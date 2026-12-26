// What every test file of the package uses: the fixtures Lean computed, and what holds the package to each.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";

import * as codec from "../src/codec.js";
import * as $ from "../src/runtime.js";

/** A fixture file, read as Lean wrote it: no number passes through a JavaScript number. */
function fixture(path) {
  return $.parseJson(readFileSync(new URL(`./fixtures/${path}`, import.meta.url), "utf8"));
}

/** Two JSON values are the same when they are written as the same text. */
function same(got, want) {
  assert.equal($.writeJson(got), $.writeJson(want));
}

/** A provided that answers what a fixture holds, by each interface's name, and has no answer for anything else. */
function providedFrom(table) {
  const out = {};
  for (const [name, entry] of codec.provided) {
    out[entry.method] = (...given) => {
      const written = entry.params.map(([, type], at) => $.writeJson(type.write(given[at])));
      for (const answer of table?.get(name) ?? []) {
        if (entry.params.every(([param], at) => $.writeJson(answer.get("in").get(param)) === written[at])) {
          return entry.result.read(answer.get("out"));
        }
      }
      throw new $.NoAnswer(name, given);
    };
  }
  return out;
}

/** What a flow is supplied: each node answering what `answers` holds for it, and nothing otherwise. */
function suppliedFrom(flow, answers) {
  const out = {};
  for (const [name, node] of flow.nodes) {
    if (node.kind === "effect" || node.kind === "relation") {
      const key = `${flow.name}/${name}`;
      const pairs = (answers?.get(flow.name)?.get(name) ?? []).map((answer) => [
        codec.inputs.get(key).read(answer.get("in")),
        codec.outputs.get(key).read(answer.get("out")),
      ]);
      out[node.key] = (input) => {
        for (const [given, output] of pairs) if ($.equal(given, input)) return output;
        return null;
      };
    }
    if (node.kind === "flow") out[node.key] = suppliedFrom(node.sub(), answers);
    if (node.kind === "handoff") continue;
    for (const found of node.cases.values()) {
      for (const edge of found.edges) if (edge.each !== null) out[edge.key] = suppliedFrom(edge.via(), answers);
    }
  }
  return out;
}

function edgeAndNext(flow, node, held, input, output, provided) {
  const edges = $.matching(node, input, output, provided);
  if (held.get("edge") === null) assert.notEqual(edges.length, 1);
  else assert.deepEqual(edges, [held.get("edge")]);
  if (held.get("next") !== null) {
    const bound = $.edgeOf(node, held.get("edge")).bind(input, output, provided);
    same(codec.inputs.get(`${flow.name}/${held.get("next").get("node")}`).write(bound), held.get("next").get("input"));
  }
}

/** A function node, held to what Lean's evaluator gives. `loses` says two values of its output can have one JSON,
 * so what is written is compared, and not what is read. */
export function functionNode(module, name, loses) {
  const flow = module.flow;
  const node = flow.nodes.get(name);
  const [ins, outs] = [codec.inputs.get(`${flow.name}/${name}`), codec.outputs.get(`${flow.name}/${name}`)];
  const file = fixture(`${flow.name}/nodes/${name}.json`);
  const provided = providedFrom(file.get("provided"));
  for (const held of file.get("cases")) {
    test(`${flow.name}, node ${name}: ${held.get("name")}`, () => {
      const input = ins.read(held.get("in"));
      same(ins.write(input), held.get("in"));
      const output = node.run(input, provided);
      same(outs.write(output), held.get("out"));
      if (loses) same(outs.write(outs.read(held.get("out"))), held.get("out"));
      else assert.ok($.equal(outs.read(held.get("out")), output), "the output read from JSON isn't the output");
      edgeAndNext(flow, node, held, input, output, provided);
    });
  }
}

/** An effect or relation node: its ensures as a check, and its edges, held to what Lean's evaluator gives. */
export function suppliedNode(module, name) {
  const flow = module.flow;
  const node = flow.nodes.get(name);
  const [ins, outs] = [codec.inputs.get(`${flow.name}/${name}`), codec.outputs.get(`${flow.name}/${name}`)];
  const file = fixture(`${flow.name}/nodes/${name}.json`);
  const provided = providedFrom(file.get("provided"));
  for (const held of file.get("cases")) {
    test(`${flow.name}, node ${name}: ${held.get("name")}`, () => {
      const input = ins.read(held.get("in"));
      const output = outs.read(held.get("out"));
      same(outs.write(output), held.get("out"));
      assert.equal(node.ensures(input, output, provided), held.get("holds"));
      if (held.get("holds")) edgeAndNext(flow, node, held, input, output, provided);
    });
  }
}

/** Whole runs of a flow, held to how Lean's evaluator says each rests. `entry` is what runs it. */
export function runs(module, entry = module.run, label = module.flow.name) {
  const flow = module.flow;
  const ins = codec.inputs.get(`${flow.name}/${flow.start}`);
  const file = fixture(`${flow.name}/run.json`);
  // With nothing given, the package's own answers and body files are what a run has: it rests, or it stops at a
  // body nobody has written.
  for (const held of file.get("cases").slice(0, 3)) {
    test(`${label}, run with the package's own answers and bodies: ${held.get("name")}`, async () => {
      let rest;
      try {
        rest = await entry(ins.read(held.get("in")));
      } catch (fault) {
        if (!(fault instanceof $.NoBody)) throw fault;
        return;
      }
      assert.ok([$.Ended, $.HandedOff, $.NoEdge, $.Waiting, $.Unanswered, $.UnansweredCall].some((kind) => rest instanceof kind), "the run gave no rest");
      $.restToJson(codec, rest);
    });
  }
  for (const held of file.get("cases")) {
    test(`${label}, run: ${held.get("name")}`, async () => {
      const given = {
        supplied: suppliedFrom(flow, held.get("answers")),
        provided: providedFrom(held.has("provided") ? held.get("provided") : file.get("provided")),
      };
      if (held.has("broken")) {
        const broken = held.get("broken");
        await assert.rejects(
          async () => entry(ins.read(held.get("in")), given),
          (fault) => fault instanceof $.ContractBroken && fault.flow === broken.get("flow") && fault.node === broken.get("node"),
        );
        return;
      }
      same($.restToJson(codec, await entry(ins.read(held.get("in")), given)), held.get("rest"));
    });
  }
}

/** A node's input as a caller might send it: what Lean reads is read to the same value, and what Lean refuses is
 * refused. */
export function reads() {
  for (const held of fixture("reads.json").get("cases")) {
    test(`read: ${held.get("name")}`, () => {
      const type = codec.inputs.get(`${held.get("flow")}/${held.get("node")}`);
      if (held.get("refused")) assert.throws(() => type.read(held.get("json")), $.Refused);
      else same(type.write(type.read(held.get("json"))), held.get("value"));
    });
  }
}

/** Each scalar type's JSON: what Lean reads is read to the same value, and what Lean refuses is refused. */
export function scalars() {
  for (const held of fixture("scalars.json").get("cases")) {
    test(`scalar: ${held.get("name")}`, () => {
      const type = codec.scalars.get(held.get("type"));
      if (held.get("refused")) {
        assert.throws(() => type.read(held.get("json")), $.Refused);
        return;
      }
      const value = type.read(held.get("json"));
      assert.ok(type.is(value), "what was read isn't of the type");
      same(type.write(value), held.get("value"));
      if (typeof value === "object" && typeof value.constructor.parse === "function") {
        assert.ok($.equal(value.constructor.parse(String(value)), value), "the value's own text doesn't read back");
      }
    });
  }
}

/** The local time of an instant in a zone, as text, by the runtime's own Intl. */
function wall(zone, nanos) {
  const parts = new Intl.DateTimeFormat("en-US", {
    timeZone: zone, hourCycle: "h23", year: "numeric", month: "2-digit", day: "2-digit", hour: "2-digit", minute: "2-digit", second: "2-digit",
  }).formatToParts(new Date(Number(nanos / 1000000n)));
  return ["year", "month", "day", "hour", "minute", "second"].map((part) => parts.find((p) => p.type === part).value).join(" ");
}

/** A provided interface, apart from the flows. With a default: a result is of the interface's type, keeps its
 * contract, which is checked as Lean checks it, is what Lean computes where Lean computes it, and is the same when
 * asked again. Without one: the package has no answer. `later` says which instant a local time that comes twice
 * gives, for zone.to_instant. */
export function providedInterface(module, name, hasDefault, later = false) {
  const entry = codec.provided.get(name);
  const contract = module.contracts.get(name);
  for (const held of fixture(`provided/${name}.json`).get("cases")) {
    test(`provided ${name}: ${held.get("name")}`, (t) => {
      const given = entry.params.map(([param, type]) => type.read(held.get("in").get(param)));
      for (const tried of held.get("keeps") ?? []) {
        if (contract !== undefined) assert.equal(contract(...given, entry.result.read(tried.get("out"))), tried.get("holds"));
      }
      const standard = module.standard();
      if (!hasDefault) {
        assert.throws(() => standard[entry.method](...given), (fault) => fault instanceof $.NoAnswer && fault.interface === name
          && fault.arguments.length === given.length && fault.arguments.every((each, at) => $.equal(each, given[at])));
        return;
      }
      let result;
      try {
        result = standard[entry.method](...given);
      } catch (fault) {
        if (fault instanceof $.NoAnswer) return; // a default may have no answer for some arguments
        throw fault;
      }
      assert.ok(entry.result.is(result), "the result isn't of the interface's type");
      if (contract !== undefined) assert.ok(contract(...given, result), "the result breaks the interface's contract");
      const comes = held.get("comes");
      if (comes !== undefined) {
        const zone = held.get("in").get("zone");
        try {
          wall(zone, 0n);
        } catch {
          t.skip("the system has no data for this time zone");
          return;
        }
        if (comes === "never") assert.equal(result, null);
        else assert.notEqual(result, null);
        if (comes === "twice") {
          const steps = [-7200n, -3600n, -1800n, 1800n, 3600n, 7200n];
          const other = steps.filter((step) => wall(zone, result.nanos + step * 1000000000n) === wall(zone, result.nanos));
          assert.deepEqual(other.map((step) => step < 0n), [later]);
        }
      }
      const written = entry.result.write(result);
      if (held.has("out")) same(written, held.get("out"));
      same(entry.result.write(standard[entry.method](...given)), written);
    });
  }
}

/** The body of a node, held to the node's types and its ensures on the node's fixture inputs. A body nobody has
 * written yet throws NoBody and is skipped. One that is written gives a case, or null for no answer: undefined is a
 * fault, since a function that forgot to return isn't a body with no answer. */
export function body(module, name, loses) {
  const flow = module.flow;
  const node = flow.nodes.get(name);
  const [ins, outs] = [codec.inputs.get(`${flow.name}/${name}`), codec.outputs.get(`${flow.name}/${name}`)];
  for (const held of fixture(`${flow.name}/nodes/${name}.json`).get("cases")) {
    test(`${flow.name}, the body of ${name}: ${held.get("name")}`, async (t) => {
      const input = ins.read(held.get("in"));
      let output;
      try {
        output = await flow.bodies()[node.key](input);
      } catch (fault) {
        if (!(fault instanceof $.NoBody)) throw fault;
        t.skip("the body isn't written yet");
        return;
      }
      assert.notEqual(output, undefined, `the body of ${name} gave undefined: give one of the node's cases, or null for no answer`);
      if (output === null) return; // no answer
      assert.ok(outs.is(output), "the output isn't one of the node's cases");
      if (loses) same(outs.write(outs.read(outs.write(output))), outs.write(output));
      else assert.ok($.equal(outs.read(outs.write(output)), output), "the output doesn't read back from its JSON");
      let kept;
      try {
        kept = node.ensures(input, output, flow.standard());
      } catch (fault) {
        if (!(fault instanceof $.NoAnswer)) throw fault;
        t.skip("a provided interface has no default");
        return;
      }
      assert.ok(kept, "the output breaks the node's ensures");
    });
  }
}
