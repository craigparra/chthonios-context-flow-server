
// A run. A flow's module gives its graph as a table: each node with its cases, and each case with the edges that
// leave on it. `run` follows the table as Lean's `exec` follows the flow, until the run rests.

/** The names of the edges whose guards hold for an output of a node, in the flow's order. */
export function matching(node, input, output, provided) {
  const found = node.cases.get(node.which(output));
  if (found === undefined) return [];
  return found.edges.filter((edge) => edge.guard === null || edge.guard(input, output, provided)).map((edge) => edge.name);
}

/** The edge of a node, by its name. */
export function edgeOf(node, name) {
  for (const found of node.cases.values()) {
    for (const edge of found.edges) if (edge.name === name) return edge;
  }
  return undefined;
}

/** Whether what was supplied for a node is one of the node's cases and keeps its ensures. */
export function keeps(node, input, output, provided) {
  return node.out().is(output) && node.ensures(input, output, provided);
}

const CHECKED = new WeakSet();

/** A provided whose every answer is looked at before the flow has it. A provided interface answers at once, in the
 * middle of an expression, so a promise is no answer: an `async` method would else be read as a true Bool, or go
 * on into a record. It is a TypeError, as is an interface the provided has no method for. */
function checked(provided) {
  if (CHECKED.has(provided)) return provided;
  const methods = new Map();
  // Over an object of its own: a provided may be frozen, and nothing may stand in for a frozen object's own method.
  const out = new Proxy({}, {
    get(_, name) {
      if (typeof name !== "string") return provided[name];
      let method = methods.get(name);
      if (method === undefined) {
        method = (...given) => {
          if (typeof provided[name] !== "function") throw new TypeError(`the provided has no method ${name}: a flow calls it`);
          const answer = provided[name](...given);
          if (answer !== null && typeof answer === "object" && typeof answer.then === "function") {
            throw new TypeError(`the provided interface ${name} gave a promise: a provided interface answers at once, so its method can't be async`);
          }
          return answer;
        };
        methods.set(name, method);
      }
      return method;
    },
  });
  CHECKED.add(out);
  return out;
}

/** Runs a flow from its start until the run rests. `given.supplied` answers for each effect and relation node, and
 * without it the body files do. `given.provided` answers each provided interface, and without it the package's
 * standard answers do, where it has them. A body gives one of its node's cases, or `null` for no answer, and may be
 * async. One that gives `undefined` is a TypeError: a function that forgot to return isn't a body with no answer.
 * A body nobody has written throws NoBody, which is let through. */
export async function run(flow, input, given = {}) {
  const supplied = given.supplied ?? flow.bodies();
  const provided = checked(given.provided ?? flow.standard());
  const budget = new Map(flow.bounds);
  let name = flow.start;
  let held = input;
  for (;;) {
    const node = flow.nodes.get(name);
    if (node.kind === "handoff") return new HandedOff(flow.name, name, held);
    let output;
    if (node.kind === "flow") {
      const rest = await run(node.sub(), held, { supplied: supplied[node.key], provided });
      if (!(rest instanceof Ended)) return rest;
      output = node.cases.get(rest.case).make(rest.value);
    } else if (node.kind !== "function") {
      output = await supplied[node.key](held);
      if (output === undefined) throw new TypeError(`the body of ${name} of ${flow.name} gave undefined: give one of the node's cases, or null for no answer`);
      if (output === null) return new Unanswered(flow.name, name, held);
    }
    try {
      if (node.kind === "function") output = node.run(held, provided);
      else if (node.kind !== "flow" && !keeps(node, held, output, provided)) throw new ContractBroken(flow.name, name, held, output);
      const caseName = node.which(output);
      const found = node.cases.get(caseName);
      if (found.waits) return new Waiting(flow.name, name);
      if (found.ends) return new Ended(flow.name, name, caseName, found.value(output));
      const holding = found.edges.filter((edge) => edge.guard === null || edge.guard(held, output, provided));
      if (holding.length !== 1) return new NoEdge(flow.name, name, output, holding.map((edge) => edge.name));
      const edge = holding[0];
      if (edge.each !== null) {
        const results = [];
        for (const it of edge.each(held, output, provided)) {
          const rest = await run(edge.via(), edge.bind(held, output, provided, it), { supplied: supplied[edge.key], provided });
          if (rest instanceof NoEdge || rest instanceof UnansweredCall) return rest;
          results.push(rest instanceof Ended ? edge.results.get(rest.case)(rest.value) : null);
        }
        held = edge.gather(output, results);
        name = edge.to;
        continue;
      }
      const next = edge.bind(held, output, provided);
      if (edge.bound === null) name = edge.to;
      else if (budget.get(edge.name) === 0) name = edge.otherwise;
      else {
        budget.set(edge.name, budget.get(edge.name) - 1);
        name = edge.to;
      }
      held = next;
    } catch (fault) {
      if (fault instanceof NoAnswer) return new UnansweredCall(flow.name, name, fault.interface, fault.arguments);
      throw fault;
    }
  }
}
