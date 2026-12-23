"""Tests of the exporter: stored flow resources and Statements become the file `flow check` reads."""
import contextlib
import io
import tempfile
import unittest

import json
import os
from pathlib import Path

from flow_service.resources import FlowExportError, export, main, proofs, to_resources

EXAMPLES = Path(os.environ.get("FLOW_EXAMPLES", Path(__file__).resolve().parents[2] / "examples"))

API = "flow.chthonios.org/v1"


def ref(kind, name):
    return {"apiVersion": API, "kind": kind, "name": name}


def res(resource_kind, resource_name, **spec):
    return {"apiVersion": API, "kind": resource_kind, "metadata": {"name": resource_name},
            "spec": {"flow": {k.rstrip("_"): v for k, v in spec.items()}}}


def st(flow, edge, predicate, node, context_kind="Flow"):
    return {"apiVersion": "context.chthonios.org/v1", "kind": "Statement",
            "metadata": {"name": f"{flow}-{edge}-{predicate}"},
            "spec": {"context": {"apiVersion": API, "kind": context_kind, "name": flow} if flow else None,
                     "subject": ref("Edge", edge),
                     "predicate": {"apiVersion": "owl.chthonios.org/v1", "kind": "ObjectProperty", "namespace": "flow", "name": predicate},
                     "object": ref("Node", node)}}


def small():
    return [
        res("Flow", "one", start=ref("Node", "a"), types="type T = | A"),
        res("Node", "a", kind="function", in_="{ n: Int }", out="| Done { n: Int }", transform="Done { n: in.n }"),
        res("Node", "h", kind="handoff", in_="{ n: Int }"),
        res("Edge", "go", case="Done", bind="out"),
        st("one", "go", "from", "a"), st("one", "go", "to", "h"),
    ]


class ExportTest(unittest.TestCase):
    def test_a_small_flow(self):
        self.assertEqual(export(small()), {"flows": [{
            "name": "one", "start": "a", "types": "type T = | A",
            "nodes": [
                {"name": "a", "kind": "function", "in": "{ n: Int }", "out": "| Done { n: Int }", "transform": "Done { n: in.n }"},
                {"name": "h", "kind": "handoff", "in": "{ n: Int }"}],
            "edges": [{"name": "go", "from": "a", "to": "h", "case": "Done", "bind": "out"}]}]})

    def test_every_field_of_a_node_and_an_edge(self):
        docs = small() + [
            res("Flow", "inner", start=ref("Node", "h")),
            res("Node", "g", kind="function", in_="{ from: { n: Int }, results: List T? }", out="| Ok", ends=["Ok"],
                transform="Ok", ensures="out == Ok", gathers=ref("Edge", "split")),
            res("Node", "e", kind="effect", in_="{ n: Int }", out="| Ok | No", ends=["Ok", "No"],
                examples=[{"in": {"n": 1}, "out": {"tag": "Ok"}}]),
            res("Node", "f", kind="flow", in_="{ n: Int }", out="| Ok", runs=ref("Flow", "inner")),
            res("Edge", "split", case="Done", each="[out]", via=ref("Flow", "inner"), bind="it"),
            res("Edge", "again", case="Done", guard="0 < out.n", bind="out", bound=2, otherwise=ref("Node", "h")),
            res("Flow", "two", start=ref("Node", "a")),
            st("two", "split", "from", "a"), st("two", "split", "to", "g"),
            st("two", "again", "from", "e"), st("two", "again", "to", "f"),
        ]
        two = next(f for f in export(docs)["flows"] if f["name"] == "two")
        by = {n["name"]: n for n in two["nodes"]}
        self.assertEqual(by["g"]["gathers"], "split")
        self.assertEqual(by["g"]["ends"], ["Ok"])
        self.assertEqual(by["g"]["ensures"], "out == Ok")
        self.assertEqual(by["e"]["examples"], [{"in": {"n": 1}, "out": {"tag": "Ok"}}])
        self.assertEqual(by["f"]["flow"], "inner")
        self.assertNotIn("runs", by["f"])
        edges = {e["name"]: e for e in two["edges"]}
        self.assertEqual(edges["split"], {"name": "split", "from": "a", "to": "g", "case": "Done", "each": "[out]", "via": "inner", "bind": "it"})
        self.assertEqual(edges["again"], {"name": "again", "from": "e", "to": "f", "case": "Done", "guard": "0 < out.n",
                                          "bind": "out", "bound": 2, "otherwise": "h"})
        self.assertNotIn("types", two)

    def test_a_node_in_two_flows_is_in_both_and_each_has_its_own_edges(self):
        docs = small() + [res("Flow", "other", start=ref("Node", "a")), res("Edge", "skip", case="Done", bind="out"),
                          st("other", "skip", "from", "a"), st("other", "skip", "to", "h")]
        flows = {f["name"]: f for f in export(docs)["flows"]}
        self.assertEqual([e["name"] for e in flows["one"]["edges"]], ["go"])
        self.assertEqual([e["name"] for e in flows["other"]["edges"]], ["skip"])
        self.assertEqual([n["name"] for n in flows["other"]["nodes"]], ["a", "h"])

    def test_text_is_exported_unchanged(self):
        text = 'if in.name == "é\\\\" then\n  A { s: "q\\"q" }\nelse B'
        docs = small()
        docs[1]["spec"]["flow"]["transform"] = text
        self.assertEqual(export(docs)["flows"][0]["nodes"][0]["transform"], text)

    def test_names_ignore_case(self):
        docs = small()
        docs[4]["spec"]["object"]["name"] = "A"
        docs[5]["spec"]["context"]["name"] = "ONE"
        docs[0]["spec"]["flow"]["start"]["name"] = "A"
        flow = export(docs)["flows"][0]
        self.assertEqual((flow["start"], flow["edges"][0]["from"], flow["edges"][0]["to"]), ("a", "a", "h"))

    def test_a_flow_with_one_node_and_no_edges(self):
        docs = [res("Flow", "lone", start=ref("Node", "a")), res("Node", "a", kind="handoff", in_="{}")]
        self.assertEqual(export(docs), {"flows": [{"name": "lone", "start": "a", "nodes": [{"name": "a", "kind": "handoff", "in": "{}"}], "edges": []}]})

    def test_only_the_flows_asked_for(self):
        docs = small() + [res("Flow", "lone", start=ref("Node", "h"))]
        self.assertEqual([f["name"] for f in export(docs, ["lone"])["flows"]], ["lone"])
        with self.assertRaisesRegex(FlowExportError, "nowhere"):
            export(docs, ["nowhere"])

    def test_an_edge_without_to_is_refused(self):
        docs = small()[:5]
        with self.assertRaisesRegex(FlowExportError, r"flow one.*edge go.*to"):
            export(docs)

    def test_an_edge_with_two_from_is_refused(self):
        docs = small() + [st("one", "go", "from", "h")]
        docs[-1]["metadata"]["name"] = "second"
        with self.assertRaisesRegex(FlowExportError, r"flow one.*edge go.*from"):
            export(docs)

    def test_a_statement_that_names_a_missing_node_is_refused(self):
        docs = small()
        docs[5]["spec"]["object"]["name"] = "ghost"
        with self.assertRaisesRegex(FlowExportError, r"flow one.*ghost"):
            export(docs)

    def test_a_statement_about_a_missing_edge_is_refused(self):
        docs = small() + [st("one", "phantom", "from", "a"), st("one", "phantom", "to", "h")]
        with self.assertRaisesRegex(FlowExportError, r"flow one.*phantom"):
            export(docs)

    def test_a_missing_start_node_is_refused(self):
        docs = small()
        docs[0]["spec"]["flow"]["start"]["name"] = "ghost"
        with self.assertRaisesRegex(FlowExportError, r"flow one.*ghost"):
            export(docs)

    def test_ends_as_one_value_is_a_list(self):
        docs = small()
        docs[1]["spec"]["flow"]["ends"] = "Done"
        self.assertEqual(export(docs)["flows"][0]["nodes"][0]["ends"], ["Done"])

    def test_statements_of_other_contexts_are_ignored(self):
        docs = small() + [st(None, "go", "from", "h"), st("one", "go", "to", "a", context_kind="Entity")]
        docs[-2]["metadata"]["name"] = "no-context"
        docs[-1]["metadata"]["name"] = "other-kind"
        docs.append({"apiVersion": "context.chthonios.org/v1", "kind": "Statement", "metadata": {"name": "text-context"},
                     "spec": {"context": "one", "subject": ref("Edge", "go"), "predicate": "flow:from", "object": ref("Node", "h")}})
        self.assertEqual(export(docs)["flows"][0]["edges"], [{"name": "go", "from": "a", "to": "h", "case": "Done", "bind": "out"}])

    def test_implemented_by_is_not_exported(self):
        docs = small()
        docs.append(st("one", "a", "implementedBy", "h"))
        docs[-1]["spec"]["subject"] = ref("Node", "a")
        self.assertEqual(len(export(docs)["flows"][0]["edges"]), 1)

    def test_nodes_and_edges_are_in_name_order(self):
        docs = small() + [res("Edge", "back", case="Done", bind="out"), st("one", "back", "from", "a"), st("one", "back", "to", "h")]
        self.assertEqual([e["name"] for e in export(docs)["flows"][0]["edges"]], ["back", "go"])

    def test_a_misspelt_field_is_refused_and_named(self):
        for index, field, word in [(1, "ensure", "node a"), (3, "gaurd", "edge go"), (0, "typs", "flow one")]:
            with self.subTest(word):
                docs = small()
                docs[index]["spec"]["flow"][field] = "x"
                with self.assertRaisesRegex(FlowExportError, rf"{word}.*{field}"):
                    export(docs)

    def test_a_field_the_statements_say_is_refused_as_a_field(self):
        docs = small()
        docs[3]["spec"]["flow"]["from"] = ref("Node", "a")
        with self.assertRaisesRegex(FlowExportError, r"edge go.*from"):
            export(docs)

    def test_asking_for_a_flow_also_gives_the_flows_it_runs(self):
        docs = small() + [
            res("Flow", "inner", start=ref("Node", "h")),
            res("Flow", "deep", start=ref("Node", "h")),
            res("Flow", "apart", start=ref("Node", "h")),
            res("Node", "f", kind="flow", in_="{ n: Int }", out="| Ok", ends=["Ok"], runs=ref("Flow", "deep")),
            res("Flow", "mid", start=ref("Node", "f")),
            res("Flow", "outer", start=ref("Node", "a")),
            res("Edge", "split", case="Done", each="[out]", via=ref("Flow", "mid"), bind="it"),
            st("outer", "split", "from", "a"), st("outer", "split", "to", "h"),
        ]
        self.assertEqual([f["name"] for f in export(docs, ["outer"])["flows"]], ["outer", "mid", "deep"])

    def test_a_missing_flow_that_is_run_is_left_for_lean_to_report(self):
        docs = small() + [res("Node", "f", kind="flow", in_="{}", out="| Ok", runs=ref("Flow", "ghost")),
                          res("Flow", "outer", start=ref("Node", "f"))]
        flows = export(docs, ["outer"])["flows"]
        self.assertEqual([f["name"] for f in flows], ["outer"])
        self.assertEqual(flows[0]["nodes"][0]["flow"], "ghost")

    def test_a_source_with_no_flows_is_a_failure(self):
        with tempfile.NamedTemporaryFile("w", suffix=".yaml") as f:
            f.write("apiVersion: flow.chthonios.org/v1\nkind: Node\nmetadata: {name: a}\nspec: {flow: {kind: handoff, in: '{}'}}\n")
            f.flush()
            err, out = io.StringIO(), io.StringIO()
            with contextlib.redirect_stderr(err), contextlib.redirect_stdout(out):
                code = main(["--file", f.name])
        self.assertEqual((code, out.getvalue()), (1, ""))
        self.assertIn("no flows", err.getvalue())


def proof(name, flow, obligation="ensures:a", lean="flow_auto"):
    return res("Proof", name, proves=ref("Flow", flow), obligation=obligation, lean=lean)


class ProofsTest(unittest.TestCase):
    def test_proofs_come_in_name_order_with_their_text_unchanged(self):
        text = "intro i p hi hg\n  flow_eval  -- é 😀\n"
        got = proofs(small() + [proof("zeta", "One"), proof("Alpha", "one", "guards:a:Done", text)])
        self.assertEqual(got, [{"name": "Alpha", "flow": "one", "obligation": "guards:a:Done", "lean": text},
                               {"name": "zeta", "flow": "one", "obligation": "ensures:a", "lean": "flow_auto"}])

    def test_a_proof_without_its_fields_is_passed_over(self):
        broken = [res("Proof", "a", proves=ref("Flow", "one"), obligation="ensures:a"),
                  res("Proof", "b", obligation="ensures:a", lean="flow_auto"),
                  res("Proof", "c", proves=ref("Flow", "one"), obligation=3, lean="flow_auto"),
                  {"apiVersion": API, "kind": "Proof", "metadata": {"name": "d"}, "spec": {"flow": "text"}},
                  {**proof("e", "one"), "apiVersion": "other.org/v1"}]
        self.assertEqual(proofs(broken), [])

    def test_the_command_prints_the_proofs_of_the_flows_asked_for(self):
        with tempfile.NamedTemporaryFile("w", suffix=".yaml") as f:
            f.write("\n---\n".join(json.dumps(d) for d in small() + [proof("p", "one"), proof("q", "two")]))
            f.flush()
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                code = main(["--file", f.name, "--proofs", "--flow", "One"])
        self.assertEqual(code, 0)
        self.assertEqual([p["name"] for p in json.loads(out.getvalue())["proofs"]], ["p"])


class ToResourcesTest(unittest.TestCase):
    def test_what_is_stored_exports_as_the_file_it_came_from(self):
        for name in ("corpus-check", "fading-echo", "order", "label"):
            with self.subTest(name):
                flows = json.loads((EXAMPLES / f"{name}.json").read_text())
                back = export(to_resources(flows, "ns"))
                key = lambda f: {**f, "nodes": sorted(f["nodes"], key=lambda n: n["name"]),  # noqa: E731
                                 "edges": sorted(f["edges"], key=lambda e: e["name"])}
                self.assertEqual(sorted((key(f) for f in back["flows"]), key=lambda f: f["name"]),
                                 sorted((key(f) for f in flows["flows"]), key=lambda f: f["name"]))

    def test_the_orders_types_are_stored_as_the_text_they_are(self):
        # A node's types are text that only Lean reads. The new types pass through as written.
        flows = json.loads((EXAMPLES / "order.json").read_text())
        given = json.loads((EXAMPLES / "order.proofs.json").read_text())["proofs"]
        docs = to_resources(flows, "ns", given)
        total = next(d for d in docs if d["kind"] == "Node" and d["metadata"]["name"] == "total")
        self.assertIn("price: Decimal, quantity: UInt16", total["spec"]["flow"]["in"])
        self.assertIn("units: Map Text Int", total["spec"]["flow"]["out"])
        self.assertEqual(proofs(docs), given)

    def test_proofs_are_stored_and_read_back(self):
        flows = json.loads((EXAMPLES / "fading-echo.json").read_text())
        given = json.loads((EXAMPLES / "fading-echo.proofs.json").read_text())["proofs"]
        docs = to_resources(flows, "ns", given)
        self.assertEqual(proofs(docs), sorted(given, key=lambda p: p["name"]))
        self.assertTrue(all(d["metadata"]["namespace"] == "ns" for d in docs))
        stored = next(d for d in docs if d["kind"] == "Proof")
        self.assertEqual(sorted(stored["spec"]["flow"]), ["lean", "obligation", "proves"])

    def test_two_nodes_of_one_name_that_differ_are_refused(self):
        node = lambda out: {"name": "n", "kind": "handoff", "in": out}  # noqa: E731
        flows = {"flows": [{"name": "a", "start": "n", "nodes": [node("{}")], "edges": []},
                           {"name": "b", "start": "n", "nodes": [node("{ x: Int }")], "edges": []}]}
        with self.assertRaisesRegex(FlowExportError, "two nodes are called n and differ"):
            to_resources(flows, "ns")
        flows["flows"][1]["nodes"] = [node("{}")]
        self.assertEqual(len([d for d in to_resources(flows, "ns") if d["kind"] == "Node"]), 1)
