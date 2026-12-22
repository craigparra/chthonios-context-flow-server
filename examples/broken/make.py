# Writes the broken copies of corpus-check.json that the tests use. Each differs from the good file in one way.
# It edits JSON only: it never reads the flow language.
#   python3 -I examples/broken/make.py
import copy, json, os
here = os.path.dirname(os.path.abspath(__file__))
good = json.load(open(os.path.join(here, "..", "corpus-check.json")))

def node(d, flow, name): return next(n for n in d["flows"][flow]["nodes"] if n["name"] == name)
def edge(d, flow, name): return next(e for e in d["flows"][flow]["edges"] if e["name"] == name)
ITEM, MAIN = 0, 1
cases = {}
def case(name):
    def wrap(fn):
        d = copy.deepcopy(good); fn(d); cases[name] = d
    return wrap

@case("node-twice")
def _(d): d["flows"][MAIN]["nodes"].append({"name": "Report", "kind": "handoff", "in": "{ passed: Int, failed: Int }"})
@case("edge-twice")
def _(d): d["flows"][MAIN]["edges"].append(dict(edge(d, MAIN, "summarised"), name="Summarised"))
@case("flow-twice")
def _(d): d["flows"].append(dict(copy.deepcopy(d["flows"][ITEM]), name="Check-Item"))
@case("unknown-node")
def _(d): edge(d, MAIN, "summarised")["to"] = "nowhere"
@case("no-start")
def _(d): d["flows"][MAIN]["start"] = "nowhere"
@case("function-without-transform")
def _(d): del node(d, ITEM, "route-item")["transform"]
@case("relation-without-ensures")
def _(d): node(d, MAIN, "summarise-check")["kind"] = "relation"
@case("handoff-with-out")
def _(d): node(d, MAIN, "report")["out"] = "| Done"; node(d, MAIN, "report")["ends"] = ["Done"]
@case("flow-node-without-flow")
def _(d): node(d, MAIN, "summarise-check")["kind"] = "flow"
@case("effect-with-transform")
def _(d): node(d, MAIN, "summarise-check")["transform"] = "Failed { reason: \"x\" }"
@case("transform-wrong-type")
def _(d): node(d, ITEM, "route-item")["transform"] = "1"
@case("ensures-not-bool")
def _(d): node(d, ITEM, "route-item")["ensures"] = "out"
@case("example-wrong-type")
def _(d): node(d, MAIN, "summarise-check")["examples"][0]["in"] = {"name": 3}
@case("example-extra-field")
def _(d): node(d, MAIN, "summarise-check")["examples"][0]["note"] = "x"
@case("ends-unknown-case")
def _(d): node(d, MAIN, "summarise-check")["ends"] = ["Nope"]
@case("case-named-wait")
def _(d): n = node(d, MAIN, "summarise-check"); n["out"] += " | Wait"; n["ends"] = ["Wait"]
@case("case-without-edge")
def _(d): d["flows"][MAIN]["edges"].remove(edge(d, MAIN, "summary-failed"))
@case("end-with-edge")
def _(d): node(d, MAIN, "summarise-check")["ends"] = ["Failed"]
@case("two-edges-one-unguarded")
def _(d): del edge(d, MAIN, "summarised")["guard"]
@case("guard-not-bool")
def _(d): edge(d, MAIN, "summarised")["guard"] = "out.passed"
@case("each-not-list")
def _(d): edge(d, MAIN, "split")["each"] = "out.check"
@case("bind-wrong-type")
def _(d): edge(d, MAIN, "summarised")["bind"] = "out.passed"
@case("bound-without-otherwise")
def _(d): edge(d, MAIN, "summarised")["bound"] = 2
@case("otherwise-without-bound")
def _(d): edge(d, MAIN, "summarised")["otherwise"] = "report"
@case("otherwise-wrong-type")
def _(d): e = edge(d, MAIN, "summarised"); e["bound"] = 2; e["otherwise"] = "report-failure"
@case("cycle-without-bound")
def _(d):
    n = node(d, MAIN, "summarise-check"); n["out"] += " | Again"
    d["flows"][MAIN]["edges"].append({"name": "again", "from": "summarise-check", "case": "Again", "to": "summarise-check", "bind": "in"})
@case("each-without-via")
def _(d): del edge(d, MAIN, "split")["via"]
@case("each-to-plain-node")
def _(d): del node(d, MAIN, "check-completion")["gathers"]
@case("gather-wrong-in")
def _(d): node(d, MAIN, "check-completion")["in"] = "{ from: { check: Text, items: List Item }, results: List Verdict? }"
@case("each-bind-wrong-type")
def _(d): edge(d, MAIN, "split")["bind"] = "out.check"
@case("each-with-bound")
def _(d): e = edge(d, MAIN, "split"); e["bound"] = 2; e["otherwise"] = "check-completion"
@case("plain-edge-into-gather")
def _(d):
    n = node(d, MAIN, "summarise-check"); n["out"] += " | Back"
    d["flows"][MAIN]["nodes"].append({"name": "stop", "kind": "handoff", "in": node(d, MAIN, "check-completion")["in"]})
    d["flows"][MAIN]["edges"].append({"name": "back", "from": "summarise-check", "case": "Back", "to": "check-completion", "bound": 1, "otherwise": "stop",
                                      "bind": "{ from: { check: \"c\", items: [] }, results: [] }"})
@case("flows-in-a-cycle")
def _(d):
    d["flows"][ITEM]["nodes"].append({"name": "again", "kind": "flow", "flow": "corpus-check", "in": "{ corpus: Text }"})
@case("flow-node-wrong-in")
def _(d):
    d["flows"][MAIN]["nodes"].append({"name": "one-item", "kind": "flow", "flow": "check-item", "in": "{ id: Text }",
        "out": "| Judged { verdict: Verdict } | Failed { reason: Text }", "ends": ["Judged", "Failed"]})
@case("flow-node-lacks-case")
def _(d):
    d["flows"][MAIN]["nodes"].append({"name": "one-item", "kind": "flow", "flow": "check-item", "in": "Item",
        "out": "| Judged { verdict: Verdict }", "ends": ["Judged"]})
@case("ends-two-types")
def _(d): n = node(d, ITEM, "check-unit"); n["out"] = "| Judged { verdict: Verdict } | Failed { why: Text }"; n["examples"] = []
@case("unreached-node")
def _(d): d["flows"][MAIN]["nodes"].append({"name": "orphan", "kind": "handoff", "in": "{ x: Int }"})
@case("guards-gap")
def _(d): edge(d, MAIN, "nothing-checked")["guard"] = "out.passed + out.failed == 0"
@case("guards-overlap")
def _(d): edge(d, MAIN, "nothing-checked")["guard"] = "out.passed + out.failed <= 1"
@case("gather-waits-when-full")
def _(d): node(d, MAIN, "check-completion")["transform"] = "if length(in.results) == 1 then Wait else Summarise { name: in.from.check }"
@case("ensures-broken")
def _(d): node(d, ITEM, "route-item")["ensures"] = "out != in"
@case("flow-node-with-ensures")
def _(d):
    d["flows"][MAIN]["nodes"].append({"name": "one-item", "kind": "flow", "flow": "check-item", "in": "Item",
        "out": "| Judged { verdict: Verdict } | Failed { reason: Text }", "ends": ["Judged", "Failed"], "ensures": "out == out"})
@case("example-breaks-ensures")
def _(d): node(d, ITEM, "check-unit")["ensures"] = "out != Judged { verdict: Unsure }"
@case("unknown-field")
def _(d): node(d, ITEM, "route-item")["ensure"] = "out == in"

for name, d in cases.items():
    json.dump(d, open(os.path.join(here, name + ".json"), "w"), indent=2)
open(os.path.join(here, "not-json.json"), "w").write("{ this isn't JSON")
json.dump({"nodes": []}, open(os.path.join(here, "no-flows.json"), "w"))
d = copy.deepcopy(good); del node(d, MAIN, "report")["kind"]; json.dump(d, open(os.path.join(here, "node-without-kind.json"), "w"), indent=2)
d = copy.deepcopy(good); node(d, MAIN, "report")["in"] = "{ passed: "; json.dump(d, open(os.path.join(here, "bad-type-text.json"), "w"), indent=2)
print(len(cases) + 4, "files")
