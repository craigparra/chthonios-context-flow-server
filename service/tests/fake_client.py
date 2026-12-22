"""Stand-ins for the tests: Chthonios in memory, the Lean program from recorded answers, and the example flows as the
resources that store them."""
import copy
import json
import os
from pathlib import Path

from flow_service.checker import digest

FLOW = "flow.chthonios.org/v1"
CONTEXT = "context.chthonios.org/v1"
NS = "context-flows"
EXAMPLES = Path(os.environ.get("FLOW_EXAMPLES", Path(__file__).resolve().parents[2] / "examples"))
RECORDED = Path(__file__).parent / "data" / "checks.json"


class FakeChthonios:
    def __init__(self, docs=()):
        self.docs, self.applied, self.deleted = {}, [], []
        for d in docs:
            self.put(d)

    @staticmethod
    def key(api, ns, kind, name):
        return api, ns, kind, name.lower()

    def put(self, d):
        self.docs[self.key(d["apiVersion"], d["metadata"]["namespace"], d["kind"], d["metadata"]["name"])] = copy.deepcopy(d)

    def remove(self, kind, name, api=FLOW, ns=NS):
        del self.docs[self.key(api, ns, kind, name)]

    def get(self, api, ns, kind, name):
        return copy.deepcopy(self.docs.get(self.key(api, ns, kind, name)))

    def list(self, api, ns, kind):
        return [copy.deepcopy(d) for (a, n, k, _), d in self.docs.items() if (a, n, k) == (api, ns, kind)]

    def apply(self, docs):
        for d in docs:
            self.applied.append(d)
            self.put(d)

    def delete(self, api, ns, kind, name):
        self.deleted.append((kind, name))
        self.docs.pop(self.key(api, ns, kind, name), None)


class FakeLean:
    """Gives what the real program gave for the same flows. test_checker checks the recording against the program."""

    def __init__(self):
        self.recorded = json.loads(RECORDED.read_text())
        self.refuse = None

    def check(self, flows):
        if self.refuse:
            raise self.refuse
        return copy.deepcopy(self.recorded[digest(flows)])


def example():
    return json.loads((EXAMPLES / "corpus-check.json").read_text())


def _ref(kind, name):
    return {"apiVersion": FLOW, "kind": kind, "name": name}


def stored(flows, ns=NS):
    """The resources and Statements that store `flows`, as chthonios-context-praxes keeps the corpus check."""
    out = {}

    def add(api, kind, name, spec):
        out[(kind, name)] = {"apiVersion": api, "kind": kind, "metadata": {"name": name, "namespace": ns}, "spec": spec}

    for f in flows["flows"]:
        fields = {"start": _ref("Node", f["start"])}
        if "types" in f:
            fields["types"] = f["types"]
        add(FLOW, "Flow", f["name"], {"flow": fields})
        for n in f["nodes"]:
            fields = {k: v for k, v in n.items() if k not in ("name", "gathers", "flow")}
            if "gathers" in n:
                fields["gathers"] = _ref("Edge", n["gathers"])
            if "flow" in n:
                fields["runs"] = _ref("Flow", n["flow"])
            add(FLOW, "Node", n["name"], {"flow": fields})
        for e in f["edges"]:
            fields = {k: v for k, v in e.items() if k not in ("name", "from", "to", "via", "otherwise")}
            if "via" in e:
                fields["via"] = _ref("Flow", e["via"])
            if "otherwise" in e:
                fields["otherwise"] = _ref("Node", e["otherwise"])
            add(FLOW, "Edge", e["name"], {"flow": fields})
            for which in ("from", "to"):
                add(CONTEXT, "Statement", f"{f['name']}-{e['name']}-{which}", {
                    "context": _ref("Flow", f["name"]), "subject": _ref("Edge", e["name"]),
                    "predicate": {"apiVersion": "owl.chthonios.org/v1", "kind": "ObjectProperty", "namespace": "flow", "name": which},
                    "object": _ref("Node", e[which])})
    return list(out.values())
