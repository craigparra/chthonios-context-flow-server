"""Stand-ins for the tests: Chthonios in memory, the Lean program from recorded answers, and the example flows as the
resources that store them."""
import copy
import hashlib
import json
import os
from pathlib import Path

from flow_service.resources import binding_resources, direction_resources, examples_resources, to_resources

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


def digest(value) -> str:
    """A stand-in for `flow digest`: different for different JSON, and nothing more is asked of it here."""
    return hashlib.sha256(json.dumps(value, sort_keys=True, ensure_ascii=False).encode("utf-8", "surrogatepass")).hexdigest()


def recorded_key(flows, proofs=None):
    """What a recorded answer is filed under: the flows, and the proofs that came with them."""
    return digest({"flows": flows, "proofs": proofs or []})


class FakeLean:
    """Gives what the real program gave for the same flows. test_checker checks the recording against the program."""

    def __init__(self):
        self.recorded = json.loads(RECORDED.read_text())
        self.refuse = None
        self.digested = []

    def check(self, flows, proofs=None):
        if self.refuse:
            raise self.refuse
        return copy.deepcopy(self.recorded[recorded_key(flows, proofs)])

    def digest(self, flows):
        self.digested.append(flows)
        return "d" + digest(flows)[1:]


def example():
    return json.loads((EXAMPLES / "corpus-check.json").read_text())


def stored(flows, ns=NS, proofs=()):
    """The resources and Statements that store `flows`, as chthonios-context-praxes keeps the corpus check."""
    return to_resources(flows, ns, proofs)


# What the echo's `fade` promises, as its file writes it. Tests change it to see a proof stop counting.
ENSURES = "length(e.lines) == length(filter(in.words, w => 0 < size(w)))"


def echo():
    return json.loads((EXAMPLES / "fading-echo.json").read_text())


def echo_proofs():
    return json.loads((EXAMPLES / "fading-echo.proofs.json").read_text())["proofs"]


BIND = "flow-bind.chthonios.org/v1"


def exported_binding(name):
    """One of examples/bindings: what `flow emit --binding` reads."""
    return json.loads((EXAMPLES / "bindings" / f"{name}.json").read_text())


def bound(name, ns=NS):
    """An example binding as it is stored: its Profile, its Binding and its Examples in `ns`, and each Direction in its vocabulary's
    namespace."""
    file = exported_binding(name)
    return binding_resources(file, ns) + direction_resources(file) + examples_resources(file, ns)
