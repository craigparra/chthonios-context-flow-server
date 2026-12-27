import shutil

import pytest
from fastapi.testclient import TestClient

from fake_client import BIND, FLOW, NS, FakeChthonios, FakeLean, bound, digest, echo, echo_proofs, example, exported_binding, stored
from flow_service.app import create_app
from flow_service.checker import Checker
from flow_service.lean import Lean, LeanRefused
from flow_service.worker import Debouncer


class VerbLean(FakeLean):
    """Records how step, run and judge are called, and gives back a marked answer."""

    def __init__(self):
        super().__init__()
        self.calls = []

    def _answer(self, verb, flows, *rest):
        if self.refuse:
            raise self.refuse
        self.calls.append((verb, [f["name"] for f in flows["flows"]], *rest))
        return {"answered": verb, "results": [None]}

    def step(self, flows, flow, node, input, answers=None):
        return self._answer("step", flows, flow, node, input, answers)

    def run(self, flows, flow, input, answers=None):
        return self._answer("run", flows, flow, input, answers)

    def outline(self, flows, flow):
        return self._answer("outline", flows, flow)

    def trace(self, flows, flow, input, answers=None):
        return self._answer("trace", flows, flow, input, answers)

    def judge(self, flows, flow, node, input, output, answers=None):
        return self._answer("judge", flows, flow, node, input, output, answers)

    def emit(self, flows, flow, proofs=None, binding=None, allow_open=False):
        if self.refuse:
            raise self.refuse
        self.calls.append(("emit", [f["name"] for f in flows["flows"]], flow, [p["name"] for p in proofs or []], binding, allow_open))
        return {"files": [{"path": "flow-manifest.json", "content": "{}"}, {"path": "src/p/bodies/f/n.py", "content": "", "once": True}],
                "digest": self.digest(flows), "output": digest([flows, binding]), "verdict": "open" if allow_open else "sound",
                "generator": "0.3.0", "flow": flow, "bindingDigest": digest(binding),
                "binding": {"language": "python", "component": "library", "package": (binding or {}).get("package")}}


@pytest.fixture
def world():
    server, lean, queued = FakeChthonios(stored(example()) + bound("corpus-check")), VerbLean(), []
    checker = Checker(server, lean, "9.9")
    debouncer = Debouncer(60, queued.append)
    # Not entered as a context manager: that would start the debouncer's thread.
    return server, lean, debouncer, TestClient(create_app(checker, debouncer), raise_server_exceptions=False)


def verb(client, name, body, flow="corpus-check", ns=NS, kind="Flow"):
    headers = {"x-chth-iac-event-verb": name, "x-chth-iac-event-namespace": ns, "x-chth-iac-event-name": flow,
               "x-chth-iac-event-kind": kind}
    return client.post("/verbs", json=body, headers={k: v for k, v in headers.items() if v is not None})


BOTH = ["corpus-check", "check-item"]


def test_check_writes_the_flow_check_and_replies_with_it(world):
    server, _, _, client = world
    r = verb(client, "check", {})
    assert r.status_code == 200 and r.json()["metadata"]["name"] == "corpus-check-check"
    assert server.applied == [r.json()]


def test_step(world):
    _, lean, _, client = world
    r = verb(client, "step", {"node": "check-completion", "input": {"results": [None]}})
    assert (r.status_code, r.json()) == (200, {"answered": "step", "results": [None]})
    assert lean.calls == [("step", BOTH, "corpus-check", "check-completion", {"results": [None]}, None)]


ANSWERS = {"hash.sha256": [{"in": {"data": "YWJj"}, "out": "AA=="}]}


def test_step_passes_a_provided_interfaces_answers(world):
    _, lean, _, client = world
    assert verb(client, "step", {"node": "n", "input": 1, "answers": ANSWERS}).status_code == 200
    assert lean.calls == [("step", BOTH, "corpus-check", "n", 1, ANSWERS)]


def test_run_with_and_without_answers(world):
    server, lean, _, client = world
    assert verb(client, "run", {"input": {"corpus": "handbook"}}).status_code == 200
    assert verb(client, "run", {"input": 1, "answers": {"n": []}}).status_code == 200
    assert lean.calls == [("run", BOTH, "corpus-check", {"corpus": "handbook"}, None), ("run", BOTH, "corpus-check", 1, {"n": []})]
    assert server.applied == []


def test_outline(world):
    _, lean, _, client = world
    r = verb(client, "outline", {})
    assert (r.status_code, r.json()) == (200, {"answered": "outline", "results": [None]})
    assert lean.calls == [("outline", BOTH, "corpus-check")]


def test_trace_with_and_without_answers(world):
    _, lean, _, client = world
    assert verb(client, "trace", {"input": {"corpus": "handbook"}}).status_code == 200
    assert verb(client, "trace", {"input": 1, "answers": {"n": []}}).json() == {"answered": "trace", "results": [None]}
    assert lean.calls == [("trace", BOTH, "corpus-check", {"corpus": "handbook"}, None), ("trace", BOTH, "corpus-check", 1, {"n": []})]


def test_judge(world):
    _, lean, _, client = world
    assert verb(client, "judge", {"node": "summarise-check", "input": 1, "output": None}).status_code == 200
    assert lean.calls == [("judge", BOTH, "corpus-check", "summarise-check", 1, None, None)]


def test_judge_passes_a_provided_interfaces_answers(world):
    _, lean, _, client = world
    assert verb(client, "judge", {"node": "n", "input": 1, "output": 2, "answers": ANSWERS}).status_code == 200
    assert lean.calls == [("judge", BOTH, "corpus-check", "n", 1, 2, ANSWERS)]


@pytest.mark.parametrize("name,body", [("check", {}), ("step", {"node": "n", "input": 1}), ("run", {"input": 1}), ("outline", {}), ("trace", {"input": 1}),
                                       ("judge", {"node": "n", "input": 1, "output": 1})])
def test_a_flow_that_isnt_stored_is_a_404(world, name, body):
    r = verb(world[3], name, body, flow="ghost")
    assert r.status_code == 404 and "ghost" in r.json()["error"]


def test_what_lean_refuses_is_a_400_with_its_reason(world):
    _, lean, _, client = world
    lean.refuse = LeanRefused("the node check-claim isn't a function, so it can't be stepped")
    r = verb(client, "step", {"node": "check-claim", "input": {}})
    assert (r.status_code, r.json()) == (400, {"error": "the node check-claim isn't a function, so it can't be stepped"})


def test_a_graph_that_cant_be_exported_is_a_400_with_the_reason(world):
    server, _, _, client = world
    server.remove("Statement", "corpus-check-listing-failed-to", "context.chthonios.org/v1")
    r = verb(client, "run", {"input": 1})
    assert r.status_code == 400 and "listing-failed" in r.json()["error"]


@pytest.mark.parametrize("name,body,missing", [("step", {"input": 1}, "node"), ("step", {"node": "n"}, "input"), ("run", {}, "input"), ("trace", {}, "input"),
                                               ("judge", {"node": "n", "input": 1}, "output")])
def test_a_body_without_a_field_it_needs_is_a_400(world, name, body, missing):
    r = verb(world[3], name, body)
    assert r.status_code == 400 and missing in r.json()["error"]


def test_an_unknown_verb_a_missing_header_and_a_body_that_isnt_an_object(world):
    client = world[3]
    assert verb(client, "fixtures", {}).status_code == 400
    assert verb(client, "check", {}, ns=None).status_code == 400
    assert verb(client, "check", {}, flow=None).status_code == 400
    assert verb(client, None, {}).status_code == 400
    assert verb(client, "step", [1]).status_code == 400
    assert client.post("/verbs", content=b"not json", headers={
        "x-chth-iac-event-verb": "run", "x-chth-iac-event-namespace": NS, "x-chth-iac-event-name": "corpus-check"}).status_code == 400


def test_a_crash_is_a_500(world):
    _, lean, _, client = world
    lean.refuse = RuntimeError("flow step exited with 139")
    assert verb(client, "step", {"node": "n", "input": 1}).status_code == 500


def test_a_fault_of_the_services_own_is_not_a_404(world):
    _, lean, _, client = world
    lean.refuse = KeyError("status")
    assert verb(client, "step", {"node": "n", "input": 1}).status_code == 500


def event(client, kind, api=FLOW, verb="update"):
    doc = {"apiVersion": api, "kind": kind, "metadata": {"name": "x", "namespace": NS}, "spec": {}}
    return client.post("/events", json=doc, headers={
        "x-chth-iac-event-verb": verb, "x-chth-iac-event-kind": kind, "x-chth-iac-event-api-version": api,
        "x-chth-iac-event-namespace": NS, "x-chth-iac-event-name": "x"})


def test_an_event_queues_its_namespace_once(world):
    _, _, debouncer, client = world
    for _ in range(39):
        assert event(client, "Node").json() == {"namespace": NS}
    assert debouncer.pending() == 1


def test_the_services_own_write_queues_nothing(world):
    _, _, debouncer, client = world
    assert event(client, "FlowCheck").json() == {"namespace": None}
    assert debouncer.pending() == 0


def test_health(world):
    assert world[3].get("/health").json() == {"status": "ok", "version": "9.9", "pending": 0}


def test_the_debouncer_runs_while_the_app_does():
    server = FakeChthonios(stored(example()))
    checker = Checker(server, VerbLean(), "9.9")
    with TestClient(create_app(checker, Debouncer(60, checker.check_namespace))) as client:
        event(client, "Node")
        assert server.applied == []
    assert len(server.applied) == 2, "what is queued is checked before the app stops"


BINDING = "corpus-check-python"
EMIT = {"binding": BINDING}


def emitted(server, name=BINDING):
    return server.get(FLOW, NS, "FlowEmit", name)


def ask(client, body=None, name=BINDING):
    """The check verb of a Binding."""
    return verb(client, "check", body or {}, flow=name, kind="Binding")


def test_emit_reads_the_binding_by_name_and_keeps_a_record_without_the_files(world):
    server, lean, _, client = world
    r = verb(client, "emit", EMIT)
    assert r.status_code == 200 and [f["path"] for f in r.json()["files"]] == ["flow-manifest.json", "src/p/bodies/f/n.py"]
    assert r.json()["record"] == BINDING
    # The program is given the exported binding: the stored one with each direction's words.
    assert lean.calls == [("emit", BOTH, "corpus-check", [], exported_binding("corpus-check"), False)]
    record = emitted(server)
    assert record["metadata"] == {"name": BINDING, "namespace": NS}
    spec = record["spec"]["flow"]
    assert spec.pop("computedBy").startswith("chthonios-context-flow-server 9.9, ")
    assert spec == {"emits": {"apiVersion": FLOW, "kind": "Flow", "name": "corpus-check"},
                    "binding": {"apiVersion": BIND, "kind": "Binding", "name": BINDING},
                    "bindingDigest": r.json()["bindingDigest"], "package": "corpus_check",
                    "graph": r.json()["digest"], "output": r.json()["output"], "generator": "0.3.0", "verdict": "sound"}
    assert "files" not in str(record)


def test_the_record_and_the_check_name_the_graph_alike(world):
    server, _, _, client = world
    verb(client, "emit", EMIT)
    check = verb(client, "check", {}).json()
    assert emitted(server)["spec"]["flow"]["graph"] == check["spec"]["flow"]["graph"]


def test_emit_passes_on_that_an_open_flow_is_allowed(world):
    server, lean, _, client = world
    r = verb(client, "emit", {**EMIT, "allowOpen": True})
    assert r.status_code == 200 and lean.calls[0][-1] is True and emitted(server)["spec"]["flow"]["verdict"] == "open"


def test_a_second_emit_writes_nothing_and_another_binding_is_another_record(world):
    server, _, _, client = world
    verb(client, "emit", EMIT)
    verb(client, "emit", EMIT)
    assert [d["kind"] for d in server.applied] == ["FlowEmit"]
    other = server.get(BIND, NS, "Binding", BINDING)
    other["metadata"]["name"] = "second"
    server.put(other)
    assert verb(client, "emit", {"binding": "second"}).status_code == 200
    assert sorted(d["metadata"]["name"] for d in server.list(FLOW, NS, "FlowEmit")) == [BINDING, "second"]


def test_names_in_another_case_are_one_record_in_small_letters(world):
    server, _, _, client = world
    assert verb(client, "emit", {"binding": "Corpus-Check-PYTHON"}, flow="Corpus-Check").json()["record"] == BINDING
    assert verb(client, "emit", EMIT).json()["record"] == BINDING
    assert [d["metadata"]["name"] for d in server.applied] == [BINDING]
    assert ask(client, name="CORPUS-check-python").json()["current"] is True


def test_an_emit_lean_refuses_is_a_400_and_keeps_no_record(world):
    server, lean, _, client = world
    lean.refuse = LeanRefused("the flow corpus-check is open, so it isn't emitted")
    r = verb(client, "emit", EMIT)
    assert r.status_code == 400 and "is open" in r.json()["error"] and server.applied == []


def test_emit_needs_the_name_of_a_stored_binding_and_a_stored_flow(world):
    server, _, _, client = world
    assert verb(client, "emit", {}).status_code == 400
    r = verb(client, "emit", {"binding": {"package": "p"}})
    assert r.status_code == 400 and "name" in r.json()["error"]
    # The flow is there, so this is a 400: Chthonios gives a 404's reason as its own text, and the name would be lost.
    r = verb(client, "emit", {"binding": "nope"})
    assert r.status_code == 400 and "nope" in r.json()["error"] and "Binding" in r.json()["error"]
    assert verb(client, "emit", EMIT, flow="nope").status_code == 404
    assert server.applied == []


def test_a_profile_or_a_direction_that_is_not_there_is_a_400_that_names_it(world):
    server, lean, _, client = world
    server.remove("Direction", "idempotent", BIND, "flow-bind-py")
    r = verb(client, "emit", EMIT)
    assert r.status_code == 400 and "flow-bind-py/idempotent" in r.json()["error"]
    server.remove("Profile", "python-careful", "flow-bind-py.chthonios.org/v1")
    r = verb(client, "emit", EMIT)
    assert r.status_code == 400 and "python-careful" in r.json()["error"] and "Profile" in r.json()["error"]
    assert server.applied == [] and lean.calls == []


def test_a_profile_is_read_from_the_namespace_its_reference_names(world):
    server, lean, _, client = world
    profile = server.get("flow-bind-py.chthonios.org/v1", NS, "Profile", "python-careful")
    server.remove("Profile", "python-careful", "flow-bind-py.chthonios.org/v1")
    profile["metadata"]["namespace"] = "profiles"
    server.put(profile)
    binding = server.get(BIND, NS, "Binding", BINDING)
    binding["spec"]["flow-bind"]["profile"]["namespace"] = "profiles"
    server.put(binding)
    assert verb(client, "emit", EMIT).status_code == 200
    assert lean.calls[0][4] == exported_binding("corpus-check")


def test_a_profile_of_no_binding_vocabulary_is_not_fetched(world):
    server, _, _, client = world
    binding = server.get(BIND, NS, "Binding", BINDING)
    binding["spec"]["flow-bind"]["profile"] = {"apiVersion": "v1", "kind": "Secret", "name": "x"}
    server.put(binding)
    r = verb(client, "emit", EMIT)
    assert r.status_code == 400 and "profile" in r.json()["error"]


def test_emit_passes_the_stored_proofs_of_the_flows_it_emits():
    from fake_client import echo, echo_proofs
    server, lean = FakeChthonios(stored(echo(), proofs=echo_proofs()) + bound("fading-echo")), VerbLean()
    client = TestClient(create_app(Checker(server, lean, "9.9"), Debouncer(60, [].append)), raise_server_exceptions=False)
    assert verb(client, "emit", {"binding": "echo-python"}, flow="echo-text").status_code == 200
    assert sorted(lean.calls[0][3]) == sorted(p["name"] for p in echo_proofs())


def test_a_record_chthonios_wont_keep_is_a_400_with_the_reason_and_no_files(world):
    import httpx
    server, _, _, client = world

    def refuse(docs):
        request = httpx.Request("POST", "http://chthonios/iac/resources")
        raise httpx.HTTPStatusError("400", request=request, response=httpx.Response(400, text="the name is too long", request=request))
    server.apply = refuse
    r = verb(client, "emit", EMIT)
    assert r.status_code == 400 and "files" not in r.json()
    assert BINDING in r.json()["error"] and "the name is too long" in r.json()["error"]


def test_an_emit_that_doesnt_finish_is_a_500_that_says_why(world):
    _, lean, _, client = world
    lean.refuse = RuntimeError("flow emit didn't answer in 300 seconds")
    r = verb(client, "emit", EMIT)
    assert r.status_code == 500 and "didn't answer in 300 seconds" in r.json()["error"]


# The check verb of a Binding

def test_check_says_a_binding_can_be_emitted_and_stores_nothing(world):
    server, lean, _, client = world
    r = ask(client)
    assert r.status_code == 200
    got = r.json()
    assert got == {"emits": True, "reasons": [], "flow": "corpus-check", "record": BINDING, "current": False,
                   "bindingDigest": digest(exported_binding("corpus-check")), "graph": got["graph"], "output": got["output"],
                   "generator": "0.3.0", "verdict": "sound"}
    assert "files" not in got and server.applied == [] and server.deleted == []
    assert lean.calls == [("emit", BOTH, "corpus-check", [], exported_binding("corpus-check"), False)]


def test_check_says_when_the_record_is_current_and_when_it_no_longer_is(world):
    server, _, _, client = world
    assert ask(client).json()["current"] is False
    verb(client, "emit", EMIT)
    assert ask(client).json()["current"] is True
    # The profile gains a direction: the binding says something else now.
    profile = server.get("flow-bind-py.chthonios.org/v1", NS, "Profile", "python-careful")
    profile["spec"]["flow-bind-py"]["bodies"].append({"apiVersion": BIND, "kind": "Direction", "namespace": "flow-bind-py", "name": "no-network"})
    server.put(profile)
    before = emitted(server)["spec"]["flow"]["bindingDigest"]
    got = ask(client).json()
    assert got["current"] is False and got["bindingDigest"] != before and got["emits"] is True
    verb(client, "emit", EMIT)
    assert ask(client).json()["current"] is True


def test_check_is_not_current_when_the_graph_changed(world):
    server, _, _, client = world
    verb(client, "emit", EMIT)
    node = server.get(FLOW, NS, "Node", "check-completion")
    node["spec"]["flow"]["ensures"] = "true"
    server.put(node)
    assert ask(client).json()["current"] is False


def test_check_replies_200_with_the_reason_when_the_program_refuses(world):
    server, lean, _, client = world
    lean.refuse = LeanRefused("the profile: naming: flow emit has no direction flow-bind-py:camel")
    r = ask(client)
    assert (r.status_code, r.json()) == (200, {"emits": False, "reasons": ["the profile: naming: flow emit has no direction flow-bind-py:camel"],
                                              "flow": "corpus-check", "record": BINDING, "current": False})
    assert server.applied == []
    assert verb(client, "emit", EMIT).status_code == 400


def test_check_gives_the_reason_when_a_direction_the_profile_or_the_flow_is_not_there(world):
    server, _, _, client = world
    server.remove("Direction", "idempotent", BIND, "flow-bind-py")
    got = ask(client).json()
    assert got["emits"] is False and "flow-bind-py/idempotent" in got["reasons"][0]
    binding = server.get(BIND, NS, "Binding", BINDING)
    binding["spec"]["flow-bind"]["binds"]["name"] = "ghost"
    server.put(binding)
    got = ask(client).json()
    assert got["emits"] is False and got["flow"] == "ghost"


def test_check_of_a_binding_that_is_not_stored_is_a_404_and_other_verbs_on_one_are_400(world):
    _, _, _, client = world
    r = ask(client, name="nope")
    assert r.status_code == 404 and "nope" in r.json()["error"]
    r = verb(client, "emit", EMIT, flow=BINDING, kind="Binding")
    assert r.status_code == 400 and "Binding" in r.json()["error"]
    assert verb(client, "run", {"input": 1}, flow=BINDING, kind="Binding").status_code == 400


def test_check_passes_on_that_an_open_flow_is_allowed(world):
    _, lean, _, client = world
    assert ask(client, {"allowOpen": True}).json()["verdict"] == "open" and lean.calls[0][-1] is True


def test_a_record_of_plan_2c_is_never_read_as_the_bindings(world):
    server, _, _, client = world
    old = {"apiVersion": FLOW, "kind": "FlowEmit", "metadata": {"name": "corpus-check-corpus_check", "namespace": NS},
           "spec": {"flow": {"emits": {"apiVersion": FLOW, "kind": "Flow", "name": "corpus-check"},
                             "binding": {"language": "python", "component": "library", "package": "corpus_check"},
                             "graph": "0" * 64, "output": "0" * 64, "generator": "0.2.0", "verdict": "sound"}}}
    server.put(old)
    assert ask(client).json()["current"] is False
    assert verb(client, "emit", EMIT).json()["record"] == BINDING
    assert server.get(FLOW, NS, "FlowEmit", "corpus-check-corpus_check") == old


# What the review of plan 3b found

def unsupported(server, api):
    """Chthonios answers a read of a kind it doesn't have with a 400, not a 404."""
    import httpx
    real = server.get

    def get(a, ns, kind, name):
        if a == api:
            request = httpx.Request("GET", f"http://chthonios/iac/namespaces/{ns}/{kind}/{name}")
            raise httpx.HTTPStatusError("400", request=request, response=httpx.Response(400, text=f'"{a}/{kind} not supported."', request=request))
        return real(a, ns, kind, name)
    server.get = get


def test_a_profile_of_a_language_that_is_not_installed_is_a_400_that_names_it_and_check_says_so(world):
    server, lean, _, client = world
    binding = server.get(BIND, NS, "Binding", BINDING)
    binding["spec"]["flow-bind"]["profile"] = {"apiVersion": "flow-bind-js.chthonios.org/v1", "kind": "Profile", "name": "node-library"}
    server.put(binding)
    unsupported(server, "flow-bind-js.chthonios.org/v1")
    r = verb(client, "emit", EMIT)
    assert r.status_code == 400 and "node-library" in r.json()["error"] and "not supported" in r.json()["error"]
    got = ask(client)
    assert got.status_code == 200 and got.json()["emits"] is False and "node-library" in got.json()["reasons"][0]
    assert server.applied == [] and lean.calls == []


@pytest.mark.parametrize("name", ["corpus-check-python\n", "a/b", "..", "", "a b", "x" * 254])
def test_emit_takes_only_a_name_as_its_binding(world, name):
    server, lean, _, client = world
    r = verb(client, "emit", {"binding": name})
    assert r.status_code == 400 and "name" in r.json()["error"] and lean.calls == []


@pytest.mark.parametrize("where,value", [("namespace", 7), ("namespace", "a/b"), ("namespace", ".."), ("name", "a?b/../c"), ("name", 7)])
def test_a_profile_reference_that_is_no_name_is_a_400_and_nothing_is_fetched_for_it(world, where, value):
    server, lean, _, client = world
    binding = server.get(BIND, NS, "Binding", BINDING)
    binding["spec"]["flow-bind"]["profile"][where] = value
    server.put(binding)
    fetched = []
    real = server.get
    server.get = lambda a, ns, kind, name: (fetched.append(kind), real(a, ns, kind, name))[1]
    r = verb(client, "emit", EMIT)
    assert r.status_code == 400 and "profile" in r.json()["error"] and "Profile" not in fetched
    assert ask(client).json()["emits"] is False


def test_a_direction_reference_that_is_no_name_is_a_400(world):
    server, _, _, client = world
    profile = server.get("flow-bind-py.chthonios.org/v1", NS, "Profile", "python-careful")
    profile["spec"]["flow-bind-py"]["naming"]["namespace"] = "../x"
    server.put(profile)
    r = verb(client, "emit", EMIT)
    assert r.status_code == 400 and "naming" in r.json()["error"]


def test_a_binding_of_the_same_name_as_a_record_of_plan_2c_is_not_current(world):
    server, _, _, client = world
    other = server.get(BIND, NS, "Binding", BINDING)
    other["metadata"]["name"] = "corpus-check-corpus_check"
    server.put(other)
    server.put({"apiVersion": FLOW, "kind": "FlowEmit", "metadata": {"name": "corpus-check-corpus_check", "namespace": NS},
                "spec": {"flow": {"emits": {"apiVersion": FLOW, "kind": "Flow", "name": "corpus-check"},
                                  "binding": {"language": "python", "component": "library", "package": "corpus_check"},
                                  "graph": "0" * 64, "output": "0" * 64, "generator": "0.2.0", "verdict": "sound"}}})
    assert ask(client, name="corpus-check-corpus_check").json()["current"] is False
    assert verb(client, "emit", {"binding": "corpus-check-corpus_check"}).status_code == 200
    assert emitted(server, "corpus-check-corpus_check")["spec"]["flow"]["binding"]["kind"] == "Binding"


# With the program itself, so these run when the image is built

real = pytest.mark.skipif(shutil.which("flow") is None, reason="the program flow isn't on the path")
ECHO = "echo-python"


def echoes(change=None):
    """The echo's flows, proofs and binding, stored, with the program itself. `change` edits the stored Binding first."""
    docs = stored(echo(), proofs=echo_proofs()) + bound("fading-echo")
    for d in docs:
        if d["kind"] == "Binding" and change:
            change(d["spec"]["flow-bind"]["interfaces"][0]["operations"][0])
    server = FakeChthonios(docs)
    return server, TestClient(create_app(Checker(server, Lean(), "9.9"), Debouncer(60, lambda ns: None)), raise_server_exceptions=False)


@real
def test_emit_of_a_binding_with_a_command_replies_with_its_cli():
    _, client = echoes()
    r = verb(client, "emit", {"binding": ECHO}, flow="echo-text")
    assert r.status_code == 200, r.text
    files = {f["path"]: f["content"] for f in r.json()["files"]}
    assert "def fading_echo(argv" in files["src/fading_echo/cli.py"]
    assert 'fading-echo = "fading_echo.cli:fading_echo"' in files["pyproject.toml"]
    assert "tests/test_cli.py" in files and "tests/fixtures/cli/fading-echo.json" in files


@real
def test_check_gives_leans_reason_when_an_interface_names_a_field_the_flow_lacks():
    server, client = echoes(lambda o: o.__setitem__("content", "words"))
    got = ask(client, name=ECHO).json()
    assert got["emits"] is False and server.applied == []
    assert "words" in got["reasons"][0] and "content" in got["reasons"][0]
