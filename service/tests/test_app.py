import pytest
from fastapi.testclient import TestClient

from fake_client import FLOW, NS, FakeChthonios, FakeLean, example, stored
from flow_service.app import create_app
from flow_service.checker import Checker
from flow_service.lean import LeanRefused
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

    def judge(self, flows, flow, node, input, output, answers=None):
        return self._answer("judge", flows, flow, node, input, output, answers)


@pytest.fixture
def world():
    server, lean, queued = FakeChthonios(stored(example())), VerbLean(), []
    checker = Checker(server, lean, "9.9")
    debouncer = Debouncer(60, queued.append)
    # Not entered as a context manager: that would start the debouncer's thread.
    return server, lean, debouncer, TestClient(create_app(checker, debouncer), raise_server_exceptions=False)


def verb(client, name, body, flow="corpus-check", ns=NS):
    headers = {"x-chth-iac-event-verb": name, "x-chth-iac-event-namespace": ns, "x-chth-iac-event-name": flow}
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


def test_judge(world):
    _, lean, _, client = world
    assert verb(client, "judge", {"node": "summarise-check", "input": 1, "output": None}).status_code == 200
    assert lean.calls == [("judge", BOTH, "corpus-check", "summarise-check", 1, None, None)]


def test_judge_passes_a_provided_interfaces_answers(world):
    _, lean, _, client = world
    assert verb(client, "judge", {"node": "n", "input": 1, "output": 2, "answers": ANSWERS}).status_code == 200
    assert lean.calls == [("judge", BOTH, "corpus-check", "n", 1, 2, ANSWERS)]


@pytest.mark.parametrize("name,body", [("check", {}), ("step", {"node": "n", "input": 1}), ("run", {"input": 1}),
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


@pytest.mark.parametrize("name,body,missing", [("step", {"input": 1}, "node"), ("step", {"node": "n"}, "input"), ("run", {}, "input"),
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
