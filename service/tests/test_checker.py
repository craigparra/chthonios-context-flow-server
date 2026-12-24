import json
import re
import shutil

import pytest

from fake_client import ENSURES, FLOW, NS, RECORDED, FakeChthonios, FakeLean, echo, echo_proofs, example, stored
from flow_service.checker import Checker
from flow_service.lean import LeanRefused


@pytest.fixture
def server():
    return FakeChthonios(stored(example()))


@pytest.fixture
def checker(server):
    return Checker(server, FakeLean(), "9.9")


def spec(server, name):
    return server.get(FLOW, NS, "FlowCheck", name)["spec"]["flow"]


def test_the_corpus_flows_give_two_sound_checks(server, checker):
    docs = checker.check_namespace(NS)
    assert [d["metadata"] for d in docs] == [{"name": "check-item-check", "namespace": NS}, {"name": "corpus-check-check", "namespace": NS}]
    assert docs == server.applied and all((d["apiVersion"], d["kind"]) == (FLOW, "FlowCheck") for d in docs)
    got = spec(server, "corpus-check-check")
    assert got["checks"] == {"apiVersion": FLOW, "kind": "Flow", "name": "corpus-check"}
    assert (got["status"], got["faults"], got["unreached"]) == ("sound", [], [])
    assert {o["kind"] for o in got["obligations"]} == {"gather", "guards"}
    assert all(o["status"] == "proved" and o["by"] == "auto" and "HasType" in o["lean"] for o in got["obligations"])
    assert re.fullmatch(r"[0-9a-f]{64}", got["graph"])
    assert re.fullmatch(r"chthonios-context-flow-server 9\.9, \d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", got["computedBy"])


def test_nothing_changed_writes_nothing_and_returns_what_is_stored(server, checker):
    first = checker.check_namespace(NS)
    server.applied.clear()
    assert checker.check_namespace(NS) == first
    assert server.applied == [] and server.deleted == []


def test_deleting_an_error_edge_is_an_unsound_check_with_a_new_graph(server, checker):
    checker.check_namespace(NS)
    before = spec(server, "corpus-check-check")["graph"]
    server.remove("Statement", "corpus-check-listing-failed-from", "context.chthonios.org/v1")
    server.remove("Statement", "corpus-check-listing-failed-to", "context.chthonios.org/v1")
    server.applied.clear()
    checker.check_namespace(NS)
    assert [d["metadata"]["name"] for d in server.applied] == ["corpus-check-check"]
    after = spec(server, "corpus-check-check")
    assert after["status"] == "unsound" and after["graph"] != before
    assert after["faults"][0]["subject"] == "check-corpus" and "Failed" in after["faults"][0]["message"]


def test_an_edge_with_one_end_is_an_unsound_check_and_the_other_flow_is_still_checked(server, checker):
    server.remove("Statement", "corpus-check-listing-failed-to", "context.chthonios.org/v1")
    checker.check_namespace(NS)
    got = spec(server, "corpus-check-check")
    assert got["status"] == "unsound" and len(got["faults"]) == 1
    assert got["faults"][0]["subject"] == "corpus-check" and "edge listing-failed" in got["faults"][0]["message"]
    assert got["obligations"] == [] and got["unreached"] == [] and "graph" not in got
    assert spec(server, "check-item-check")["status"] == "sound"


def test_a_via_flow_that_isnt_stored_is_a_fault_that_names_it(server, checker):
    server.remove("Flow", "check-item")
    checker.check_namespace(NS)
    got = spec(server, "corpus-check-check")
    assert got["status"] == "unsound" and any("check-item" in f["message"] for f in got["faults"])


def test_deleting_a_flow_deletes_its_check(server, checker):
    checker.check_namespace(NS)
    server.remove("Flow", "corpus-check")
    assert [d["metadata"]["name"] for d in checker.check_namespace(NS)] == ["check-item-check"]
    assert server.deleted == [("FlowCheck", "corpus-check-check")]


def test_a_namespace_with_no_flows_writes_nothing_and_loses_its_checks(server, checker):
    checker.check_namespace(NS)
    server.applied.clear()
    server.remove("Flow", "corpus-check")
    server.remove("Flow", "check-item")
    assert checker.check_namespace(NS) == []
    assert server.applied == [] and len(server.deleted) == 2


def test_what_lean_refuses_is_an_unsound_check(server, checker):
    checker.lean.refuse = LeanRefused("flow check-item, node route-item, field in: unknown type Itme")
    checker.check_namespace(NS)
    got = spec(server, "check-item-check")
    assert (got["status"], got["faults"]) == ("unsound", [
        {"subject": "check-item", "message": "flow check-item, node route-item, field in: unknown type Itme"}])
    assert "graph" in got


def test_a_check_that_doesnt_finish_says_so_and_the_next_flow_is_still_checked(server, checker, caplog):
    real = checker.lean.check

    def crash(flows, proofs=None):
        if flows["flows"][0]["name"] == "check-item":
            raise RuntimeError("flow check exited with 137: Killed")
        return real(flows, proofs)
    checker.lean.check = crash
    assert [d["metadata"]["name"] for d in checker.check_namespace(NS)] == ["check-item-check", "corpus-check-check"]
    got = spec(server, "check-item-check")
    # Not sound, and not unsound: nothing is known about the flow as it is now.
    assert (got["status"], got["obligations"]) == ("open", []) and re.fullmatch(r"[0-9a-f]{64}", got["graph"])
    assert got["faults"] == [{"subject": "check-item", "message": "the check didn't finish: flow check exited with 137: Killed"}]
    assert "137" in caplog.text
    assert spec(server, "corpus-check-check")["status"] == "sound"


def test_a_write_that_breaks_leaves_the_stored_check_and_goes_on_to_the_next_flow(server, checker, caplog):
    real = server.apply

    def refuse(docs):
        if docs[0]["metadata"]["name"] == "check-item-check":
            raise RuntimeError("HTTP 503")
        return real(docs)
    server.apply = refuse
    assert [d["metadata"]["name"] for d in checker.check_namespace(NS)] == ["corpus-check-check"]
    assert "check-item" in caplog.text and "503" in caplog.text


def test_a_flow_is_given_only_its_own_proofs(echoes):
    checker = Checker(echoes, FakeLean(), "9.9")
    seen = []
    real = checker.lean.check

    def watch(flows, proofs=None):
        seen.append([p["name"] for p in proofs])
        return real(flows, proofs)
    checker.lean.check = watch
    echoes.put({"apiVersion": FLOW, "kind": "Proof", "metadata": {"name": "other", "namespace": NS}, "spec": {"flow": {
        "proves": {"apiVersion": FLOW, "kind": "Flow", "name": "elsewhere"}, "obligation": "ensures:x", "lean": "flow_auto"}}})
    checker.check_namespace(NS)
    assert sorted(seen) == [["fade-says-each-word-once", "join-counts-its-lines"], ["join-undoes-split"]]


def test_a_proof_that_no_longer_fits_its_flow_leaves_the_obligation_open_and_says_why(echoes):
    checker = Checker(echoes, FakeLean(), "9.9")
    checker.check_namespace(NS)
    fade = echoes.get(FLOW, NS, "Node", "fade")
    fade["spec"]["flow"]["ensures"] = fade["spec"]["flow"]["ensures"].replace(ENSURES, "length(e.lines) < 50")
    echoes.put(fade)
    checker.check_namespace(NS)
    got = spec(echoes, "echo-words-check")
    stale = next(o for o in got["obligations"] if o["id"] == "ensures:fade")
    assert (got["status"], stale["status"]) == ("open", "open")
    assert stale["attempts"][0]["proof"] == "fade-says-each-word-once" and "Did not find" in stale["attempts"][0]["reason"]


def test_check_flow_checks_one_flow_whatever_the_case_of_its_name(server, checker):
    assert checker.check_flow(NS, "Corpus-Check")["metadata"]["name"] == "corpus-check-check"
    assert [d["metadata"]["name"] for d in server.applied] == ["corpus-check-check"]


def test_check_flow_of_a_flow_that_isnt_stored(checker):
    with pytest.raises(KeyError):
        checker.check_flow(NS, "ghost")


def test_a_null_that_the_server_drops_is_no_difference(server, checker):
    """The server leaves out a field whose value is null, so a counterexample can come back without it."""
    real = checker.lean.check
    checker.lean.check = lambda flows, proofs=None: [{**c, "obligations": [{"id": "x", "counterexample": {"in": {"a": None, "b": [None]}}}]} for c in real(flows)]
    checker.check_flow(NS, "check-item")
    kept = server.get(FLOW, NS, "FlowCheck", "check-item-check")
    del kept["spec"]["flow"]["obligations"][0]["counterexample"]["in"]["a"]
    server.put(kept)
    server.applied.clear()
    checker.check_flow(NS, "check-item")
    assert server.applied == []


def test_flow_file_gives_a_flow_with_the_flows_it_runs(checker):
    assert [f["name"] for f in checker.flow_file(NS, "corpus-check")["flows"]] == ["corpus-check", "check-item"]
    with pytest.raises(KeyError):
        checker.flow_file(NS, "ghost")


@pytest.fixture
def echoes():
    """A namespace that holds the fading echo, which is two flows, and its three proofs."""
    return FakeChthonios(stored(echo(), proofs=echo_proofs()))


def how(server):
    return {o["id"]: o.get("by", o["status"]) for o in spec(server, "echo-words-check")["obligations"]}


def test_stored_proofs_make_the_echo_sound(echoes):
    Checker(echoes, FakeLean(), "9.9").check_namespace(NS)
    assert spec(echoes, "echo-words-check")["status"] == "sound"
    assert spec(echoes, "echo-text-check")["status"] == "sound"
    assert [o.get("by") for o in spec(echoes, "echo-text-check")["obligations"]] == [{"proof": "join-undoes-split"}]
    assert how(echoes) == {"guards:fade:Echoed": "auto", "ensures:fade": {"proof": "fade-says-each-word-once"},
                           "ensures:join": {"proof": "join-counts-its-lines"}}


def test_deleting_a_proof_opens_its_obligation_again(echoes):
    checker = Checker(echoes, FakeLean(), "9.9")
    checker.check_namespace(NS)
    echoes.remove("Proof", "fade-says-each-word-once")
    echoes.applied.clear()
    checker.check_namespace(NS)
    assert [d["metadata"]["name"] for d in echoes.applied] == ["echo-words-check"]
    assert spec(echoes, "echo-words-check")["status"] == "open" and how(echoes)["ensures:fade"] == "open"


def test_a_proof_that_fails_leaves_the_flow_open_and_says_why(echoes):
    echoes.remove("Proof", "fade-says-each-word-once")
    echoes.put({"apiVersion": FLOW, "kind": "Proof", "metadata": {"name": "a-wrong-one", "namespace": NS}, "spec": {"flow": {
        "proves": {"apiVersion": FLOW, "kind": "Flow", "name": "Echo-Words"}, "obligation": "ensures:fade", "lean": "sorry"}}})
    Checker(echoes, FakeLean(), "9.9").check_namespace(NS)
    got = spec(echoes, "echo-words-check")
    fade = next(o for o in got["obligations"] if o["id"] == "ensures:fade")
    assert (got["status"], fade["status"]) == ("open", "open")
    assert fade["attempts"] == [{"proof": "a-wrong-one", "reason": "the proof uses sorry"}]


def test_a_proof_stops_counting_when_its_flow_changes(echoes):
    checker = Checker(echoes, FakeLean(), "9.9")
    checker.check_namespace(NS)
    before = spec(echoes, "echo-words-check")["graph"]
    fade = echoes.get(FLOW, NS, "Node", "fade")
    fade["spec"]["flow"]["ensures"] = fade["spec"]["flow"]["ensures"].replace(ENSURES, ENSURES + " + 1")
    echoes.put(fade)
    checker.check_namespace(NS)
    got = spec(echoes, "echo-words-check")
    assert got["status"] == "unsound" and got["graph"] != before
    assert next(o for o in got["obligations"] if o["id"] == "ensures:fade")["status"] == "refuted"


def test_a_proof_for_a_flow_that_isnt_stored_is_passed_over(echoes, caplog):
    echoes.put({"apiVersion": FLOW, "kind": "Proof", "metadata": {"name": "lost", "namespace": NS}, "spec": {"flow": {
        "proves": {"apiVersion": FLOW, "kind": "Flow", "name": "gone"}, "obligation": "ensures:x", "lean": "flow_auto"}}})
    with caplog.at_level("INFO"):
        Checker(echoes, FakeLean(), "9.9").check_namespace(NS)
    assert spec(echoes, "echo-words-check")["status"] == "sound"
    assert "the proof lost is for the flow gone, which isn't stored" in caplog.text


def test_what_a_check_left_unchecked_is_logged_and_not_stored(echoes, caplog):
    class Unchecked(FakeLean):
        def check(self, flows, proofs=None):
            return [{**c, "unchecked": ["ask: its examples aren't held to its ensures"]} for c in super().check(flows, proofs)]

    with caplog.at_level("INFO"):
        Checker(echoes, Unchecked(), "9.9").check_namespace(NS)
    assert "echo-words: unchecked: ask: its examples aren't held to its ensures" in caplog.text
    assert "unchecked" not in spec(echoes, "echo-words-check")


@pytest.mark.skipif(shutil.which("flow") is None, reason="the program flow isn't on the path")
def test_the_recorded_answers_are_what_the_program_gives():
    from record import record
    assert record() == json.loads(RECORDED.read_text())


def test_the_graph_is_the_digest_lean_gives_and_not_one_of_the_services_own(server, checker):
    checker.check_namespace(NS)
    got = spec(server, "corpus-check-check")["graph"]
    assert got.startswith("d") and got == checker.lean.digest(checker.flow_file(NS, "corpus-check"))


def test_a_file_lean_refuses_to_check_still_has_its_graph(server, checker):
    checker.lean.refuse = LeanRefused("node x: it has no type")
    got = checker.check_flow(NS, "corpus-check")["spec"]["flow"]
    assert got["status"] == "unsound" and got["graph"] == checker.lean.digest(checker.flow_file(NS, "corpus-check"))


BIND = "flow-bind.chthonios.org/v1"


def emit_record(flow, binding):
    return {"apiVersion": FLOW, "kind": "FlowEmit", "metadata": {"name": binding.lower(), "namespace": NS},
            "spec": {"flow": {"emits": {"apiVersion": FLOW, "kind": "Flow", "name": flow},
                              "binding": {"apiVersion": BIND, "kind": "Binding", "name": binding}}}}


def binding_doc(name):
    return {"apiVersion": BIND, "kind": "Binding", "metadata": {"name": name, "namespace": NS}, "spec": {"flow-bind": {}}}


def test_a_check_of_the_namespace_deletes_the_emit_record_of_a_flow_or_a_binding_that_is_gone(server, checker):
    for name in ("Kept", "of-gone-flow"):
        server.put(binding_doc(name))
    server.put(emit_record("corpus-check", "Kept"))
    server.put(emit_record("Gone-Flow", "of-gone-flow"))
    server.put(emit_record("corpus-check", "gone-binding"))
    # A record of plan 2c, which names no binding
    old = emit_record("corpus-check", "corpus-check-p")
    old["spec"]["flow"]["binding"] = {"language": "python", "component": "library", "package": "p"}
    server.put(old)
    checker.check_namespace(NS)
    assert sorted(n for k, n in server.deleted if k == "FlowEmit") == ["corpus-check-p", "gone-binding", "of-gone-flow"]
