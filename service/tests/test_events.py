import json

import pytest

from flow_service.events import namespace_of

FLOW = "flow.chthonios.org/v1"
CONTEXT = "context.chthonios.org/v1"


def headers(kind, verb="update", api=FLOW, ns="flows"):
    return {"x-chth-iac-event-kind": kind, "x-chth-iac-event-verb": verb, "x-chth-iac-event-api-version": api,
            "x-chth-iac-event-namespace": ns, "x-chth-iac-event-name": "x"}


def doc(kind, api=FLOW, ns="flows", spec=None):
    return {"apiVersion": api, "kind": kind, "metadata": {"name": "x", "namespace": ns}, "spec": spec or {}}


def statement(context):
    return doc("Statement", CONTEXT, spec={"context": context, "subject": {}, "predicate": {}, "object": {}})


IN_A_FLOW = statement({"apiVersion": FLOW, "kind": "Flow", "name": "corpus-check"})
OF_STATEMENT = headers("Statement", api=CONTEXT)


@pytest.mark.parametrize("kind", ["Flow", "Node", "Edge", "Proof"])
@pytest.mark.parametrize("verb", ["create", "update", "patch", "delete", "DELETE"])
def test_a_write_of_a_part_of_a_flow(kind, verb):
    assert namespace_of(doc(kind), headers(kind, verb)) == "flows"


def test_the_services_own_write_asks_for_nothing():
    check = doc("FlowCheck", spec={"flow": {"checks": {"apiVersion": FLOW, "kind": "Flow", "name": "x", "metadata": {}}}})
    for verb in ("create", "update", "delete"):
        assert namespace_of(check, headers("FlowCheck", verb)) is None


def test_an_emit_record_which_the_service_writes_asks_for_nothing():
    record = doc("FlowEmit", spec={"flow": {"emits": {"apiVersion": FLOW, "kind": "Flow", "name": "x"}}})
    for verb in ("create", "update", "apply", "delete"):
        assert namespace_of(record, headers("FlowEmit", verb)) is None


@pytest.mark.parametrize("verb", ["list", "get", "check", "step", "run", "judge"])
def test_reads_and_the_services_own_verbs_ask_for_nothing(verb):
    assert namespace_of(doc("Flow"), headers("Flow", verb)) is None


def test_an_event_that_doesnt_say_its_verb_asks_for_nothing():
    assert namespace_of(doc("Flow"), {}) is None


def test_the_same_kind_name_of_another_vocabulary():
    assert namespace_of(doc("Node", "other.chthonios.org/v1"), headers("Node", api="other.chthonios.org/v1")) is None


def test_a_statement_whose_context_is_a_flow():
    assert namespace_of(IN_A_FLOW, OF_STATEMENT) == "flows"
    assert namespace_of(statement({"kind": "Flow", "name": "corpus-check"}), OF_STATEMENT) == "flows"


@pytest.mark.parametrize("context", [None, "corpus-check", {"apiVersion": "other.chthonios.org/v1", "kind": "Flow", "name": "x"},
                                     {"apiVersion": CONTEXT, "kind": "Graph", "name": "x"}])
def test_a_statement_with_another_context(context):
    assert namespace_of(statement(context), OF_STATEMENT) is None


def test_a_statement_about_a_flow_whose_context_is_something_else():
    s = statement({"apiVersion": CONTEXT, "kind": "Graph", "name": "x"})
    s["spec"]["subject"] = {"apiVersion": FLOW, "kind": "Flow", "name": "x"}
    assert namespace_of(s, OF_STATEMENT) is None


def test_the_body_may_be_wrapped_or_text():
    for body in ({"body": IN_A_FLOW}, json.dumps(IN_A_FLOW), json.dumps(IN_A_FLOW).encode(), json.dumps({"body": IN_A_FLOW})):
        assert namespace_of(body, OF_STATEMENT) == "flows"


def test_a_body_that_cant_be_read_falls_back_on_the_headers():
    for body in (b"", b"not json", b"\xff", "[]"):
        assert namespace_of(body, headers("Edge", "delete")) == "flows"
        assert namespace_of(body, OF_STATEMENT) is None


def test_the_namespace_comes_from_the_resource_when_the_headers_have_none():
    h = headers("Flow")
    del h["x-chth-iac-event-namespace"]
    assert namespace_of(doc("Flow", ns="other"), h) == "other"


@pytest.mark.parametrize("api,kind", [("flow-bind.chthonios.org/v1", "Binding"), ("flow-bind.chthonios.org/v1", "Direction"), ("flow-bind.chthonios.org/v1", "Examples"),
                                      ("flow-bind-py.chthonios.org/v1", "Profile")])
def test_a_write_of_a_binding_a_profile_or_a_direction_asks_for_nothing(api, kind):
    doc = {"apiVersion": api, "kind": kind, "metadata": {"name": "x", "namespace": "ns"}, "spec": {}}
    headers = {"x-chth-iac-event-verb": "update", "x-chth-iac-event-api-version": api, "x-chth-iac-event-kind": kind,
               "x-chth-iac-event-namespace": "ns"}
    assert namespace_of(doc, headers) is None and namespace_of(doc, {"x-chth-iac-event-verb": "create"}) is None
