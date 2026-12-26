"""Tests that the exporter reshapes a stored Binding, its Profile and their Directions into the file `flow emit --binding`
reads, and back. It copies fields and resolves references. It never reads what a field means."""
import json
import os
from pathlib import Path

import pytest

from flow_service.resources import FlowExportError, binding_resources, direction_refs, direction_resources, export_binding, profile_ref

EXAMPLES = Path(os.environ.get("FLOW_EXAMPLES", Path(__file__).resolve().parents[2] / "examples"))
NAMES = ["corpus-check", "fading-echo", "label", "ops", "order", "shapes", "zones", "zones-later"]


def exported(name):
    return json.loads((EXAMPLES / "bindings" / f"{name}.json").read_text())


def stored(name, ns="here"):
    """The Binding, its Profile, and every Direction by (namespace, name)."""
    file = exported(name)
    profile, binding = binding_resources(file, ns)
    return binding, profile, {(d["metadata"]["namespace"], d["metadata"]["name"]): d for d in direction_resources(file)}


@pytest.mark.parametrize("name", NAMES)
def test_a_stored_binding_exports_to_the_file_it_was_made_from(name):
    assert export_binding(*stored(name)) == exported(name)


def test_the_stored_binding_refers_and_holds_no_text_of_a_direction():
    binding, profile, _ = stored("corpus-check")
    assert binding["apiVersion"] == "flow-bind.chthonios.org/v1" and binding["kind"] == "Binding"
    assert binding["metadata"] == {"name": "corpus-check-python", "namespace": "here"}
    spec = binding["spec"]["flow-bind"]
    assert spec["binds"] == {"apiVersion": "flow.chthonios.org/v1", "kind": "Flow", "name": "corpus-check"}
    assert spec["profile"] == {"apiVersion": "flow-bind-py.chthonios.org/v1", "kind": "Profile", "name": "python-careful"}
    assert spec["package"] == "corpus_check"
    assert spec["bodies"]["check-item/check-claim"] == [
        {"apiVersion": "flow-bind.chthonios.org/v1", "kind": "Direction", "namespace": "flow-bind-py", "name": "no-network"}]
    assert profile["apiVersion"] == "flow-bind-py.chthonios.org/v1" and profile["kind"] == "Profile"
    assert profile["spec"]["flow-bind-py"]["component"] == {
        "apiVersion": "flow-bind.chthonios.org/v1", "kind": "Direction", "namespace": "flow-bind", "name": "library"}
    assert "comment" not in json.dumps([binding, profile])


def test_exports_are_references_to_flows():
    binding, _, _ = stored("fading-echo")
    assert binding["spec"]["flow-bind"]["exports"] == [{"name": "echo", "flows": [
        {"apiVersion": "flow.chthonios.org/v1", "kind": "Flow", "name": "echo-text"},
        {"apiVersion": "flow.chthonios.org/v1", "kind": "Flow", "name": "echo-words"}]}]


def test_a_direction_is_stored_in_its_vocabulary_s_namespace_with_its_words():
    by = {(d["metadata"]["namespace"], d["metadata"]["name"]): d for d in direction_resources(exported("zones-later"))}
    later = by["flow-bind-py", "later-instant"]
    assert later["apiVersion"] == "flow-bind.chthonios.org/v1" and later["kind"] == "Direction"
    assert later["spec"]["flow-bind"] == {"slot": "provides", "mode": "determined", "interface": "zone.to_instant"}
    assert later["spec"]["rdfs"]["label"] == "later instant"
    assert "interface" not in by["flow-bind-py", "pep-8"]["spec"]["flow-bind"]


def test_the_refs_are_every_direction_the_two_name_once():
    binding, profile, _ = stored("corpus-check")
    assert direction_refs(binding, profile) == [
        ("flow-bind", "library"), ("flow-bind-py", "idempotent"), ("flow-bind-py", "no-network"), ("flow-bind-py", "pep-8"),
        ("flow-bind-py", "python-3-12"), ("flow-bind-py", "src-layout"), ("flow-bind-py", "standard-library-only"),
        ("flow-bind-py", "unittest")]


def test_a_direction_that_is_not_there_is_named():
    binding, profile, directions = stored("zones-later")
    del directions["flow-bind-py", "later-instant"]
    with pytest.raises(FlowExportError, match="flow-bind-py/later-instant"):
        export_binding(binding, profile, directions)


def test_names_ignore_case():
    binding, profile, directions = stored("zones-later")
    profile["spec"]["flow-bind-py"]["provides"]["zone.to_instant"]["name"] = "Later-Instant"
    assert export_binding(binding, profile, directions) == exported("zones-later")


def test_text_is_copied_and_never_read():
    binding, profile, directions = stored("shapes")
    odd = directions["flow-bind-example", "awkward-text"]
    odd["spec"]["rdfs"]["comment"] = text = "import os\n\"\"\"\n{{ not a template }} \\ ☃"
    assert export_binding(binding, profile, directions)["bodies"]["choose/pick"][0]["comment"] == text


def test_what_the_stored_direction_says_is_what_is_exported_not_what_the_generator_expects():
    binding, profile, directions = stored("zones")
    directions["flow-bind-py", "pep-8"]["spec"]["flow-bind"]["mode"] = "instructed"
    assert export_binding(binding, profile, directions)["profile"]["naming"]["mode"] == "instructed"


def test_a_profile_may_leave_out_what_it_need_not_say():
    binding, profile, directions = stored("zones")
    for field in ("naming", "layout", "tests"):
        del profile["spec"]["flow-bind-py"][field]
    out = export_binding(binding, profile, directions)
    assert sorted(out["profile"]) == ["component", "language", "name"]
    assert "exports" not in out and "bodies" not in out


@pytest.mark.parametrize("doc,field", [("binding", "templates"), ("profile", "idioms")])
def test_a_field_the_exporter_does_not_know_is_refused_and_not_dropped(doc, field):
    binding, profile, directions = stored("zones")
    which = binding["spec"]["flow-bind"] if doc == "binding" else profile["spec"]["flow-bind-py"]
    which[field] = "x"
    with pytest.raises(FlowExportError, match=field):
        export_binding(binding, profile, directions)


def test_a_reference_that_is_text_is_refused():
    binding, profile, directions = stored("zones")
    profile["spec"]["flow-bind-py"]["language"] = "python"
    with pytest.raises(FlowExportError, match="language"):
        export_binding(binding, profile, directions)


def test_a_binding_without_its_group_is_refused():
    binding, profile, directions = stored("zones")
    binding["spec"] = {}
    with pytest.raises(FlowExportError, match="zones-python"):
        export_binding(binding, profile, directions)


def test_an_interface_is_stored_with_a_reference_to_its_flow():
    binding, profile, _ = stored("fading-echo")
    operations = [{"flow": {"apiVersion": "flow.chthonios.org/v1", "kind": "Flow", "name": "echo-text"}, "content": "text",
                   "plain": {"Spoken": "text"}, "quiet": ["echo-words/silent"]}]
    assert binding["spec"]["flow-bind"]["interfaces"] == [{"kind": "command", "name": "fading-echo", "operations": operations},
                                                          {"kind": "api", "name": "Fading echo", "operations": operations}]
    assert profile["spec"]["flow-bind-py"]["api"]["name"] == "fastapi"
    assert profile["spec"]["flow-bind-py"]["command"] == {
        "apiVersion": "flow-bind.chthonios.org/v1", "kind": "Direction", "namespace": "flow-bind-py", "name": "argparse"}
    assert ("flow-bind-py", "argparse") in direction_refs(binding, profile)


def test_a_binding_with_no_interfaces_exports_none():
    assert "interfaces" not in export_binding(*stored("zones")) and "command" not in export_binding(*stored("zones"))["profile"]


def test_an_interface_s_words_are_copied_and_never_read():
    binding, profile, directions = stored("fading-echo")
    operation = binding["spec"]["flow-bind"]["interfaces"][0]["operations"][0]
    operation.update(content="__import__('os')", plain={"Spoken": "x\nimport os"}, fails=["1 + 1"], quiet=["a/b/c"])
    binding["spec"]["flow-bind"]["interfaces"][0]["name"] = "rm -rf /"
    out = export_binding(binding, profile, directions)["interfaces"][0]
    assert out["name"] == "rm -rf /"
    assert out["operations"][0] == {"flow": "echo-text", "content": "__import__('os')", "plain": {"Spoken": "x\nimport os"},
                                    "fails": ["1 + 1"], "quiet": ["a/b/c"]}


@pytest.mark.parametrize("change, word", [
    (lambda i: i.__setitem__("operations", "echo-text"), "operations"),
    (lambda i: i["operations"].__setitem__(0, "echo-text"), "operation"),
    (lambda i: i["operations"][0].__setitem__("flow", "echo-text"), "Flow"),
    (lambda i: i["operations"][0].__setitem__("script", "x"), "script"),
    (lambda i: i.__setitem__("path", "/x"), "path"),
])
def test_an_interface_of_another_shape_is_refused_and_named(change, word):
    binding, profile, directions = stored("fading-echo")
    change(binding["spec"]["flow-bind"]["interfaces"][0])
    with pytest.raises(FlowExportError, match=word):
        export_binding(binding, profile, directions)


def test_interfaces_that_are_no_list_are_refused():
    binding, profile, directions = stored("fading-echo")
    binding["spec"]["flow-bind"]["interfaces"] = {"kind": "command"}
    with pytest.raises(FlowExportError, match="interfaces"):
        export_binding(binding, profile, directions)


def test_a_profile_s_api_direction_is_stored_and_exported():
    file = exported("fading-echo")
    file["profile"]["api"] = {"term": "flow-bind-py:fastapi", "slot": "api", "mode": "determined", "label": "FastAPI", "comment": "An API."}
    profile, binding = binding_resources(file, "here")
    assert profile["spec"]["flow-bind-py"]["api"] == {
        "apiVersion": "flow-bind.chthonios.org/v1", "kind": "Direction", "namespace": "flow-bind-py", "name": "fastapi"}
    directions = {(d["metadata"]["namespace"], d["metadata"]["name"]): d for d in direction_resources(file)}
    assert ("flow-bind-py", "fastapi") in direction_refs(binding, profile)
    assert export_binding(binding, profile, directions) == file


def as_javascript(binding, profile, directions):
    """The same binding with a profile of JavaScript's vocabulary, which names its language and no more."""
    ref = {"apiVersion": "flow-bind.chthonios.org/v1", "kind": "Direction", "namespace": "flow-bind-js", "name": "node-22"}
    profile = {"apiVersion": "flow-bind-js.chthonios.org/v1", "kind": "Profile", "metadata": dict(profile["metadata"], name="javascript-library"),
               "spec": {"flow-bind-js": {"language": ref, "component": profile["spec"]["flow-bind-py"]["component"]}}}
    binding["spec"]["flow-bind"]["profile"] = {"apiVersion": "flow-bind-js.chthonios.org/v1", "kind": "Profile", "name": "javascript-library"}
    node = {"apiVersion": "flow-bind.chthonios.org/v1", "kind": "Direction", "metadata": {"namespace": "flow-bind-js", "name": "node-22"},
            "spec": {"rdfs": {"label": "Node 22", "comment": "The package is written for Node 22 or later."},
                     "flow-bind": {"slot": "language", "mode": "determined"}}}
    return binding, profile, {**directions, ("flow-bind-js", "node-22"): node}


def test_a_profile_of_another_language_s_vocabulary_exports_with_that_vocabulary_s_terms():
    """The exporter finds a profile's fields under its own API group, whatever the language. It decides nothing."""
    binding, profile, directions = as_javascript(*stored("zones"))
    out = export_binding(binding, profile, directions)
    assert out["profile"]["language"] == {"term": "flow-bind-js:node-22", "slot": "language", "mode": "determined", "label": "Node 22",
                                          "comment": "The package is written for Node 22 or later."}
    assert out["profile"]["component"]["term"] == "flow-bind:library" and out["profile"]["name"] == "javascript-library"
    assert profile_ref(binding) == ("flow-bind-js.chthonios.org/v1", None, "javascript-library")
    assert direction_refs(binding, profile) == [("flow-bind", "library"), ("flow-bind-js", "node-22")]


def test_a_profile_s_fields_under_another_language_s_group_are_not_read():
    binding, profile, directions = as_javascript(*stored("zones"))
    profile["spec"] = {"flow-bind-py": profile["spec"]["flow-bind-js"]}
    with pytest.raises(FlowExportError, match="flow-bind-js"):
        export_binding(binding, profile, directions)


@pytest.mark.parametrize("api", ["agent.chthonios.org/v1", "flow-bind.chthonios.org/v1", "flow-bind-js.example.org/v1"])
def test_a_profile_of_no_language_s_vocabulary_is_refused(api):
    binding, _, _ = stored("zones")
    binding["spec"]["flow-bind"]["profile"]["apiVersion"] = api
    with pytest.raises(FlowExportError, match="language's vocabulary"):
        profile_ref(binding)
