"""Tests of the Lean caller. Those marked `real` need the program `flow`, so they run when the image is built."""
import json
import os
import shutil
import stat
from pathlib import Path

import pytest

from flow_service.lean import Lean, LeanRefused

real = pytest.mark.skipif(shutil.which("flow") is None, reason="the program flow isn't on the path")
EXAMPLES = Path(os.environ.get("FLOW_EXAMPLES", Path(__file__).resolve().parents[2] / "examples"))


@pytest.fixture
def example():
    return json.loads((EXAMPLES / "corpus-check.json").read_text())


def fake(tmp_path, script):
    """A stand-in for the program, to test how its exit codes and output are read."""
    path = tmp_path / "flow"
    path.write_text("#!/bin/sh\n" + script)
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return Lean(str(path))


@pytest.mark.parametrize("code", [0, 1])
def test_check_reads_the_answer_whether_or_not_a_flow_is_unsound(tmp_path, code):
    assert fake(tmp_path, f"echo '[{{\"flow\": \"a\"}}]'; exit {code}").check({"flows": []}) == [{"flow": "a"}]


def test_a_refusal_carries_the_reason_without_the_name_of_the_file(tmp_path):
    with pytest.raises(LeanRefused) as e:
        fake(tmp_path, "echo \"$2: flow a, node b: field in: is missing\" >&2; exit 2").check({"flows": []})
    assert str(e.value) == "flow a, node b: field in: is missing"


def test_a_crash_is_not_a_refusal(tmp_path):
    with pytest.raises(RuntimeError, match="139"):
        fake(tmp_path, "exit 139").step({"flows": []}, "f", "n", {})


def test_exit_1_is_an_answer_only_for_check(tmp_path):
    with pytest.raises(RuntimeError):
        fake(tmp_path, "echo '{}'; exit 1").run({"flows": []}, "f", {})


def test_a_check_that_runs_too_long_is_a_failure_and_not_a_refusal(tmp_path, monkeypatch):
    monkeypatch.setattr("flow_service.lean.TIMEOUT_SECONDS", 0.2)
    with pytest.raises(RuntimeError, match="didn't answer in 0.2 seconds"):
        fake(tmp_path, "sleep 5").check({"flows": []})


def test_the_bound_is_passed_on(tmp_path):
    lean = fake(tmp_path, "echo \"[\\\"$*\\\"]\"")
    lean.bound = 2
    assert lean.check({"flows": []}) == ["check flows.json --json --bound 2"]


def test_text_that_isnt_text_is_refused(tmp_path):
    with pytest.raises(LeanRefused, match="Unicode"):
        fake(tmp_path, "echo '{}'").step({"flows": []}, "f", "n", "\ud800")


def test_proofs_go_in_a_file_of_their_own(tmp_path):
    lean = fake(tmp_path, "cat proofs.json >&2; echo \"[\\\"$*\\\"]\"")
    proof = {"name": "p", "flow": "f", "obligation": "ensures:n", "lean": "flow_auto"}
    assert lean.check({"flows": []}, [proof]) == ["check flows.json --json --proofs proofs.json"]
    assert lean.check({"flows": []}, []) == ["check flows.json --json"]


@real
def test_the_example_checks_as_sound_and_says_how(example):
    checks = Lean().check(example)
    assert [(c["flow"], c["status"], c["faults"]) for c in checks] == [("check-item", "sound", []), ("corpus-check", "sound", [])]
    assert all(o["status"] == "proved" and o["by"] == "auto" and o["lean"] for c in checks for o in c["obligations"])


@real
def test_the_echo_is_sound_only_with_its_proofs():
    echo = json.loads((EXAMPLES / "fading-echo.json").read_text())
    proofs = json.loads((EXAMPLES / "fading-echo.proofs.json").read_text())["proofs"]
    assert [(c["flow"], c["status"]) for c in Lean().check(echo)] == [("echo-words", "open"), ("echo-text", "open")]
    with_proofs = Lean().check(echo, proofs)
    assert [c["status"] for c in with_proofs] == ["sound", "sound"]
    assert [o["by"] for c in with_proofs for o in c["obligations"]] == [
        "auto", {"proof": "fade-says-each-word-once"}, {"proof": "join-counts-its-lines"}, {"proof": "join-undoes-split"}]


@real
def test_the_order_is_sound_with_its_proof_and_runs():
    order = json.loads((EXAMPLES / "order.json").read_text())
    proofs = json.loads((EXAMPLES / "order.proofs.json").read_text())["proofs"]
    assert [(c["flow"], c["status"]) for c in Lean().check(order)] == [("order-total", "open")]
    with_proof = Lean().check(order, proofs)
    assert [(c["status"], [o["by"] for o in c["obligations"]]) for c in with_proof] == [
        ("sound", [{"proof": "due-not-before-placed-and-units-within-lines"}])]
    given = json.loads((EXAMPLES / "order-in.json").read_text())
    assert Lean().run(order, "order-total", given)["rest"] == {
        "case": "Priced", "ended": "total", "value": {"total": "17.52", "due": "2027-01-23", "units": {"ink": 1, "pen": 5}}}
    assert Lean().run(order, "order-total", {**given, "lines": []})["rest"]["handedOff"] == "empty-order"
    # A value outside its type is refused before anything runs.
    with pytest.raises(Exception, match="UInt8"):
        Lean().run(order, "order-total", {**given, "terms": 256})


@real
@pytest.mark.parametrize("tactics, word", [
    ("sorry", "sorry"), ("run_tac (pure ())\nflow_auto", "run_tac"), ("native_decide", "native_decide"),
    ("flow_auto\n#eval 1", "parse"), ("have s : String := include_str \"/etc/hostname\"\nflow_auto", "include_str")])
def test_a_proof_that_cheats_is_refused_and_the_flow_stays_open(tactics, word):
    echo = json.loads((EXAMPLES / "fading-echo.json").read_text())
    cheat = {"name": "cheat", "flow": "echo-words", "obligation": "ensures:fade", "lean": tactics}
    check = Lean().check(echo, [cheat])[0]
    fade = next(o for o in check["obligations"] if o["id"] == "ensures:fade")
    assert (check["status"], fade["status"]) == ("open", "open")
    assert fade["attempts"][0]["proof"] == "cheat" and word in fade["attempts"][0]["reason"]


@real
def test_a_smaller_bound_tries_less():
    # The echo without its proofs, because only an obligation left open says how many values were tried.
    echo = json.loads((EXAMPLES / "fading-echo.json").read_text())
    tried = [sum(o.get("searched", 0) for c in Lean(bound=b).check(echo) for o in c["obligations"]) for b in (1, 3)]
    assert 0 < tried[0] < tried[1]


@real
def test_a_broken_flow_is_an_answer(example):
    example["flows"][1]["edges"] = [e for e in example["flows"][1]["edges"] if e["name"] != "listing-failed"]
    broken = Lean().check(example)[1]
    assert broken["status"] == "unsound"
    assert broken["faults"][0]["subject"] == "check-corpus" and "Failed" in broken["faults"][0]["message"]


@real
def test_a_file_lean_cant_load_is_refused(example):
    example["flows"][0]["nodes"][0]["in"] = "Itme"
    with pytest.raises(LeanRefused, match="^flow check-item, node route-item"):
        Lean().check(example)


@real
def test_step(example):
    got = Lean().step(example, "check-item", "route-item", {"tag": "Claim", "value": {"id": "é 😀"}})
    assert got["edge"] == "to-claim" and got["next"] == [{"flow": "check-item", "node": "check-claim", "input": {"id": "é 😀"}}]


@real
def test_step_with_an_input_of_the_wrong_type(example):
    with pytest.raises(LeanRefused, match="the input: "):
        Lean().step(example, "check-item", "route-item", {"tag": "Claim", "value": {}})


@real
def test_run_with_and_without_answers(example):
    plain = Lean().run(example, "corpus-check", {"corpus": "handbook"})
    assert plain["rest"]["handedOff"] == "report"
    answers = {"check-corpus": [{"in": {"corpus": "handbook"}, "out": {"tag": "Failed", "value": {"reason": "down"}}}]}
    assert Lean().run(example, "corpus-check", {"corpus": "handbook"}, answers)["rest"]["handedOff"] == "report-failure"


@real
def test_judge(example):
    ask = lambda out: Lean().judge(example, "corpus-check", "summarise-check", {"name": "c1-final"}, out)  # noqa: E731
    assert ask({"tag": "Summary", "value": {"passed": 2, "failed": 0}}) == {"ok": True}
    no = ask({"tag": "Summary", "value": {"passed": 2}})
    assert no["ok"] is False and "failed" in no["reason"]


@real
def test_the_label_is_sound_with_its_proof_and_runs_with_its_answers():
    label, read = json.loads((EXAMPLES / "label.json").read_text()), lambda n: json.loads((EXAMPLES / n).read_text())  # noqa: E731
    assert [(c["flow"], c["status"]) for c in Lean().check(label)] == [("label-file", "open")]
    (proved,) = Lean().check(label, read("label.proofs.json")["proofs"])
    assert (proved["status"], proved["obligations"][0]["by"]) == ("sound", {"proof": "key-is-64-characters"})
    assert proved["obligations"][0]["assumes"] == [{"interface": "hash.sha256", "ensures": "size(out) == 32"}]
    given = read("label-in.json")
    assert Lean().run(label, "label-file", given)["rest"] == {"unanswered": "hash.sha256", "node": "label", "in": {"data": "YWJj"}}
    assert Lean().run(label, "label-file", given, read("label-answers.json"))["rest"] == {
        "case": "Labelled", "ended": "label",
        "value": {"key": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", "image": True}}


# One flow whose node calls a provided interface in its transform, and one whose node promises what it answers.
CALLS = {"flows": [
    {"name": "twice", "start": "t", "types": "provided my.twice(n: Int): Int ensures out == n + n",
     "nodes": [{"name": "t", "kind": "function", "in": "{ n: Int }", "out": "| Done { m: Int }", "ends": ["Done"],
                "transform": "Done { m: my.twice(in.n) }"}], "edges": []},
    {"name": "asked", "start": "ask", "types": "provided my.twice(n: Int): Int ensures out == n + n",
     "nodes": [{"name": "ask", "kind": "effect", "in": "{ n: Int }", "out": "| Said { m: Int }", "ends": ["Said"],
                "ensures": "match out { Said s => s.m == my.twice(in.n) }"}], "edges": []}]}
TWICE = {"my.twice": [{"in": {"n": 3}, "out": 6}]}
LACKS = {"unanswered": "my.twice", "node": "t", "in": {"n": 3}}


@real
def test_run_names_the_call_it_lacks_and_ends_with_its_answer():
    assert Lean().run(CALLS, "twice", {"n": 3})["rest"] == LACKS
    assert Lean().run(CALLS, "twice", {"n": 3}, TWICE)["rest"] == {"ended": "t", "case": "Done", "value": {"m": 6}}


@real
def test_step_with_and_without_a_provided_interfaces_answers():
    assert Lean().step(CALLS, "twice", "t", {"n": 3}) == {"output": None, "edge": None, "rest": LACKS, "next": []}
    assert Lean().step(CALLS, "twice", "t", {"n": 3}, TWICE)["output"] == {"tag": "Done", "value": {"m": 6}}


@real
def test_judge_with_and_without_a_provided_interfaces_answers():
    said = {"tag": "Said", "value": {"m": 6}}
    assert Lean().judge(CALLS, "asked", "ask", {"n": 3}, said, TWICE) == {"ok": True}
    assert Lean().judge(CALLS, "asked", "ask", {"n": 3}, {"tag": "Said", "value": {"m": 7}}, TWICE)["ok"] is False
    with pytest.raises(LeanRefused, match="my.twice"):
        Lean().judge(CALLS, "asked", "ask", {"n": 3}, said)


@real
def test_answers_that_break_a_contract_are_refused():
    with pytest.raises(LeanRefused, match="answer 0: it breaks the interface's contract"):
        Lean().run(CALLS, "twice", {"n": 3}, {"my.twice": [{"in": {"n": 3}, "out": 7}]})


@real
def test_outline_and_trace_name_the_graph_as_a_check_does(example):
    assert Lean().outline(example, "corpus-check")["graph"] == Lean().digest(example)
    traced = Lean().trace(example, "corpus-check", {"corpus": "handbook"})
    assert (traced["graph"], traced["pending"][0]["key"]) == (Lean().digest(example), "corpus-check/check-corpus")


@real
def test_trace_with_and_without_a_provided_interfaces_answers():
    assert Lean().trace(CALLS, "twice", {"n": 3})["pending"][0]["key"] == "my.twice"
    traced = Lean().trace(CALLS, "twice", {"n": 3}, TWICE)
    assert (traced["pending"], traced["rest"]["ended"]) == ([], "t")


def test_answers_are_a_file_that_isnt_an_argument_before_the_option(tmp_path):
    program = fake(tmp_path, """printf '['; for a in "$@"; do printf '"%s", ' "$a"; done; printf '"end"]'""")
    assert program.step({}, "f", "n", 1, {"a": []}) == [
        "step", "flows.json", "f", "n", "input.json", "--answers", "answers.json", "end"]
    assert program.judge({}, "f", "n", 1, 2, {"a": []}) == [
        "judge", "flows.json", "f", "n", "input.json", "output.json", "--answers", "answers.json", "end"]
    assert program.step({}, "f", "n", 1) == ["step", "flows.json", "f", "n", "input.json", "end"]


def test_digest_reads_the_line_the_program_prints(tmp_path):
    assert fake(tmp_path, "echo abc123").digest({"flows": []}) == "abc123"


@real
def test_the_digest_is_the_one_the_echos_package_records():
    from fake_client import EXAMPLES, echo
    manifest = json.loads((EXAMPLES / "emitted" / "fading-echo" / "flow-manifest.json").read_text())
    assert Lean().digest(echo()) == manifest["digest"]


@real
def test_a_file_with_faults_has_a_digest_too(example):
    example["flows"][0]["nodes"][0]["in"] = "{ nope"
    assert len(Lean().digest(example)) == 64


@real
def test_emit_gives_the_files_and_what_the_record_holds():
    from fake_client import echo, echo_proofs
    from fake_client import EXAMPLES, exported_binding
    got = Lean().emit(echo(), "echo-text", echo_proofs(), exported_binding("fading-echo"))
    manifest = json.loads((EXAMPLES / "emitted" / "fading-echo" / "flow-manifest.json").read_text())
    assert got["bindingDigest"] == manifest["bindingDigest"] and got["binding"]["package"] == "fading_echo"
    assert (got["verdict"], got["flow"], got["digest"]) == ("sound", "echo-text", Lean().digest(echo()))
    assert len(got["output"]) == 64 and {"flow-manifest.json", "src/fading_echo/echo_text.py"} <= {f["path"] for f in got["files"]}


@real
def test_emit_refuses_an_open_flow_unless_it_is_allowed():
    from fake_client import echo
    with pytest.raises(LeanRefused, match="is open"):
        Lean().emit(echo(), "echo-text")
    assert Lean().emit(echo(), "echo-text", allow_open=True)["verdict"] == "open"


@real
def test_emit_refuses_the_three_words_and_a_binding_of_another_flow():
    from fake_client import echo, exported_binding
    with pytest.raises(LeanRefused, match="profile"):
        Lean().emit(echo(), "echo-text", binding={"language": "python", "component": "library", "package": "fading_echo"}, allow_open=True)
    with pytest.raises(LeanRefused, match="echo-text"):
        Lean().emit(echo(), "echo-words", binding=exported_binding("fading-echo"), allow_open=True)


@real
@pytest.mark.parametrize("folder,word,built", [("js", "javascript", "package.json"), ("java", "java", "pom.xml"), ("rs", "rust", "Cargo.toml")])
def test_emit_writes_the_package_of_the_bindings_language(folder, word, built):
    """Each language's echo is the checked-in package, file for file, and the service adds nothing to it."""
    from fake_client import EXAMPLES, echo, exported_binding
    out = Lean().emit(echo(), "echo-text", binding=exported_binding(f"{folder}/fading-echo"), allow_open=True)
    assert out["binding"]["language"] == word
    files = {f["path"]: f["content"] for f in out["files"]}
    assert built in files and not any(path.endswith(".py") for path in files)
    golden = EXAMPLES / "emitted" / folder / "fading-echo"
    assert {str(p.relative_to(golden)) for p in golden.rglob("*") if p.is_file()} == set(files)
    listed = {f["path"] for f in json.loads(files["flow-manifest.json"])["files"]}
    assert listed == set(files) - {"flow-manifest.json"}


@real
def test_emit_refuses_a_profile_that_mixes_two_languages():
    from fake_client import echo, exported_binding
    binding = exported_binding("fading-echo")
    binding["interfaces"] = []
    binding["profile"]["language"] = {"term": "flow-bind-js:node-22", "slot": "language", "mode": "determined", "label": "", "comment": ""}
    with pytest.raises(LeanRefused, match="flow-bind-py:pep-8 is a direction of flow-bind-py"):
        Lean().emit(echo(), "echo-text", binding=binding, allow_open=True)
