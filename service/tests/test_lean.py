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


def test_the_bound_is_passed_on(tmp_path):
    lean = fake(tmp_path, "echo \"[\\\"$*\\\"]\"")
    lean.bound = 2
    assert lean.check({"flows": []}) == ["check flows.json --json --bound 2"]


def test_text_that_isnt_text_is_refused(tmp_path):
    with pytest.raises(LeanRefused, match="Unicode"):
        fake(tmp_path, "echo '{}'").step({"flows": []}, "f", "n", "\ud800")


@real
def test_the_example_checks_as_open(example):
    assert [(c["flow"], c["status"], c["faults"]) for c in Lean().check(example)] == [
        ("check-item", "open", []), ("corpus-check", "open", [])]


@real
def test_a_smaller_bound_tries_less(example):
    tried = [sum(o.get("searched", 0) for c in Lean(bound=b).check(example) for o in c["obligations"]) for b in (1, 3)]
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
