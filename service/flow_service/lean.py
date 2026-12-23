"""Calls the Lean program `flow`, the only thing that reads the flow language."""

from __future__ import annotations

import json
import subprocess
import tempfile
from pathlib import Path
from typing import Any

TIMEOUT_SECONDS = 300


class LeanRefused(Exception):
    """The program won't answer: the file can't be loaded, the flow has a fault, or the request doesn't fit it."""


class Lean:
    def __init__(self, binary: str = "flow", bound: int | None = None):
        self.binary, self.bound = binary, bound

    def _call(self, command: str, arguments: list[str], files: dict[str, Any], options: list[str], answers=(0,)) -> Any:
        """Runs `flow command flows.json arguments… files… options…` in a private directory that holds the files."""
        with tempfile.TemporaryDirectory(prefix="flow-") as work:
            for name, value in files.items():
                try:
                    (Path(work) / name).write_text(json.dumps(value, ensure_ascii=False), encoding="utf-8")
                except UnicodeEncodeError:
                    raise LeanRefused(f"{name.removesuffix('.json')}: it holds text that isn't valid Unicode") from None
            names = [n for n in files if n not in ("flows.json", "answers.json", "proofs.json")]
            # Relative names, so that no message holds the directory's random one.
            args = [self.binary, command, "flows.json", *arguments, *names, *options]
            try:
                done = subprocess.run(args, cwd=work, capture_output=True, text=True, encoding="utf-8", timeout=TIMEOUT_SECONDS)
            except subprocess.TimeoutExpired:
                raise RuntimeError(f"flow {command} didn't answer in {TIMEOUT_SECONDS} seconds") from None
        if done.returncode == 2:
            raise LeanRefused(done.stderr.strip().removeprefix("flows.json: "))
        if done.returncode not in answers:
            raise RuntimeError(f"flow {command} exited with {done.returncode}: {done.stderr.strip()[:2000]}")
        return json.loads(done.stdout)

    def check(self, flows: dict, proofs: list[dict] | None = None) -> list[dict]:
        """Checks every flow in the file. `proofs` are stored proofs, each {name, flow, obligation, lean}."""
        bound = [] if self.bound is None else ["--bound", str(self.bound)]
        files = {"flows.json": flows}
        if proofs:
            files["proofs.json"] = {"proofs": proofs}
            bound += ["--proofs", "proofs.json"]
        return self._call("check", [], files, ["--json", *bound], answers=(0, 1))

    def _given(self, command: str, arguments: list[str], files: dict[str, Any], answers: dict | None) -> dict:
        """A call that may carry answers: what effect nodes and provided interfaces answer, as `flow run` reads them."""
        if answers is None:
            return self._call(command, arguments, files, [])
        return self._call(command, arguments, {**files, "answers.json": answers}, ["--answers", "answers.json"])

    def step(self, flows: dict, flow: str, node: str, input: Any, answers: dict | None = None) -> dict:
        return self._given("step", [flow, node], {"flows.json": flows, "input.json": input}, answers)

    def run(self, flows: dict, flow: str, input: Any, answers: dict | None = None) -> dict:
        return self._given("run", [flow], {"flows.json": flows, "input.json": input}, answers)

    def judge(self, flows: dict, flow: str, node: str, input: Any, output: Any, answers: dict | None = None) -> dict:
        files = {"flows.json": flows, "input.json": input, "output.json": output}
        return self._given("judge", [flow, node], files, answers)
