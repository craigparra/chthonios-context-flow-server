import Emit.Command
import Emit.Py.Run
/-!
A flow as a command line.

The library works with Python's types and knows no content type. `cli.py` is the layer that does: it turns arguments
and standard input into a flow's input, runs the flow through the library, and turns how the run rested into text
and an exit code. What the graph can't say, the binding does: which field plain text fills, which field of an ending
is given as plain text, which endings mean failure, and which handoffs are a quiet success.

The module goes through `codec` alone, as JSON, so it names none of the package's types.
-/
namespace Emit.Py
open Flow
open Lean (Json)

/-- The names `cli.py` has at its top, which a command's function can't take. -/
def cliNames : List String :=
  ["argparse", "os", "sys", "Any", "BinaryIO", "codec", "ContractBroken", "Ended", "HandedOff", "Rest", "annotations",
   -- Builtins the module itself calls or names: a function of that name would take the builtin's place.
   "open", "super", "getattr", "object", "exit", "help", "id", "print", "type", "repr", "next", "iter", "hasattr"]

/-- The binding's commands, each with its function in `cli.py`. -/
def checkCommands (b : Binding) (flows emitted : List Flow) : Except String (List Command) :=
  Emit.checkCommands (fun names => distinct (names.map (fun n => safe (snake n))) (cliNames ++ pyBuiltins)) b flows emitted

/-- What `cli.py` holds whatever its commands are. -/
def cliHelpers : String := r#"
# A switch that wasn't given.
_ABSENT: Any = object()


class _Stop(Exception):
    """The arguments end the command: with its help, or with what is wrong with them."""

    def __init__(self, code: int) -> None:
        super().__init__(code)
        self.code = code


class _Parser(argparse.ArgumentParser):
    """A parser that writes to the command's own streams, and never ends the process."""

    def __init__(self, stdout: BinaryIO, stderr: BinaryIO, **named: Any) -> None:
        super().__init__(**named)
        self._stdout = stdout
        self._stderr = stderr

    def _print_message(self, message: str, file: Any = None) -> None:
        if message:
            (self._stderr if file is sys.stderr else self._stdout).write(message.encode("utf-8", "backslashreplace"))

    def exit(self, status: int = 0, message: str | None = None) -> Any:
        if message:
            self._stderr.write(message.encode("utf-8", "backslashreplace"))
        raise _Stop(status)


def _text(data: bytes) -> str:
    """The bytes as text. They are UTF-8, whatever the locale says."""
    return data.decode("utf-8")


def _bounded(number: str) -> float:
    """Refuses a number with an exponent of five digits or more. The library would read it exactly, and that takes
    time that grows with the square of the exponent."""
    if len(number.lower().partition("e")[2].lstrip("+-")) > 4:
        raise ValueError(f"the exponent of {number[:40]} is too large to read")
    return 0.0


def _json(text: str, what: str) -> Any:
    try:
        j = codec.loads(text)
        json.loads(text, parse_float=_bounded, parse_int=len)
        return j
    except (ValueError, RecursionError) as fault:
        raise ValueError(f"{what} isn't JSON the flow can read: {fault}") from None


def _file(parser: _Parser, path: str) -> bytes:
    try:
        with open(path, "rb") as file:
            return file.read()
    except OSError as fault:
        parser.error(f"--input: {fault}")


def _content(stdin: BinaryIO) -> str:
    """The text on standard input, less one final newline, which is what a shell's echo adds."""
    text = _text(stdin.read())
    return text[:-1] if text.endswith("\n") else text


def _switch(parser: _Parser, switch: str, value: Any, required: bool, as_json: bool) -> Any:
    """What a switch gives its field, as JSON. A field that needn't be given is null without its switch."""
    if value is _ABSENT:
        if required:
            parser.error(f"{switch} is needed")
        return None
    return _json(value, switch) if as_json else value


def _fault(stderr: BinaryIO, prog: str, fault: BaseException, code: int) -> int:
    stderr.write(f"{prog}: {fault}\n".encode("utf-8", "backslashreplace"))
    return code


def _finish(rest: Rest, as_json: bool, stdout: BinaryIO, plain: dict[str, str], fails: frozenset[str],
            quiet: frozenset[tuple[str, str]]) -> int:
    """Writes how the run rested, and gives the exit code. A quiet handoff writes nothing: it is an acknowledgement."""
    code = 4
    field = None
    match rest:
        case HandedOff(flow=flow, node=node) if (flow, node) in quiet:
            return 0
        case Ended(case=case):
            code = 1 if case in fails else 0
            field = None if as_json else plain.get(case)
    j = codec.rest_to_json(rest)
    text = j["value"][field] if field is not None else codec.dumps(j)
    try:
        stdout.write((text + "\n").encode("utf-8"))
        stdout.flush()
    except BrokenPipeError:
        # Whoever was reading has stopped. Python would say so again as it closes its own stdout, so that is sent nowhere.
        if stdout is getattr(sys.stdout, "buffer", None):
            os.dup2(os.open(os.devnull, os.O_WRONLY), sys.stdout.fileno())
        return 141
    return code
"#

/-- The name `cli.py` knows a flow's module by, which no name of its own can be. -/
def cliFlowModule (f : Flow) : String := s!"_flow_{flowModuleName f}"

private def pyBool (b : Bool) : String := if b then "True" else "False"

/-- One command's function. -/
def commandFunction (c : Command) : List String :=
  let o := c.operation
  let prog := pyString c.name
  let switches := c.switches
  let dests := (List.range switches.length).map (fun i => s!"field_{i}")
  let declared := (switches.zip dests).map (fun ((field, t), dest) =>
    let optional := if t.optOf?.isSome then " It needn't be given." else ""
    let lead := s!"parser.add_argument({pyString (switchName field)}, dest={pyString dest}, default=_ABSENT, "
    match switchKind t with
    | .text => lead ++ s!"metavar=\"TEXT\", help={pyString s!"the input's {field}.{optional}"})"
    | .json => lead ++ s!"metavar=\"JSON\", help={pyString s!"the input's {field}, as JSON.{optional}"})"
    | .flag => lead ++ s!"action=argparse.BooleanOptionalAction, help={pyString s!"the input's {field}.{optional}"})")
  let content := match o.content with
    | some field => [s!"parser.add_argument(\"content\", nargs=\"*\", metavar=\"TEXT\", help={pyString s!"the input's {field}. Without it, standard input is read."})"]
    | none => []
  let given := "[" ++ ", ".intercalate (dests.map (fun d => s!"given.{d}")) ++ "]"
  let fieldLines := (switches.zip dests).map (fun ((field, t), dest) =>
    s!"{pyString field}: _switch(parser, {pyString (switchName field)}, given.{dest}, {pyBool t.optOf?.isNone}, {pyBool (switchKind t == .json)}),")
    ++ (match o.content with
      | some field => [s!"{pyString field}: \" \".join(given.content) if given.content else _content(stdin),"]
      | none => [])
  let whole := "j = _json(_text(stdin.read() if given.input is None else _file(parser, given.input)), \"the input\")"
  let others := (if o.content.isSome then ["given.content"] else [])
    ++ (if switches.isEmpty then [] else ["any(value is not _ABSENT for value in switches)"])
  let build :=
    if !c.isRecord then [whole]
    else
      -- With no content field, the switches build the input, and with none given it is read as JSON.
      let asWhole := if o.content.isSome then "whole" else if switches.isEmpty then "True" else "whole or not any(value is not _ABSENT for value in switches)"
      (if switches.isEmpty then [] else [s!"switches = {given}"])
      ++ (if others.isEmpty then [] else [s!"if whole and ({" or ".intercalate others}):",
          "    parser.error(\"--json and --input take the whole input as JSON: leave out the other arguments\")"])
      ++ (if asWhole == "True" then [whole] else [s!"if {asWhole}:", "    " ++ whole, "else:", "    j = {"] ++ indent (indent fieldLines) ++ ["    }"])
  let plain := "{" ++ ", ".intercalate (o.plain.map (fun (k, v) => s!"{pyString k}: {pyString v}")) ++ "}"
  let set := fun (xs : List String) => if xs.isEmpty then "frozenset()" else "frozenset({" ++ ", ".intercalate xs ++ "})"
  let fails := set ((o.fails.toArray.qsort (· < ·)).toList.map pyString)
  let quiet := set ((c.quiet.toArray.qsort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2))).toList.map (fun (g, n) => s!"({pyString g}, {pyString n})"))
  [s!"def {c.function}(argv: list[str] | None = None, stdin: BinaryIO | None = None, stdout: BinaryIO | None = None,",
   String.ofList (List.replicate (c.function.length + 5) ' ') ++ "stderr: BinaryIO | None = None) -> int:",
   s!"    \"\"\"The command {c.name}: runs {c.flow.name}, and gives the exit code.", "",
   "    0: the run ended, or handed off quietly. 1: it ended at an ending that means failure. 2: the arguments are wrong.",
   "    3: the input isn't the flow's. 4: the run rests without ending, and the rest is written as JSON. 5: a node has",
   "    no body yet.", "    \"\"\"",
   "    argv = sys.argv[1:] if argv is None else argv",
   "    stdin = sys.stdin.buffer if stdin is None else stdin",
   "    stdout = sys.stdout.buffer if stdout is None else stdout",
   "    stderr = sys.stderr.buffer if stderr is None else stderr",
   s!"    parser = _Parser(stdout, stderr, prog={prog}, description={pyString s!"Runs the flow {c.flow.name}."}, allow_abbrev=False)",
   "    parser.add_argument(\"--json\", action=\"store_true\", help=\"read the whole input as JSON, from standard input or --input, and write the result as JSON\")",
   "    parser.add_argument(\"--input\", metavar=\"FILE\", help=\"read the whole input as JSON from FILE\")"]
  ++ indent (declared ++ content)
  ++ ["    try:",
      "        given = parser.parse_args(argv)",
      "        for argument in argv:",
      "            argument.encode(\"utf-8\")",
      "        whole = given.json or given.input is not None"]
  ++ indent (indent build)
  ++ [s!"        input = codec.INPUT_FROM_JSON[({pyString c.flow.name}, {pyString c.start.name})](j)",
      "    except _Stop as stop:",
      "        return stop.code",
      "    except (ValueError, RecursionError) as fault:",
      s!"        return _fault(stderr, {prog}, fault, 3)",
      "    try:",
      s!"        rest = {cliFlowModule c.flow}.run(input)",
      "    except ContractBroken as fault:",
      s!"        return _fault(stderr, {prog}, fault, 3)",
      "    except NotImplementedError as fault:",
      s!"        return _fault(stderr, {prog}, fault, 5)",
      s!"    return _finish(rest, given.json, stdout, {plain}, {fails}, {quiet})"]

/-- `cli.py`, without its header: a function for each command. -/
def cliModule (b : Binding) (cs : List Command) : String :=
  let modules := sortedNames (cs.map (fun c => s!"{flowModuleName c.flow} as {cliFlowModule c.flow}"))
  let head := [s!"\"\"\"The command lines of {b.package}, as its binding gives them.", "",
    "Only this module knows of arguments, streams and exit codes. Each command reads its input, runs its flow through the",
    "library, and writes how the run rested.", "\"\"\"", "", "from __future__ import annotations", "",
    "import argparse", "import json", "import os", "import sys", "from typing import Any, BinaryIO", "",
    "from . import codec"] ++ modules.map (fun m => s!"from . import {m}") ++ ["from ._runtime import ContractBroken, Ended, HandedOff, Rest", ""]
  "\n".intercalate head ++ trimmed cliHelpers ++ "\n"
    ++ String.join (cs.map (fun c => "\n\n" ++ "\n".intercalate (commandFunction c) ++ "\n"))

/-- The script each command is installed as, for `pyproject.toml`. -/
def cliScripts (b : Binding) (cs : List Command) : List String :=
  if cs.isEmpty then [] else ["", "[project.scripts]"] ++ cs.map (fun c => s!"{c.name} = \"{b.package}.cli:{c.function}\"")

/-- `tests/test_cli.py`: each command, held to its cases. The test compares, and decides nothing. -/
def cliTestModule (b : Binding) (cs : List (Command × Json)) : String :=
  let head := r#"import io
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
"# ++ s!"\nfrom {b.package} import cli, codec  # noqa: E402\n" ++ r#"
FIXTURES = Path(__file__).parent / "fixtures" / "cli"


def _cases(path: str) -> dict:
    text = (FIXTURES / path).read_text(encoding="utf-8")
    return {case["name"]: case for case in codec.loads(text)["cases"]}


def _refusals(path: str) -> list:
    return codec.loads((FIXTURES / path).read_text(encoding="utf-8"))["refusals"]


class _Command:
    """A command, held to the cases Lean derived from its flow's run fixtures: the arguments and standard input it is
    given, the exit code it gives, and what it writes."""

    cases: dict
    refusals: list

    def call(self, args: list, stdin: str | None) -> tuple:
        out, err = io.BytesIO(), io.BytesIO()
        code = self.entry(list(args), io.BytesIO((stdin or "").encode("utf-8")), out, err)
        return code, out.getvalue(), err.getvalue()

    def check(self, name: str) -> None:
        case = self.cases[name]
        code, out, err = self.call(case["args"], case["stdin"])
        self.assertEqual(code, case["exit"], err)
        if code == 0:
            self.assertEqual(err, b"")
        if "plain" in case:
            self.assertEqual(out, (case["plain"] + "\n").encode("utf-8"))
        elif "json" in case:
            self.assertEqual(codec.dumps(codec.loads(out.decode("utf-8"))), codec.dumps(case["json"]))
        else:
            self.assertEqual(out, b"")

    def test_refusals(self) -> None:
        self.assertTrue(self.refusals)
        for case in self.refusals:
            with self.subTest(case["name"]):
                code, out, err = self.call(case["args"], case["stdin"])
                self.assertEqual((code, out), (case["exit"], b""), err)
                self.assertTrue(err)

    def test_help(self) -> None:
        code, out, err = self.call(["--help"], None)
        self.assertEqual((code, err), (0, b""))
        self.assertTrue(out.startswith(b"usage: "), out)

    def test_unknown_switch(self) -> None:
        code, out, err = self.call(["--no-such-switch-as-this"], None)
        self.assertEqual((code, out), (2, b""))
        self.assertTrue(err)
"#
  let classNames := distinct (cs.map (fun (c, _) => camel c.name ++ "Test")) ["_Command"]
  let classes := (cs.zip classNames).map (fun ((c, fixtures), cls) =>
    let cases := ((fixtures.getObjValAs? (Array Json) "cases").toOption.getD #[]).toList.filterMap (fun k => (k.getObjValAs? String "name").toOption)
    let methods := distinct (cases.map (fun n => s!"test_{snake n}")) ["check", "cases", "refusals", "call", "entry", "test_help", "test_unknown_switch", "test_refusals"]
    [s!"class {cls}(_Command, unittest.TestCase):",
     s!"    \"\"\"The command {c.name}, given each run of {c.flow.name} that Lean's evaluator ran.\"\"\"", "",
     s!"    cases = _cases({pyString s!"{c.name}.json"})",
     s!"    refusals = _refusals({pyString s!"{c.name}.json"})",
     s!"    entry = staticmethod(cli.{c.function})"]
    ++ ((methods.zip cases).flatMap (fun (m, n) => ["", s!"    def {m}(self) -> None:", s!"        self.check({pyString n})"])))
  head ++ String.join (classes.map (fun cl => "\n\n" ++ "\n".intercalate cl ++ "\n"))
    ++ "\n\nif __name__ == \"__main__\":\n    unittest.main()\n"

end Emit.Py
