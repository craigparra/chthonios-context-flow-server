"""Runs each judged body on its examples: for this input, exactly this output.

Then, when every example passes, it runs each body on the inputs of its node's own fixtures, and holds what it gives to
the node's types and its ensures. A body that isn't written for one of them fails here, where the generated tests skip it.

The last line it prints is {"passed", "of", "failed", "contract", "notes"}, for a judge: `failed` names the examples,
and `contract` the fixtures' inputs. It exits 0 when neither names any. An example no body may satisfy is
{"error"}, and exits 2. What a hidden example asks for is never printed. Given `examples`, it runs the examples alone.
With FLOW_JUDGE_ONLY, a judged node as <flow>/<node>, everything here is of that node alone.
"""
import importlib
import json
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from __PACKAGE__ import codec  # noqa: E402

# A judged node, by its flow and its name, to its body's module and function, and its flow's module with what holds an
# output to the node's ensures, and whether that asks a provided interface.
BODIES = {
__BODIES__
}
ONLY = os.environ.get("FLOW_JUDGE_ONLY")
if ONLY:
    BODIES = {key: body for key, body in BODIES.items() if "/".join(key) == ONLY}
FIXTURES = Path(__file__).parent / "fixtures"


def _examples(flow: str, node: str) -> list:
    return codec.loads((FIXTURES / "examples" / flow / f"{node}.json").read_text(encoding="utf-8"))["examples"]


def _keeps(key: tuple, given, gives) -> bool:
    """Whether an output keeps what the node ensures, both as JSON. An interface with no answer here can't say no."""
    _, _, module, ensures, asks = BODIES[key]
    package = importlib.import_module("__PACKAGE__")
    more = [package.Standard()] if asks else []
    try:
        return getattr(importlib.import_module(module), ensures)(codec.INPUT_FROM_JSON[key](given), codec.OUTPUT_FROM_JSON[key](gives), *more)
    except getattr(package, "NoAnswer", ()):
        return True


def impossible() -> str | None:
    """The first example that asks for what its node's ensures refuses, which no body may give."""
    for flow, node in BODIES:
        for example in _examples(flow, node):
            if example["out"] is not None and not _keeps((flow, node), example["in"], example["out"]):
                return f"the example {flow}/{node}/{example['name']} asks for an output that breaks what {node} ensures, so no body may give it"
    return None


def contract() -> tuple[list, list]:
    """Each input of the nodes' own fixtures on which a body doesn't keep its node's types and ensures, and why."""
    failed, notes = [], []
    for (flow, node), (module, function, *_) in BODIES.items():
        body = getattr(importlib.import_module(module), function)
        for case in codec.loads((FIXTURES / flow / "nodes" / f"{node}.json").read_text(encoding="utf-8"))["cases"]:
            why = None
            try:
                output = body(codec.INPUT_FROM_JSON[(flow, node)](case["in"]))
                if output is not None:
                    written = codec.OUTPUT_TO_JSON[(flow, node)](output)
                    if codec.dumps(codec.OUTPUT_TO_JSON[(flow, node)](codec.OUTPUT_FROM_JSON[(flow, node)](written))) != codec.dumps(written):
                        why = "what it gave doesn't read back from its JSON"
                    elif not _keeps((flow, node), case["in"], written):
                        why = f"it gave {codec.dumps(written)}, which breaks what {node} ensures"
            except BaseException as e:
                if isinstance(e, KeyboardInterrupt):
                    raise
                why = f"{type(e).__name__}: {e}"
            if why is not None:
                failed.append(f"{flow}/{node}/{case['name']}")
                notes.append(f"{flow}/{node}/{case['name']}, an input of the generated tests: {why}")
    return failed, notes


def run() -> dict:
    passed, failed, notes = 0, [], []
    for (flow, node), (module, function, *_) in BODIES.items():
        examples = _examples(flow, node)
        try:
            body = getattr(importlib.import_module(module), function)
        except BaseException as e:  # a body that can't be read fails each of its examples
            if isinstance(e, KeyboardInterrupt):
                raise
            failed += [f"{flow}/{node}/{example['name']}" for example in examples]
            notes.append(f"{flow}/{node}: the body can't be read: {type(e).__name__}: {e}")
            continue
        for example in examples:
            name = f"{flow}/{node}/{example['name']}"
            want = codec.dumps(example["out"])
            try:
                output = body(codec.INPUT_FROM_JSON[(flow, node)](example["in"]))
                got = codec.dumps(None if output is None else codec.OUTPUT_TO_JSON[(flow, node)](output))
                why = None if got == want else f"it gave {got}, not {want}"
            except BaseException as e:
                if isinstance(e, KeyboardInterrupt):
                    raise
                why = f"{type(e).__name__}: {e}"
            if why is None:
                passed += 1
            else:
                failed.append(name)
                notes.append(f"{name}: {why}" if example.get("shown") else f"{name}: failed")
    return {"passed": passed, "of": passed + len(failed), "failed": failed, "contract": [], "notes": notes}


def end(result: dict, code: int) -> None:
    # A body may have printed a line it didn't end.
    print("\n" + json.dumps(result))
    sys.exit(code)


if __name__ == "__main__":
    if not BODIES:
        end({"error": f"{ONLY} is no node of this package that has examples"}, 2)
    whole = sys.argv[1:] != ["examples"]
    why = impossible() if whole else None
    if why is not None:
        end({"error": why}, 2)
    result = run()
    if whole and not result["failed"]:
        result["contract"], result["notes"] = contract()
    for note in result["notes"]:
        print(note, file=sys.stderr)
    end(result, 1 if result["failed"] or result["contract"] else 0)
