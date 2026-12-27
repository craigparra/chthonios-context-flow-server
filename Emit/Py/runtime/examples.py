"""Runs each judged body on its examples: for this input, exactly this output.

The last line it prints is {"passed", "of", "failed"}, for a judge. It exits 0 when every example passes. What a hidden
example asks for is never printed.
"""
import importlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from __PACKAGE__ import codec  # noqa: E402

# A judged node, by its flow and its name, to its body's module and function.
BODIES = {
__BODIES__
}
FIXTURES = Path(__file__).parent / "fixtures" / "examples"


def run() -> dict:
    passed, failed, notes = 0, [], []
    for (flow, node), (module, function) in BODIES.items():
        examples = codec.loads((FIXTURES / flow / f"{node}.json").read_text(encoding="utf-8"))["examples"]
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
    for note in notes:
        print(note, file=sys.stderr)
    return {"passed": passed, "of": passed + len(failed), "failed": failed}


if __name__ == "__main__":
    result = run()
    print(json.dumps(result))
    sys.exit(0 if not result["failed"] else 1)
