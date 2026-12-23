"""Records what the real program answers for the flows the checker tests use, in data/checks.json. Run it where the
program `flow` is on the path, from service/:  python tests/record.py"""
import json
import sys
from pathlib import Path

sys.path[:0] = [str(Path(__file__).parent), str(Path(__file__).parents[1])]
from fake_client import ENSURES, RECORDED, echo, echo_proofs, example, recorded_key, stored  # noqa: E402
from flow_service.lean import Lean  # noqa: E402
from flow_service.resources import export  # noqa: E402

WRONG = {"name": "a-wrong-one", "flow": "echo-words", "obligation": "ensures:fade", "lean": "sorry"}


def cases():
    """Each file of flows a test has checked, with the proofs that go with it."""
    docs = stored(example())
    no_item = [d for d in docs if (d["kind"], d["metadata"]["name"]) != ("Flow", "check-item")]
    no_failure = [d for d in docs if not d["metadata"]["name"].startswith("corpus-check-listing-failed-")]
    corpus = [export(docs, ["check-item"]), export(docs, ["corpus-check"]), export(no_item, ["corpus-check"]),
              export(no_failure, ["corpus-check"])]
    words, text = export(stored(echo()), ["echo-words"]), export(stored(echo()), ["echo-text"])
    proofs = [p for p in echo_proofs() if p["flow"] == "echo-words"]
    splits = [p for p in echo_proofs() if p["flow"] == "echo-text"]
    change = lambda flows, to: json.loads(json.dumps(flows).replace(ENSURES, to))  # noqa: E731
    changed, stale = change(words, ENSURES + " + 1"), change(words, "length(e.lines) < 50")
    assert changed != words and stale != words, "the echo's ensures isn't what the tests change"
    # echo-text runs echo-words, so it is checked again whenever echo-words changes.
    return [(f, []) for f in corpus] + [(words, proofs), (words, []), (words, proofs[1:]), (words, [WRONG] + proofs[1:]),
                                        (changed, proofs), (stale, proofs), (text, splits), (text, []),
                                        (change(text, ENSURES + " + 1"), splits), (change(text, "length(e.lines) < 50"), splits)]


def record():
    return {recorded_key(flows, proofs): Lean().check(flows, proofs) for flows, proofs in cases()}


if __name__ == "__main__":
    RECORDED.parent.mkdir(exist_ok=True)
    RECORDED.write_text(json.dumps(record(), indent=1, ensure_ascii=False, sort_keys=True) + "\n")
