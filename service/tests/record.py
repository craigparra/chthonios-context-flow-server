"""Records what the real program answers for the flows the checker tests use, in data/checks.json. Run it where the
program `flow` is on the path, from service/:  python tests/record.py"""
import json
import sys
from pathlib import Path

sys.path[:0] = [str(Path(__file__).parent), str(Path(__file__).parents[1])]
from fake_client import RECORDED, example, stored  # noqa: E402
from flow_service.checker import digest  # noqa: E402
from flow_service.lean import Lean  # noqa: E402
from flow_service.resources import export  # noqa: E402


def cases():
    docs = stored(example())
    no_item = [d for d in docs if (d["kind"], d["metadata"]["name"]) != ("Flow", "check-item")]
    no_failure = [d for d in docs if not d["metadata"]["name"].startswith("corpus-check-listing-failed-")]
    return [export(docs, ["check-item"]), export(docs, ["corpus-check"]), export(no_item, ["corpus-check"]),
            export(no_failure, ["corpus-check"])]


def record():
    return {digest(flows): Lean().check(flows) for flows in cases()}


if __name__ == "__main__":
    RECORDED.parent.mkdir(exist_ok=True)
    RECORDED.write_text(json.dumps(record(), indent=1, ensure_ascii=False, sort_keys=True) + "\n")
