"""Tests that the corpus check stored in the corpus praxis is the flow this repository's example checks.

    .venv/bin/python -I -m unittest discover -s tools -p 'test_*.py'

It needs PyYAML and the repository chthonios-context-praxes beside this one, and is skipped without either.
"""
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
from flow_resources import export, read_file  # noqa: E402

FLOWS = ROOT.parent / "chthonios-context-praxes" / "corpus" / "flows.yaml"

try:
    import yaml  # noqa: F401
    HAVE_YAML = True
except ImportError:
    HAVE_YAML = False


def by_name(flows):
    return {f["name"]: {**f, "nodes": sorted(f["nodes"], key=lambda n: n["name"]),
                        "edges": sorted(f["edges"], key=lambda e: e["name"])} for f in flows["flows"]}


@unittest.skipUnless(HAVE_YAML, "PyYAML isn't installed: python3 -m venv .venv && .venv/bin/pip install pyyaml")
@unittest.skipUnless(FLOWS.parent.exists(), "chthonios-context-praxes isn't beside this repository")
class CorpusFlowsTest(unittest.TestCase):
    def test_the_stored_flows_are_the_example(self):
        self.assertTrue(FLOWS.exists(), f"{FLOWS} doesn't exist")
        stored = by_name(export(read_file(FLOWS)))
        example = by_name(json.loads((ROOT / "examples" / "corpus-check.json").read_text()))
        self.assertEqual(sorted(stored), sorted(example))
        for name in example:
            with self.subTest(name):
                self.assertEqual(stored[name], example[name])

    def test_every_resource_carries_the_praxis_label(self):
        for doc in read_file(FLOWS):
            with self.subTest(doc["metadata"]["name"]):
                self.assertEqual((doc["metadata"].get("labels") or {}).get("praxis"), "corpus")

    def test_each_node_with_existing_code_says_what_implements_it(self):
        said = {(d["spec"]["subject"]["name"], d["spec"]["object"]["kind"], d["spec"]["object"]["name"])
                for d in read_file(FLOWS)
                if d["kind"] == "Statement" and d["spec"]["predicate"]["name"] == "implementedBy"}
        self.assertEqual(said, {
            ("check-corpus", "AgentRoute", "check-corpus"), ("check-claim", "AgentRoute", "check-claim"),
            ("check-unit", "AgentRoute", "check-unit"), ("summarise-check", "AgentRoute", "summarise-check"),
            ("check-completion", "RuleSet", "check-completion")})


if __name__ == "__main__":
    unittest.main()
