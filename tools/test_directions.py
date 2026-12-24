"""Tests that the generator's rows are the determined directions of the binding vocabularies.

    .venv/bin/python -I -m unittest discover -s tools -p 'test_*.py'

examples/bindings/rows.json is what `flow directions` prints, and lake test holds it to the generator. This holds it to
the vocabularies flow-bind and flow-bind-py in chthonios-context. It needs PyYAML and that repository beside this one,
and is skipped without either.
"""
import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PACK = ROOT.parent / "chthonios-context"
ROWS = ROOT / "examples" / "bindings" / "rows.json"

try:
    import yaml
    HAVE_YAML = True
except ImportError:
    HAVE_YAML = False


def directions(vocab):
    docs = yaml.safe_load_all((PACK / vocab / "instances.yaml").read_text())
    return {f"{vocab}:{d['metadata']['name']}": d["spec"] for d in docs if d and d["kind"] == "Direction"}


@unittest.skipUnless(HAVE_YAML, "PyYAML isn't installed: python3 -m venv .venv && .venv/bin/pip install pyyaml")
@unittest.skipUnless((PACK / "flow-bind-py").exists(), "chthonios-context, with flow-bind-py, isn't beside this repository")
class DirectionsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = json.loads(ROWS.read_text())
        cls.terms = {**directions("flow-bind"), **directions("flow-bind-py")}

    def test_every_determined_direction_has_a_row_and_every_row_a_direction(self):
        determined = {t for t, spec in self.terms.items() if spec["flow-bind"]["mode"] == "determined"}
        self.assertEqual({r["term"] for r in self.rows["rows"]}, determined)
        self.assertEqual(len(self.rows["rows"]), len(determined), "a row is there twice")

    def test_each_row_has_its_directions_slot_and_interface(self):
        for r in self.rows["rows"]:
            group = self.terms[r["term"]]["flow-bind"]
            with self.subTest(r["term"]):
                self.assertEqual((r["slot"], r.get("interface")), (group["slot"], group.get("interface")))

    def test_supplied_has_the_vocabularys_own_words(self):
        """The generator writes them for an interface that a profile doesn't list and Python's library can't answer."""
        s = self.rows["supplied"]
        spec = self.terms[s["term"]]
        self.assertEqual((s["slot"], s["mode"], s["label"], s["comment"]),
                         (spec["flow-bind"]["slot"], spec["flow-bind"]["mode"], spec["rdfs"]["label"], spec["rdfs"]["comment"]))

    def test_the_profiles_schema_lists_the_interfaces_pythons_library_answers(self):
        shape = yaml.safe_load((PACK / "flow-bind-py" / "shape.yaml").read_text())
        self.assertEqual(sorted(shape["Profile"]["properties"]["provides"]["properties"]), sorted(self.rows["answered"]))


if __name__ == "__main__":
    unittest.main()
