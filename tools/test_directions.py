"""Tests that the generator's rows are the determined directions of the binding vocabularies.

    .venv/bin/python -I -m unittest discover -s tools -p 'test_*.py'

examples/bindings/rows.json is what `flow directions` prints, and lake test holds it to the generator. This holds it to
the vocabularies flow-bind and each language's, flow-bind-py and its like, in chthonios-context. It needs PyYAML and that repository beside this one,
and is skipped without either.
"""
import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PACK = ROOT.parent / "chthonios-context"
ROWS = ROOT / "examples" / "bindings" / "rows.json"

# The core, then each language's vocabulary the pack has.
VOCABS = ["flow-bind"] + sorted(p.name for p in PACK.glob("flow-bind-*") if (p / "instances.yaml").exists())
# Folders under examples/emitted that hold a language's packages, and so aren't one of Python's.
LANGUAGES = ("js", "java", "rs")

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
        cls.terms = {t: spec for vocab in VOCABS for t, spec in directions(vocab).items()}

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

    def test_each_profiles_schema_lists_the_interfaces_its_languages_library_answers(self):
        self.assertEqual(sorted(self.rows["answered"]), sorted(VOCABS[1:]))
        for vocab, answered in self.rows["answered"].items():
            with self.subTest(vocab):
                shape = yaml.safe_load((PACK / vocab / "shape.yaml").read_text())
                listed = shape["Profile"]["properties"].get("provides", {}).get("properties", {})
                self.assertEqual(sorted(listed), sorted(answered))


if __name__ == "__main__":
    unittest.main()


@unittest.skipUnless(HAVE_YAML, "PyYAML isn't installed")
@unittest.skipUnless((PACK / "flow-bind-py").exists(), "chthonios-context, with flow-bind-py, isn't beside this repository")
class StoredBindingsTest(unittest.TestCase):
    """Each example binding, stored as resources and exported with the pack's own Directions, is the checked-in file. So
    the words in examples/bindings are the vocabulary's, and the exporter writes what `flow emit --binding` reads."""

    @classmethod
    def setUpClass(cls):
        import sys
        sys.path.insert(0, str(ROOT / "service"))
        from flow_service import resources
        cls.resources = resources
        cls.pack = {}
        for vocab in VOCABS:
            for d in yaml.safe_load_all((PACK / vocab / "instances.yaml").read_text()):
                if d and d["kind"] == "Direction":
                    cls.pack[vocab, d["metadata"]["name"].lower()] = d
        cls.files = sorted(p for p in (ROOT / "examples" / "bindings").glob("*.json") if p.name != "rows.json")

    def stored(self, path):
        file = json.loads(path.read_text())
        profile, binding = self.resources.binding_resources(file, "examples")
        # A direction of no vocabulary, which only an example has, comes from the file itself.
        own = {(d["metadata"]["namespace"], d["metadata"]["name"]): d for d in self.resources.direction_resources(file)
               if d["metadata"]["namespace"] not in VOCABS}
        return file, profile, binding, own

    def examples(self, file):
        return {(None, d["metadata"]["name"]): d for d in self.resources.examples_resources(file, "examples")}

    def test_there_is_a_binding_for_each_checked_in_package(self):
        self.assertEqual(sorted(p.stem for p in self.files), sorted(p.name for p in (ROOT / "examples" / "emitted").iterdir() if p.is_dir() and p.name not in LANGUAGES))

    def test_each_exports_to_its_file_with_the_vocabulary_s_words(self):
        for path in self.files:
            file, profile, binding, own = self.stored(path)
            with self.subTest(path.stem):
                self.assertEqual(self.resources.export_binding(binding, profile, {**self.pack, **own}, self.examples(file)), file)

    def test_only_shapes_has_a_direction_of_no_vocabulary(self):
        self.assertEqual({path.stem: sorted(self.stored(path)[3]) for path in self.files if self.stored(path)[3]},
                         {"shapes": [("flow-bind-example", "awkward-text")]})

    def test_each_stored_document_fits_the_pack_s_schema(self):
        try:
            import sys
            sys.path.insert(0, str(PACK / "tools"))
            import test_shape
            from jsonschema import Draft202012Validator
        except ImportError:
            self.skipTest("jsonschema isn't installed: run this with chthonios-context's .venv/bin/python")
        kinds, registry = test_shape.load_schemas()
        for path in self.files:
            file, profile, binding, own = self.stored(path)
            for doc in [profile, binding] + list(own.values()) + list(self.examples(file).values()):
                with self.subTest(f"{path.stem}: {doc['kind']}"):
                    errors = [e.message[:160] for e in Draft202012Validator(kinds[doc["apiVersion"], doc["kind"]], registry=registry).iter_errors(doc)]
                    self.assertEqual(errors, [])
