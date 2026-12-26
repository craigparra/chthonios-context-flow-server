"""Tests that a language's generator keeps to its own folder under Emit/.

    .venv/bin/python -I -m unittest discover -s tools -p 'test_*.py'

A module directly in Emit/ is neutral: every language builds on it, so it imports no language's module. Two register
the languages, Vocabularies.lean and Languages.lean, and they alone may. A language's modules import no other
language's, and name nothing of another's. This reads only the Lean modules' text, and nothing of the flow language.
"""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EMIT = ROOT / "Emit"
REGISTERS = {"Vocabularies.lean", "Languages.lean"}
IMPORT = re.compile(r"^import\s+(\S+)", re.M)


def imports(path):
    return IMPORT.findall(path.read_text())


def language_of(module):
    """The folder under Emit/ a module is in, or None for a neutral one: Emit.Py.Ops is of Py."""
    parts = module.split(".")
    return parts[1] if len(parts) > 2 and parts[0] == "Emit" else None


class SeamTest(unittest.TestCase):
    def test_python_has_its_own_folder(self):
        for name in ("Vocabulary.lean", "Package.lean"):
            self.assertTrue((EMIT / "Py" / name).exists(), f"Emit/Py/{name}")

    def test_a_neutral_module_imports_no_language_s(self):
        for path in sorted(EMIT.glob("*.lean")):
            if path.name in REGISTERS:
                continue
            with self.subTest(path.name):
                self.assertEqual([m for m in imports(path) if language_of(m)], [])

    def test_a_language_s_module_imports_no_other_language_s(self):
        for path in sorted(EMIT.glob("*/**/*.lean")) + sorted(EMIT.glob("*/*.lean")):
            own = path.relative_to(EMIT).parts[0]
            with self.subTest(str(path.relative_to(EMIT))):
                self.assertEqual([m for m in imports(path) if language_of(m) not in (None, own)], [])

    def test_a_language_s_module_names_nothing_of_another_language_s(self):
        """A module reaches every language's vocabulary through Emit.Binding, with no import of its own to show it."""
        folders = sorted(p.name for p in EMIT.iterdir() if p.is_dir())
        for path in sorted(EMIT.glob("*/*.lean")):
            own = path.relative_to(EMIT).parts[0]
            others = "|".join(f for f in folders + ["Js", "Java", "Rs"] if f != own)
            with self.subTest(str(path.relative_to(EMIT))):
                self.assertEqual(re.findall(rf"(?<![\w.])(?:Emit\.)?(?:{others})\.[A-Za-z_]\w*", path.read_text()), [])

    def test_every_module_under_emit_is_in_a_folder_or_neutral(self):
        """Emit.lean, the library's root, imports each neutral module and each register, so nothing is left unbuilt."""
        root = set(imports(ROOT / "Emit.lean"))
        for path in sorted(EMIT.glob("*.lean")):
            with self.subTest(path.name):
                self.assertIn(f"Emit.{path.stem}", root)

    def test_only_the_registers_name_a_language_in_a_neutral_module(self):
        """A neutral module that writes `Py.` reaches a language without importing it by name."""
        for path in sorted(EMIT.glob("*.lean")):
            if path.name in REGISTERS:
                continue
            with self.subTest(path.name):
                self.assertIsNone(re.search(r"\b(Py|Js|Java|Rs)\.[a-zA-Z]", path.read_text()))


if __name__ == "__main__":
    unittest.main()
