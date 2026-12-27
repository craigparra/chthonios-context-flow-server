import Emit.Vocabulary
import Emit.Py.Text
/-! Python as the binding's reader needs it: the directions of `flow-bind-py`, and Python's rule for a package's name. -/
namespace Emit.Py

/-- The interfaces Python's library answers. -/
def libraryAnswers : List String :=
  ["compress.deflate", "compress.inflate", "float.add", "float.div", "float.mul", "float.of_decimal", "float.sqrt",
   "float.sub", "float.to_decimal", "hash.sha256", "regex.matches", "regex.replace", "zone.to_instant", "zone.to_local"]

/-- What an interface takes when a profile doesn't list it. -/
def standardAnswer (interface : String) : Term :=
  if interface == "zone.to_instant" then determined "flow-bind-py:earlier-instant" "provides" (some interface)
  else if libraryAnswers.contains interface then determined "flow-bind-py:standard-library" "provides"
  else suppliedTerm

def isPackageName (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isLower || c.isDigit || c == '_') && !(s.toList.head?.map Char.isDigit).getD true
    && !pyKeywords.contains s

def standard : Standard :=
  { naming := determined "flow-bind-py:pep-8" "naming", layout := determined "flow-bind-py:src-layout" "layout",
    tests := determined "flow-bind-py:unittest" "tests" }

def vocabulary : Vocabulary :=
  { language := "flow-bind-py:python-3-12", group := "flow-bind-py", word := "python",
    rows := [
      ⟨"flow-bind-py:argparse", "command", none⟩,
      ⟨"flow-bind-py:ast-mutation", "mutation", none⟩,
      ⟨"flow-bind-py:earlier-instant", "provides", some "zone.to_instant"⟩,
      ⟨"flow-bind-py:fastapi", "api", none⟩,
      ⟨"flow-bind-py:later-instant", "provides", some "zone.to_instant"⟩,
      ⟨"flow-bind-py:pep-8", "naming", none⟩,
      ⟨"flow-bind-py:python-3-12", "language", none⟩,
      ⟨"flow-bind-py:src-layout", "layout", none⟩,
      ⟨"flow-bind-py:standard-library", "provides", none⟩,
      ⟨"flow-bind-py:unittest", "tests", none⟩],
    libraryAnswers, standardAnswer, standard := some standard,
    refusesAnswer := fun i t =>
      if t.term != "flow-bind-py:standard-library" then none
      else if i == "zone.to_instant" then
        some s!"{t.term} doesn't say which instant a local time that comes twice gives. Use flow-bind-py:earlier-instant or flow-bind-py:later-instant"
      else if !libraryAnswers.contains i then
        some s!"Python's library has no answer for it, so {t.term} can't be its direction. Use flow-bind:supplied"
      else none,
    refusesPackage := fun p =>
      if !isPackageName p then some s!"{p} can't be a Python package. Use small letters, digits and _, starting with a letter"
      else if stdlibModules.contains p then
        some s!"{p} is a module of Python's own library, which a package of that name would hide. Name another with package"
      else none,
    packageFor := snake,
    testing := { image := "python:3.12-slim", tests := ["python", "-I", "-B", "-m", "unittest", "discover", "-s", "tests"],
                 examples := ["python", "-I", "-B", "tests/examples.py"],
                 mutation := [("flow-bind-py:ast-mutation", ["python", "-I", "-B", "tests/mutation.py"])], fixtures := "tests/fixtures" } }

end Emit.Py
