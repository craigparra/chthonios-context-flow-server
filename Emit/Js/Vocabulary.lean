import Emit.Vocabulary
import Emit.Js.Text
/-! JavaScript as the binding's reader needs it: the directions of `flow-bind-js`, and its rule for a package's name. -/
namespace Emit.Js

/-- The interfaces the package's own runtime answers. -/
def libraryAnswers : List String :=
  ["compress.deflate", "compress.inflate", "float.add", "float.div", "float.mul", "float.of_decimal", "float.sqrt",
   "float.sub", "float.to_decimal", "hash.sha256", "regex.matches", "regex.replace", "zone.to_instant", "zone.to_local"]

/-- What an interface takes when a profile doesn't list it. -/
def standardAnswer (interface : String) : Term :=
  if interface == "zone.to_instant" then determined "flow-bind-js:earlier-instant" "provides" (some interface)
  else if libraryAnswers.contains interface then determined "flow-bind-js:runtime" "provides"
  else suppliedTerm

/-- An npm name without a scope: small letters, digits, `-`, `.` and `_`, starting with a letter. -/
def isPackageName (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isLower || c.isDigit || c == '-' || c == '.' || c == '_')
    && (s.toList.head?.map Char.isLower).getD false && !jsKeywords.contains s

def standard : Standard :=
  { naming := determined "flow-bind-js:camel-case" "naming", layout := determined "flow-bind-js:package-exports" "layout",
    tests := determined "flow-bind-js:node-test" "tests" }

def vocabulary : Vocabulary :=
  { language := "flow-bind-js:node-22", group := "flow-bind-js", word := "javascript",
    rows := [
      ⟨"flow-bind-js:acorn-mutation", "mutation", none⟩,
      ⟨"flow-bind-js:camel-case", "naming", none⟩,
      ⟨"flow-bind-js:earlier-instant", "provides", some "zone.to_instant"⟩,
      ⟨"flow-bind-js:express", "api", none⟩,
      ⟨"flow-bind-js:hono", "api", none⟩,
      ⟨"flow-bind-js:later-instant", "provides", some "zone.to_instant"⟩,
      ⟨"flow-bind-js:node-22", "language", none⟩,
      ⟨"flow-bind-js:node-test", "tests", none⟩,
      ⟨"flow-bind-js:package-exports", "layout", none⟩,
      ⟨"flow-bind-js:parse-args", "command", none⟩,
      ⟨"flow-bind-js:runtime", "provides", none⟩],
    libraryAnswers, standardAnswer, standard := some standard,
    refusesAnswer := fun i t =>
      if t.term != "flow-bind-js:runtime" then none
      else if i == "zone.to_instant" then
        some s!"{t.term} doesn't say which instant a local time that comes twice gives. Use flow-bind-js:earlier-instant or flow-bind-js:later-instant"
      else if !libraryAnswers.contains i then
        some s!"the package's runtime has no answer for it, so {t.term} can't be its direction. Use flow-bind:supplied"
      else none,
    refusesPackage := fun p =>
      if !isPackageName p then
        some s!"{p} can't be a JavaScript package. Use small letters, digits, -, . and _, starting with a letter, and no word JavaScript reserves"
      else if nodeModules.contains p then
        some s!"{p} is a module of Node's own, which would hide a package of that name. Name another with package"
      else none,
    packageFor := kebab,
    testing := { image := "node:22.24.0-slim", install := ["npm", "install", "--no-audit", "--no-fund", "--no-package-lock", "--loglevel=error"],
                 tests := ["node", "--test"], examples := ["node", "scripts/examples.js"],
                 mutation := [("flow-bind-js:acorn-mutation", ["node", "scripts/mutation.js"])], fixtures := "test/fixtures" } }

end Emit.Js
