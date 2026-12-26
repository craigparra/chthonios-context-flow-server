import Emit.Js.Run
import Emit.Binding
/-!
`provided.js`: the provided interfaces a package's flows call.

A provided is what a caller gives to `run`: an object with a method for each interface. `standard()` is what `run`
uses without one: the runtime's answer for each interface the binding gives it, and no answer for the rest. A
contract becomes a check, which the tests hold each answer to.
-/
namespace Emit.Js
open Flow

/-- What the package answers an interface with, or none where the direction leaves it to whoever uses the package.
Each determined `provides` row has its JavaScript here. -/
def defaultOf (b : Binding) (interface : String) : Option Default :=
  let t := b.answers interface
  if t.mode != "determined" then none
  else if t.term == "flow-bind-js:later-instant" then (standardDefault interface).map (fun d => { d with fn := "zoneToInstantLater" })
  else standardDefault interface

/-- The provided interfaces the flows' emitted code calls, each once: the standard ones in their own order, then the
flows' own. Two that fall together get a method each. -/
def calledProvided (flows : List Flow) : Except String (List Provided) := do
  let mut found : List Provided := []
  for f in flows do
    for name in flowCalls f do
      match f.provided.find? (·.name == name) with
      | none => throw s!"flow {f.name}: no provided interface is called {name}"
      | some d =>
        if found.contains d then continue
        if found.any (·.name == d.name) then
          throw s!"the provided interface {d.name} has two signatures in the flows of one package, and a provided has one method for it"
        if let some x := found.find? (fun x => providedFn x.name == providedFn d.name) then
          throw s!"the provided interfaces {x.name} and {d.name} would both be the JavaScript method {providedFn d.name}"
        found := found ++ [d]
  let standard := standardProvided.filter found.contains
  pure (standard ++ found.filter (fun d => !standard.contains d))

/-- The JavaScript names of an interface's parameters, and of its result in a contract. -/
def providedParams (d : Provided) : List String × String :=
  let names := distinct (d.params.names.map (fun p => safe (lowerCamel p))) ["provided", "input", "output"]
  (names, (distinct ["out"] names).headD "out")

def providedHint (d : Provided) : String := camel (providedFn d.name)

/-- Names the types of every interface, so that the modules and the codec agree on them. -/
def nameProvided (ds : List Provided) : M Unit := do
  for d in ds do
    located s!"the provided interface {d.name}" (do
      for (p, t) in d.params.toList do
        nameTy (providedHint d ++ camel p) t
      nameTy (providedHint d ++ "Result") d.res)

/-- What holds an answer: the tests of `test/provided.test.js`. -/
def heldBy (d : Provided) : String :=
  "test/provided.test.js: its type" ++ (if d.ensures.isSome then ", its contract" else "")
    ++ (if d.name == "hash.sha256" then ", and digests Lean computes" else "")
    ++ (if d.name == "zone.to_instant" then ", and which instant a local time that comes twice gives" else "")

/-- The manifest's list: each interface the package calls, the direction that answers it, its default, and what
holds the default. -/
def providedManifest (b : Binding) (ds : List Provided) : Lean.Json :=
  .arr (ds.map (fun d =>
    let direction := ("direction", Lean.Json.str (b.answers d.name).term)
    match defaultOf b d.name with
    | some dflt => Lean.Json.mkObj [("interface", .str d.name), direction, ("default", .str dflt.uses), ("held", .str (heldBy d))]
    | none => Lean.Json.mkObj [("interface", .str d.name), direction, ("default", .null), ("held", .null)])).toArray

/-- The text of `provided.js`, without its header. -/
def providedModule (b : Binding) (ds : List Provided) : M String := do
  let mut methods : List (List String) := []
  let mut contracts : List String := []
  for d in ds do
    let (names, out) := providedParams d
    let params := ", ".intercalate names
    -- What the method takes and what it gives, for a reader and for a checker of types.
    let types ← do
      let taken ← (d.params.toList.zip names).mapM (fun ((_, t), name) => do pure (" * @param {" ++ (← jsType "$." "T." t) ++ "} " ++ name))
      pure (taken ++ [" * @returns {" ++ (← jsType "$." "T." d.res) ++ "}"])
    match defaultOf b d.name with
    | some dflt =>
      let cls ← if !dflt.classed then pure [] else match d.res.optOf?.getD d.res with
        | .record fs => do pure [s!"T.{← classOf (providedHint d ++ "Result") fs}"]
        | _ => pure []
      let cls ← if !dflt.rounding then pure cls else do
        let modes ← roundingCases.mapM (fun (c, ct) => do pure s!"{c}: T.{← caseClass c ct}")
        pure (["{ " ++ ", ".intercalate modes ++ " }"] ++ cls)
      methods := methods ++ [["/**", s!" * {commentText d.name}, by the runtime's own answer, made from {dflt.uses}: the binding's choice."] ++ types ++ [" */",
        s!"{providedFn d.name}({params}) " ++ "{", s!"  return $.{dflt.fn}({", ".intercalate (cls ++ names)});", "},"]]
    | none =>
      let told := b.answers d.name
      methods := methods ++ [["/**", s!" * {commentText d.name} has no default: there is no answer until the caller gives one.",
        s!" * {told.term}: {commentText told.comment}"] ++ types ++ [" */",
        s!"{providedFn d.name}({params}) " ++ "{", s!"  throw new $.NoAnswer({jsString d.name}, [{params}]);", "},"]]
    match d.ensures with
    | none => pure ()
    | some ens =>
      let bound := (d.params.names.zip names) ++ [("out", out)]
      let c ← compiled s!"the contract of the provided interface {d.name}" (providedHint d ++ "Record") bound.reverse
        (("out", d.res) :: d.params.toList.reverse) .bool ens
      contracts := contracts ++ [s!"// {commentText d.name}: {commentText d.ensuresText}",
        s!"[{jsString d.name}, ({", ".intercalate (names ++ [out])}) => {c}],"]
  pure ("\n".intercalate ([
    "// What answers the provided interfaces the flows call. A provided is an object with a method for each interface.",
    "// Each is a function of its arguments alone: the same arguments always give the same answer. One throws",
    "// `$.NoAnswer` where it has none, and the run rests there. A method answers at once: it is never async.",
    "import * as $ from \"./runtime.js\";", "import * as T from \"./types.js\";", "",
    "const STANDARD = Object.freeze({"] ++ indent (methods.map (fun m => "\n".intercalate m) |>.intersperse "" |>.flatMap (·.splitOn "\n")) ++ ["});", "",
    "/**", " * What `run` uses when it is given no other: the runtime's answer for each interface the binding gives it, and no",
    " * answer for the rest. Nothing is proved of an answer. The tests hold each to its interface's type and contract.",
    " * @returns {typeof STANDARD}", " */",
    "export function standard() {", "  return STANDARD;", "}", "",
    "/** The check of each interface that states a contract, by the interface's name: its arguments, then a result. */",
    "export const contracts = new Map(["] ++ indent contracts ++ ["]);"]) ++ "\n")

end Emit.Js
