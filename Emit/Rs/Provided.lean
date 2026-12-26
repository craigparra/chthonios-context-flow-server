import Emit.Rs.Run
import Emit.Binding
/-!
`provided.rs`: the provided interfaces a package's flows call.

`Provided` is a trait with a method for each interface, which a caller implements. An interface a direction answers
has the library's answer as its method's default, and a caller may still write its own. An interface that is supplied
has no default: whoever implements the trait writes it. A contract becomes a check, which the tests hold each
default to.
-/
namespace Emit.Rs
open Flow

/-- A default for a provided interface: the lines of its method's body, which names the parameters as the interface
does, the crates it needs, and what it is made from. -/
structure Default where
  source : List String
  crates : List String := []
  uses : String

/-- The provided interfaces the flows' emitted code calls, each once: the standard ones in their own order, then the
flows' own. Two that would share a method are refused by name. -/
def calledProvided (flows : List Flow) : Except String (List Provided) := do
  let mut found : List Provided := []
  for f in flows do
    for name in flowCalls f do
      match f.provided.find? (·.name == name) with
      | none => throw s!"flow {f.name}: no provided interface is called {name}"
      | some d =>
        if found.contains d then continue
        match found.find? (fun x => providedFn x.name == providedFn d.name) with
        | some x =>
          if x.name == d.name then
            throw s!"the provided interface {d.name} has two signatures in the flows of one package, and Provided has one method for it"
          else throw s!"the provided interfaces {x.name} and {d.name} would both be the Rust method {providedFn d.name}"
        | none => found := found ++ [d]
  let standard := standardProvided.filter found.contains
  pure (standard ++ found.filter (fun d => !standard.contains d))

/-- The Rust names of an interface's parameters. -/
def providedParams (d : Provided) : List String :=
  (distinctBy "_" (d.params.names.map snake) ["self", "cx", "out"]).map ident

def providedHint (d : Provided) : String := camel d.name

/-- The Rust types of an interface's parameters, and of its result. -/
def providedTypes (d : Provided) : M (List String × String) := located s!"the provided interface {d.name}" (do
  let ps ← d.params.toList.mapM (fun (p, t) => tyName (providedHint d ++ camel p) t)
  pure (ps, ← tyName (providedHint d ++ "Result") d.res))

/-- Names the types of every interface, so that the modules and the codec agree on them. -/
def nameProvided (ds : List Provided) : M Unit := do
  for d in ds do
    let _ ← providedTypes d

/-- What holds a default: the tests of `tests/provided.rs`. -/
def heldBy (d : Provided) : String :=
  "tests/provided.rs: its type" ++ (if d.ensures.isSome then ", its contract" else "")
    ++ (if d.name == "hash.sha256" then ", and digests Lean computes" else "")
    ++ (if d.name == "zone.to_instant" then ", and which instant a local time that comes twice gives" else "")

/-- The manifest's list: each interface the package calls, the direction that answers it, its default, and what
holds the default. -/
def providedManifest (b : Binding) (defaultOf : String → Option Default) (ds : List Provided) : Lean.Json :=
  .arr (ds.map (fun d =>
    let direction := ("direction", Lean.Json.str (b.answers d.name).term)
    match defaultOf d.name with
    | some dflt => Lean.Json.mkObj [("interface", .str d.name), direction, ("default", .str dflt.uses), ("held", .str (heldBy d))]
    | none => Lean.Json.mkObj [("interface", .str d.name), direction, ("default", .null), ("held", .null)])).toArray

def contractFn (d : Provided) : String := s!"keeps_{snake d.name}"

/-- The signature of an interface's method. -/
def providedSig (d : Provided) : M String := do
  let (types, resT) ← providedTypes d
  let params := (providedParams d).zip types |>.map (fun (n, t) => s!", {n}: &{t}")
  pure s!"fn {providedFn d.name}(&self{String.join params}) -> Option<{resT}>"

/-- The text of `provided.rs`, without its header. -/
def providedModule (b : Binding) (defaultOf : String → Option Default) (ds : List Provided) : M String := do
  let mut methods : List (List String) := []
  let mut contracts : List (List String) := []
  for d in ds do
    let sig ← providedSig d
    match defaultOf d.name with
    | some dflt =>
      let (_, resT) ← providedTypes d
      let inner := if resT.startsWith "Option<" then ((resT.drop 7).dropRight 1).toString else resT
      let told := b.answers d.name
      methods := methods ++ [[s!"/// {docText d.name}, by {docText dflt.uses}: the binding's choice, {docText told.term}. `None` is no answer.",
        sig ++ " {"] ++ indent (dflt.source.map (·.replace "RESULT" inner)) ++ ["}"]]
    | none =>
      let told := b.answers d.name
      methods := methods ++ [[s!"/// {docText d.name} has no default: whoever implements the trait answers it. `None` is no answer.",
        s!"/// {docText told.term}: {docText told.comment}", sig ++ ";"]]
    match d.ensures with
    | none => pure ()
    | some ens =>
      let (types, resT) ← providedTypes d
      let names := (providedParams d).map (fun n => "v_" ++ (n.replace "r#" ""))
      let bound : List (String × Code) := (d.params.names.zip names).map (fun (p, n) => (p, ({ expr := n, kind := .ref } : Code)))
      let outCode : Code := { expr := "v_out", kind := .ref }
      let scope : Scope := {
        names := ("out", outCode) :: bound.reverse,
        hint := providedHint d ++ "Record",
        used := rsKeywords ++ ["cx", "v_out"] ++ names }
      let (c, _) ← located s!"the contract of the provided interface {d.name}"
        ((compile (("out", d.res) :: d.params.toList.reverse) .bool ens).run scope)
      let params := (names.zip types).map (fun (n, t) => s!"{n}: &{t}, ")
      contracts := contracts ++ [function s!"Whether a result keeps the contract of {d.name}: {d.ensuresText}"
        s!"pub fn {contractFn d}({String.join params}v_out: &{resT}, cx: &Context) -> Result<bool, NoAnswer>"
        (c.stmts ++ [s!"Ok({c.owned .bool})"])]
  let answered := ds.all (fun d => (defaultOf d.name).isSome)
  let between := fun (blocks : List (List String)) => "\n\n".intercalate (blocks.map (fun b => "\n".intercalate (indent b)))
  let trait_ := ["/// What answers the provided interfaces the flows call. Each is a function of its arguments alone: the same",
    "/// arguments always give the same answer. One gives `None` where it has no answer, and the run rests there.",
    "pub trait Provided {"] ++ (if methods.isEmpty then [] else [between methods]) ++ ["}"]
  let standard := if answered then [["/// The library's own answer for every interface. Nothing is proved of one. The tests hold each to its contract.",
    "pub struct Standard;", "", "impl Provided for Standard {}"]] else []
  let head := ["//! The provided interfaces the flows call, and what answers them.",
    "#![allow(unused_variables, unused_mut, unused_parens, unused_imports, unused_assignments, dead_code, non_snake_case)]", "",
    "use crate::rest::{Context, Held, NoAnswer};", "use crate::{ops, rt, types};"]
  pure ("\n\n".intercalate (([head, trait_] ++ standard ++ contracts).map (fun b => "\n".intercalate b)) ++ "\n")

end Emit.Rs
