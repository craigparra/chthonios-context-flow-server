import Emit.Rs.Provided
import Emit.Rs.Runtime
/-!
The modules a package's types give rise to: `types.rs`, which holds them, `codec.rs`, which reads each from JSON and
writes it as the flow language does, `rest.rs`, which says how a run rests and holds what a rest carries, and
`supplied.rs`, which is what answers for the effect and relation nodes.
-/
namespace Emit.Rs
open Flow

def allowed : String :=
  "#![allow(unused_variables, unused_mut, unused_parens, unused_imports, unused_assignments, dead_code, non_snake_case)]"

/-- The text of `types.rs`, without its header. -/
def Named.typesModule (nm : Named) : String :=
  let head := ["//! The types of the package's flows. A record is a struct, a union is an enum, and an optional is an `Option`.",
    allowed, "", "use crate::{rt, types};"]
  "\n\n".intercalate ((head :: nm.defs).map (fun b => "\n".intercalate b)) ++ "\n"

/-- The text of `codec.rs`, without its header. -/
def Named.codecModule (nm : Named) : String :=
  let head := ["//! How each type of the package is read from JSON and written to it, as the flow language does.",
    allowed, "", "use crate::rt::Wire;", "use crate::{json, rt, types};", "",
    "/// A value from JSON text.", "pub fn from_text<T: Wire>(text: &str) -> Result<T, String> {",
    "    T::from_json(&json::parse(text)?)", "}", "",
    "/// A value as compact JSON text, an object's names in order.", "pub fn to_text<T: Wire>(value: &T) -> String {",
    "    value.to_json().text()", "}"]
  "\n\n".intercalate ((head :: nm.wires).map (fun b => "\n".intercalate b)) ++ "\n"

/-- The text of `rest.rs`, without its header. `standard` is whether every provided interface has an answer. -/
def Named.restModule (nm : Named) (standard : Bool) : String :=
  let variants := nm.held.map (fun (_, rust, v) => s!"{v}({rust}),")
  let arms := nm.held.map (fun (_, _, v) => s!"            Held::{v}(value) => value.to_json(),")
  let head := ["//! How a run rests, what a rest holds, and what a run is given.", allowed, "",
    "use crate::provided::Provided;", "use crate::rt::Wire;", "use crate::supplied::{Bodies, Supplied};", "use crate::{json, rt, types};"]
    ++ (if standard then ["use crate::provided::Standard;"] else [])
  let held := ["/// A value a rest holds: a variant for each type one can be of.", "#[derive(Clone, Debug, PartialEq)]", "pub enum Held {"]
    ++ indent variants ++ ["}"]
  let whole := if standard then ["", "impl Context<'static> {",
    "    /// The library's own answer for each provided interface, and the body files.",
    "    pub fn standard() -> Context<'static> {", "        Context { provided: &Standard, supplied: &Bodies }", "    }", "}"] else []
  "\n".intercalate head ++ "\n\n" ++ "\n".intercalate held ++ "\n\n"
    ++ restSource.replace "HELD_ARMS" ("\n".intercalate arms) ++ "\n".intercalate whole ++ (if whole.isEmpty then "" else "\n")

/-- The text of `supplied.rs`, without its header: a method for each effect or relation node. `bodyOf` gives the
path of a node's body function, where it has a body file. -/
def suppliedModule (flows : List Flow) (bodyFn : Flow → Node → Option String) : M String := do
  let mut methods : List (List String) := []
  for f in flows do
    for n in f.nodes.filter isSupplied do
      let inT ← tyName (inputHint n) n.inTy
      let outT ← tyName (outputHint n) (.union n.outW)
      let kind := if n.kind == .relation then "relation" else "effect"
      let body := match bodyFn f n with
        | some path => s!"{path}(input)"
        | none => "Ok(None)"
      methods := methods ++ [[s!"/// The {kind} node {docText n.name} of {docText f.name}. `Ok(None)` is no answer, and the run rests there.",
        "/// A failure stops the run: the body file gives one until its body is written.",
        s!"fn {suppliedMethod flows f n}(&self, input: &{inT}) -> Result<Option<{outT}>, Fault> " ++ "{", s!"    {body}", "}"]]
  let between := "\n\n".intercalate (methods.map (fun b => "\n".intercalate (indent b)))
  let head := ["//! What answers for the effect and relation nodes, whose bodies the graph doesn't give.", allowed, "",
    "use crate::rest::Fault;", "use crate::{rt, types};"]
  let trait_ := ["/// A method for each effect or relation node. Each one's default is the node's body file. A caller that answers",
    "/// another way implements the trait and writes the method.", "pub trait Supplied {"] ++ (if methods.isEmpty then [] else [between]) ++ ["}"]
  let bodies := ["/// What the body files answer.", "pub struct Bodies;", "", "impl Supplied for Bodies {}"]
  pure ("\n\n".intercalate ([head, trait_, bodies].map (fun b => "\n".intercalate b)) ++ "\n")

end Emit.Rs
