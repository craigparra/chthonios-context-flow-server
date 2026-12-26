import Flow.Graph
import Flow.Typing
import Emit.Rs.Text
import Emit.Rs.Scalars
/-!
The names of a package's types.

The flow language's types are structures. Rust's are named. This table gives each record and each union one name, by
the name the flow declared for it, or else by the first place it is used. Two places with the same structure share a
type. An optional is `Option`, the empty record is `rt::Unit`, and the records of `entries` and `zip` are the
runtime's `Entry` and `Pair`.
-/
namespace Emit.Rs
open Flow

/-- The names `types.rs` can't give a type, because Rust's prelude or the module itself has them. -/
def reservedTypes : List String :=
  ["Option", "Some", "None", "Result", "Ok", "Err", "Vec", "String", "Box", "Self", "Clone", "Debug", "PartialEq", "Copy",
   "Send", "Sync", "Sized", "Drop", "Fn", "FnMut", "FnOnce", "Iterator", "Into", "From", "ToString", "ToOwned", "Eq", "Ord",
   "PartialOrd", "AsRef", "AsMut", "IntoIterator", "Extend", "Default", "TryFrom", "TryInto", "FromIterator", "Unpin",
   "DoubleEndedIterator", "ExactSizeIterator"]

structure Named where
  /-- Every name taken in `types.rs`. -/
  used : List String := reservedTypes
  records : List (Fields × String) := []
  unions : List (Fields × String) := []
  /-- The text of each type, in the order they were named. -/
  defs : List (List String) := []
  /-- How each type is read from JSON and written to it. -/
  wires : List (List String) := []
  /-- The scalar types the package holds, in the order they were met. -/
  scalars : List Scalar := []
  /-- Each type a rest can hold, with its Rust type and its variant of `Held`. -/
  held : List (Ty × String × String) := []

abbrev M := StateT Named (Except String)

def refuse (what : String) : M α :=
  throw s!"flow emit has no Rust for {what}, which the checker never lets through: a fault in the generator"

/-- Says where a refusal arose, unless it already says. -/
def located (place : String) (m : M α) : M α := fun s =>
  (m s).mapError (fun e => if (e.splitOn ": flow ").length > 1 then e else s!"{e}: {place}")

/-- A type's name nothing else has: the one wanted, or that with a number after it. -/
def fresh (wanted : String) : M String := do
  let nm ← get
  let pick := (([wanted] ++ (List.range 1000).map (fun i => s!"{wanted}{i + 2}")).find? (fun c => !nm.used.contains c)).getD wanted
  set { nm with used := pick :: nm.used }
  pure pick

/-- The Rust name of each field of a record: in snake_case, a reserved word as Rust takes it, and a name an earlier
field has with a number after it. -/
def rsFields (fs : Fields) : List (String × String) :=
  fs.names.zip ((distinctBy "_" (fs.names.map snake)).map ident)

def rsField (fs : Fields) (f : String) : String := ((rsFields fs).lookup f).getD (ident (snake f))

/-- The Rust name of each case of a union: in PascalCase, and a name an earlier case has with a number after it. -/
def rsCases (cs : Fields) : List (String × String) :=
  cs.names.zip ((distinctBy "" (cs.names.map camel)).map ident)

def rsCase (cs : Fields) (c : String) : String := ((rsCases cs).lookup c).getD (ident (camel c))

/-- What a record is in Rust when it isn't a struct of its own. -/
inductive Shape where
  | unit | entry (k v : Ty) | pair (a b : Ty) | named
  deriving DecidableEq

def shapeOf : Fields → Shape
  | .nil => .unit
  | .cons "key" k (.cons "value" v .nil) => .entry k v
  | .cons "first" a (.cons "second" b .nil) => .pair a b
  | _ => .named

mutual
/-- The Rust type for `t`, as every module of the package writes it. A record or union not yet named is named after
`hint`. -/
partial def tyName (hint : String) (t : Ty) : M String := do
  match t with
  | .bool => pure "bool"
  | .int => pure "rt::BigInt"
  | .text => pure "String"
  | .opaque => pure "rt::Json"
  | .scalar s => do
    modify (fun nm => if nm.scalars.contains s then nm else { nm with scalars := nm.scalars ++ [s] })
    pure (scalarType s)
  | .list et => do pure s!"Vec<{← tyName (hint ++ "Item") et}>"
  | .set et => do pure s!"rt::BTreeSet<{← tyName (hint ++ "Item") et}>"
  | .map k v => do pure s!"rt::BTreeMap<{← tyName (hint ++ "Key") k}, {← tyName (hint ++ "Value") v}>"
  | .record fs =>
    match shapeOf fs with
    | .unit => pure "rt::Unit"
    | .entry k v => do pure s!"rt::Entry<{← tyName (hint ++ "Key") k}, {← tyName (hint ++ "Value") v}>"
    | .pair a b => do pure s!"rt::Pair<{← tyName (hint ++ "First") a}, {← tyName (hint ++ "Second") b}>"
    | .named =>
      match (← get).records.lookup fs with
      | some name => pure s!"types::{name}"
      | none => do
        let name ← fresh (camel hint)
        modify (fun nm => { nm with records := nm.records ++ [(fs, name)] })
        let names := rsFields fs
        let lines ← fs.toList.mapM (fun (f, ft) => do
          pure s!"pub {(names.lookup f).getD f}: {← tyName (name ++ camel f) ft},")
        let writes := fs.toList.map (fun (f, _) => s!"({rsString f}, self.{(names.lookup f).getD f}.to_json()),")
        let reads := fs.toList.map (fun (f, _) => s!"{(names.lookup f).getD f}: rt::field_of(j, {rsString f})?,")
        modify (fun nm => { nm with
          defs := nm.defs ++ [["#[derive(Clone, Debug, PartialEq)]", s!"pub struct {name} " ++ "{"] ++ indent lines ++ ["}"]],
          wires := nm.wires ++ [[s!"impl Wire for types::{name} " ++ "{",
            "    fn to_json(&self) -> json::Value {", "        json::object(vec!["] ++ indent (indent (indent writes)) ++ ["        ])", "    }",
            s!"    fn from_json(j: &json::Value) -> Result<types::{name}, String> " ++ "{",
            "        rt::object_of(j)?;", s!"        Ok(types::{name} " ++ "{"] ++ indent (indent (indent reads)) ++ ["        })", "    }", "}"]] })
        pure s!"types::{name}"
  | .union cs =>
    match t.optOf? with
    | some inner => do pure s!"Option<{← tyName hint inner}>"
    | none =>
      if t == Ty.rounding then pure "rt::Rounding"
      else match (← get).unions.lookup cs with
      | some name => pure s!"types::{name}"
      | none => do
        if cs.toList.isEmpty then refuse "a union with no cases"
        let name ← fresh (camel hint)
        modify (fun nm => { nm with unions := nm.unions ++ [(cs, name)] })
        let names := rsCases cs
        let variant := fun (c : String) => (names.lookup c).getD c
        let lines ← cs.toList.mapM (fun (c, ct) => do
          if ct == Ty.unit then pure s!"{variant c},"
          else pure s!"{variant c}({← tyName (camel c ++ "Value") ct}),")
        let all := ", ".intercalate cs.names
        let writes := cs.toList.map (fun (c, ct) =>
          if ct == Ty.unit then s!"types::{name}::{variant c} => json::object(vec![(\"tag\", json::Value::str({rsString c}))]),"
          else s!"types::{name}::{variant c}(value) => json::object(vec![(\"tag\", json::Value::str({rsString c})), (\"value\", value.to_json())]),")
        let reads := cs.toList.map (fun (c, ct) =>
          if ct == Ty.unit then s!"{rsString c} => Ok(types::{name}::{variant c}),"
          else s!"{rsString c} => Ok(types::{name}::{variant c}(rt::payload_of(j, {rsString c})?)),")
        modify (fun nm => { nm with
          defs := nm.defs ++ [["#[derive(Clone, Debug, PartialEq)]", s!"pub enum {name} " ++ "{"] ++ indent lines ++ ["}"]],
          wires := nm.wires ++ [[s!"impl Wire for types::{name} " ++ "{",
            "    fn to_json(&self) -> json::Value {", "        match self {"] ++ indent (indent (indent writes)) ++ ["        }", "    }",
            s!"    fn from_json(j: &json::Value) -> Result<types::{name}, String> " ++ "{",
            s!"        match rt::tag_of(j, {rsString all})? " ++ "{"] ++ indent (indent (indent reads))
            ++ [s!"            other => Err(format!(\"unknown case " ++ "{}" ++ s!": expected one of " ++ "{}" ++ s!"\", other, {rsString all})),", "        }", "    }", "}"]] })
        pure s!"types::{name}"
end

/-- A value of a union's case, from the Rust for what it carries. -/
def caseOf (hint : String) (cs : Fields) (c : String) (payload : Option String) : M String := do
  let t := Ty.union cs
  match t.optOf? with
  | some inner =>
    match payload with
    | some p => if c == "some" then pure s!"Some({p})" else pure s!"Option::<{← tyName hint inner}>::None"
    | none => pure s!"Option::<{← tyName hint inner}>::None"
  | none =>
    let name ← tyName hint t
    match cs.find? c, payload with
    | some ct, some p => if ct == Ty.unit then pure s!"{name}::{rsCase cs c}" else pure s!"{name}::{rsCase cs c}({p})"
    | _, _ => pure s!"{name}::{rsCase cs c}"

/-- The pattern that matches a union's case, binding what it carries to `var` by reference. A case that carries
nothing binds nothing. -/
def casePattern (hint : String) (cs : Fields) (c : String) (var : String) : M String := do
  let t := Ty.union cs
  match t.optOf? with
  | some _ => pure (if c == "some" then s!"Some({var})" else "None")
  | none =>
    let name ← tyName hint t
    match cs.find? c with
    | some ct => if ct == Ty.unit then pure s!"{name}::{rsCase cs c}" else pure s!"{name}::{rsCase cs c}({var})"
    | none => pure s!"{name}::{rsCase cs c}"

/-- What a type is called where nothing names it. -/
partial def heldBase : Ty → String
  | .bool => "Bool" | .int => "Int" | .text => "Text" | .opaque => "Json"
  | .scalar s => s.name
  | .list et => "ListOf" ++ heldBase et
  | .set et => "SetOf" ++ heldBase et
  | .map k v => "MapOf" ++ heldBase k ++ "To" ++ heldBase v
  | .record fs => if fs == .nil then "Unit" else "Record"
  | .union cs => match (Ty.union cs).optOf? with
    | some inner => "Optional" ++ heldBase inner
    | none => "Union"

/-- The variant of `Held` for a type a rest can carry. -/
def heldOf (hint : String) (t : Ty) : M String := do
  match (← get).held.find? (·.1 == t) with
  | some (_, _, v) => pure v
  | none =>
    let rust ← tyName hint t
    let wanted := match rust.splitOn "types::" with
      | ["", name] => name
      | _ => heldBase t
    let taken := (← get).held.map (·.2.2)
    let pick := (([wanted] ++ (List.range 1000).map (fun i => s!"{wanted}{i + 2}")).find? (fun c => !taken.contains c)).getD wanted
    modify (fun nm => { nm with held := nm.held ++ [(t, rust, pick)] })
    pure pick

def inputHint (n : Node) : String := camel n.name ++ "Input"
def outputHint (n : Node) : String := camel n.name ++ "Output"

/-- Names every type the flows declare, then every node's input and output, in the file's order. -/
def nameAll (flows : List Flow) : M Unit := do
  for f in flows do
    for (name, t) in f.types do
      let _ ← located s!"flow {f.name}, the type {name}" (tyName name t)
    for n in f.nodes do
      let _ ← located s!"flow {f.name}, node {n.name}" (tyName (inputHint n) n.inTy)
      if !n.out.toList.isEmpty then
        let _ ← located s!"flow {f.name}, node {n.name}" (tyName (outputHint n) (.union n.outW))

def Named.build (flows : List Flow) : Except String Named := (·.2) <$> (nameAll flows).run {}

/-- The names `types.rs` gives, in the order they were named. -/
def Named.typeNames (nm : Named) : List String :=
  nm.defs.filterMap (fun d => ((d.getD 1 "").splitOn " ")[2]?)

end Emit.Rs
