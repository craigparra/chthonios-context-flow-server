import Flow.Graph
import Flow.Typing
import Emit.Js.Text
/-!
The names of a package's types.

The flow language's types are structures. A JavaScript value needs a class to say which record or which case it is.
This table gives each record and each case one class, named by the name the flow declared for it, or else by the
first place it is used. Two places with the same structure share a class.
-/
namespace Emit.Js
open Flow

structure Named where
  /-- Every name taken among the classes, and every name they may not take. -/
  used : List String := ["Ended", "HandedOff", "NoEdge", "Waiting", "Unanswered", "UnansweredCall", "ContractBroken",
    "NoAnswer", "Refused", "Some", "Num", "Json", "Decimal", "PlainDate", "PlainTime", "Instant", "Duration"] ++ globalNames
  /-- The scalar types the package holds, in the order they were met. -/
  scalars : List Scalar := []
  records : List (Fields × String) := []
  /-- A case and what it carries, to its class. -/
  cases : List ((String × Ty) × String) := []
  /-- The text of each class, in the order they were named. -/
  classes : List (List String) := []

abbrev M := StateT Named (Except String)

def refuse (what : String) : M α :=
  throw s!"flow emit has no JavaScript for {what}, which the checker never lets through: a fault in the generator"

/-- A name nothing else has: the one wanted, or that with a number after it. -/
def fresh (wanted : String) : M String := do
  let nm ← get
  let base := safe wanted
  let pick := (([base] ++ (List.range 1000).map (fun i => s!"{base}{i + 2}")).find? (fun c => !nm.used.contains c)).getD base
  set { nm with used := pick :: nm.used }
  pure pick

/-- The JavaScript name of each field of a record: in camel case. A name that would change what the object is gains
`_`, and a name another field already has gains a number. -/
def jsFields (fs : Fields) : List (String × String) :=
  fs.names.zip (distinct (fs.names.map (fun f =>
    let c := lowerCamel f
    if memberNames.contains c || c.startsWith "__" then c ++ "_" else c)))

def jsField (fs : Fields) (f : String) : String := ((jsFields fs).lookup f).getD (lowerCamel f)

/-- Says where a refusal arose, unless it already says. -/
def located (place : String) (m : M α) : M α := fun s =>
  (m s).mapError (fun e => if (e.splitOn ": flow ").length > 1 then e else s!"{e}: {place}")

/-- Whether a value of the type can be `null`, so that `null` alone would lose which optional is empty. -/
def nullable (t : Ty) : Bool := t.optOf?.isSome

mutual
/-- Names every record and case in `t`. One not yet named is named after `hint`. -/
partial def nameTy (hint : String) (t : Ty) : M Unit := do
  match t with
  | .bool | .int | .text | .opaque => pure ()
  | .list et | .set et => nameTy (hint ++ "Item") et
  | .map k v => do
    nameTy (hint ++ "Key") k
    nameTy (hint ++ "Value") v
  | .record fs => do let _ ← classOf hint fs
  | .union cs =>
    match t.optOf? with
    | some inner => nameTy hint inner
    | none => do
      if cs.toList.isEmpty then refuse "a union with no cases"
      for (c, ct) in cs.toList do
        let _ ← caseClass c ct
  | .scalar s => modify (fun nm => if nm.scalars.contains s then nm else { nm with scalars := nm.scalars ++ [s] })
/-- The class of a record type, named after `hint` when it is new. -/
partial def classOf (hint : String) (fs : Fields) : M String := do
  match (← get).records.lookup fs with
  | some name => pure name
  | none => do
    let name ← fresh (camel hint)
    modify (fun nm => { nm with records := nm.records ++ [(fs, name)] })
    for (f, ft) in fs.toList do
      nameTy (name ++ camel f) ft
    let sets := (fs.toList.zip (jsFields fs)).map (fun ((_, ft), (_, js)) =>
      if ft.optOf?.isSome then s!"this.{js} = fields.{js} ?? null;" else s!"this.{js} = fields.{js};")
    let told := ", ".intercalate ((jsFields fs).map (·.2))
    let doc := if fs.toList.isEmpty then "/** A record with no fields. */" else s!"/** A record: {told}. */"
    modify (fun nm => { nm with classes := nm.classes ++ [[doc, s!"export class {name} " ++ "{"]
      ++ indent ([if fs.toList.isEmpty then "constructor() {" else "constructor(fields) {"] ++ indent (sets ++ ["Object.freeze(this);"]) ++ ["}"]) ++ ["}"]] })
    pure name
/-- The class of a case that carries `ct`. -/
partial def caseClass (c : String) (ct : Ty) : M String := do
  match (← get).cases.lookup (c, ct) with
  | some name => pure name
  | none => do
    let name ← fresh (camel c)
    modify (fun nm => { nm with cases := nm.cases ++ [((c, ct), name)] })
    if ct != Ty.unit then nameTy (name ++ "Value") ct
    let body := if ct == Ty.unit then ["constructor() {", "  Object.freeze(this);", "}"]
      else ["constructor(value) {", "  this.value = value;", "  Object.freeze(this);", "}"]
    let doc := if ct == Ty.unit then s!"/** The case {commentText c}, which carries nothing. */"
      else s!"/** The case {commentText c}: what it carries is its value. */"
    modify (fun nm => { nm with classes := nm.classes ++ [[doc, s!"export class {name} " ++ "{"] ++ indent body ++ ["}"]] })
    pure name
end

def inputHint (n : Node) : String := camel n.name ++ "Input"
def outputHint (n : Node) : String := camel n.name ++ "Output"

/-- The JavaScript function of each node of a flow: its name in camel case, each one its own. -/
def nodeFns (f : Flow) : List (String × String) :=
  f.nodes.map (·.name) |>.zip (distinct (f.nodes.map (fun n => safe (lowerCamel n.name))) ["flow", "run", "standard", "codec"])

def nodeFn (f : Flow) (n : Node) : String := ((nodeFns f).lookup n.name).getD (safe (lowerCamel n.name))

/-- Names every type the flows declare, then every node's input and output, in the file's order. -/
def nameAll (flows : List Flow) : M Unit := do
  for f in flows do
    for (name, t) in f.types do
      located s!"flow {f.name}, the type {name}" (nameTy name t)
    for n in f.nodes do
      located s!"flow {f.name}, node {n.name}" (nameTy (inputHint n) n.inTy)
      if !n.out.toList.isEmpty then
        located s!"flow {f.name}, node {n.name}" (nameTy (outputHint n) (.union n.outW))

def Named.build (flows : List Flow) : Except String Named := (·.2) <$> (nameAll flows).run {}

/-- Every class `types.js` gives. -/
def Named.typeNames (nm : Named) : List String := nm.records.map (·.2) ++ nm.cases.map (·.2)

/-- The text of `types.js`, without its header. -/
def Named.typesModule (nm : Named) : String :=
  let lead := "// The classes of the package's records and cases. Each makes a frozen object. A whole number is a bigint, a list\n"
    ++ "// an Array, an optional the value or null, and every other type is told in runtime.js.\n"
  if nm.classes.isEmpty then lead ++ "\nexport {};\n"
  else lead ++ "\n" ++ "\n\n".intercalate (nm.classes.map (fun c => "\n".intercalate c)) ++ "\n"

end Emit.Js
