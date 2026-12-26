import Flow.Graph
import Flow.Typing
import Emit.Java.Text
import Emit.Java.Scalars
/-!
The names of a package's types.

The flow language's types are structures. Java's are named. This table gives each record, each case and each union
one name, by the name the flow declared for it, or else by the first place it is used. Two places with the same
structure share a class. A record is a Java record. A case is a record that holds what the case carries. A union of
several cases is a sealed interface that its cases implement, and a union of one case is that case. An optional is
an `Optional`.
-/
namespace Emit.Java
open Flow

/-- A class of the package: what it is, with what its file needs. -/
inductive Def where
  /-- A record: each field's name in the flow, its Java name, and the Java type of its component. -/
  | record (name : String) (fields : Fields) (components : List (String × String × String))
  /-- A case: its name in the flow, what it carries, and the Java type of that when it carries anything. -/
  | case (name : String) (tag : String) (carries : Ty) (component : Option String)
  /-- A union of several cases: the classes of its cases. -/
  | union (name : String) (cases : Fields) (classes : List String)

def Def.name : Def → String
  | .record n _ _ | .case n _ _ _ | .union n _ _ => n

structure Named where
  /-- Every name taken in the package. -/
  used : List String := javaTypes
  /-- The scalar types the package holds, in the order they were met. -/
  scalars : List Scalar := []
  records : List (Fields × String) := []
  /-- A case and what it carries, to its class. -/
  cases : List ((String × Ty) × String) := []
  /-- A union of more than one case, to its interface. -/
  unions : List (Fields × String) := []
  /-- Each class, an inner one before the one that holds it. -/
  defs : List Def := []
  /-- A flow's name, to its class. -/
  flows : List (String × String) := []
  /-- A flow's name, to the segment its bodies' package ends in. -/
  segments : List (String × String) := []
  /-- A flow's name and a node's, to the class of the node's body. -/
  bodies : List ((String × String) × String) := []

abbrev M := StateT Named (Except String)

def refuse (what : String) : M α :=
  throw s!"flow emit has no Java for {what}, which the checker never lets through: a fault in the generator"

/-- A name nothing else has: the one wanted, or that with a number after it. -/
def fresh (wanted : String) : M String := do
  let nm ← get
  -- Two classes are two files, and some disks hold `Echo.java` and `echo.java` as one.
  let pick := (([wanted] ++ (List.range 1000).map (fun i => s!"{wanted}{i + 2}")).find?
    (fun c => !nm.used.any (·.toLower == c.toLower))).getD wanted
  set { nm with used := pick :: nm.used }
  pure pick

/-- What a record's component may not be called: a method every Java object has already. -/
def objectMethods : List String :=
  ["hashCode", "toString", "getClass", "notify", "notifyAll", "wait", "clone", "finalize", "equals", "tag"]

/-- The Java name of each field of a record, in Java's case. A word Java keeps gets `_` after it, and a name another
field already has gets a number. -/
def javaFields (fs : Fields) : List (String × String) :=
  fs.names.zip (apart (fs.names.map (fun f =>
    let m := safe (memberCase f)
    if objectMethods.contains m then m ++ "_" else m)))

def javaField (fs : Fields) (f : String) : String := ((javaFields fs).lookup f).getD (safe (memberCase f))

/-- Says where a refusal arose, unless it already says. -/
def located (place : String) (m : M α) : M α := fun s =>
  (m s).mapError (fun e => if (e.splitOn ": flow ").length > 1 then e else s!"{e}: {place}")

/-- The Java type of a record's component, given the type that can stand as a type's argument: a `Boolean` is a
`boolean` there, and a float is a `double` or a `float`. -/
def componentOf (t : Ty) (boxed : String) : String :=
  match t with
  | .bool => "boolean"
  | .scalar s => ((scalarRow? s).map (·.component)).getD boxed
  | _ => boxed

mutual
/-- The Java type for `t`, as it can stand anywhere a type can. A record, case or union not yet named is named after
`hint`. -/
partial def tyName (hint : String) (t : Ty) : M String := do
  match t with
  | .bool => pure "Boolean"
  | .int => pure "BigInteger"
  | .text => pure "String"
  | .list et => do pure s!"List<{← tyName (hint ++ "Item") et}>"
  | .record fs =>
    match (← get).records.lookup fs with
    | some name => pure name
    | none => do
      let name ← fresh (classCase hint)
      modify (fun nm => { nm with records := nm.records ++ [(fs, name)] })
      let names := javaFields fs
      let components ← fs.toList.mapM (fun (f, ft) => do
        pure (f, (names.lookup f).getD f, componentOf ft (← tyName (name ++ classCase f) ft)))
      modify (fun nm => { nm with defs := nm.defs ++ [.record name fs components] })
      pure name
  | .union cs =>
    match t.optOf? with
    | some inner => do pure s!"Optional<{← tyName hint inner}>"
    | none =>
      match (← get).unions.lookup cs with
      | some name => pure name
      | none => do
        if cs.toList.isEmpty then refuse "a union with no cases"
        let names ← cs.toList.mapM (fun (c, ct) => caseClass c ct)
        match names with
        | [one] => pure one
        | _ => do
          let name ← fresh (classCase hint)
          modify (fun nm => { nm with unions := nm.unions ++ [(cs, name)], defs := nm.defs ++ [.union name cs names] })
          pure name
  | .scalar s =>
    match scalarRow? s with
    | some row => do
      modify (fun nm => if nm.scalars.contains s then nm else { nm with scalars := nm.scalars ++ [s] })
      pure row.type
    | none => throw s!"flow emit has no Java for the type {s.name} yet"
  | .opaque => pure "Json"
  | .map k v => do pure s!"Map<{← tyName (hint ++ "Key") k}, {← tyName (hint ++ "Value") v}>"
  | .set et => do pure s!"Set<{← tyName (hint ++ "Item") et}>"
/-- The class of a case that carries `ct`. -/
partial def caseClass (c : String) (ct : Ty) : M String := do
  match (← get).cases.lookup (c, ct) with
  | some name => pure name
  | none => do
    let name ← fresh (classCase c)
    modify (fun nm => { nm with cases := nm.cases ++ [((c, ct), name)] })
    let component ← if ct == Ty.unit then pure none else do pure (some (componentOf ct (← tyName (name ++ "Value") ct)))
    modify (fun nm => { nm with defs := nm.defs ++ [.case name c ct component] })
    pure name
end

/-- The class of a record type, named after `hint` when it is new. -/
def classOf (hint : String) (fs : Fields) : M String := tyName hint (.record fs)

/-- The Java type of a record's component, or of what a case carries. -/
def componentType (hint : String) (t : Ty) : M String := do pure (componentOf t (← tyName hint t))

def inputHint (n : Node) : String := classCase n.name ++ "Input"
def outputHint (n : Node) : String := classCase n.name ++ "Output"

/-- What every flow's class has already, which a node's method may not be called. -/
def classMembers : List String :=
  ["run", "runs", "bodies", "input", "output", "state", "provided", "supplied", "edges", "rest", "next", "results", "it", "out",
   "matched", "answer", "lacking", "ended", "budget"]

private def capitalized (s : String) : String := s.capitalize

/-- The methods of a flow's class: one for each node, and those that follow its edges. No two share a name, whatever
the nodes and edges are called. -/
structure FlowNames where
  node : List (String × String)
  edgesOf : List (String × String)
  ensures : List (String × String)
  at_ : List (String × String)
  bind : List (String × String)
  each : List (String × String)

def flowNames (f : Flow) : FlowNames :=
  let nodes := f.nodes.map (·.name)
  let edges := f.edges.map (·.name)
  let fns := apart (nodes.map (fun n => safe (memberCase n))) (classMembers ++ objectMethods)
  let rest := apart ((fns.map (fun n => "edgesOf" ++ capitalized n)) ++ (fns.map (fun n => "ensures" ++ capitalized n))
    ++ (fns.map (fun n => "at" ++ capitalized n)) ++ (edges.map (fun e => "bind" ++ classCase e))
    ++ (edges.map (fun e => "each" ++ classCase e))) (classMembers ++ objectMethods ++ fns)
  let k := nodes.length
  { node := nodes.zip fns, edgesOf := nodes.zip rest, ensures := nodes.zip (rest.drop k), at_ := nodes.zip (rest.drop (2 * k)),
    bind := edges.zip (rest.drop (3 * k)), each := edges.zip (rest.drop (3 * k + edges.length)) }

def nodeFn (f : Flow) (n : Node) : String := (((flowNames f).node.lookup n.name)).getD (memberCase n.name)
def edgesFn (f : Flow) (n : Node) : String := (((flowNames f).edgesOf.lookup n.name)).getD ("edgesOf" ++ classCase n.name)
def ensuresFn (f : Flow) (n : Node) : String := (((flowNames f).ensures.lookup n.name)).getD ("ensures" ++ classCase n.name)
def atFn (f : Flow) (n : Node) : String := (((flowNames f).at_.lookup n.name)).getD ("at" ++ classCase n.name)
def bindFn (f : Flow) (e : Edge) : String := (((flowNames f).bind.lookup e.name)).getD ("bind" ++ classCase e.name)
def eachFn (f : Flow) (e : Edge) : String := (((flowNames f).each.lookup e.name)).getD ("each" ++ classCase e.name)

/-- A flow's class. -/
def flowClass (nm : Named) (f : Flow) : String := (nm.flows.lookup f.name).getD (classCase f.name)

/-- Names each flow's class, then every type the flows declare, then every node's input and output, in the file's
order. -/
def nameAll (flows : List Flow) : M Unit := do
  for f in flows do
    -- A flow named as a class of Java's or of the runtime's, such as `json`, is `JsonFlow`.
    let wanted := classCase f.name
    let cls ← fresh (if (← get).used.any (·.toLower == wanted.toLower) then wanted ++ "Flow" else wanted)
    modify (fun nm => { nm with flows := nm.flows ++ [(f.name, cls)] })
  modify (fun nm => { nm with segments := (flows.map (·.name)).zip (apart (flows.map (fun f => segmentCase f.name))) })
  for f in flows do
    for n in f.nodes do
      if n.kind == .effect || n.kind == .relation then
        let cls ← fresh ((nodeFn f n).capitalize ++ "Body")
        modify (fun nm => { nm with bodies := nm.bodies ++ [((f.name, n.name), cls)] })
  for f in flows do
    for (name, t) in f.types do
      let _ ← located s!"flow {f.name}, the type {name}" (tyName name t)
    for n in f.nodes do
      let _ ← located s!"flow {f.name}, node {n.name}" (tyName (inputHint n) n.inTy)
      if !n.out.toList.isEmpty then
        let _ ← located s!"flow {f.name}, node {n.name}" (tyName (outputHint n) (.union n.outW))

/-- The segment a flow's bodies' package ends in. -/
def flowSegment (nm : Named) (f : Flow) : String := (nm.segments.lookup f.name).getD (segmentCase f.name)

/-- The class of a node's body. -/
def bodyClass (nm : Named) (f : Flow) (n : Node) : String := (nm.bodies.lookup (f.name, n.name)).getD ((nodeFn f n).capitalize ++ "Body")

def Named.build (flows : List Flow) : Except String Named := (·.2) <$> (nameAll flows).run {}

/-- Every class of the package's types. -/
def Named.typeNames (nm : Named) : List String := nm.defs.map (·.name)

/-- The interfaces a case's class implements: each union it is a case of, and the runtime's `Case`. -/
def Named.unionsOf (nm : Named) (cls : String) : List String :=
  nm.defs.filterMap (fun d => match d with
    | .union name _ classes => if classes.contains cls then some name else none
    | _ => none)

/-- The text of a class's file, after its package and imports. -/
def Named.classText (nm : Named) (d : Def) : List String :=
  match d with
  | .record name _ components =>
    [s!"/** A record of the flow language: {if components.isEmpty then "it has no fields" else ", ".intercalate (components.map (fun (f, _, _) => docText f))}. */",
     s!"public record {name}({", ".intercalate (components.map (fun (_, j, t) => s!"{t} {j}"))}) " ++ "{}"]
  | .case name tag _ component =>
    let unions := nm.unionsOf name
    [s!"/** The case {docText tag}{if component.isSome then ", with what it carries" else ", which carries nothing"}. */",
     s!"public record {name}({(component.map (fun t => s!"{t} value")).getD ""}) implements {", ".intercalate (unions ++ ["Case"])} " ++ "{",
     "    @Override", "    public String tag() {", s!"        return {javaString tag};", "    }", "}"]
  | .union name cases classes =>
    [s!"/** One of the cases {", ".intercalate (cases.names.map docText)}. */",
     s!"public sealed interface {name} extends Case permits {", ".intercalate classes} " ++ "{}"]

end Emit.Java
