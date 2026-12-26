import Emit.Java.Run
import Emit.Binding
/-!
The provided interfaces a package's flows call, as three classes.

`Provided` is what a caller gives to `run`: a plain Java interface, with a method for each. `Standard` is what `run`
uses without one: the binding's default for each interface that has one, and no answer for the rest. `Contracts`
holds each interface's contract as a check, which the tests hold each default to.
-/
namespace Emit.Java
open Flow

/-- What the package answers an interface with, or none where the direction leaves it to whoever uses the package.
Each determined `provides` row has its Java here. -/
def defaultOf (b : Binding) (interface : String) : Option Default :=
  let t := b.answers interface
  if t.mode != "determined" then none
  else if t.term == "flow-bind-java:later-instant" then some (zoneInstantDefault true)
  else if t.term == "flow-bind-java:earlier-instant" then some (zoneInstantDefault false)
  else standardDefault interface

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
          else throw s!"the provided interfaces {x.name} and {d.name} would both be the Java method {providedFn d.name}"
        | none => found := found ++ [d]
  let standard := standardProvided.filter found.contains
  pure (standard ++ found.filter (fun d => !standard.contains d))

/-- The Java names of an interface's parameters, and of its result in a contract. -/
def providedParams (d : Provided) : List String × String :=
  let names := apart (d.params.names.map (fun p => safe (memberCase p))) ["provided"]
  (names, (apart ["out"] names).headD "out")

def providedHint (d : Provided) : String := classCase (providedFn d.name)

/-- The Java types of an interface's parameters, and of its result, each as a method takes and gives it. -/
def providedTypes (d : Provided) : M (List String × String) := located s!"the provided interface {d.name}" (do
  let ps ← d.params.toList.mapM (fun (p, t) => componentType (providedHint d ++ classCase p) t)
  pure (ps, ← componentType (providedHint d ++ "Result") d.res))

/-- Names the types of every interface, so that the classes and the codec agree on them. -/
def nameProvided (ds : List Provided) : M Unit := do
  for d in ds do
    let _ ← providedTypes d

/-- What holds a default: the tests of `ProvidedTest`. -/
def heldBy (d : Provided) : String :=
  "ProvidedTest: its type" ++ (if d.ensures.isSome then ", its contract" else "")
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

def contractFn (d : Provided) : String := "keeps" ++ (providedFn d.name).capitalize

/-- The three classes, each after its package and imports, and what `Standard` imports beside what its text names. -/
structure ProvidedText where
  provided : List String
  standard : List String
  standardImports : List String
  contracts : List String

def providedClasses (b : Binding) (ds : List Provided) : M ProvidedText := do
  let mut stubs : List (List String) := []
  let mut methods : List (List String) := []
  let mut contracts : List (List String) := []
  let mut imports : List String := []
  for d in ds do
    let (names, out) := providedParams d
    let (types, resT) ← providedTypes d
    let params := ", ".intercalate ((names.zip types).map (fun (n, t) => s!"{t} {n}"))
    let sig := s!"{resT} {providedFn d.name}({params})"
    stubs := stubs ++ [[s!"/** {docText d.name}{if d.ensuresText.isEmpty then "" else ". It promises: " ++ docText d.ensuresText}. */", sig ++ ";"]]
    match defaultOf b d.name with
    | some dflt =>
      let cls ← match d.res.optOf? with
        | some inner => tyName (providedHint d ++ "Result") inner
        | none => pure resT
      imports := imports ++ dflt.imports
      methods := methods ++ [[s!"/** {docText d.name}, by the JDK's {dflt.uses}: the binding's choice. */", "@Override", s!"public {sig} " ++ "{"]
        ++ indent (dflt.source.map (·.replace "RESULT" cls)) ++ ["}"]]
    | none =>
      let told := b.answers d.name
      methods := methods ++ [["/**", s!" * {docText d.name} has no default: there is no answer until the caller supplies one.", " *",
        s!" * {told.term}: {docProse told.comment}", " */", "@Override", s!"public {sig} " ++ "{",
        s!"    throw new NoAnswer({", ".intercalate ([javaString d.name] ++ names)});", "}"]]
    match d.ensures with
    | none => pure ()
    | some ens =>
      let bound := (d.params.names.zip names) ++ [("out", out)]
      let scope : Scope := {
        names := bound.reverse, hint := providedHint d ++ "Record",
        used := javaKeywords ++ classMembers ++ bound.map (·.2) }
      let (c, _) ← located s!"the contract of the provided interface {d.name}"
        ((compile (("out", d.res) :: d.params.toList.reverse) .bool ens).run scope)
      contracts := contracts ++ [[s!"/** Whether a result keeps the contract of {docText d.name}: {docText d.ensuresText} */",
        s!"public static boolean {contractFn d}({if params.isEmpty then "" else params ++ ", "}{resT} {out}) " ++ "{"]
        ++ indent (c.stmts ++ [s!"return {c.expr};"]) ++ ["}"]]
  let between := fun (blocks : List (List String)) => (blocks.map indent).intersperse [""] |>.flatten
  pure {
    provided := ["/**", " * What answers the provided interfaces the flows call. Each is a function of its arguments alone: the same",
        " * arguments always give the same answer. One throws NoAnswer where it has none, and the run rests there.", " */",
        "public interface Provided {"] ++ between stubs ++ ["}"],
    standard := ["/**", " * What `run` uses when it is given no other: the binding's choice for each interface the JDK's own library can",
        " * answer, and no answer for the rest. Nothing is proved of a default. The tests hold each to its interface's type",
        " * and contract. To answer one another way, extend this class or implement Provided.", " */",
        "public class Standard implements Provided {"] ++ between methods ++ ["}"],
    standardImports := imports,
    contracts := ["/** The contract of each provided interface that states one, as a check. */", "public final class Contracts {",
        "    private Contracts() {}"] ++ (contracts.flatMap (fun c => [""] ++ indent c)) ++ ["}"] }

end Emit.Java
