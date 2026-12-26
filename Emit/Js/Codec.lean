import Emit.Js.Expr
/-!
`codec.js`: each type of the package's boundary, as the runtime's reader and writer of it.

A type is built from the runtime's own: `$.recordOf`, `$.unionOf`, `$.listOf` and the rest. Each record and union is
built once and named, so two places of one structure share one.
-/
namespace Emit.Js
open Flow

/-- The codec of a scalar type: a name of `runtime.js`. -/
def scalarCodec (_s : Scalar) : Option String := none

structure Codecs where
  /-- A type, to the name it was built under. -/
  built : List (Ty × String) := []
  lines : List String := []

abbrev K := StateT Codecs M

/-- The JavaScript that gives the codec of `t`. -/
partial def codecOf (t : Ty) : K String := do
  match t with
  | .bool => pure "$.boolCodec"
  | .int => pure "$.intCodec"
  | .text => pure "$.textCodec"
  | .opaque => pure "$.jsonCodec"
  | .scalar s =>
    match scalarCodec s with
    | some name => pure s!"$.{name}"
    | none => (refuse s!"the scalar type {s.name}" : M String)
  | _ =>
    match (← get).built.lookup t with
    | some name => pure name
    | none => do
      let text ← match t with
        | .list et => do pure s!"$.listOf({← codecOf et})"
        | .set et => do pure s!"$.setOf({← codecOf et})"
        | .map k v => do pure s!"$.mapOf({← codecOf k}, {← codecOf v}, {if k.textKey then "true" else "false"})"
        | .record fs => do
          let cls ← (classOf "Record" fs : M String)
          let parts ← (fs.toList.zip (jsFields fs)).mapM (fun ((f, ft), (_, js)) => do
            pure s!"[{jsString f}, {jsString js}, {← codecOf ft}]")
          pure s!"$.recordOf(T.{cls}, [{", ".intercalate parts}])"
        | .union cs =>
          match t.optOf? with
          | some inner => do pure s!"$.{if nullable inner then "someOf" else "optionalOf"}({← codecOf inner})"
          | none => do
            let parts ← cs.toList.mapM (fun (c, ct) => do
              let cls ← (caseClass c ct : M String)
              let held ← if ct == Ty.unit then pure "null" else codecOf ct
              pure s!"[{jsString c}, T.{cls}, {held}]")
            pure s!"$.unionOf([{", ".intercalate parts}])"
        | _ => pure "$.jsonCodec"
      let name := s!"t{(← get).built.length + 1}"
      modify (fun k => { k with built := k.built ++ [(t, name)], lines := k.lines ++ [s!"const {name} = {text};"] })
      pure name

def table (name doc : String) (rows : List String) : List String :=
  [s!"/** {doc} */", s!"export const {name} = new Map(["] ++ indent rows ++ ["]);"]

/-- The text of `codec.js`, without its header. -/
def codecModule (flows : List Flow) (ds : List Provided) : M String := do
  let (tables, k) ← (do
    let mut inputs : List String := []
    let mut outputs : List String := []
    let mut endings : List String := []
    for f in flows do
      for n in f.nodes do
        let key := jsString s!"{f.name}/{n.name}"
        inputs := inputs ++ [s!"[{key}, {← codecOf n.inTy}],"]
        if !n.out.toList.isEmpty then
          outputs := outputs ++ [s!"[{key}, {← codecOf (.union n.outW)}],"]
          for (c, ct) in n.out.toList do
            if n.ends.contains c && ct != Ty.unit then
              endings := endings ++ [s!"[{jsString s!"{f.name}/{n.name}/{c}"}, {← codecOf ct}],"]
    let mut provided : List String := []
    for d in ds do
      let params ← d.params.toList.mapM (fun (p, pt) => do pure s!"[{jsString p}, {← codecOf pt}]")
      provided := provided ++ [s!"[{jsString d.name}, " ++ "{ " ++ s!"method: {jsString (providedFn d.name)}, params: [{", ".intercalate params}], result: {← codecOf d.res}" ++ " }],"]
    let mut scalars : List String := []
    for s in (← getThe Named).scalars do
      scalars := scalars ++ [s!"[{jsString s.name}, {← codecOf (.scalar s)}],"]
    pure (table "inputs" "The input of each node, by `<flow>/<node>`." inputs
      ++ [""] ++ table "outputs" "The output of each node that has one, by `<flow>/<node>`." outputs
      ++ [""] ++ table "endings" "What each case that ends a run carries, by `<flow>/<node>/<case>`. A case that carries nothing isn't here." endings
      ++ [""] ++ table "provided" "Each provided interface the flows call: its method, its parameters and its result." provided
      ++ [""] ++ table "scalars" "Each scalar type the package holds, by its name in the flow language." scalars) : K _).run {}
  pure ("\n".intercalate (["// JSON, to and from the package's values. Each type has `read`, which takes JSON as `$.parseJson` gives it and",
    "// throws `$.Refused` for what isn't of the type, `write`, which gives JSON for `$.writeJson`, and `is`.",
    "import * as $ from \"./runtime.js\";", "import * as T from \"./types.js\";", ""] ++ k.lines ++ (if k.lines.isEmpty then [] else [""]) ++ tables) ++ "\n")

end Emit.Js
