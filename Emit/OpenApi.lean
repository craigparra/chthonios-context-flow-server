import Emit.Command
/-!
A flow as an API: what a binding's API is checked against, and its OpenAPI description.

The description is written here, from the same types the library is, and is the authority: the application serves this
document and never one its framework derives. A schema says the JSON form the codec reads and writes, and is never
stricter than the codec: where a scalar's test is more than JSON Schema says plainly, the schema names its `format`
and the codec decides.
-/
namespace Emit

open Flow
open Lean (Json)

/-- An operation of an API, checked against the flows. -/
structure ApiOp where
  fronted : Fronted
  /-- Its route's function in the language's API module, which is its `operationId`. -/
  function : String
  /-- Its path: `/` and the flow's name. -/
  path : String
  /-- With a content field: the input's other fields that a query parameter can carry. -/
  query : List (String × Ty)

structure Api where
  title : String
  ops : List ApiOp

/-- The names a language has given the flows' types, which the description's schemas take: a record's, a case's by
what it carries, and a union's. A language gives its own, so a schema is named as its type is in the code. -/
structure TypeNames where
  records : List (Fields × String)
  cases : List ((String × Ty) × String)
  unions : List (Fields × String)

/-- A type without its optional. -/
def unOpt (t : Ty) : Ty := t.optOf?.getD t

/-- Whether a query parameter can carry a value of the type: its JSON is a string, a `Bool` or a jsWhole number. -/
def fitsQuery (t : Ty) : Bool :=
  match unOpt t with
  | .bool | .int | .text => true
  | .scalar s => s != .float32 && s != .float64
  | _ => false

/-- The binding's API, or why it can't be. Each operation is held to its flow, as a command's is. `functionsFor`
gives each flow's name the function its language has for its route, in the same order. -/
def checkApi (functionsFor : List String → List String) (b : Binding) (flows emitted : List Flow) : Except String (Option Api) := do
  match b.interfaces.find? (·.kind == "api") with
  | none => pure none
  | some i =>
    let what := s!"the binding: the API {i.name}"
    let wanted := (i.operations.toArray.qsort (fun x y => x.flow.toLower < y.flow.toLower)).toList
    let functions := functionsFor (wanted.map (·.flow.toLower))
    let mut ops : List ApiOp := []
    for (o, function) in wanted.zip functions do
      let fronted ← checkOperation what o flows emitted
      let f := fronted.flow
      let others : List (String × Ty) := match fronted.start.inTy with
        | .record fs => fs.toList.filter (fun (g, _) => some g != o.content)
        | _ => []
      if let some content := o.content then
        if let some (g, _) := others.find? (fun (_, t) => !fitsQuery t && t.optOf?.isNone) then
          throw (s!"{what}: content is {content}, and a request of plain text can't give the field {g} of {f.name}, which is needed "
            ++ "and fits no query parameter. Leave content out: the operation takes JSON")
      ops := ops ++ [{ fronted, function, path := "/" ++ f.name,
                       query := if o.content.isSome then others.filter (fun (_, t) => fitsQuery t) else [] }]
    pure (some { title := i.name, ops })

private def jsObj (kvs : List (String × Json)) : Json := Json.mkObj kvs
private def jsStrs (xs : List String) : Json := .arr (xs.map Json.str).toArray
private def schemaRef (name : String) : Json := jsObj [("$ref", .str s!"#/components/schemas/{name}")]
private def jsWhole (i : Int) : Json := .num (Lean.JsonNumber.fromInt i)
private def ofType (t : String) (more : List (String × Json) := []) : Json := jsObj ([("type", Json.str t)] ++ more)

/-- A jsWhole number beyond 2^53 either way is written as its bigDigits. -/
private def bigDigits : Json := ofType "string" [("pattern", .str "^-?[1-9][0-9]{15,}$")]

/-- The JSON form of a scalar. -/
def scalarSchema (s : Scalar) : Json :=
  match s.range? with
  | some (least, greatest) =>
    let number := ofType "integer" [("minimum", jsWhole least), ("maximum", jsWhole greatest)]
    if s == .int64 || s == .uint64 then jsObj [("anyOf", .arr #[number, bigDigits])] else number
  | none =>
    match s with
    | .decimal => ofType "string" [("format", .str "decimal")]
    | .float32 => jsObj [("anyOf", .arr #[ofType "number" [("format", .str "float")], jsObj [("enum", jsStrs ["NaN", "Infinity", "-Infinity", "-0.0"])]])]
    | .float64 => jsObj [("anyOf", .arr #[ofType "number" [("format", .str "double")], jsObj [("enum", jsStrs ["NaN", "Infinity", "-Infinity", "-0.0"])]])]
    | .bytes => ofType "string" [("contentEncoding", .str "base64")]
    | .date => ofType "string" [("format", .str "date")]
    | .time => ofType "string" [("format", .str "time")]
    | .instant => ofType "string" [("format", .str "date-time")]
    | .duration => ofType "string" [("format", .str "duration")]
    | .uuid => ofType "string" [("format", .str "uuid")]
    | .uri => ofType "string" [("format", .str "uri")]
    | _ => ofType "integer"

mutual
/-- The schema of a case: its tag, and what it carries. -/
partial def caseSchema (nm : TypeNames) (c : String) (ct : Ty) : Json :=
  if ct == Ty.unit then ofType "object" [("properties", jsObj [("tag", jsObj [("const", .str c)])]), ("required", jsStrs ["tag"])]
  else ofType "object" [("properties", jsObj [("tag", jsObj [("const", .str c)]), ("value", tySchema nm ct)]), ("required", jsStrs ["tag", "value"])]

/-- The schema of a record, in full. -/
partial def recordSchema (nm : TypeNames) (fs : Fields) : Json :=
  ofType "object" [("properties", jsObj (fs.toList.map (fun (f, ft) => (f, tySchema nm ft)))),
                  ("required", jsStrs ((fs.toList.filter (fun (_, ft) => ft.optOf?.isNone)).map (·.1)))]

/-- The schema of a type as it is used: a record, a case and a union by the name `types.py` gives it. -/
partial def tySchema (nm : TypeNames) (t : Ty) : Json :=
  match t with
  | .bool => ofType "boolean"
  | .int => jsObj [("anyOf", .arr #[ofType "integer", bigDigits])]
  | .text => ofType "string"
  | .opaque => jsObj []
  | .scalar s => scalarSchema s
  | .list et => ofType "array" [("items", tySchema nm et)]
  | .set et => ofType "array" [("items", tySchema nm et), ("uniqueItems", .bool true)]
  | .map kt vt =>
    if kt.textKey then ofType "object" [("additionalProperties", tySchema nm vt)]
    else ofType "array" [("items", ofType "object" [("properties", jsObj [("key", tySchema nm kt), ("value", tySchema nm vt)]),
                                                 ("required", jsStrs ["key", "value"])])]
  | .record fs =>
    match nm.records.lookup fs with
    | some name => schemaRef name
    | none => recordSchema nm fs
  | .union cs =>
    match t.optOf? with
    | some inner => jsObj [("anyOf", .arr #[tySchema nm inner, ofType "null"])]
    | none =>
      match nm.unions.lookup cs with
      | some name => schemaRef name
      | none => jsObj [("oneOf", .arr (cs.toList.map (fun (c, ct) => caseRef nm c ct)).toArray)]

/-- A case as it is used: by its class's name where it has one. -/
partial def caseRef (nm : TypeNames) (c : String) (ct : Ty) : Json :=
  match nm.cases.lookup (c, ct) with
  | some name => schemaRef name
  | none => caseSchema nm c ct
end

/-- Every named schema that `t` uses, itself included, each once, in the order they are met. -/
partial def namedIn (nm : TypeNames) (t : Ty) (seen : List (String × Json)) : List (String × Json) :=
  match t with
  | .list et | .set et => namedIn nm et seen
  | .map kt vt => namedIn nm vt (namedIn nm kt seen)
  | .record fs =>
    let within := fun (acc : List (String × Json)) => fs.toList.foldl (fun acc (_, ft) => namedIn nm ft acc) acc
    match nm.records.lookup fs with
    | some name => if seen.any (·.1 == name) then seen else within (seen ++ [(name, recordSchema nm fs)])
    | none => within seen
  | .union cs =>
    match t.optOf? with
    | some inner => namedIn nm inner seen
    | none =>
      let cases := fun (acc : List (String × Json)) => cs.toList.foldl (fun acc (c, ct) =>
        let acc := match nm.cases.lookup (c, ct) with
          | some name => if acc.any (·.1 == name) then acc else acc ++ [(name, caseSchema nm c ct)]
          | none => acc
        namedIn nm ct acc) acc
      match nm.unions.lookup cs with
      | some name =>
        if seen.any (·.1 == name) then seen
        else cases (seen ++ [(name, jsObj [("oneOf", .arr (cs.toList.map (fun (c, ct) => caseRef nm c ct)).toArray)])])
      | none => cases seen
  | _ => seen

/-- The endings of an operation's flow: the node, the case, and what the case carries. -/
def ApiOp.endings (o : ApiOp) : List (String × String × Ty) :=
  o.fronted.flow.nodes.flatMap (fun n => n.ends.map (fun c => (n.name, c, (n.out.find? c).getD Ty.unit)))

/-- Whether a run can rest waiting, or hand off where it isn't quiet: what a 202 says. -/
def ApiOp.canRest (flows : List Flow) (o : ApiOp) : Bool :=
  o.fronted.handoffs.any (fun h => !o.fronted.quiet.contains h)
    || (covered flows o.fronted.flow).any (fun g => g.nodes.any (·.gathers.isSome))

/-- Whether any ending the operation gives as JSON alone has a plain field. -/
def ApiOp.plainCases (o : ApiOp) : List String := o.fronted.operation.plain.map (·.1)

private def ended (nm : TypeNames) (es : List (String × String × Ty)) : Json :=
  let one := fun ((node, c, ct) : String × String × Ty) =>
    ofType "object" [("properties", jsObj ([("ended", jsObj [("const", .str node)]), ("case", jsObj [("const", .str c)])]
                      ++ (if ct == Ty.unit then [] else [("value", tySchema nm ct)]))),
                    ("required", jsStrs (["ended", "case"] ++ (if ct == Ty.unit then [] else ["value"])))]
  match es with
  | [e] => one e
  | _ => jsObj [("oneOf", .arr (es.map one).toArray)]

/-- The OpenAPI description of the binding's API. -/
def openApi (nm : TypeNames) (flows : List Flow) (a : Api) (version : String) : Json :=
  let json := fun (schema : Json) => ("application/json", jsObj [("schema", schema)])
  let text := ("text/plain", jsObj [("schema", ofType "string")])
  let said := fun (description : String) (content : List (String × Json)) =>
    jsObj ([("description", Json.str description)] ++ (if content.isEmpty then [] else [("content", jsObj content)]))
  let named := a.ops.foldl (fun acc o =>
    o.endings.foldl (fun acc (_, _, ct) => namedIn nm ct acc) (namedIn nm o.fronted.start.inTy acc)) []
  -- What a refusal holds, under a name no type of the package has.
  let problemName := (distinct ["Problem"] (named.map (·.1))).headD "Problem"
  let operation := fun (o : ApiOp) =>
    let f := o.fronted.flow
    let op := o.fronted.operation
    let fails := o.endings.filter (fun (_, c, _) => op.fails.contains c)
    let ends := o.endings.filter (fun (_, c, _) => !op.fails.contains c)
    let plain := ends.any (fun (_, c, _) => o.plainCases.contains c)
    let parameters := o.query.map (fun (g, t) =>
      jsObj [("name", .str g), ("in", .str "query"), ("required", .bool t.optOf?.isNone), ("schema", tySchema nm (unOpt t)),
           ("description", .str s!"The input's {g}, for a request of plain text. A request of JSON holds it in its body.")])
    let responses :=
      (if ends.isEmpty then [] else [("200", said s!"The flow ended." ([json (ended nm ends)] ++ (if plain then [text] else [])))])
      ++ (if o.canRest flows then [("202", said "The flow rests without ending: it waits, or it handed off. The body says where." [json (ofType "object")])] else [])
      ++ (if o.fronted.quiet.isEmpty then [] else [("204", said "The flow took its input and handed it on. There is nothing to say." [])])
      ++ (if fails.isEmpty then [] else [("400", said "The flow ended in a case that means failure." [json (ended nm fails)])])
      ++ [("415", said "The request's content type isn't one the operation takes." [json (schemaRef problemName)]),
          ("422", said "The input isn't of the flow's input type." [json (schemaRef problemName)]),
          ("501", said "The flow rests where nothing answers yet. The body says where." [json (ofType "object")])]
    jsObj [("post", jsObj ([("operationId", Json.str o.function), ("summary", .str s!"Runs the flow {f.name}.")]
      ++ (if parameters.isEmpty then [] else [("parameters", Json.arr parameters.toArray)])
      ++ [("requestBody", jsObj [("required", .bool true),
            ("content", jsObj ([json (tySchema nm o.fronted.start.inTy)] ++ (if op.content.isSome then [text] else [])))]),
          ("responses", jsObj responses)]))]
  let problem := ofType "object" [("properties", jsObj [("detail", ofType "array" [("items", ofType "object" [
      ("properties", jsObj [("type", ofType "string"), ("loc", ofType "array"), ("msg", ofType "string")]),
      ("required", jsStrs ["type", "loc", "msg"])])])]), ("required", jsStrs ["detail"])]
  jsObj [("openapi", .str "3.1.0"),
       ("info", jsObj [("title", .str a.title), ("version", .str version)]),
       ("paths", jsObj (a.ops.map (fun o => (o.path, operation o)))),
       ("components", jsObj [("schemas", jsObj (named ++ [(problemName, problem)]))])]

/-- What an API refuses, whatever its flows mean: the request, and the status. Every language's API is held to these,
so an operation with no case still has them. A number of more than 4,300 digits, or with an exponent of five digits
or more, is refused unread: read exactly, either could hold a worker for a time that grows with its square. -/
def apiRefusals (a : Api) (runs : List (String × Json)) : List Json :=
  let refusal := fun (name method path : String) (contentType : Option String) (body : String) (status : Nat) =>
    Json.mkObj [("name", .str name), ("method", .str method), ("path", .str path),
      ("contentType", (contentType.map Json.str).getD .null), ("body", .str body), ("status", .num status)]
  let json := some "application/json"
  a.ops.flatMap (fun o =>
    let f := o.fronted.flow.name
    -- Each number is in a field the flow hasn't, of an input it would take, wherever a run gives one: then only the
    -- rule about numbers refuses it.
    let sample := (runs.lookup f).getD .null
    let nines := String.ofList (List.replicate 4301 '9')
    let isRecord := match o.fronted.start.inTy with
      | .record _ => true
      | _ => false
    [refusal s!"{f}-get" "GET" o.path none "" 405,
     refusal s!"{f}-another-content-type" "POST" o.path (some "application/x-www-form-urlencoded") "a=b" 415,
     refusal s!"{f}-not-json" "POST" o.path json "{" 422,
     refusal s!"{f}-empty" "POST" o.path json "" 422,
     refusal s!"{f}-huge-exponent" "POST" o.path json ((withUnread sample "1e2000000").getD "[1e2000000]") 422,
     refusal s!"{f}-long-number" "POST" o.path json ((withUnread sample nines).getD s!"[{nines}]") 422]
    ++ (if isRecord then [refusal s!"{f}-not-the-input" "POST" o.path json "[]" 422] else [])
    ++ (if o.fronted.operation.content.isNone then [refusal s!"{f}-text" "POST" o.path (some "text/plain") "a" 415] else []))
  ++ [refusal "no-such-route" "POST" "/no-such-route-as-this" json "{}" 404]

/-- `tests/fixtures/api/<package>.json`: for each run fixture of each operation's flow, how it is sent and what the
reply must be. A run is sent as JSON and, where content is named, as plain text, each with and without an `Accept`
that asks for the other. A flow that needs a body or a provided interface has no case. -/
def apiFixtures (flows : List Flow) (a : Api) (runs : List (String × Json)) : Json :=
  let cases := a.ops.flatMap (fun o =>
    let f := o.fronted.flow
    let op := o.fronted.operation
    let needs := flowNeeds flows f
    let all := if needs.supplied || needs.provided then []
      else ((((runs.lookup f.name).getD .null).getObjValAs? (Array Json) "cases").toOption.getD #[]).toList
    all.flatMap (fun run =>
      let name := (run.getObjValAs? String "name").toOption.getD ""
      let input := (run.getObjVal? "in").toOption.getD .null
      let rest := (run.getObjVal? "rest").toOption.getD .null
      let word := fun (j : Json) (k : String) => (j.getObjValAs? String k).toOption
      -- The status, and the plain text where the ending has a plain field: `none` where the rest doesn't say which
      -- of two handoffs it is.
      let expected : Option (Nat × Option Json) :=
        match word rest "handedOff", word rest "case" with
        | some node, _ =>
          let named := o.fronted.handoffs.filter (·.2.toLower == node.toLower)
          if !named.isEmpty && named.all o.fronted.quiet.contains then some (204, none)
          else if named.any o.fronted.quiet.contains then none
          else some (202, none)
        | none, some case_ =>
          if (word rest "ended").isNone then some (501, none)
          else if op.fails.contains case_ then some (400, none)
          else some (200, (op.plain.lookup case_).bind (fun g => (rest.getObjVal? "value").toOption.bind (fun v => (v.getObjVal? g).toOption)))
        | none, none => some (if (rest.getObjVal? "waiting").isOk then 202 else 501, none)
      match expected with
      | none => []
      | some (status, plain) =>
        let sent := fun (suffix contentType : String) (query : List (String × Json)) (body : String) (accept : Option String) (asText : Bool) =>
          Json.mkObj ([("name", Json.str s!"{f.name}-{name}-{suffix}"), ("path", .str o.path), ("contentType", .str contentType),
            ("query", Json.mkObj query), ("body", .str body), ("accept", (accept.map Json.str).getD .null), ("status", .num status)]
            ++ [if status == 204 then ("nothing", Json.bool true)
                else match (if asText then plain else none) with
                  | some p => ("plain", p)
                  | none => ("json", rest)])
        let fieldsOf : List (String × Json) := match input with
          | .obj kvs => kvs.toList
          | _ => []
        let content := op.content.bind (fun g => word input g)
        let query := o.query.filterMap (fun (g, t) =>
          match (input.getObjVal? g).toOption.getD .null with
          | .null => none
          | .str s => some (g, if switchKind (unOpt t) == .text then Json.str s else Json.str (Json.str s).compress)
          | v => some (g, Json.str v.compress))
        -- Text can carry the run only when the query carries every other field the input has.
        let carried := fieldsOf.all (fun (g, v) => some g == op.content || v == .null || query.any (·.1 == g))
        [sent "json" "application/json" [] input.compress none false,
         sent "json-accept-text" "application/json" [] input.compress (some "text/plain") true]
        ++ (match content with
            | some t => if carried then [sent "text" "text/plain" query t none true,
                                         sent "text-accept-json" "text/plain" query t (some "application/json") false] else []
            | none => [])))
  Json.mkObj [("api", .str a.title), ("cases", .arr cases.toArray), ("refusals", .arr (apiRefusals a runs).toArray)]

end Emit
