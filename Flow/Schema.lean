import Lean.Data.Json
import Flow.Syntax
import Flow.Scalar
/-!
A type as JSON Schema: the JSON form `Value.fromJson` reads and `Value.toJson` writes.

A schema is never stricter than the codec: where a scalar's test is more than JSON Schema says plainly, the schema
names its `format` and the codec decides.
-/
namespace Flow
open Lean (Json)

/-- The names a language has given the flows' types, which the description's schemas take: a record's, a case's by
what it carries, and a union's. A language gives its own, so a schema is named as its type is in the code. -/
structure TypeNames where
  records : List (Fields × String)
  cases : List ((String × Ty) × String)
  unions : List (Fields × String)
  /-- Whether a record also lists its fields in the order they were declared, as `x-order`. A JSON object keeps none. -/
  ordered : Bool := false

/-- No names: every schema is written where it is used, with no `$ref`, and a form can show a record's fields in
their order. -/
def inPlace : TypeNames := { records := [], cases := [], unions := [], ordered := true }

def jsObj (kvs : List (String × Json)) : Json := Json.mkObj kvs
def jsStrs (xs : List String) : Json := .arr (xs.map Json.str).toArray
def schemaRef (name : String) : Json := jsObj [("$ref", .str s!"#/components/schemas/{name}")]
def jsWhole (i : Int) : Json := .num (Lean.JsonNumber.fromInt i)
def ofType (t : String) (more : List (String × Json) := []) : Json := jsObj ([("type", Json.str t)] ++ more)

/-- A jsWhole number beyond 2^53 either way is written as its bigDigits. -/
def bigDigits : Json := ofType "string" [("pattern", .str "^-?[1-9][0-9]{15,}$")]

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
  ofType "object" ([("properties", jsObj (fs.toList.map (fun (f, ft) => (f, tySchema nm ft)))),
                   ("required", jsStrs ((fs.toList.filter (fun (_, ft) => ft.optOf?.isNone)).map (·.1)))]
    ++ (if nm.ordered then [("x-order", jsStrs (fs.toList.map (·.1)))] else []))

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

end Flow
