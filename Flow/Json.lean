import Lean.Data.Json
import Flow.Syntax
import Flow.Scalar
import Flow.Text
import Flow.Decimal
import Flow.Float
import Flow.Bytes
import Flow.Calendar
/-!
Values to and from JSON, directed by a type.

- A record is an object.
- A union value is `{"tag": "Summarise", "value": …}`. `value` is left out when the case carries nothing.
- An optional is `null` or the value itself.
- An opaque value is any JSON.
- A map whose key is text is an object. Any other map is an array of `{"key": …, "value": …}`. A set is an array.
  Each is read in any order, and an array is written in the order of its keys. The same key twice is refused.
- A whole number is a JSON number. Beyond 2^53 either way, where a JSON number stops being exact in many languages,
  it is written as text, and read as text or as a number.
- A scalar is read and written by its type. `Scalar.toJson` and `Scalar.fromJson` say how.
-/
namespace Flow
open Lean (Json)

/-- The greatest whole number every language's JSON number holds exactly: 2^53. -/
def exactInt : Nat := 9007199254740992

def intToJson (i : Int) : Json := if i.natAbs ≤ exactInt then .num ⟨i, 0⟩ else .str (toString i)

/-- A scalar as JSON. -/
def Scalar.toJson (s : Scalar) (v : Value) : Json :=
  match s, v with
  | .decimal, .decimal u scale => .str (Decimal.toText (u, scale))
  | .bytes, .bytes bs => .str (Bytes.toBase64 bs)
  | .uuid, .text t => .str t
  | .uri, .text t => .str t
  | .date, .int i => .str (Calendar.dateText i)
  | .time, .int i => .str (Calendar.timeText i)
  | .instant, .int i => .str (Calendar.instantText i)
  | .duration, .int i => .str (Calendar.durationText i)
  | _, .float double bits =>
    let sign := FloatBits.signBit double
    let neg := sign ≤ bits
    let mag := if neg then bits - sign else bits
    match FloatBits.decode double mag with
    | none => .str (if mag = FloatBits.infinity double then (if neg then "-Infinity" else "Infinity") else "NaN")
    | some (m, e) =>
      if m = 0 then (if neg then .str "-0.0" else .num ⟨0, 0⟩)
      else
        let (d, k) := FloatBits.shortest double mag m e
        let d : Int := if neg then -(d : Int) else (d : Int)
        if k < 0 then .num ⟨d, k.natAbs⟩ else .num ⟨d * 10 ^ k.natAbs, 0⟩
  | _, .int i => intToJson i
  | _, _ => .null

mutual
def Value.toJson (t : Ty) (v : Value) : Json :=
  match t, v with
  | .bool, .bool b => .bool b
  | .int, .int i => intToJson i
  | .scalar s, v => s.toJson v
  | .text, .text s => .str s
  | .opaque, .opaque s => (Json.parse s).toOption.getD (.str s)
  | .list t, .list vs => .arr (Values.toJson t vs).toArray
  | .set t, .list vs => .arr (Values.toJson t vs).toArray
  | .map k v, .list vs =>
    let pairs := Values.pairsToJson k v vs
    if k.textKey then
      Json.mkObj (pairs.map (fun (kj, vj) => (match kj with
        | .str s => s
        | other => other.compress, vj)))
    else .arr (pairs.map (fun (kj, vj) => Json.mkObj [("key", kj), ("value", vj)])).toArray
  | .record fs, .record vs => Json.mkObj (VFields.toJson fs vs)
  | .union cs, .tag name payload =>
    match Ty.optOf? (.union cs), name with
    | some _, "none" => .null
    | some inner, _ => payload.toJson inner
    | none, _ =>
      match cs.find? name with
      | some (.record .nil) => Json.mkObj [("tag", .str name)]
      | some ct => Json.mkObj [("tag", .str name), ("value", payload.toJson ct)]
      | none => Json.mkObj [("tag", .str name)]
  | _, _ => .null
/-- Each entry's key and value. -/
def Values.pairsToJson (k v : Ty) : Values → List (Json × Json)
  | .nil => []
  | .cons (.record (.cons _ kv (.cons _ vv .nil))) rest => (kv.toJson k, vv.toJson v) :: Values.pairsToJson k v rest
  | .cons _ rest => Values.pairsToJson k v rest
def Values.toJson (t : Ty) : Values → List Json
  | .nil => []
  | .cons v rest => v.toJson t :: Values.toJson t rest
def VFields.toJson (fs : Fields) : VFields → List (String × Json)
  | .nil => []
  | .cons n v rest =>
    match fs.find? n with
    | some ft => (n, v.toJson ft) :: VFields.toJson fs rest
    | none => VFields.toJson fs rest
end

/-- A whole number from a JSON number, or nothing when it has a fractional part. -/
def wholeOf (n : Lean.JsonNumber) : Option Int :=
  let p : Int := 10 ^ n.exponent
  if n.mantissa % p == 0 then some (n.mantissa / p) else none

def describe (j : Json) : String :=
  let s := j.compress
  if s.length > 60 then (s.take 60).toString ++ "…" else s

/-- Reads each item with `read`, and names the item that fails. -/
def listFromJson (read : Json → Except String Value) (js : List Json) (i : Nat) : Except String Values :=
  match js with
  | [] => pure .nil
  | j :: rest => do
    let v ← (read j).mapError (fun e => s!"item {i}: {e}")
    pure (.cons v (← listFromJson read rest (i + 1)))

/-- A whole number from JSON: a number with no fraction, or, beyond 2^53 either way, text that `parse_int` reads and
`to_text` would write. `what` names what was expected. -/
def intFromJson (what : String) (j : Json) : Except String Int :=
  match j with
  | .num n =>
    match wholeOf n with
    | some i => pure i
    | none => throw s!"expected {what}, got {describe j}"
  | .str t =>
    match Text.parseInt t with
    | some i =>
      if toString i != t then throw s!"expected {what}, got {describe j}"
      else if i.natAbs ≤ exactInt then throw s!"expected {what} as a number, got the text {describe j}"
      else pure i
    | none => throw s!"expected {what}, got {describe j}"
  | _ => throw s!"expected {what}, got {describe j}"

/-- A float from JSON: a number, which is rounded to the nearest float, or `"NaN"`, `"Infinity"`, `"-Infinity"` or
`"-0.0"`. A JSON number has no negative zero, so that one is text. -/
def floatFromJson (double : Bool) (what : String) (j : Json) : Except String Value :=
  let sign := FloatBits.signBit double
  match j with
  | .num n =>
    let bits := FloatBits.nearest double n.mantissa.natAbs (-(n.exponent : Int))
    if bits = FloatBits.infinity double then throw s!"the number {Flow.describe j} is too large for {what}"
    else pure (.float double (if n.mantissa < 0 then bits + sign else bits))
  | .str "NaN" => pure (.float double (FloatBits.nan double))
  | .str "Infinity" => pure (.float double (FloatBits.infinity double))
  | .str "-Infinity" => pure (.float double (FloatBits.infinity double + sign))
  | .str "-0.0" => pure (.float double sign)
  | _ => throw s!"expected {what}: a number, \"NaN\", \"Infinity\", \"-Infinity\" or \"-0.0\", got {Flow.describe j}"

/-- A scalar whose value is a number and whose JSON is text. -/
def textual (what : String) (parse : String → Option Int) (j : Json) : Except String Value :=
  match j with
  | .str t =>
    match parse t with
    | some i => pure (.int i)
    | none => throw s!"expected {what}, got {Flow.describe j}"
  | _ => throw s!"expected {what}, got {Flow.describe j}"

/-- What the type holds, for a message. -/
def Scalar.describe (s : Scalar) : String :=
  match s.range? with
  | some (lo, hi) => s!"{s.name}, from {lo} to {hi}"
  | none => s.name

/-- A scalar from JSON. The value it gives is one the type holds. -/
def Scalar.fromJson (s : Scalar) (j : Json) : Except String Value := do
  let v ← (match s.range?, s with
    | some _, _ => do pure (Value.int (← intFromJson s.describe j))
    | none, .decimal =>
      match j with
      | .str t =>
        match Decimal.parse t with
        | some (u, scale) => pure (Value.decimal u scale)
        | none => throw s!"expected Decimal, as digits with a point, like \"12.50\", got {Flow.describe j}"
      | _ => throw s!"expected Decimal as text, like \"12.50\", got {Flow.describe j}"
    | none, .bytes =>
      match j with
      | .str t =>
        match Bytes.fromBase64 t with
        | some bs => pure (Value.bytes bs)
        | none => throw s!"expected Bytes, as Base64 with its padding, got {Flow.describe j}"
      | _ => throw s!"expected Bytes, as Base64 text, got {Flow.describe j}"
    | none, .date => textual "Date, as \"2026-12-23\"" Calendar.parseDate j
    | none, .time => textual "Time, as \"13:05:00\" or \"13:05:00.5\"" Calendar.parseTime j
    | none, .instant => textual "Instant, as \"2026-12-23T13:05:00Z\", in years 1 to 9999" Calendar.parseInstant j
    | none, .duration => textual "Duration, as \"PT90S\" or \"-PT0.5S\"" Calendar.parseDuration j
    | none, .float32 => floatFromJson false "Float32" j
    | none, .float64 => floatFromJson true "Float64" j
    | none, .uuid =>
      match j with
      | .str t =>
        match uuidOf t with
        | some u => pure (Value.text u)
        | none => throw s!"expected Uuid, as \"123e4567-e89b-12d3-a456-426614174000\", got {Flow.describe j}"
      | _ => throw s!"expected Uuid as text, got {Flow.describe j}"
    | none, .uri =>
      match j with
      | .str t =>
        if isUri t then pure (Value.text t)
        else throw s!"expected Uri: a scheme, a colon, and no space or control character, got {Flow.describe j}"
      | _ => throw s!"expected Uri as text, got {Flow.describe j}"
    | none, _ => throw s!"{s.name} can't be read")
  if s.holds v then pure v else throw s!"expected {s.describe}, got {Flow.describe j}, which is outside it"

/-- The value of a literal, `Decimal "12.50"`: the text between the quotes is what JSON would hold. A type whose
JSON is a number is written as that number. -/
def Scalar.ofLiteral (s : Scalar) (text : String) : Except String Value :=
  if s == .float32 || s == .float64 then
    if text == "NaN" || text == "Infinity" || text == "-Infinity" || text == "-0.0" then s.fromJson (.str text)
    else
      match Json.parse text with
      | .ok (.num n) => s.fromJson (.num n)
      | _ => throw s!"expected {s.name} as a number, got \"{text}\""
  else if s.sized then
    match Json.parse text with
    | .ok j => s.fromJson j
    | .error _ => throw s!"expected {s.describe}, got \"{text}\""
  else s.fromJson (.str text)

/-- Puts the elements in the order of their keys, and refuses a key that is there twice. -/
def inOrder (what : String) (showKey : Value → String) (xs : List Value) : Except String Values := do
  let mut acc : List Value := []
  for x in xs do
    if acc.any (fun y => entryKey y == entryKey x) then throw s!"{what} {showKey (entryKey x)} appears twice"
    acc := insertK x acc
  pure (Values.ofList acc)

/-- Reads each field of an object as an entry. -/
def entriesFromObject (readKey : String → Except String Value) (readValue : Json → Except String Value) :
    List (String × Json) → Except String (List Value)
  | [] => pure []
  | (n, j) :: rest => do
    let k ← readKey n
    let v ← (readValue j).mapError (fun e => s!"key {n}: {e}")
    pure (Value.entry k v :: (← entriesFromObject readKey readValue rest))

/-- Reads each `{"key": …, "value": …}` of an array as an entry. -/
def entriesFromArray (readKey readValue : Json → Except String Value) : List Json → Nat → Except String (List Value)
  | [], _ => pure []
  | j :: rest, i => do
    let kj ← (j.getObjVal? "key").mapError (fun _ => s!"item {i}: expected an object with a key and a value, got {describe j}")
    let vj ← (j.getObjVal? "value").mapError (fun _ => s!"item {i}: the value is missing")
    let k ← (readKey kj).mapError (fun e => s!"item {i}: key: {e}")
    let v ← (readValue vj).mapError (fun e => s!"item {i}: value: {e}")
    pure (Value.entry k v :: (← entriesFromArray readKey readValue rest (i + 1)))

mutual
def Value.fromJson (t : Ty) (j : Json) : Except String Value :=
  match t with
  | .bool =>
    match j with
    | .bool b => pure (.bool b)
    | _ => throw s!"expected a Bool, got {describe j}"
  | .int =>
    match j with
    | .num n =>
      match wholeOf n with
      | some i => pure (.int i)
      | none => throw s!"expected a whole number, got {describe j}"
    | .str _ => do pure (.int (← intFromJson "an Int" j))
    | _ => throw s!"expected an Int, got {describe j}"
  | .scalar s => s.fromJson j
  | .text =>
    match j with
    | .str s => pure (.text s)
    | _ => throw s!"expected Text, got {describe j}"
  | .opaque => pure (.opaque j.compress)
  | .list et =>
    match j with
    | .arr js => do pure (.list (← listFromJson (Value.fromJson et) js.toList 0))
    | _ => throw s!"expected a list, got {describe j}"
  | .set et =>
    match j with
    | .arr js => do
      let vs ← listFromJson (Value.fromJson et) js.toList 0
      pure (.list (← inOrder "the element" (fun x => (x.toJson et).compress) vs.toList))
    | _ => throw s!"expected {(Ty.set et).show} as an array, got {describe j}"
  | .map k v =>
    if k.textKey then
      match j with
      | .obj kvs => do
        let es ← entriesFromObject (fun n => (Value.fromJson k (.str n)).mapError (fun e => s!"key {n}: {e}"))
          (Value.fromJson v) kvs.toList
        pure (.list (← inOrder "the key" (fun x => (x.toJson k).compress) es))
      | _ => throw s!"expected {(Ty.map k v).show} as an object, got {describe j}"
    else
      match j with
      | .arr js => do
        let es ← entriesFromArray (Value.fromJson k) (Value.fromJson v) js.toList 0
        pure (.list (← inOrder "the key" (fun x => (x.toJson k).compress) es))
      | _ => throw s!"expected {(Ty.map k v).show} as an array of keys and values, got {describe j}"
  | .record fs =>
    match j with
    | .obj _ => do pure (.record (← VFields.fromJson fs j))
    | _ => throw s!"expected an object, got {describe j}"
  | .union cs =>
    if (Ty.optOf? (.union cs)).isSome then Opt.fromJson cs j
    else
      match j.getObjValAs? String "tag" with
      | .error _ => throw s!"expected an object with a tag, one of {cs.names}, got {describe j}"
      | .ok name => Cases.fromJson cs cs.names name j
/-- Reads an optional, whose cases are `none` and `some`. -/
def Opt.fromJson (cs : Fields) (j : Json) : Except String Value :=
  match cs with
  | .cons _ _ (.cons _ inner .nil) =>
    match j with
    | .null => pure Value.none
    | _ => do pure (Value.some (← Value.fromJson inner j))
  | _ => throw "not an optional"
def VFields.fromJson (fs : Fields) (j : Json) : Except String VFields :=
  match fs with
  | .nil => pure .nil
  | .cons n ft rest =>
    match j.getObjVal? n with
    | .error _ =>
      -- An optional field may be left out.
      match Ty.optOf? ft with
      | some _ => do pure (.cons n Value.none (← VFields.fromJson rest j))
      | none => throw s!"the field {n} is missing"
    | .ok fj => do
      let v ← (Value.fromJson ft fj).mapError (fun e => s!"field {n}: {e}")
      pure (.cons n v (← VFields.fromJson rest j))
/-- Finds the case `name` among `cs` and reads its payload. `all` is every case's name, for the error. -/
def Cases.fromJson (cs : Fields) (all : List String) (name : String) (j : Json) : Except String Value :=
  match cs with
  | .nil => throw s!"unknown case {name}: expected one of {all}"
  | .cons n ct rest =>
    if n = name then
      match ct with
      | .record .nil => pure (.tag name Value.unit)
      | _ =>
        match j.getObjVal? "value" with
        | .error _ => throw s!"the case {name} needs a value"
        | .ok pj => do
          let p ← (Value.fromJson ct pj).mapError (fun e => s!"case {name}: {e}")
          pure (.tag name p)
    else Cases.fromJson rest all name j
end

end Flow
