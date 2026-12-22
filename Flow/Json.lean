import Lean.Data.Json
import Flow.Syntax
/-!
Values to and from JSON, directed by a type.

- A record is an object.
- A union value is `{"tag": "Summarise", "value": …}`. `value` is left out when the case carries nothing.
- An optional is `null` or the value itself.
- An opaque value is any JSON.
-/
namespace Flow
open Lean (Json)

mutual
def Value.toJson (t : Ty) (v : Value) : Json :=
  match t, v with
  | .bool, .bool b => .bool b
  | .int, .int i => .num ⟨i, 0⟩
  | .text, .text s => .str s
  | .opaque, .opaque s => (Json.parse s).toOption.getD (.str s)
  | .list t, .list vs => .arr (Values.toJson t vs).toArray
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
    | _ => throw s!"expected an Int, got {describe j}"
  | .text =>
    match j with
    | .str s => pure (.text s)
    | _ => throw s!"expected Text, got {describe j}"
  | .opaque => pure (.opaque j.compress)
  | .list et =>
    match j with
    | .arr js => do pure (.list (← listFromJson (Value.fromJson et) js.toList 0))
    | _ => throw s!"expected a list, got {describe j}"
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
