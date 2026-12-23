import Lean.Data.Json
/-!
JSON as a flow reads it. A `Json` value is the compact text of some JSON, its objects' names in order, so that two
values are equal when their texts are. Each function reads the text, takes one step into it, and writes what it
found the same way. Text that isn't JSON has no parts.
-/
namespace Flow.JsonText
open Lean

def read (j : String) : Option Json := (Json.parse j).toOption

/-- The JSON a text holds, as compact text. -/
def ofText (t : String) : Option String := (read t).map Json.compress

/-- The value of an object's name. -/
def get (j name : String) : Option String :=
  match read j with
  | some (.obj kvs) => ((Json.obj kvs).getObjVal? name).toOption.map Json.compress
  | _ => none

/-- The element of an array at an index, counted from 0. -/
def item (j : String) (i : Int) : Option String :=
  match read j with
  | some (.arr a) => if i < 0 then none else a[i.toNat]?.map Json.compress
  | _ => none

def asText (j : String) : Option String :=
  match read j with
  | some (.str s) => some s
  | _ => none

/-- A number that is whole, however it is written: `1.0` and `1e2` are. -/
def asInt (j : String) : Option Int :=
  match read j with
  | some (.num n) => if n.mantissa % (10 : Int) ^ n.exponent = 0 then some (n.mantissa / (10 : Int) ^ n.exponent) else none
  | _ => none

def asBool (j : String) : Option Bool :=
  match read j with
  | some (.bool b) => some b
  | _ => none

def asList (j : String) : Option (List String) :=
  match read j with
  | some (.arr a) => some (a.toList.map Json.compress)
  | _ => none

end Flow.JsonText
