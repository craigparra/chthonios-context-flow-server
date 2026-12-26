import Flow.Ops
import Emit.Rs.Text
/-!
Each operation of the flow language as a function of the package's `ops.rs`.

An operation that takes more than one shape of argument has a function for each. Every function takes its arguments
by reference and gives a value, and is total: where Lean gives nothing, it gives `None`.
-/
namespace Emit.Rs
open Flow

private def always (name : String) : List Ty → Option String := fun _ => some name

/-- For every operation, the function that is its meaning, by the types of its arguments. -/
def ops : List (Op × (List Ty → Option String)) := [
  (.default, always "default"),
  (.size, fun ts => match ts with
    | [.text] => some "text_size" | [.scalar .bytes] => some "bytes_size" | [.map _ _] => some "map_size"
    | [.set _] => some "set_size" | _ => none),
  (.split, always "split"), (.join, always "join"), (.trim, always "trim"),
  (.contains, fun ts => match ts with
    | [.text, _] => some "text_contains" | [.list _, _] => some "list_contains" | _ => none),
  (.startsWith, always "starts_with"), (.endsWith, always "ends_with"), (.replace, always "replace"),
  (.slice, fun ts => match ts with
    | .text :: _ => some "text_slice" | .scalar .bytes :: _ => some "bytes_slice" | _ => none),
  (.indexOf, fun ts => match ts with
    | [.text, _] => some "text_index_of" | [.list _, _] => some "list_index_of" | _ => none),
  (.chars, always "chars"), (.upper, always "upper"), (.lower, always "lower"), (.toText, always "to_text"),
  (.parseInt, always "parse_int"),
  (.get, fun ts => match ts with
    | [.list _, _] => some "list_get" | [.opaque, _] => some "json_get" | _ => none),
  (.first, always "first"), (.last, always "last"), (.take, always "take"), (.drop, always "drop"),
  (.reverse, always "reverse"), (.sort, always "sort"), (.range, always "range"), (.sum, always "sum"),
  (.flatten, always "flatten"), (.distinct, always "distinct"),
  (.div, always "div"), (.mod, always "modulo"), (.abs, always "abs"), (.min, always "min"), (.max, always "max"),
  (.toInt, always "to_int"),
  (.addDays, always "add_days"), (.daysBetween, always "days_between"), (.year, always "year"), (.month, always "month"),
  (.day, always "day"), (.weekday, always "weekday"), (.hour, always "hour"), (.minute, always "minute"),
  (.second, always "second"), (.nanosecond, always "nanosecond"), (.dateOf, always "date_of"), (.timeOf, always "time_of"),
  (.instant, always "instant"), (.addDuration, always "add_duration"), (.seconds, always "seconds"),
  (.nanoseconds, always "nanoseconds"), (.toSeconds, always "to_seconds"), (.toNanoseconds, always "to_nanoseconds"),
  (.parseDate, always "parse_date"), (.parseTime, always "parse_time"), (.parseInstant, always "parse_instant"),
  (.parseDuration, always "parse_duration"), (.dateToText, always "date_to_text"), (.timeToText, always "time_to_text"),
  (.instantToText, always "instant_to_text"), (.durationToText, always "duration_to_text"),
  (.parseUuid, always "parse_uuid"), (.parseUri, always "parse_uri"),
  (.lookup, always "lookup"), (.hasKey, always "has_key"), (.put, always "put"),
  (.remove, fun ts => match ts with
    | .map _ _ :: _ => some "map_remove" | .set _ :: _ => some "set_remove" | _ => none),
  (.keys, always "keys"), (.values, always "values"), (.entries, always "entries"), (.toMap, always "to_map"),
  (.has, always "has"), (.add, always "add"), (.union, always "union"), (.intersect, always "intersect"),
  (.toList, always "to_list"), (.toSet, always "to_set"),
  (.jsonAt, always "json_at"), (.asText, always "as_text"), (.asInt, always "as_int"), (.asBool, always "as_bool"),
  (.asList, always "as_list"), (.toJson, always "to_json"), (.zip, always "zip"),
  (.toHex, always "to_hex"), (.fromHex, always "from_hex"), (.toBase64, always "to_base64"), (.fromBase64, always "from_base64"),
  (.round, always "round"), (.divide, always "divide"), (.toDecimal, always "to_decimal"),
  (.parseDecimal, always "parse_decimal"), (.scale, always "scale"),
  (.toInt8, always "to_int8"), (.toInt16, always "to_int16"), (.toInt32, always "to_int32"), (.toInt64, always "to_int64"),
  (.toUInt8, always "to_uint8"), (.toUInt16, always "to_uint16"), (.toUInt32, always "to_uint32"), (.toUInt64, always "to_uint64")]

/-- The function of `ops.rs` for an operation on arguments of these types. -/
def opFn (op : Op) (ts : List Ty) : Option String := (ops.find? (·.1 == op)).bind (·.2 ts)

/-- The function of `ops.rs` for an operator whose left operand is of a scalar type. -/
def scalarOp (op : BinOp) (s : Scalar) : Option String :=
  match op, s with
  | .add, .decimal => some "decimal_add" | .sub, .decimal => some "decimal_sub" | .mul, .decimal => some "decimal_mul"
  | .add, .duration => some "duration_add" | .sub, .duration => some "duration_sub" | .mul, .duration => some "duration_mul"
  | .sub, .instant => some "instant_sub"
  | .lt, _ => some "lt" | .le, _ => some "le"
  | _, _ => none

end Emit.Rs
