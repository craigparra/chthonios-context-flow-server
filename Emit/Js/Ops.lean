import Flow.Ops
import Emit.Js.Types
/-!
The operations in JavaScript. Each is a function of `runtime.js`, chosen by the operation and the types of its
arguments, so that the code calls one function wherever Lean has one meaning.
-/
namespace Emit.Js
open Flow

/-- What an operation is in JavaScript. -/
inductive JsOp where
  /-- A function of `runtime.js`, on the arguments. -/
  | fn (name : String)
  /-- A function of `runtime.js` that makes records: it is given the record's class first. -/
  | classed (of : Ty) (name : String)
  /-- A function of `runtime.js` that rounds: it is given the class of each way to round first. -/
  | rounding (name : String)

/-- The JavaScript for `op` on arguments of the types `ts`, or `none` when there is none. -/
def Op.js (op : Op) (ts : List Ty) : Option JsOp :=
  let fn := fun (name : String) => some (JsOp.fn name)
  match op, ts with
  | .default, [_, d] => fn (if nullable d then "orElseSome" else "orElse")
  | .size, [.text] => fn "sizeText"
  | .size, [.scalar .bytes] => fn "sizeBytes"
  | .size, [.map _ _] | .size, [.set _] => fn "sizeOf"
  | .split, _ => fn "split"
  | .join, _ => fn "join"
  | .trim, _ => fn "trim"
  | .contains, [.text, .text] => fn "containsText"
  | .contains, [.list _, _] => fn "containsItem"
  | .startsWith, _ => fn "startsWith"
  | .endsWith, _ => fn "endsWith"
  | .replace, _ => fn "replaceText"
  | .slice, [.text, _, _] => fn "sliceText"
  | .slice, [.scalar .bytes, _, _] => fn "sliceBytes"
  | .indexOf, [.text, .text] => fn "indexOfText"
  | .indexOf, [.list _, _] => fn "indexOfItem"
  | .chars, _ => fn "chars"
  | .upper, _ => fn "upper"
  | .lower, _ => fn "lower"
  | .toText, [.int] => fn "textOf"
  | .toText, [.bool] => fn "textOfBool"
  | .toText, [.opaque] => fn "textOfJson"
  | .toText, [.scalar s] =>
    if s.sized || s == .decimal then fn "textOf"
    else if s == .uuid || s == .uri then fn "same"
    else none
  | .parseInt, _ => fn "parseWhole"
  | .get, [.list t, .int] => fn (if nullable t then "getItemSome" else "getItem")
  | .get, [.opaque, .text] => fn "jsonGet"
  | .first, [.list t] => fn (if nullable t then "firstSome" else "first")
  | .last, [.list t] => fn (if nullable t then "lastSome" else "last")
  | .take, _ => fn "take"
  | .drop, _ => fn "drop"
  | .reverse, _ => fn "reverse"
  | .sort, _ => fn "sort"
  | .range, _ => fn "range"
  | .sum, _ => fn "sum"
  | .flatten, _ => fn "flatten"
  | .distinct, _ => fn "distinct"
  | .zip, [.list a, .list b] => some (.classed (Ty.pair a b) "zip")
  | .div, _ => fn "div"
  | .mod, _ => fn "mod"
  | .abs, _ => fn "abs"
  | .min, _ => fn "min"
  | .max, _ => fn "max"
  | .jsonAt, _ => fn "jsonAt"
  | .asText, _ => fn "asText"
  | .asInt, _ => fn "asInt"
  | .asBool, _ => fn "asBool"
  | .asList, _ => fn "asList"
  | .toJson, _ => fn "jsonOfText"
  | .addDays, _ => fn "addDays"
  | .daysBetween, _ => fn "daysBetween"
  | .year, _ => fn "yearOf"
  | .month, _ => fn "monthOf"
  | .day, _ => fn "dayOf"
  | .weekday, _ => fn "weekdayOf"
  | .hour, _ => fn "hourOf"
  | .minute, _ => fn "minuteOf"
  | .second, _ => fn "secondOf"
  | .nanosecond, _ => fn "nanosecondOf"
  | .dateOf, _ => fn "dateOf"
  | .timeOf, _ => fn "timeOf"
  | .instant, _ => fn "instantOf"
  | .addDuration, _ => fn "addDuration"
  | .seconds, _ => fn "seconds"
  | .nanoseconds, _ => fn "nanoseconds"
  | .toSeconds, _ => fn "toSeconds"
  | .toNanoseconds, _ => fn "toNanoseconds"
  | .parseDate, _ => fn "parseDate"
  | .parseTime, _ => fn "parseTime"
  | .parseInstant, _ => fn "parseInstant"
  | .parseDuration, _ => fn "parseDuration"
  | .dateToText, _ | .timeToText, _ | .instantToText, _ | .durationToText, _ => fn "textOf"
  | .parseUuid, _ => fn "parseUuid"
  | .parseUri, _ => fn "parseUri"
  | .lookup, [.map _ v, _] => fn (if nullable v then "lookupSome" else "lookup")
  | .hasKey, _ => fn "hasKey"
  | .put, _ => fn "put"
  | .remove, [.map _ _, _] => fn "removeKey"
  | .remove, [.set _, _] => fn "removeItem"
  | .keys, _ => fn "keys"
  | .values, _ => fn "values"
  | .entries, [.map k v] => some (.classed (Ty.entry k v) "entries")
  | .toMap, _ => fn "toMap"
  | .has, _ => fn "has"
  | .add, _ => fn "add"
  | .union, _ => fn "union"
  | .intersect, _ => fn "intersect"
  | .toList, _ => fn "toList"
  | .toSet, _ => fn "toSet"
  | .toHex, _ => fn "toHex"
  | .fromHex, _ => fn "fromHex"
  | .toBase64, _ => fn "toBase64"
  | .fromBase64, _ => fn "fromBase64"
  | .round, _ => some (.rounding "roundDecimal")
  | .divide, _ => some (.rounding "divide")
  | .toDecimal, _ => fn "toDecimal"
  | .parseDecimal, _ => fn "parseDecimal"
  | .scale, _ => fn "scaleOf"
  | .toInt, _ => fn "same"
  | .toInt8, _ => fn "toInt8"
  | .toInt16, _ => fn "toInt16"
  | .toInt32, _ => fn "toInt32"
  | .toInt64, _ => fn "toInt64"
  | .toUInt8, _ => fn "toUInt8"
  | .toUInt16, _ => fn "toUInt16"
  | .toUInt32, _ => fn "toUInt32"
  | .toUInt64, _ => fn "toUInt64"
  | _, _ => none

end Emit.Js
