import Flow.Ops
import Emit.Java.Text
/-!
The Java for each built-in operation.

Most are a method of the runtime's `Ops`, which holds each as the flow language computes it. A few are a method Java's
own library has with the same meaning for every argument.

Lean doesn't prove this text. The fixtures test it: every expected value in them is what Lean's evaluator gave.
-/
namespace Emit.Java
open Flow

/-- Java text with how tightly its outermost operator binds, so that the text around it knows when to add
parentheses. `stmts` run first. -/
structure Code where
  stmts : List String := []
  expr : String
  prec : Nat := 15

/-- The text, in parentheses when it binds less tightly than `min`. -/
def Code.at (c : Code) (min : Nat) : String := if c.prec < min then "(" ++ c.expr ++ ")" else c.expr

/-- Whether the text can be written twice without doing work twice: a name. -/
def Code.plain (c : Code) : Bool := c.prec == 15 && c.expr.toList.all (fun ch => ch.isAlphanum || ch == '_')

inductive JavaOp where
  /-- Written where it is used. -/
  | inline (render : List Code → Code)
  /-- A method of the runtime's `Ops`. -/
  | runtime (name : String)
  /-- Written where it is used, with the name of the class of a record type. -/
  | classed (of : Ty) (render : String → List Code → Code)

/-- A call of a method of the first argument on the rest. -/
def javaMethod (m : String) : JavaOp := .inline (fun
  | a :: rest => { expr := s!"{a.at 15}.{m}({", ".intercalate (rest.map (·.expr))})" }
  | [] => { expr := "" })

def javaOne (f : Code → Code) : JavaOp := .inline (fun
  | [a] => f a
  | _ => { expr := "" })

/-- The operations that have Java. `Tests/JavaEmit.lean` fails when one of the flow language's is missing. -/
def ops : List Op := [.default, .size, .split, .join]

/-- The Java for `op` on arguments of the types `ts`, or `none` when there is none. -/
def Op.java (op : Op) (ts : List Ty) : Option JavaOp :=
  if !ops.contains op then none else
  match op, ts with
  | .default, [_, _] => some (javaMethod "orElse")
  | .size, [_] => some (.runtime "size")
  | .split, _ => some (.runtime "split")
  | .join, _ => some (.runtime "join")
  | .trim, _ => some (.runtime "trim")
  | .contains, [.text, .text] | .contains, [.list _, _] => some (javaMethod "contains")
  | .startsWith, _ => some (javaMethod "startsWith")
  | .endsWith, _ => some (javaMethod "endsWith")
  | .replace, _ => some (.runtime "replace")
  | .slice, _ => some (.runtime "slice")
  | .indexOf, _ => some (.runtime "indexOf")
  | .chars, _ => some (.runtime "chars")
  | .upper, _ => some (.runtime "upper")
  | .lower, _ => some (.runtime "lower")
  | .toText, [.int] | .toText, [.bool] | .toText, [.opaque] => some (.runtime "toText")
  | .toText, [.scalar s] => if s.texted then some (.runtime "toText") else none
  | .parseInt, _ => some (.runtime "parseInt")
  | .get, [.list _, .int] | .get, [.opaque, .text] => some (.runtime "get")
  | .first, _ => some (.runtime "first")
  | .last, _ => some (.runtime "last")
  | .take, _ => some (.runtime "take")
  | .drop, _ => some (.runtime "drop")
  | .reverse, _ => some (.runtime "reverse")
  | .sort, _ => some (.runtime "sort")
  | .range, _ => some (.runtime "range")
  | .sum, _ => some (.runtime "sum")
  | .flatten, _ => some (.runtime "flatten")
  | .distinct, _ => some (.runtime "distinct")
  | .zip, [.list a, .list b] => some (.classed (Ty.pair a b) (fun cls => fun
      | [xs, ys] => { expr := s!"Ops.zip({xs.expr}, {ys.expr}, {cls}::new)" }
      | _ => { expr := "" }))
  | .div, _ => some (.runtime "div")
  | .mod, _ => some (.runtime "mod")
  | .abs, _ => some (javaMethod "abs")
  | .min, _ => some (javaMethod "min")
  | .max, _ => some (javaMethod "max")
  | .jsonAt, _ => some (.runtime "jsonAt")
  | .asText, _ => some (.runtime "asText")
  | .asInt, _ => some (.runtime "asInt")
  | .asBool, _ => some (.runtime "asBool")
  | .asList, _ => some (.runtime "asList")
  | .toJson, _ => some (.runtime "toJson")
  | .addDays, _ => some (.runtime "addDays")
  | .daysBetween, _ => some (.runtime "daysBetween")
  | .year, _ => some (.runtime "year")
  | .month, _ => some (.runtime "month")
  | .day, _ => some (.runtime "day")
  | .weekday, _ => some (.runtime "weekday")
  | .hour, _ => some (.runtime "hour")
  | .minute, _ => some (.runtime "minute")
  | .second, _ => some (.runtime "second")
  | .nanosecond, _ => some (.runtime "nanosecond")
  | .dateOf, _ => some (.runtime "dateOf")
  | .timeOf, _ => some (.runtime "timeOf")
  | .instant, _ => some (.runtime "instant")
  | .addDuration, _ => some (.runtime "addDuration")
  | .seconds, _ => some (.runtime "seconds")
  | .nanoseconds, _ => some (.runtime "nanoseconds")
  | .toSeconds, _ => some (javaMethod "seconds")
  | .toNanoseconds, _ => some (javaMethod "nanos")
  | .parseDate, _ => some (.inline (fun cs => { expr := s!"Scalars.parseDate({", ".intercalate (cs.map (·.expr))})" }))
  | .parseTime, _ => some (.inline (fun cs => { expr := s!"Scalars.parseTime({", ".intercalate (cs.map (·.expr))})" }))
  | .parseInstant, _ => some (.inline (fun cs => { expr := s!"Scalars.parseInstant({", ".intercalate (cs.map (·.expr))})" }))
  | .parseDuration, _ => some (.inline (fun cs => { expr := s!"Duration.parse({", ".intercalate (cs.map (·.expr))})" }))
  | .dateToText, _ => some (.inline (fun cs => { expr := s!"Scalars.dateText({", ".intercalate (cs.map (·.expr))})" }))
  | .timeToText, _ => some (.inline (fun cs => { expr := s!"Scalars.timeText({", ".intercalate (cs.map (·.expr))})" }))
  | .instantToText, _ => some (.inline (fun cs => { expr := s!"Scalars.instantText({", ".intercalate (cs.map (·.expr))})" }))
  | .durationToText, _ => some (javaMethod "toString")
  | .parseUuid, _ => some (.inline (fun cs => { expr := s!"Scalars.parseUuid({", ".intercalate (cs.map (·.expr))})" }))
  | .parseUri, _ => some (.inline (fun cs => { expr := s!"Uri.parse({", ".intercalate (cs.map (·.expr))})" }))
  | .lookup, [.map _ _, _] => some (.runtime "lookup")
  | .hasKey, _ => some (javaMethod "containsKey")
  | .has, _ => some (javaMethod "contains")
  | .put, _ => some (.runtime "put")
  | .remove, _ => some (.runtime "remove")
  | .keys, _ => some (.runtime "keys")
  | .values, _ => some (.runtime "values")
  | .entries, [.map k v] => some (.classed (Ty.entry k v) (fun cls => fun
      | [m] => { expr := s!"Ops.entries({m.expr}, {cls}::new)" }
      | _ => { expr := "" }))
  | .toMap, [.list (.record fs)] => some (.classed (.record fs) (fun cls => fun
      | [xs] => { expr := s!"Ops.toMap({xs.expr}, {cls}::key, {cls}::value)" }
      | _ => { expr := "" }))
  | .add, _ => some (.runtime "add")
  | .union, _ => some (.runtime "union")
  | .intersect, _ => some (.runtime "intersect")
  | .toList, _ => some (.runtime "toList")
  | .toSet, _ => some (.runtime "toSet")
  | .toHex, _ => some (javaMethod "toHex")
  | .fromHex, _ => some (.inline (fun cs => { expr := s!"Bytes.fromHex({", ".intercalate (cs.map (·.expr))})" }))
  | .toBase64, _ => some (javaMethod "toBase64")
  | .fromBase64, _ => some (.inline (fun cs => { expr := s!"Bytes.fromBase64({", ".intercalate (cs.map (·.expr))})" }))
  | .round, _ => some (.inline (fun
      | [d, n, m] => { expr := s!"Ops.round({d.expr}, {n.expr}, {m.at 15}.tag())" }
      | _ => { expr := "" }))
  | .divide, _ => some (.inline (fun
      | [a, b, n, m] => { expr := s!"Ops.divide({a.expr}, {b.expr}, {n.expr}, {m.at 15}.tag())" }
      | _ => { expr := "" }))
  | .toDecimal, _ => some (.runtime "toDecimal")
  | .parseDecimal, _ => some (.inline (fun cs => { expr := s!"Scalars.parseDecimal({", ".intercalate (cs.map (·.expr))})" }))
  | .scale, _ => some (.runtime "scale")
  | .toInt, _ => some (javaOne id)
  | .toInt8, _ => some (.runtime "toInt8")
  | .toInt16, _ => some (.runtime "toInt16")
  | .toInt32, _ => some (.runtime "toInt32")
  | .toInt64, _ => some (.runtime "toInt64")
  | .toUInt8, _ => some (.runtime "toUInt8")
  | .toUInt16, _ => some (.runtime "toUInt16")
  | .toUInt32, _ => some (.runtime "toUInt32")
  | .toUInt64, _ => some (.runtime "toUInt64")
  | _, _ => none

end Emit.Java
