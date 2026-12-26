import Flow.Ops
import Emit.Py.Text
/-!
The Python for each built-in operation.

Lean doesn't prove this text. The fixtures test it: every expected value in them is what Lean's evaluator gave. An
operation is here only once some emitted package's fixtures exercise it.
-/
namespace Emit.Py
open Flow

/-- Python text with how tightly its outermost operator binds, so that the text around it knows when to add
parentheses. `stmts` run first. -/
structure Code where
  stmts : List String := []
  expr : String
  prec : Nat := 15

/-- The text, in parentheses when it binds less tightly than `min`. -/
def Code.at (c : Code) (min : Nat) : String := if c.prec < min then "(" ++ c.expr ++ ")" else c.expr

/-- Whether the text can be written twice without doing work twice: a name, or a field of one. -/
def Code.plain (c : Code) : Bool := c.prec == 15 && c.expr.toList.all (fun ch => ch.isAlphanum || ch == '_' || ch == '.')

inductive PyOp where
  /-- Written where it is used. -/
  | inline (render : List Code → Code)
  /-- A function of `_runtime.py`, by its name in `opFunctions`. -/
  | runtime (name : String)
  /-- Written where it is used, with the name of the class of a record type. -/
  | classed (of : Ty) (render : String → List Code → Code)

structure OpFn where
  name : String
  /-- The blocks of `_runtime.py` it uses. -/
  deps : List String := []
  imports : List String := []
  source : String

/-- A whole number brought into a sized type, or nothing. -/
def sizedFn (s : Scalar) : OpFn :=
  let (lo, hi) := s.range?.getD (0, 0)
  let name := "to_" ++ s.name.toLower
  { name, source := s!"def {name}(number: int) -> int | None:\n    \"\"\"The number as {if s.name.startsWith "I" then "an" else "a"} {s.name}, or None when it is outside {lo} to {hi}.\"\"\"\n    return number if {lo} <= number <= {hi} else None" }

/-- The functions of `_runtime.py` that operations call. Each says in a line what it gives. -/
def opFunctions : List OpFn := [
  { name := "default", deps := [], imports := [], source := r#"
def default(value, otherwise):
    """The value, or `otherwise` when there is none."""
    return otherwise if value is None else value
"# },
  { name := "default_some", deps := ["Some"], imports := [], source := r#"
def default_some(value, otherwise):
    """What a Some holds, or `otherwise` when there is none."""
    return otherwise if value is None else value.value
"# },
  { name := "split", deps := [], imports := [], source := r#"
def split(text: str, delimiter: str) -> list[str]:
    """The pieces between each delimiter, empty ones too. An empty delimiter gives the text whole."""
    return [text] if delimiter == "" else text.split(delimiter)
"# },
  { name := "replace", deps := [], imports := [], source := r#"
def replace(text: str, old: str, new: str) -> str:
    """The text with each `old`, left to right, become `new`. An empty `old` changes nothing."""
    return text if old == "" else text.replace(old, new)
"# },
  { name := "sliced", deps := [], imports := [], source := r#"
def sliced(items, start: int, end: int):
    """The code points of a text, or the bytes, from `start` up to and not `end`, each brought into what is there."""
    return items[max(start, 0):max(end, 0)]
"# },
  { name := "index_of_text", deps := [], imports := [], source := r#"
def index_of_text(text: str, part: str) -> int | None:
    """Where `part` first starts in the text, counting code points from 0, or None when it is nowhere."""
    at = text.find(part)
    return None if at < 0 else at
"# },
  { name := "index_of", deps := [], imports := [], source := r#"
def index_of(items: list, item) -> int | None:
    """Where `item` first is in the list, counting from 0, or None when it is nowhere."""
    for at, other in enumerate(items):
        if other == item:
            return at
    return None
"# },
  { name := "upper", deps := [], imports := [], source := r#"
def upper(text: str) -> str:
    """The text with a to z as A to Z, and every other character as it is."""
    return "".join(chr(ord(c) - 32) if "a" <= c <= "z" else c for c in text)
"# },
  { name := "lower", deps := [], imports := [], source := r#"
def lower(text: str) -> str:
    """The text with A to Z as a to z, and every other character as it is."""
    return "".join(chr(ord(c) + 32) if "A" <= c <= "Z" else c for c in text)
"# },
  { name := "parse_int", deps := [], imports := [], source := r#"
def parse_int(text: str) -> int | None:
    """The whole number the text spells with the digits 0 to 9, after a `-` or none, or None."""
    digits = text[1:] if text.startswith("-") else text
    if digits == "" or any(c not in "0123456789" for c in digits):
        return None
    return int(text)
"# },
  { name := "get", deps := [], imports := [], source := r#"
def get(items: list, at: int):
    """The element at `at`, counting from 0, or None when there is none there."""
    return items[at] if 0 <= at < len(items) else None
"# },
  { name := "get_some", deps := ["Some"], imports := [], source := r#"
def get_some(items: list, at: int):
    """The element at `at`, counting from 0, in a Some, or None when there is none there."""
    return Some(items[at]) if 0 <= at < len(items) else None
"# },
  { name := "first", deps := [], imports := [], source := r#"
def first(items: list):
    """The first element, or None when the list is empty."""
    return items[0] if items else None
"# },
  { name := "first_some", deps := ["Some"], imports := [], source := r#"
def first_some(items: list):
    """The first element, in a Some, or None when the list is empty."""
    return Some(items[0]) if items else None
"# },
  { name := "last", deps := [], imports := [], source := r#"
def last(items: list):
    """The last element, or None when the list is empty."""
    return items[-1] if items else None
"# },
  { name := "last_some", deps := ["Some"], imports := [], source := r#"
def last_some(items: list):
    """The last element, in a Some, or None when the list is empty."""
    return Some(items[-1]) if items else None
"# },
  { name := "distinct", deps := [], imports := [], source := r#"
def distinct(items: list) -> list:
    """The list without the later copies of an element."""
    kept: list = []
    for item in items:
        if item not in kept:
            kept.append(item)
    return kept
"# },
  { name := "div", deps := [], imports := [], source := r#"
def div(a: int, b: int) -> int | None:
    """`a` divided by `b` and rounded down, or None when `b` is 0."""
    return None if b == 0 else a // b
"# },
  { name := "mod", deps := [], imports := [], source := r#"
def mod(a: int, b: int) -> int | None:
    """What is left of `a` after `div(a, b)` of `b`, with the sign of `b`, or None when `b` is 0."""
    return None if b == 0 else a % b
"# },
  { name := "lookup", deps := [], imports := [], source := r#"
def lookup(entries: dict, key):
    """The value of a key, or None when the map has no such key."""
    return entries.get(key)
"# },
  { name := "lookup_some", deps := ["Some"], imports := [], source := r#"
def lookup_some(entries: dict, key):
    """The value of a key, in a Some, or None when the map has no such key."""
    return Some(entries[key]) if key in entries else None
"# },
  { name := "put", deps := [], imports := [], source := r#"
def put(entries: dict, key, value) -> dict:
    """The map with the key at the value, in place of any value it had."""
    return {**entries, key: value}
"# },
  { name := "removed", deps := [], imports := [], source := r#"
def removed(entries: dict, key) -> dict:
    """The map without the key."""
    return {other: value for other, value in entries.items() if other != key}
"# },
  { name := "values", deps := [], imports := [], source := r#"
def values(entries: dict) -> list:
    """The map's values, in the order of their keys."""
    return [entries[key] for key in sorted(entries)]
"# },
  { name := "json_get", deps := ["Json"], imports := [], source := r#"
def json_get(j: Json, name: str) -> Json | None:
    """The value of an object's name, or None when the JSON isn't an object or has no such name."""
    held = loads(j.text)
    return Json.from_json(held[name]) if isinstance(held, dict) and name in held else None
"# },
  { name := "json_at", deps := ["Json"], imports := [], source := r#"
def json_at(j: Json, at: int) -> Json | None:
    """The element of an array at `at`, counting from 0, or None when the JSON isn't an array or is too short."""
    held = loads(j.text)
    return Json.from_json(held[at]) if isinstance(held, list) and 0 <= at < len(held) else None
"# },
  { name := "as_text", deps := ["Json"], imports := [], source := r#"
def as_text(j: Json) -> str | None:
    """The text, when the JSON is a string, or None."""
    held = loads(j.text)
    return held if isinstance(held, str) else None
"# },
  { name := "as_int", deps := ["Json"], imports := [], source := r#"
def as_int(j: Json) -> int | None:
    """The whole number, when the JSON is a number that is whole however it is written, or None."""
    held = loads(j.text)
    if isinstance(held, bool) or not isinstance(held, (int, decimal.Decimal)):
        return None
    whole = int(held)
    return whole if whole == held else None
"# },
  { name := "as_bool", deps := ["Json"], imports := [], source := r#"
def as_bool(j: Json) -> bool | None:
    """True or false, when the JSON is one of them, or None."""
    held = loads(j.text)
    return held if isinstance(held, bool) else None
"# },
  { name := "as_list", deps := ["Json"], imports := [], source := r#"
def as_list(j: Json) -> list[Json] | None:
    """The elements, when the JSON is an array, or None."""
    held = loads(j.text)
    return [Json.from_json(item) for item in held] if isinstance(held, list) else None
"# },
  { name := "json_of", deps := ["Json"], imports := [], source := r#"
def json_of(text: str) -> Json | None:
    """The JSON a text holds, or None when it isn't JSON."""
    return Json.parse(text)
"# },
  { name := "add_days", deps := ["Date"], imports := [], source := r#"
def add_days(day: Date, days: int) -> Date | None:
    """The day that many days on, or None when it is outside years 1 to 9999."""
    return Date(day.days + days) if Date._holds(day.days + days) else None
"# },
  { name := "year_of", deps := ["Date"], imports := [], source := r#"
def year_of(day: Date) -> int:
    """The year of a day."""
    return _civil(day.days)[0]
"# },
  { name := "month_of", deps := ["Date"], imports := [], source := r#"
def month_of(day: Date) -> int:
    """The month of a day, 1 to 12."""
    return _civil(day.days)[1]
"# },
  { name := "day_of", deps := ["Date"], imports := [], source := r#"
def day_of(day: Date) -> int:
    """The day of the month, 1 to 31."""
    return _civil(day.days)[2]
"# },
  { name := "weekday_of", deps := ["Date"], imports := [], source := r#"
def weekday_of(day: Date) -> int:
    """The day of the week, 1 for Monday to 7 for Sunday."""
    return (day.days + 3) % 7 + 1
"# },
  { name := "hour_of", deps := ["Time"], imports := [], source := r#"
def hour_of(time: Time) -> int:
    """The hour of a time of day, 0 to 23."""
    return time.nanos // 3_600_000_000_000
"# },
  { name := "minute_of", deps := ["Time"], imports := [], source := r#"
def minute_of(time: Time) -> int:
    """The minute of the hour, 0 to 59."""
    return time.nanos // 60_000_000_000 % 60
"# },
  { name := "second_of", deps := ["Time"], imports := [], source := r#"
def second_of(time: Time) -> int:
    """The second of the minute, 0 to 59."""
    return time.nanos // _NANOS_PER_SECOND % 60
"# },
  { name := "nanosecond_of", deps := ["Time"], imports := [], source := r#"
def nanosecond_of(time: Time) -> int:
    """The nanosecond of the second."""
    return time.nanos % _NANOS_PER_SECOND
"# },
  { name := "date_of", deps := ["Instant", "Date"], imports := [], source := r#"
def date_of(moment: Instant) -> Date:
    """The day of an instant, at UTC."""
    return Date(moment.nanos // _NANOS_PER_DAY)
"# },
  { name := "time_of", deps := ["Instant", "Time"], imports := [], source := r#"
def time_of(moment: Instant) -> Time:
    """The time of day of an instant, at UTC."""
    return Time(moment.nanos % _NANOS_PER_DAY)
"# },
  { name := "instant_of", deps := ["Instant", "Date", "Time"], imports := [], source := r#"
def instant_of(day: Date, time: Time) -> Instant:
    """The instant of a time of a day, at UTC."""
    return Instant(day.days * _NANOS_PER_DAY + time.nanos)
"# },
  { name := "add_duration", deps := ["Instant", "Duration"], imports := [], source := r#"
def add_duration(moment: Instant, length: Duration) -> Instant | None:
    """The instant that long after, or None when it is outside years 1 to 9999."""
    nanos = moment.nanos + length.nanos
    return Instant(nanos) if Instant._holds(nanos) else None
"# },
  { name := "seconds", deps := ["Duration"], imports := [], source := r#"
def seconds(number: int) -> Duration:
    """That many seconds."""
    return Duration(number * _NANOS_PER_SECOND)
"# },
  { name := "nanoseconds", deps := ["Duration"], imports := [], source := r#"
def nanoseconds(number: int) -> Duration:
    """That many nanoseconds."""
    return Duration(number)
"# },
  { name := "parse_date", deps := ["Date"], imports := [], source := r#"
def parse_date(text: str) -> Date | None:
    """The day a text writes, as "2026-12-23", or None."""
    return Date.parse(text)
"# },
  { name := "parse_time", deps := ["Time"], imports := [], source := r#"
def parse_time(text: str) -> Time | None:
    """The time of day a text writes, as "13:05:00.5", or None."""
    return Time.parse(text)
"# },
  { name := "parse_instant", deps := ["Instant"], imports := [], source := r#"
def parse_instant(text: str) -> Instant | None:
    """The instant a text writes, as "2026-12-23T13:05:00Z", or None."""
    return Instant.parse(text)
"# },
  { name := "parse_duration", deps := ["Duration"], imports := [], source := r#"
def parse_duration(text: str) -> Duration | None:
    """The length of time a text writes, as "PT90S", or None."""
    return Duration.parse(text)
"# },
  { name := "parse_uuid", deps := ["Uuid"], imports := [], source := r#"
def parse_uuid(text: str) -> str | None:
    """The UUID a text writes in either case, in lower case, or None."""
    lowered = "".join(chr(ord(c) + 32) if "A" <= c <= "Z" else c for c in text)
    return lowered if is_uuid(lowered) else None
"# },
  { name := "parse_uri", deps := ["Uri"], imports := [], source := r#"
def parse_uri(text: str) -> str | None:
    """The text, when it is a URI, or None."""
    return text if is_uri(text) else None
"# },
  { name := "from_hex", deps := [], imports := ["import re"], source := r#"
def from_hex(text: str) -> bytes | None:
    """The bytes a text writes as two hex digits each, in either case, or None."""
    return bytes.fromhex(text) if re.fullmatch(r"(?:[0-9a-fA-F]{2})*", text) else None
"# },
  { name := "to_base64", deps := [], imports := ["import base64"], source := r#"
def to_base64(data: bytes) -> str:
    """The bytes as Base64, in the standard alphabet with padding."""
    return base64.b64encode(data).decode("ascii")
"# },
  { name := "from_base64", deps := [], imports := ["import base64"], source := r#"
def from_base64(text: str) -> bytes | None:
    """The bytes a text writes as Base64, or None. Only the one text `to_base64` gives for the bytes is read."""
    try:
        found = base64.b64decode(text, validate=True)
    except ValueError:
        return None
    return found if base64.b64encode(found).decode("ascii") == text else None
"# },
  { name := "_round_div", deps := [], imports := [], source := r#"
def _round_div(num: int, den: int, mode: object) -> int:
    """`num / den` as a whole number, rounded as the mode says. `den` isn't 0. Down is toward zero and Up away from
    it. HalfUp sends a tie away from zero, and HalfEven to the even one."""
    if den < 0:
        num, den = -num, -den
    q, r = divmod(num, den)
    if r == 0:
        return q
    # The mode is a case of Rounding: its class is named after the case, with a number when the name was taken.
    name = type(mode).__name__.rstrip("0123456789")
    if name == "Floor":
        return q
    if name == "Ceiling":
        return q + 1
    if name == "Down":
        return q + 1 if num < 0 else q
    if name == "Up":
        return q if num < 0 else q + 1
    if 2 * r != den:
        return q if 2 * r < den else q + 1
    if name == "HalfUp":
        return q if num < 0 else q + 1
    if name == "HalfEven":
        return q if q % 2 == 0 else q + 1
    raise ValueError(f"not a way to round: {mode!r}")
"# },
  { name := "round_decimal", deps := ["Decimal", "_round_div"], imports := [], source := r#"
def round_decimal(value: Decimal, scale: int, mode: object) -> Decimal:
    """The decimal at `scale` places, rounded as the mode says. A scale below 0 is 0, and a larger scale adds zeros."""
    places = max(scale, 0)
    if value.scale <= places:
        return Decimal(value.unscaled * 10 ** (places - value.scale), places)
    return Decimal(_round_div(value.unscaled, 10 ** (value.scale - places), mode), places)
"# },
  { name := "divide", deps := ["Decimal", "_round_div"], imports := [], source := r#"
def divide(a: Decimal, b: Decimal, scale: int, mode: object) -> Decimal | None:
    """`a / b` at `scale` places, rounded as the mode says, or None when `b` is zero. A scale below 0 is 0."""
    if b.unscaled == 0:
        return None
    places = max(scale, 0)
    return Decimal(_round_div(a.unscaled * 10 ** (b.scale + places), b.unscaled * 10 ** a.scale, mode), places)
"# },
  { name := "to_decimal", deps := ["Decimal"], imports := [], source := r#"
def to_decimal(number: int) -> Decimal:
    """The whole number as a decimal with no places."""
    return Decimal(number, 0)
"# },
  { name := "parse_decimal", deps := ["Decimal"], imports := [], source := r#"
def parse_decimal(text: str) -> Decimal | None:
    """The decimal a text writes, as "12.50", or None."""
    return Decimal.parse(text)
"# }] ++ (Scalar.all.filter (·.sized)).map sizedFn

mutual
/-- Every operation an expression calls. -/
partial def opsCalled : Expr → List Op
  | .lit _ | .scalar _ _ | .var _ => []
  | .field e _ | .tag _ e | .not e | .length e => opsCalled e
  | .record fs => fieldOps fs
  | .ite c a b => opsCalled c ++ opsCalled a ++ opsCalled b
  | .matchOn e arms => opsCalled e ++ armOps arms
  | .letIn _ v b => opsCalled v ++ opsCalled b
  | .bin _ l r => opsCalled l ++ opsCalled r
  | .listOp _ xs _ b => opsCalled xs ++ opsCalled b
  | .fold xs i _ _ b => opsCalled xs ++ opsCalled i ++ opsCalled b
  | .listLit es | .provided _ _ _ es => exprsOps es
  | .call op es => op :: exprsOps es
partial def exprsOps : Exprs → List Op
  | .nil => []
  | .cons e rest => opsCalled e ++ exprsOps rest
partial def fieldOps : EFields → List Op
  | .nil => []
  | .cons _ e rest => opsCalled e ++ fieldOps rest
partial def armOps : Arms → List Op
  | .nil => []
  | .cons _ _ b rest => opsCalled b ++ armOps rest
end

/-- Types to try each operation on: the plain ones, a list and an optional of each, and a few maps, sets and lists of
entries, of lists and of optionals. -/
def probeTypes : List Ty :=
  let plain := [Ty.bool, .int, .text, .opaque] ++ Scalar.all.map Ty.scalar ++ [Ty.rounding]
  plain ++ plain.map Ty.list ++ plain.map Ty.opt
    ++ [.map .text .int, .map .int .text, .map (.scalar .date) .opaque, .set .int, .set .text, .set (.scalar .uuid),
        .list (Ty.entry .text .int), .list (Ty.entry .int .text), .list (.list .int), .list (Ty.opt .int), Ty.opt (Ty.opt .int)]

/-- A call of a Python function on the arguments. -/
def pyCall (fn : String) : PyOp := .inline (fun cs => { expr := s!"{fn}({", ".intercalate (cs.map (·.expr))})" })

/-- A call of a method of the first argument on the rest. -/
def pyMethod (m : String) : PyOp := .inline (fun
  | a :: rest => { expr := s!"{a.at 15}.{m}({", ".intercalate (rest.map (·.expr))})" }
  | [] => { expr := "" })

def pyOne (f : Code → Code) : PyOp := .inline (fun
  | [a] => f a
  | _ => { expr := "" })

def pyTwo (f : Code → Code → Code) : PyOp := .inline (fun
  | [a, b] => f a b
  | _ => { expr := "" })

/-- Whether an optional of the type needs a `Some`: the type's own values can be `None`. -/
def wraps (t : Ty) : Bool := t.optOf?.isSome

/-- The Python for `op` on arguments of the types `ts`, or `none` when there is none yet. An operation is written
where it is used when Python has one expression that means the same for every argument, and is a function of
`_runtime.py` otherwise. -/
def Op.python (op : Op) (ts : List Ty) (args : List Code) : Option PyOp :=
  match op, ts with
  | .default, [_, d] =>
    if wraps d then some (.runtime "default_some")
    else match args with
    | [o, _] =>
      if o.plain then some (pyTwo (fun o d => { expr := s!"{o.expr} if {o.expr} is not None else {d.at 1}", prec := 1 }))
      else some (.runtime "default")
    | _ => none
  | .size, [_] => some (pyCall "len")
  | .split, _ => some (.runtime "split")
  | .join, _ => some (pyTwo (fun parts d => { expr := s!"{d.at 15}.join({parts.expr})" }))
  | .trim, _ => some (pyOne (fun s => { expr := s!"{s.at 15}.strip(\" \\t\\r\\n\")" }))
  | .contains, [.text, .text] | .contains, [.list _, _] =>
    some (pyTwo (fun whole part => { expr := s!"{part.at 6} in {whole.at 6}", prec := 5 }))
  | .startsWith, _ => some (pyMethod "startswith")
  | .endsWith, _ => some (pyMethod "endswith")
  | .replace, _ => some (.runtime "replace")
  | .slice, _ => some (.runtime "sliced")
  | .indexOf, [.text, .text] => some (.runtime "index_of_text")
  | .indexOf, [.list _, _] => some (.runtime "index_of")
  | .chars, _ => some (pyCall "list")
  | .upper, _ => some (.runtime "upper")
  | .lower, _ => some (.runtime "lower")
  | .toText, [.int] => some (pyCall "str")
  | .toText, [.bool] => some (pyOne (fun b => { expr := s!"\"true\" if {b.at 2} else \"false\"", prec := 1 }))
  | .toText, [.opaque] => some (pyOne (fun j => { expr := s!"{j.at 15}.text" }))
  | .toText, [.scalar s] =>
    if s.sized || s == .decimal then some (pyCall "str")
    else if s == .uuid || s == .uri then some (pyOne id)
    else none
  | .parseInt, _ => some (.runtime "parse_int")
  | .get, [.list t, .int] => some (.runtime (if wraps t then "get_some" else "get"))
  | .first, [.list t] => some (.runtime (if wraps t then "first_some" else "first"))
  | .last, [.list t] => some (.runtime (if wraps t then "last_some" else "last"))
  | .take, _ => some (pyTwo (fun xs n => { expr := s!"{xs.at 15}[:max({n.expr}, 0)]" }))
  | .drop, _ => some (pyTwo (fun xs n => { expr := s!"{xs.at 15}[max({n.expr}, 0):]" }))
  | .reverse, _ => some (pyOne (fun xs => { expr := s!"{xs.at 15}[::-1]" }))
  | .sort, _ => some (pyCall "sorted")
  | .range, _ => some (pyTwo (fun a b => { expr := s!"list(range({a.expr}, {b.expr}))" }))
  | .sum, _ => some (pyCall "sum")
  | .flatten, _ => some (pyOne (fun xss => { expr := s!"[item for part in {xss.at 2} for item in part]" }))
  | .distinct, _ => some (.runtime "distinct")
  | .zip, [.list a, .list b] => some (.classed (Ty.pair a b) (fun cls => fun
      | [xs, ys] => { expr := s!"[{cls}(first=a, second=b) for a, b in zip({xs.expr}, {ys.expr})]" }
      | _ => { expr := "" }))
  | .div, _ => some (.runtime "div")
  | .mod, _ => some (.runtime "mod")
  | .abs, _ => some (pyCall "abs")
  | .min, _ => some (pyCall "min")
  | .max, _ => some (pyCall "max")
  | .get, [.opaque, .text] => some (.runtime "json_get")
  | .jsonAt, _ => some (.runtime "json_at")
  | .asText, _ => some (.runtime "as_text")
  | .asInt, _ => some (.runtime "as_int")
  | .asBool, _ => some (.runtime "as_bool")
  | .asList, _ => some (.runtime "as_list")
  | .toJson, _ => some (.runtime "json_of")
  | .addDays, _ => some (.runtime "add_days")
  | .daysBetween, _ => some (pyTwo (fun a b => { expr := s!"{b.at 15}.days - {a.at 15}.days", prec := 9 }))
  | .year, _ => some (.runtime "year_of")
  | .month, _ => some (.runtime "month_of")
  | .day, _ => some (.runtime "day_of")
  | .weekday, _ => some (.runtime "weekday_of")
  | .hour, _ => some (.runtime "hour_of")
  | .minute, _ => some (.runtime "minute_of")
  | .second, _ => some (.runtime "second_of")
  | .nanosecond, _ => some (.runtime "nanosecond_of")
  | .dateOf, _ => some (.runtime "date_of")
  | .timeOf, _ => some (.runtime "time_of")
  | .instant, _ => some (.runtime "instant_of")
  | .addDuration, _ => some (.runtime "add_duration")
  | .seconds, _ => some (.runtime "seconds")
  | .nanoseconds, _ => some (.runtime "nanoseconds")
  | .toSeconds, _ => some (pyOne (fun d => { expr := s!"{d.at 15}.nanos // 1000000000", prec := 10 }))
  | .toNanoseconds, _ => some (pyOne (fun d => { expr := s!"{d.at 15}.nanos" }))
  | .parseDate, _ => some (.runtime "parse_date")
  | .parseTime, _ => some (.runtime "parse_time")
  | .parseInstant, _ => some (.runtime "parse_instant")
  | .parseDuration, _ => some (.runtime "parse_duration")
  | .dateToText, _ | .timeToText, _ | .instantToText, _ | .durationToText, _ => some (pyCall "str")
  | .parseUuid, _ => some (.runtime "parse_uuid")
  | .parseUri, _ => some (.runtime "parse_uri")
  | .lookup, [.map _ v, _] => some (.runtime (if wraps v then "lookup_some" else "lookup"))
  | .hasKey, _ | .has, _ => some (pyTwo (fun whole part => { expr := s!"{part.at 6} in {whole.at 6}", prec := 5 }))
  | .put, _ => some (.runtime "put")
  | .remove, [.map _ _, _] => some (.runtime "removed")
  | .remove, [.set _, _] => some (pyTwo (fun s x => { expr := s!"{s.at 15}.difference([{x.expr}])" }))
  | .keys, _ | .toList, _ => some (pyCall "sorted")
  | .values, _ => some (.runtime "values")
  | .entries, [.map k v] => some (.classed (Ty.entry k v) (fun cls => fun
      | [m] => { expr := s!"[{cls}(key=key, value=value) for key, value in sorted({m.at 15}.items())]" }
      | _ => { expr := "" }))
  | .toMap, _ => some (pyOne (fun xs => { expr := "{" ++ s!"entry.key: entry.value for entry in {xs.at 2}" ++ "}" }))
  | .add, _ => some (pyTwo (fun s x => { expr := s!"{s.at 15}.union([{x.expr}])" }))
  | .union, _ => some (pyMethod "union")
  | .intersect, _ => some (pyMethod "intersection")
  | .toSet, _ => some (pyCall "frozenset")
  | .toHex, _ => some (pyOne (fun b => { expr := s!"{b.at 15}.hex()" }))
  | .fromHex, _ => some (.runtime "from_hex")
  | .toBase64, _ => some (.runtime "to_base64")
  | .fromBase64, _ => some (.runtime "from_base64")
  | .round, _ => some (.runtime "round_decimal")
  | .divide, _ => some (.runtime "divide")
  | .toDecimal, _ => some (.runtime "to_decimal")
  | .parseDecimal, _ => some (.runtime "parse_decimal")
  | .scale, _ => some (pyOne (fun d => { expr := s!"{d.at 15}.scale" }))
  | .toInt, _ => some (pyOne id)
  | .toInt8, _ => some (.runtime "to_int8")
  | .toInt16, _ => some (.runtime "to_int16")
  | .toInt32, _ => some (.runtime "to_int32")
  | .toInt64, _ => some (.runtime "to_int64")
  | .toUInt8, _ => some (.runtime "to_uint8")
  | .toUInt16, _ => some (.runtime "to_uint16")
  | .toUInt32, _ => some (.runtime "to_uint32")
  | .toUInt64, _ => some (.runtime "to_uint64")
  | _, _ => none

end Emit.Py
