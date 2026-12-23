import Flow.Ops
import Emit.Py
/-!
The Python for each built-in operation.

Lean doesn't prove this text. The fixtures test it: every expected value in them is what Lean's evaluator gave. An
operation is here only once some emitted package's fixtures exercise it.
-/
namespace Emit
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

/-- The functions of `_runtime.py` that operations call: the name, the blocks it uses, and the source. Each says in a
line what it gives. -/
def opFunctions : List (String × List String × String) := [
  ("default", [], r#"
def default(value, otherwise):
    """The value, or `otherwise` when there is none."""
    return otherwise if value is None else value
"#),
  ("default_some", ["Some"], r#"
def default_some(value, otherwise):
    """What a Some holds, or `otherwise` when there is none."""
    return otherwise if value is None else value.value
"#),
  ("split", [], r#"
def split(text: str, delimiter: str) -> list[str]:
    """The pieces between each delimiter, empty ones too. An empty delimiter gives the text whole."""
    return [text] if delimiter == "" else text.split(delimiter)
"#),
  ("replace", [], r#"
def replace(text: str, old: str, new: str) -> str:
    """The text with each `old`, left to right, become `new`. An empty `old` changes nothing."""
    return text if old == "" else text.replace(old, new)
"#),
  ("sliced", [], r#"
def sliced(items, start: int, end: int):
    """The code points of a text, or the bytes, from `start` up to and not `end`, each brought into what is there."""
    return items[max(start, 0):max(end, 0)]
"#),
  ("index_of_text", [], r#"
def index_of_text(text: str, part: str) -> int | None:
    """Where `part` first starts in the text, counting code points from 0, or None when it is nowhere."""
    at = text.find(part)
    return None if at < 0 else at
"#),
  ("index_of", [], r#"
def index_of(items: list, item) -> int | None:
    """Where `item` first is in the list, counting from 0, or None when it is nowhere."""
    for at, other in enumerate(items):
        if other == item:
            return at
    return None
"#),
  ("upper", [], r#"
def upper(text: str) -> str:
    """The text with a to z as A to Z, and every other character as it is."""
    return "".join(chr(ord(c) - 32) if "a" <= c <= "z" else c for c in text)
"#),
  ("lower", [], r#"
def lower(text: str) -> str:
    """The text with A to Z as a to z, and every other character as it is."""
    return "".join(chr(ord(c) + 32) if "A" <= c <= "Z" else c for c in text)
"#),
  ("parse_int", [], r#"
def parse_int(text: str) -> int | None:
    """The whole number the text spells with the digits 0 to 9, after a `-` or none, or None."""
    digits = text[1:] if text.startswith("-") else text
    if digits == "" or any(c not in "0123456789" for c in digits):
        return None
    return int(text)
"#),
  ("get", [], r#"
def get(items: list, at: int):
    """The element at `at`, counting from 0, or None when there is none there."""
    return items[at] if 0 <= at < len(items) else None
"#),
  ("get_some", ["Some"], r#"
def get_some(items: list, at: int):
    """The element at `at`, counting from 0, in a Some, or None when there is none there."""
    return Some(items[at]) if 0 <= at < len(items) else None
"#),
  ("first", [], r#"
def first(items: list):
    """The first element, or None when the list is empty."""
    return items[0] if items else None
"#),
  ("first_some", ["Some"], r#"
def first_some(items: list):
    """The first element, in a Some, or None when the list is empty."""
    return Some(items[0]) if items else None
"#),
  ("last", [], r#"
def last(items: list):
    """The last element, or None when the list is empty."""
    return items[-1] if items else None
"#),
  ("last_some", ["Some"], r#"
def last_some(items: list):
    """The last element, in a Some, or None when the list is empty."""
    return Some(items[-1]) if items else None
"#),
  ("distinct", [], r#"
def distinct(items: list) -> list:
    """The list without the later copies of an element."""
    kept: list = []
    for item in items:
        if item not in kept:
            kept.append(item)
    return kept
"#),
  ("div", [], r#"
def div(a: int, b: int) -> int | None:
    """`a` divided by `b` and rounded down, or None when `b` is 0."""
    return None if b == 0 else a // b
"#),
  ("mod", [], r#"
def mod(a: int, b: int) -> int | None:
    """What is left of `a` after `div(a, b)` of `b`, with the sign of `b`, or None when `b` is 0."""
    return None if b == 0 else a % b
"#)]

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
  | _, _ => none

end Emit
