import Flow.Syntax
/-!
The values of a type, smallest first, up to a size and a cap. The boundaries come first: the empty list, zero, the
empty text, each case of a union. The search for counterexamples and, later, the fixtures both draw on this.
-/
namespace Flow

/-- Keeps at most `cap` values, and says whether any were dropped. -/
def capped (cap : Nat) (vs : List α) : List α × Bool :=
  if vs.length > cap then (vs.take cap, true) else (vs, false)

/-- `0, 1, -1, 2, -2, …` out to `size`. -/
def intsUpTo (size : Nat) : List Value :=
  .int 0 :: (List.range size).flatMap (fun (i : Nat) => [Value.int ((i : Int) + 1), Value.int (-((i : Int) + 1))])

/-- Every list of length `len` whose elements come from `elems`, stopping at `cap`. -/
def listsOfLength (elems : List Value) (cap : Nat) : Nat → List Values
  | 0 => [.nil]
  | len + 1 =>
    ((listsOfLength elems cap len).flatMap (fun rest => elems.map (fun v => Values.cons v rest))).take (cap + 1)

mutual
/-- The values of `t`. The `Bool` says the list was cut short at `cap`, here or inside. -/
def enumerate (t : Ty) (size cap : Nat) : List Value × Bool :=
  match t with
  | .bool => ([.bool true, .bool false], false)
  | .int => capped cap (intsUpTo size)
  | .text => capped cap ([Value.text "", .text "a", .text "b"].take (size + 1))
  | .opaque => ([.opaque "null"], false)
  | .list et =>
    let (elems, cutE) := enumerate et (size - 1) cap
    let all := (List.range (size + 1)).flatMap (fun len => (listsOfLength elems cap len).map Value.list)
    let (vs, cut) := capped cap all
    (vs, cut || cutE)
  | .record fs =>
    let (rows, cutF) := enumerateFields fs size cap
    let (vs, cut) := capped cap (rows.map Value.record)
    (vs, cut || cutF)
  | .union cs =>
    let (vs, cutC) := enumerateCases cs size cap
    let (vs, cut) := capped cap vs
    (vs, cut || cutC)
def enumerateFields (fs : Fields) (size cap : Nat) : List VFields × Bool :=
  match fs with
  | .nil => ([.nil], false)
  | .cons n ft rest =>
    let (heads, cutH) := enumerate ft size cap
    let (tails, cutT) := enumerateFields rest size cap
    let (rows, cut) := capped cap (tails.flatMap (fun tl => heads.map (fun h => VFields.cons n h tl)))
    (rows, cut || cutH || cutT)
def enumerateCases (cs : Fields) (size cap : Nat) : List Value × Bool :=
  match cs with
  | .nil => ([], false)
  | .cons n ct rest =>
    let (payloads, cutP) := enumerate ct size cap
    let (others, cutO) := enumerateCases rest size cap
    (payloads.map (Value.tag n) ++ others, cutP || cutO)
end

end Flow
