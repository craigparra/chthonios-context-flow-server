import Flow.Syntax
import Flow.Scalar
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

/-- `f i o` for each `o` of the list and each `i` of `inner`, the inner varying fastest, stopping after `limit`. It
never builds more than it gives, which a product followed by a cut would. -/
def productUpTo (limit : Nat) (inner : List α) (f : α → β → γ) : List β → List γ
  | [] => []
  | o :: more =>
    if limit == 0 then []
    else
      let here := (inner.take limit).map (fun i => f i o)
      here ++ productUpTo (limit - here.length) inner f more

/-- Every list of length `len` whose elements come from `elems`, stopping at `cap`. -/
def listsOfLength (elems : List Value) (cap : Nat) : Nat → List Values
  | 0 => [.nil]
  | len + 1 =>
    productUpTo (cap + 1) elems (fun v rest => Values.cons v rest) (listsOfLength elems cap len)

mutual
/-- The values of `t`. The `Bool` says the list was cut short at `cap`, here or inside. -/
def enumerate (t : Ty) (size cap : Nat) : List Value × Bool :=
  match t with
  | .bool => ([.bool true, .bool false], false)
  | .int => capped cap (intsUpTo size)
  | .text => capped cap ([Value.text "", .text "a", .text "b"].take (size + 1))
  | .opaque => ([.opaque "null"], false)
  | .scalar s => capped cap (s.samples size)
  | .map k v =>
    -- The empty map, each key with each value, and one map of two entries.
    let (ks, cutK) := enumerate k size cap
    let (vs, cutV) := enumerate v (size - 1) cap
    let ones := (ks.take (size + 1)).flatMap (fun kv => (vs.take (size + 1)).map (fun vv => [Value.entry kv vv]))
    let two := match ks, vs with
      | k1 :: k2 :: _, v1 :: _ => [insertAll [Value.entry k1 v1, Value.entry k2 (vs.getLastD v1)] []]
      | _, _ => []
    let (all, cut) := capped cap ((([] : List Value) :: ones ++ two).map Value.listOf)
    (all, cut || cutK || cutV)
  | .set t =>
    let (es, cutE) := enumerate t size cap
    let ones := (es.take (size + 1)).map (fun x => [x])
    let more := (List.range (size + 1)).filterMap (fun n => if n < 2 then none else some (insertAll (es.take n) []))
    let (all, cut) := capped cap ((([] : List Value) :: ones ++ more).map Value.listOf)
    (all, cut || cutE)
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
    let (rows, cut) := capped cap (productUpTo (cap + 1) heads (fun h tl => VFields.cons n h tl) tails)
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
