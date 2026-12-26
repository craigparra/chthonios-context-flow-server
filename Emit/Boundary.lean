import Flow.Graph
import Flow.Scalar
import Flow.Json
/-!
The values at the edges of a type, for fixtures: the empty, the one, the many, and the text where languages'
strings differ. The order is fixed, so the same type gives the same list every time.
-/
namespace Emit
open Flow

mutual
/-- Every text literal in an expression, in the order written. -/
partial def textLits : Expr → List String
  | .lit (.text s) => [s]
  | .lit _ | .scalar _ _ | .var _ => []
  | .field e _ | .tag _ e | .not e | .length e => textLits e
  | .record fs => fieldLits fs
  | .ite c a b => textLits c ++ textLits a ++ textLits b
  | .matchOn e arms => textLits e ++ armLits arms
  | .letIn _ v b => textLits v ++ textLits b
  | .bin _ l r => textLits l ++ textLits r
  | .listOp _ xs _ b => textLits xs ++ textLits b
  | .fold xs i _ _ b => textLits xs ++ textLits i ++ textLits b
  | .listLit es | .call _ es | .provided _ _ _ es => exprsLits es
partial def exprsLits : Exprs → List String
  | .nil => []
  | .cons e rest => textLits e ++ exprsLits rest
partial def fieldLits : EFields → List String
  | .nil => []
  | .cons _ e rest => textLits e ++ fieldLits rest
partial def armLits : Arms → List String
  | .nil => []
  | .cons _ _ b rest => textLits b ++ armLits rest
end

/-- The text literals of a node's transform and of the edges that leave it, each once, the empty one left out. -/
def literalsOf (f : Flow) (n : Node) : List String :=
  let es := f.edges.filter (·.src == n.name)
  ((n.transform.map textLits).getD [] ++ es.flatMap (fun e => ((e.guard.map textLits).getD []) ++ textLits e.bind)).eraseDups.filter (· != "")

/-- A record with the field at `i` replaced. -/
def withField (base : List (String × Value)) (i : Nat) (v : Value) : Value :=
  Value.recordOf (base.mapIdx (fun j (n, b) => if i == j then (n, v) else (n, b)))

/-- The values at the edges of `t`. `literals` are texts the code treats specially: for each, a text that has it
twice running. `ints` are whole numbers to try beside 0, 1 and -1. -/
partial def boundary (literals : List String) (t : Ty) (ints : List Int := []) : List Value :=
  match t with
  | .bool => [.bool true, .bool false]
  | .int => [.int 0, .int 1, .int (-1)] ++ ints.map Value.int
  | .text => [.text "", .text "a", .text "é ☃é𝄞"] ++ literals.map (fun l => .text s!"one{l}{l}two{l}three")
  | .list et =>
    let es := boundary literals et ints
    ([Value.listOf []] ++ (es.take 1).map (fun e => Value.listOf [e])
      ++ (if es.length > 1 then [Value.listOf (es.take 3)] else [])
      ++ (if es.length > 3 then [Value.listOf (es.drop 3)] else []))
  | .record fs =>
    let bs := fs.toList.map (fun (n, ft) => (n, boundary literals ft ints))
    if bs.any (·.2.isEmpty) then []
    else
      let base := bs.map (fun (n, vs) => (n, vs.headD Value.unit))
      let varied := (bs.mapIdx (fun i (_, vs) => (vs.drop 1).map (withField base i))).flatten
      let last := Value.recordOf (bs.map (fun (n, vs) => (n, vs.getLastD Value.unit)))
      ([Value.recordOf base] ++ varied ++ [last]).eraseDups
  | .union cs =>
    match t.optOf? with
    | some inner => [Value.none] ++ (boundary literals inner ints).map Value.some
    | none =>
      let per := cs.toList.map (fun (c, ct) => (boundary literals ct ints).map (Value.tag c))
      (per.filterMap (·.head?) ++ (per.headD []).drop 1 ++ ((per.drop 1).map (·.drop 1)).flatten).eraseDups
  | .opaque => (["null", "true", "0", "1.5", "1e2", "9007199254740993", "\"é\"", "[]", "{}", "{\"b\":1,\"a\":[true,null,\"\"]}"].filterMap
      (fun text => (Lean.Json.parse text).toOption.map (fun j => Value.opaque j.compress))).eraseDups
  | .map kt vt =>
    let ks := (boundary literals kt ints).eraseDups
    let vs := boundary literals vt ints
    if ks.isEmpty || vs.isEmpty then [Value.listOf []]
    else
      let entries := fun (n : Nat) => insertAll ((ks.take n).mapIdx (fun i k => Value.entry k (vs.getD (i % vs.length) Value.unit))) []
      ([Value.listOf [], Value.listOf (entries 1)] ++ (if ks.length > 1 then [Value.listOf (entries 3)] else [])).eraseDups
  | .set et =>
    let es := (boundary literals et ints).eraseDups
    ([Value.listOf [], Value.listOf (es.take 1)] ++ (if es.length > 1 then [Value.listOf (insertAll (es.take 3) [])] else [])).eraseDups
  -- The edges of a scalar type, and none of the small values beside them: two fields of one would be cut.
  | .scalar s => s.samples 0

/-- Whether the node's output comes from the caller. -/
def isSupplied (n : Node) : Bool := n.kind == .effect || n.kind == .relation

end Emit
