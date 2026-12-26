import Emit.Java.Codec
import Emit.Boundary
/-!
A flow as a Java class: a method for each function node, and `run`, which follows the graph as `exec` does.

For each node, `edgesOf<Node>` gives the edges whose guards hold for an output, and `at<Node>` runs the node and goes
where the one edge leads. A run rests where a case ends it, at a handoff, or where no one edge holds.
-/
namespace Emit.Java
open Flow

def refuseNode (f : Flow) (n : Node) (what : String) : M α :=
  throw s!"flow emit has no Java for {what}, which the checker never lets through: a fault in the generator: flow {f.name}, node {n.name}"

/-- A method's lines, from its head and its body. -/
def methodOf (head : List String) (body : List String) : List String :=
  match head.reverse with
  | last :: before => before.reverse ++ [last ++ " {"] ++ indent body ++ ["}"]
  | [] => body

/-- `if (cond) { body }`. -/
def ifBlock (cond : String) (body : List String) : List String := [s!"if ({cond}) " ++ "{"] ++ indent body ++ ["}"]

/-- Whether the node's output is one class: it has one case. -/
def oneCase (n : Node) : Bool := n.outW.toList.length == 1

/-- What `output` carries, when it is the case `c`. -/
def carriedBy (n : Node) (c : String) (ct : Ty) : M String := do
  if oneCase n then pure "output.value()" else do pure s!"(({← caseClass c ct}) output).value()"

/-- The lines, run when `output` is the case `c`. -/
def whenCase (n : Node) (c : String) (ct : Ty) (body : List String) : M (List String) := do
  if oneCase n then pure body else do pure (ifBlock s!"output instanceof {← caseClass c ct}" body)

/-- `at<Node>`'s lines, which rest at a call no interface answers when the node makes one. -/
def restingAt (f : Flow) (n : Node) (lines : List String) : List String :=
  if callsAny (nodeExprs f n) then
    ["try {"] ++ indent lines ++ ["} catch (NoAnswer lacking) {",
      s!"    return Step.rest(new Rest.UnansweredCall({javaString f.name}, {javaString n.name}, lacking.interfaceName(), lacking.arguments()));", "}"]
  else lines

/-- The declaration of `out`, when the code reads it. -/
def outOf (n : Node) (c : String) (ct : Ty) (sc : Scope) : M (List String) := do
  if ct != Ty.unit && sc.refs.contains "out" then do
    pure [s!"{← componentType ((← caseClass c ct) ++ "Value") ct} out = {← carriedBy n c ct};"]
  else pure []

/-- `edgesOf<Node>`: the names of the edges whose guards hold. -/
def edgesFunction (f : Flow) (n : Node) (inT outT : String) : M (List String) := do
  let mut arms : List String := []
  for (c, ct) in n.out.toList do
    let es := edgesOn f n c
    if es.isEmpty then continue
    let mut body : List String := []
    let mut reads := false
    for e in es do
      match e.guard with
      | none => body := body ++ [s!"edges.add({javaString e.name});"]
      | some g =>
        let names := (if ct == Ty.unit then [] else [("out", "out")]) ++ [("in", "input")]
        let (cg, sc) ← located s!"flow {f.name}, edge {e.name}"
          ((compile (edgeCtx n ct) .bool g).run (Scope.start f n names))
        reads := reads || sc.refs.contains "out"
        let adds := ifBlock cg.expr [s!"edges.add({javaString e.name});"]
        -- A guard's own variables are in a block of their own, since another guard may want the same names.
        body := body ++ (if cg.stmts.isEmpty then adds else ["{"] ++ indent (cg.stmts ++ adds) ++ ["}"])
    let out ← if ct != Ty.unit && reads then do
        pure [s!"{← componentType ((← caseClass c ct) ++ "Value") ct} out = {← carriedBy n c ct};"]
      else pure []
    arms := arms ++ (← whenCase n c ct (out ++ body))
  let head := [s!"/** The edges that leave {docText n.name} whose guards hold for an output, by name. */",
    s!"static List<String> {edgesFn f n}({inT} input, {outT} output{takesProvided (guardsOf f n)})"]
  pure (methodOf head (["List<String> edges = new ArrayList<>();"] ++ arms ++ ["return edges;"]))

/-- What an `each` edge runs: its flow, that flow's start node, and the type of an element. -/
def eachParts (flows : List Flow) (f : Flow) (n : Node) (ct : Ty) (e : Edge) (ex : Expr) : M (Flow × Node × Ty) := do
  let g ← match e.via.bind (findFlow flows) with
    | some g => pure g
    | none => throw s!"flow {f.name}, edge {e.name}: its flow doesn't exist"
  let start ← match g.node? g.start with
    | some s => pure s
    | none => throw s!"flow {g.name}: the start node {g.start} doesn't exist"
  match typeOf (edgeCtx n ct) none ex with
  | .ok (.list et) => pure (g, start, et)
  | _ => throw s!"flow {f.name}, edge {e.name}: its each isn't a list"

/-- The flows `f` runs that need something supplied, each once, in the file's order. -/
def suppliedSubs (flows : List Flow) (f : Flow) : List Flow :=
  let named := f.nodes.filterMap (·.sub) ++ f.edges.filterMap (·.via)
  flows.filter (fun g => named.contains g.name && (flowNeeds flows g).supplied)

/-- The methods of a flow's `Supplied`: each effect or relation node, then each flow it runs that has one. -/
def suppliedFields (flows : List Flow) (f : Flow) : List (String × (Node ⊕ Flow)) :=
  let nodes := f.nodes.filter isSupplied
  let subs := suppliedSubs flows f
  (apart (nodes.map (nodeFn f) ++ subs.map (fun g => safe (memberCase g.name))) objectMethods).zip (nodes.map Sum.inl ++ subs.map Sum.inr)

/-- The method of `Supplied` for a node of the flow. -/
def suppliedNodeField (flows : List Flow) (f : Flow) (name : String) : String :=
  (((suppliedFields flows f).find? (fun (_, x) => match x with
    | .inl n => n.name == name
    | .inr _ => false)).map (·.1)).getD name

/-- The method of `Supplied` for a flow the flow runs. -/
def suppliedFlowField (flows : List Flow) (f : Flow) (name : String) : String :=
  (((suppliedFields flows f).find? (fun (_, x) => match x with
    | .inl _ => false
    | .inr g => g.name == name)).map (·.1)).getD name

/-- What a flow passes to a flow it runs, after the input. -/
def subArgs (flows : List Flow) (f g : Flow) : String :=
  (if (flowNeeds flows g).supplied then s!", state.supplied.{suppliedFlowField flows f g.name}()" else "")
  ++ (if (flowNeeds flows g).provided then ", state.provided" else "")

/-- What `at<Node>` does once it has `output`: end, follow the one edge, or rest for want of one. -/
def afterOutput (flows : List Flow) (f : Flow) (n : Node) : M (List String) := do
  let st := if (flowNeeds flows f).any then ", state" else ""
  -- Where a run goes with what the variable holds: a handoff rests, and any other node is the next step.
  let target (name : String) (held : String) : M String := do
    match f.node? name with
    | some d => pure (if d.kind == .handoff then s!"return Step.rest(new Rest.HandedOff({javaString f.name}, {javaString d.name}, {held}));"
        else s!"return Step.go(() -> {atFn f d}({held}{st}));")
    | none => throw s!"flow {f.name}: no node {name}"
  let inputOf (name : String) : M String := do
    match f.node? name with
    | some d => tyName (inputHint d) d.inTy
    | none => throw s!"flow {f.name}: no node {name}"
  let flowName := javaString f.name
  let nodeName := javaString n.name
  let cases := n.outW.toList
  let waits := fun (c : String) => n.gathers.isSome && c == "Wait"
  let isEnd := fun (c : String) => waits c || n.ends.contains c
  let ended (c : String) (ct : Ty) : M String := do
    if waits c then pure s!"return Step.rest(new Rest.Waiting({flowName}, {nodeName}));"
    else if ct == Ty.unit then pure s!"return Step.rest(new Rest.Ended({flowName}, {nodeName}, {javaString c}, Optional.empty()));"
    else do pure s!"return Step.rest(new Rest.Ended({flowName}, {nodeName}, {javaString c}, Optional.of({← carriedBy n c ct})));"
  if cases.isEmpty then refuseNode f n "a node with no cases"
  let mut lines : List String := []
  for (c, ct) in cases do
    if isEnd c then
      if oneCase n then return [← ended c ct]
      lines := lines ++ (← whenCase n c ct [← ended c ct])
  if cases.all (fun (c, _) => isEnd c) then
    return lines ++ [s!"throw new IllegalStateException(\"not a case of {docText n.name}: \" + output);"]
  lines := lines ++ [s!"List<String> edges = {edgesFn f n}(input, output{givesProvided (guardsOf f n)});"]
  for (c, ct) in cases do
    for e in edgesOn f n c do
      let bound := s!"{bindFn f e}(input, output{givesProvided [e.bind]})"
      let goes ← match e.each, e.bound with
        | some ex, _ => do
          let (g, _, et) ← eachParts flows f n ct e ex
          let dst ← match f.node? e.dst with
            | some d => pure d
            | none => throw s!"flow {f.name}, edge {e.name}: no node {e.dst}"
          let (fromT, elemT) ← match dst.inTy with
            | .record (.cons "from" ft (.cons "results" (.list rt) .nil)) => pure (ft, rt)
            | other => throw s!"flow {f.name}, node {dst.name}: a gathering node takes from and results, not {other.show}"
          let (rcases, resultT) ← match elemT.optOf? with
            | some (.union cs) => pure (cs.toList, Ty.union cs)
            | _ => throw s!"flow {f.name}, node {dst.name}: its results aren't optional cases"
          let dstT ← tyName (inputHint dst) dst.inTy
          let resultJ ← tyName (dstT ++ "Result") resultT
          let itemJ ← tyName (classCase e.name ++ "Item") et
          let mut arms : List String := []
          for (rc, rct) in rcases do
            let cls ← caseClass rc rct
            let made ← if rct == Ty.unit then pure s!"new {cls}()" else do
              pure s!"new {cls}(({← tyName (cls ++ "Value") rct}) ended.value().orElseThrow())"
            arms := arms ++ [s!"{if arms.isEmpty then "" else "} else "}if (rest instanceof Rest.Ended ended && ended.caseName().equals({javaString rc})) " ++ "{",
              s!"    results.add(Optional.<{resultJ}>of({made}));"]
          let from_ ← if fromT == Ty.unit then do pure s!"new {← tyName (dstT ++ "From") fromT}()" else carriedBy n c ct
          let sup := subArgs flows f g
          let cls := flowClass (← get) g
          pure ([s!"List<Optional<{resultJ}>> results = new ArrayList<>();",
              s!"for ({itemJ} it : {eachFn f e}(input, output{givesProvided [ex]})) " ++ "{"] ++ indent (
              [s!"Rest rest = {cls}.run({bindFn f e}(input, output, it{givesProvided [e.bind]}){sup});"] ++ arms
                ++ [s!"{if arms.isEmpty then "" else "} else "}if (rest instanceof Rest.NoEdge || rest instanceof Rest.UnansweredCall) " ++ "{",
                  "    return Step.rest(rest);", "} else {", s!"    results.add(Optional.<{resultJ}>empty());", "}"])
            ++ ["}", s!"{dstT} next = new {dstT}({from_}, List.copyOf(results));", ← target e.dst "next"])
        | none, bound? => do
          let first := s!"{← inputOf e.dst} next = {bound};"
          match bound? with
          | none => do pure [first, ← target e.dst "next"]
          | some _ => do
            let other ← match e.otherwise with
              | some o => target o "next"
              | none => throw s!"flow {f.name}, edge {e.name}: it has a bound and no otherwise"
            pure ([first] ++ ifBlock s!"state.budget.get({javaString e.name}) == 0" [other]
              ++ [s!"state.budget.merge({javaString e.name}, -1, Integer::sum);", ← target e.dst "next"])
      lines := lines ++ ifBlock s!"edges.equals(List.of({javaString e.name}))" goes
  pure (lines ++ [s!"return Step.rest(new Rest.NoEdge({flowName}, {nodeName}, output, List.copyOf(edges)));"])

/-- `bind<Edge>` for each edge that leaves `n`: the input of the node the edge leads to. -/
def bindFunctions (flows : List Flow) (f : Flow) (n : Node) (inT outT : String) : M (List (List String)) := do
  let mut blocks : List (List String) := []
  for (c, ct) in n.out.toList do
    for e in edgesOn f n c do
      let names := (if ct == Ty.unit then [] else [("out", "out")]) ++ [("in", "input")]
      match e.each with
      | none =>
        let dst ← match f.node? e.dst with
          | some d => pure d
          | none => throw s!"flow {f.name}, edge {e.name}: no node {e.dst}"
        let (cb, sc) ← located s!"flow {f.name}, edge {e.name}"
          ((compile (edgeCtx n ct) dst.inTy e.bind).run (Scope.start f n names))
        let dstT ← tyName (inputHint dst) dst.inTy
        blocks := blocks ++ [methodOf
          [s!"/** What the edge {docText e.name} gives {docText dst.name}. */",
           s!"static {dstT} {bindFn f e}({inT} input, {outT} output{takesProvided [e.bind]})"]
          ((← outOf n c ct sc) ++ cb.stmts ++ [s!"return {cb.expr};"])]
      | some ex =>
        let (_, start, et) ← eachParts flows f n ct e ex
        let (cx, sx) ← located s!"flow {f.name}, edge {e.name}"
          ((compile (edgeCtx n ct) (.list et) ex).run (Scope.start f n names))
        let (cb, sc) ← located s!"flow {f.name}, edge {e.name}"
          ((compile (("it", et) :: edgeCtx n ct) start.inTy e.bind).run (Scope.start f n (("it", "it") :: names)))
        let etT ← tyName (classCase e.name ++ "Item") et
        let startT ← tyName (inputHint start) start.inTy
        blocks := blocks ++ [
          methodOf [s!"/** What {docText e.name} runs {docText (e.via.getD "")} for, once each. */",
            s!"static List<{etT}> {eachFn f e}({inT} input, {outT} output{takesProvided [ex]})"]
            ((← outOf n c ct sx) ++ cx.stmts ++ [s!"return {cx.expr};"]),
          methodOf [s!"/** What the edge {docText e.name} gives {docText (e.via.getD "")} for one of them. */",
            s!"static {startT} {bindFn f e}({inT} input, {outT} output, {etT} it{takesProvided [e.bind]})"]
            ((← outOf n c ct sc) ++ cb.stmts ++ [s!"return {cb.expr};"])]
  pure blocks

/-- `ensures<Node>`: whether an output keeps the node's `ensures`, for an input. -/
def ensuresFunction (f : Flow) (n : Node) (inT outT : String) : M (List String) := do
  let head := s!"static boolean {ensuresFn f n}({inT} input, {outT} output{takesProvided n.ensures.toList})"
  match n.ensures with
  | none => pure (methodOf [s!"/** {docText n.name} promises nothing of its output. */", head] ["return true;"])
  | some ens => do
    let (c, _) ← located s!"flow {f.name}, node {n.name}"
      ((compile [("out", .union n.outW), ("in", n.inTy)] .bool ens).run
        (Scope.start f n [("out", "output"), ("in", "input")]))
    pure (methodOf [s!"/** Whether an output keeps what {docText n.name} promises: {docText n.ensuresText} */", head]
      (c.stmts ++ [s!"return {c.expr};"]))

/-- `Supplied`, and `bodies`, which makes one from the body files. -/
def suppliedBlocks (package : String) (flows : List Flow) (f : Flow) : M (List (List String)) := do
  let fields := suppliedFields flows f
  if fields.isEmpty then return []
  let nm ← get
  let mut lines : List String := []
  let mut fills : List String := []
  for (name, x) in fields do
    match x with
    | .inl n =>
      let inT ← tyName (inputHint n) n.inTy
      let outT ← tyName (outputHint n) (.union n.outW)
      lines := lines ++ (if lines.isEmpty then [] else [""])
        ++ [s!"/** The {if n.kind == .relation then "relation" else "effect"} node {docText n.name}. An empty answer is no answer, and the run rests there. */",
            s!"Optional<{outT}> {name}({inT} input);"]
      fills := fills ++ (if fills.isEmpty then [] else [""]) ++ ["@Override", s!"public Optional<{outT}> {name}({inT} input) " ++ "{",
        s!"    return {package}.bodies.{flowSegment nm f}.{bodyClass nm f n}.{nodeFn f n}(input);", "}"]
    | .inr g =>
      let cls := flowClass nm g
      lines := lines ++ (if lines.isEmpty then [] else [""])
        ++ [s!"/** What the flow {docText g.name}, which this one runs, is supplied with. */", s!"{cls}.Supplied {name}();"]
      fills := fills ++ (if fills.isEmpty then [] else [""]) ++ ["@Override", s!"public {cls}.Supplied {name}() " ++ "{",
        s!"    return {cls}.bodies();", "}"]
  pure [[s!"/** What the caller supplies to {docText f.name}: an answer for each effect and relation node. */",
      "public interface Supplied {"] ++ indent lines ++ ["}"],
    ["/** What the body files under bodies supply. */", "public static Supplied bodies() {", "    return new Supplied() {"]
      ++ indent (indent fills) ++ ["    };", "}"]]

/-- Everything a class holds for one node. -/
def nodeBlocks (flows : List Flow) (f : Flow) (n : Node) : M (List (List String)) := do
  let st := if (flowNeeds flows f).any then ", State state" else ""
  match n.kind with
  | .handoff => pure []
  | .effect | .relation => do
    let inT ← tyName (inputHint n) n.inTy
    let outT ← tyName (outputHint n) (.union n.outW)
    let ens ← ensuresFunction f n inT outT
    let edges ← edgesFunction f n inT outT
    let after ← afterOutput flows f n
    let binds ← bindFunctions flows f n inT outT
    let wire ← match wireFor (← get) (.union n.outW) with
      | .ok w => pure w
      | .error e => throw e
    let at_ := methodOf [s!"private static Step {atFn f n}({inT} input, State state)"] (
      [s!"Optional<{outT}> answer = state.supplied.{suppliedNodeField flows f n.name}(input);"]
      ++ ifBlock "answer.isEmpty()" [s!"return Step.rest(new Rest.Unanswered({javaString f.name}, {javaString n.name}, input));"]
      ++ [s!"{outT} output = answer.get();"]
      ++ restingAt f n (ifBlock s!"!{wire}.holds(output) || !{ensuresFn f n}(input, output{givesProvided n.ensures.toList})"
          [s!"throw new ContractBroken({javaString f.name}, {javaString n.name}, input, output);"] ++ after))
    pure ([ens, edges] ++ binds ++ [at_])
  | .function | .flow => do
    let inT ← tyName (inputHint n) n.inTy
    let outT ← tyName (outputHint n) (.union n.outW)
    let edges ← edgesFunction f n inT outT
    let after ← afterOutput flows f n
    let binds ← bindFunctions flows f n inT outT
    if n.kind == .function then
      let fn ← nodeFunction f n
      let at_ := methodOf [s!"private static Step {atFn f n}({inT} input{st})"]
        (restingAt f n ([s!"{outT} output = {nodeFn f n}(input{givesProvided n.transform.toList});"] ++ after))
      pure ([fn, edges] ++ binds ++ [at_])
    else
      let g ← match n.sub.bind (findFlow flows) with
        | some g => pure g
        | none => throw s!"flow {f.name}, node {n.name}: its flow doesn't exist"
      let mut arms : List String := []
      for (c, ct) in n.out.toList do
        let cls ← caseClass c ct
        let made ← if ct == Ty.unit then pure s!"new {cls}()" else do
          pure s!"new {cls}(({← tyName (cls ++ "Value") ct}) ended.value().orElseThrow())"
        arms := arms ++ [s!"{if arms.isEmpty then "" else "} else "}if (rest instanceof Rest.Ended ended && ended.caseName().equals({javaString c})) " ++ "{",
          s!"    output = {made};"]
      let at_ := methodOf [s!"private static Step {atFn f n}({inT} input{st})"] (
        [s!"Rest rest = {flowClass (← get) g}.run(input{subArgs flows f g});", s!"{outT} output;"]
        ++ arms ++ [(if arms.isEmpty then "" else "} else ") ++ "{", "    return Step.rest(rest);", "}"]
        ++ restingAt f n after)
      pure ([edges] ++ binds ++ [at_])

/-- A flow's class, after its package and imports. -/
def flowClassText (package : String) (flows : List Flow) (f : Flow) : M (List String) := do
  let start ← match f.node? f.start with
    | some s => pure s
    | none => throw s!"flow {f.name}: the start node {f.start} doesn't exist"
  let cls := flowClass (← get) f
  let mut blocks : List (List String) := []
  for n in f.nodes do
    blocks := blocks ++ (← nodeBlocks flows f n)
  let inT ← tyName (inputHint start) start.inTy
  let fn := flowNeeds flows f
  let bounded := f.edges.filter (·.bound.isSome)
  let params := (if fn.supplied then [("Supplied", "supplied")] else []) ++ (if fn.provided then [("Provided", "provided")] else [])
  let given := String.join (params.map (fun (t, n) => s!", {t} {n}"))
  let goes := if start.kind == .handoff then [s!"return new Rest.HandedOff({javaString f.name}, {javaString start.name}, input);"]
    else (if fn.any then [s!"State state = new State({", ".intercalate (params.map (·.2))});"] else [])
      ++ [s!"return Step.run({atFn f start}(input{if fn.any then ", state" else ""}));"]
  let lead := s!"Runs {docText f.name} from its start, {docText start.name}, until the run rests."
  let supDoc := " `supplied` answers for each effect and relation node."
  let proDoc := " `provided` answers each provided interface."
  let run := methodOf [s!"/** {lead}{if fn.supplied then supDoc else ""}{if fn.provided then proDoc else ""} */",
    s!"public static Rest run({inT} input{given})"] goes
  -- The same run with what the package itself supplies: the body files, and Standard.
  let short := fun (doc : String) (takes : List (String × String)) (passes : List String) =>
    methodOf [s!"/** {lead} {doc} */", s!"public static Rest run({inT} input{String.join (takes.map (fun (t, n) => s!", {t} {n}"))})"]
      [s!"return run({", ".intercalate (["input"] ++ passes)});"]
  let shorts := match fn.supplied, fn.provided with
    | false, false => []
    | true, false => [short "The body files answer for each effect and relation node." [] ["bodies()"]]
    | false, true => [short "Standard answers each provided interface, where it has a default." [] ["new Standard()"]]
    | true, true => [
        short "The body files answer for each effect and relation node, and Standard answers each provided interface, where it has a default." [] ["bodies()", "new Standard()"],
        short "Standard answers each provided interface, where it has a default." [("Supplied", "supplied")] ["supplied", "new Standard()"],
        short "The body files answer for each effect and relation node." [("Provided", "provided")] ["bodies()", "provided"]]
  let supplied ← suppliedBlocks package flows f
  let state := if fn.any then
      [[s!"/** What one run of {docText f.name} carries from node to node. */", "private static final class State {"]
        ++ indent ((if fn.budget then ["final Map<String, Integer> budget = new HashMap<>();"] else [])
          ++ (if fn.supplied then ["final Supplied supplied;"] else []) ++ (if fn.provided then ["final Provided provided;"] else [])
          ++ ["", s!"State({", ".intercalate (params.map (fun (t, n) => s!"{t} {n}"))}) " ++ "{"]
          ++ indent (params.map (fun (_, n) => s!"this.{n} = {n};")
              ++ bounded.map (fun e => s!"budget.put({javaString e.name}, {e.bound.getD 0});")) ++ ["}"])
        ++ ["}"]]
    else []
  let all := supplied ++ state ++ blocks ++ shorts ++ [run]
  let casts := all.any (fun b => b.any (fun l => (l.splitOn ".orElseThrow())").length > 1))
  let body := (all.map indent).intersperse [""] |>.flatten
  pure ([s!"/** The flow {docText f.name}: a method for each of its function nodes, and `run`, which follows the graph until the run rests. */"]
    ++ (if casts then ["@SuppressWarnings(\"unchecked\")"] else [])
    ++ [s!"public final class {cls} " ++ "{", s!"    private {cls}() " ++ "{}", ""] ++ body ++ ["}"])

end Emit.Java
