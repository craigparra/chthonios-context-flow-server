import Emit.Java.Expr
/-!
`Codec.java`: each type from JSON and to JSON, as `Value.fromJson` reads it and `Value.toJson` prints it, and a rest
as `flow run` prints it. The fixtures are that JSON, so the tests reach the code through these.

A class of the package has a constant here, a `Wire` named after it. Any other type's `Wire` is built from the
runtime's, where it is needed.
-/
namespace Emit.Java
open Flow

/-- The constant of `Codec` for each class: `FADE_INPUT` for `FadeInput`. Two that would share one are numbered. -/
def codecNames (nm : Named) : List (String × String) :=
  let names := nm.defs.map (·.name)
  names.zip (apart (names.map constantCase) ["INPUT", "OUTPUT", "ENDED", "SCALAR", "PROVIDED_IN", "PROVIDED_OUT"])

/-- The class that `t` is, when it has one. -/
def typeNameOf (nm : Named) (t : Ty) : Option String :=
  match t with
  | .record fs => nm.records.lookup fs
  | .union cs =>
    match nm.unions.lookup cs with
    | some a => some a
    | none =>
      match cs with
      | .cons c ct .nil => nm.cases.lookup (c, ct)
      | _ => none
  | _ => none

/-- A Java expression for the `Wire` of `t`. -/
partial def wireFor (nm : Named) (t : Ty) : Except String String :=
  match t with
  | .bool => pure "Wire.BOOL"
  | .int => pure "Wire.INT"
  | .text => pure "Wire.TEXT"
  | .opaque => pure "Wire.JSON"
  | .scalar s =>
    match scalarRow? s with
    | some row => pure row.wire
    | none => throw s!"flow emit has no Java for the type {s.name} yet"
  | .map kt vt => do pure s!"Wire.map({← wireFor nm kt}, {← wireFor nm vt}, {if kt.textKey then "true" else "false"})"
  | .set et => do pure s!"Wire.set({← wireFor nm et})"
  | .list et => do pure s!"Wire.list({← wireFor nm et})"
  | _ =>
    match t.optOf? with
    | some inner => do pure s!"Wire.optional({← wireFor nm inner})"
    | none =>
      match typeNameOf nm t with
      | some name => pure s!"Codec.{((codecNames nm).lookup name).getD (constantCase name)}"
      | none => throw s!"flow emit has no codec for the type {t.show}, which it never named: a fault in the generator"

/-- The Java type of `t`, every class it holds being named already. -/
def javaTypeOf (nm : Named) (t : Ty) : Except String String := (·.1) <$> (tyName "Unnamed" t).run nm

/-- A table of wires by a key, with the method that reads it. -/
def wireTable (name doc : String) (rows : List (String × String)) : List String :=
  [s!"private static final Map<String, Wire<?>> {name} = new HashMap<>();", "", "static {"]
    ++ indent (rows.map (fun (k, w) => s!"{name}.put({javaString k}, {w});")) ++ ["}", "",
    s!"/** {doc} */"]

/-- The text of `Codec.java`, after its package and imports. `provided` gives each interface the package calls, with
its parameters' wires and its result's. -/
def codecClass (nm : Named) (flows : List Flow) (provided : List (String × List (String × String) × String) := []) :
    Except String (List String) := do
  let names := codecNames nm
  -- A constant is always written with `Codec.` before it where it is read: inside a `Wire`, the runtime's own constants,
  -- such as `INT`, would otherwise be the ones Java finds.
  let const := fun (name : String) => (names.lookup name).getD (constantCase name)
  let mut blocks : List (List String) := []
  for d in nm.defs do
    match d with
    | .record name fs components =>
      let reads ← fs.toList.mapM (fun (f, ft) => do
        match ft.optOf? with
        | some inner => pure s!"Wire.optionalField(o, {javaString f}, path, {← wireFor nm inner})"
        | none => pure s!"Wire.field(o, {javaString f}, path, {← wireFor nm ft})")
      let writes ← (fs.toList.zip components).mapM (fun ((f, ft), (_, j, _)) => do
        pure s!"o.put({javaString f}, {← wireFor nm ft}.write(value.{j}()));")
      let args := match reads.reverse with
        | [] => []
        | last :: rest => (rest.reverse.map (· ++ ",")) ++ [last ++ ");"]
      blocks := blocks ++ [[s!"/** {name} from JSON, and to it. */",
        s!"public static final Wire<{name}> {const name} = new Wire<>() " ++ "{", "    @Override",
        s!"    public {name} read(Json j, String path) " ++ "{"]
        ++ indent (indent (if reads.isEmpty then ["Wire.object(j, path);", s!"return new {name}();"]
            else ["Map<String, Json> o = Wire.object(j, path);", s!"return new {name}("] ++ indent args))
        ++ ["    }", "", "    @Override", s!"    public Json write({name} value) " ++ "{"]
        ++ indent (indent (["Map<String, Json> o = new LinkedHashMap<>();"] ++ writes ++ ["return Json.object(o);"]))
        ++ ["    }", "};"]]
    | .case name tag ct component =>
      let read ← if component.isNone then pure [s!"Wire.tagged(j, path, List.of({javaString tag}));", s!"return new {name}();"]
        else do pure [s!"Wire.tagged(j, path, List.of({javaString tag}));",
          s!"return new {name}(Wire.carried(j, {javaString tag}, path, {← wireFor nm ct}));"]
      let write ← if component.isNone then pure s!"return Wire.tag({javaString tag});"
        else do pure s!"return Wire.tag({javaString tag}, {← wireFor nm ct}.write(value.value()));"
      blocks := blocks ++ [[s!"/** The case {docText tag} from JSON, and to it. */",
        s!"public static final Wire<{name}> {const name} = new Wire<>() " ++ "{", "    @Override",
        s!"    public {name} read(Json j, String path) " ++ "{"] ++ indent (indent read)
        ++ ["    }", "", "    @Override", s!"    public Json write({name} value) " ++ "{", "        " ++ write, "    }", "};"]]
    | .union name cases classes =>
      let tags := cases.names
      let arms := (tags.zip classes).flatMap (fun (tag, cls) => [s!"case {javaString tag}:", s!"    return Codec.{const cls}.read(j, path);"])
      let writes := (classes.zipIdx.flatMap (fun (cls, i) =>
        [s!"{if i == 0 then "" else "} else "}if (value instanceof {cls} held) " ++ "{", s!"    return Codec.{const cls}.write(held);"]))
      blocks := blocks ++ [[s!"/** {name} from JSON, and to it. */",
        s!"public static final Wire<{name}> {const name} = new Wire<>() " ++ "{", "    @Override",
        s!"    public {name} read(Json j, String path) " ++ "{"]
        ++ indent (indent ([s!"switch (Wire.tagged(j, path, List.of({", ".intercalate (tags.map javaString)}))) " ++ "{"]
            ++ indent (arms ++ ["default:", "    throw Wire.wrong(path, \"a case\", j);"]) ++ ["}"]))
        ++ ["    }", "", "    @Override", s!"    public Json write({name} value) " ++ "{"]
        ++ indent (indent (writes ++ ["}", s!"throw new IllegalArgumentException(\"not a {name}: \" + value);"]))
        ++ ["    }", "};"]]
  -- The tables by role, for the tests and for a rest.
  let mut inputs : List (String × String) := []
  let mut outputs : List (String × String) := []
  let mut ended : List (String × String) := []
  for f in flows do
    for n in f.nodes do
      inputs := inputs ++ [(s!"{f.name}/{n.name}", ← wireFor nm n.inTy)]
      if !n.out.toList.isEmpty then
        outputs := outputs ++ [(s!"{f.name}/{n.name}", ← wireFor nm (.union n.outW))]
      for c in n.ends do
        match n.out.find? c with
        | some ct => if ct != Ty.unit then ended := ended ++ [(s!"{f.name}/{n.name}/{c}", ← wireFor nm ct)]
        | none => pure ()
  let scalarRows := nm.scalars.filterMap (fun s => (scalarRow? s).map (fun row => (s.name, row.wire)))
  blocks := blocks ++ [
    wireTable "INPUT" "A node's input from JSON and to it, by its flow and its name." inputs
      ++ ["public static Wire<?> input(String flow, String node) {", "    return INPUT.get(flow + \"/\" + node);", "}"],
    wireTable "OUTPUT" "A node's output from JSON and to it, by its flow and its name." outputs
      ++ ["public static Wire<?> output(String flow, String node) {", "    return OUTPUT.get(flow + \"/\" + node);", "}"],
    wireTable "ENDED" "What an ending carries, by its flow, its node and its case, or null when it carries nothing." ended
      ++ ["public static Wire<?> ended(String flow, String node, String caseName) {",
          "    return ENDED.get(flow + \"/\" + node + \"/\" + caseName);", "}"]]
    ++ (if scalarRows.isEmpty then [] else [
    wireTable "SCALAR" "Each scalar type the package holds, by its name in the flow language." scalarRows
      ++ ["public static Wire<?> scalar(String name) {", "    return SCALAR.get(name);", "}"]])
    ++ (if provided.isEmpty then [] else [
    ["private static final Map<String, Map<String, Wire<?>>> PROVIDED_IN = new HashMap<>();", "", "static {"]
      ++ indent (provided.flatMap (fun (name, params, _) =>
          ["{", "    Map<String, Wire<?>> parameters = new LinkedHashMap<>();"]
            ++ indent (params.map (fun (p, w) => s!"parameters.put({javaString p}, {w});"))
            ++ [s!"    PROVIDED_IN.put({javaString name}, parameters);", "}"]))
      ++ ["}", "", "/** A provided interface's parameters, in order, each with its wire, by the interface's name. */",
          "public static Map<String, Wire<?>> providedIn(String name) {", "    return PROVIDED_IN.get(name);", "}"],
    wireTable "PROVIDED_OUT" "A provided interface's result from JSON and to it, by the interface's name."
        (provided.map (fun (name, _, res) => (name, res)))
      ++ ["public static Wire<?> providedOut(String name) {", "    return PROVIDED_OUT.get(name);", "}"]])
    ++ [
    ["/** How a run rested, as `flow run` prints it. */",
     "public static Json restJson(Rest rest) {",
     "    Map<String, Json> j = new LinkedHashMap<>();",
     "    if (rest instanceof Rest.Ended ended) {",
     "        j.put(\"ended\", Json.of(ended.node()));",
     "        j.put(\"case\", Json.of(ended.caseName()));",
     "        Wire<?> write = ended(ended.flow(), ended.node(), ended.caseName());",
     "        if (write != null) {",
     "            j.put(\"value\", write.writeAny(ended.value().orElseThrow()));",
     "        }",
     "    } else if (rest instanceof Rest.HandedOff handed) {",
     "        j.put(\"handedOff\", Json.of(handed.node()));",
     "        j.put(\"input\", input(handed.flow(), handed.node()).writeAny(handed.input()));",
     "    } else if (rest instanceof Rest.NoEdge none) {",
     "        j.put(\"noEdge\", Json.of(none.node()));",
     "        List<Json> matching = new ArrayList<>();",
     "        for (String edge : none.matching()) {",
     "            matching.add(Json.of(edge));",
     "        }",
     "        j.put(\"matching\", Json.array(matching));",
     "        j.put(\"output\", output(none.flow(), none.node()).writeAny(none.output()));",
     "    } else if (rest instanceof Rest.Waiting waiting) {",
     "        j.put(\"waiting\", Json.of(waiting.node()));",
     "    } else if (rest instanceof Rest.Unanswered unanswered) {",
     "        j.put(\"unanswered\", Json.of(unanswered.node()));",
     "        j.put(\"input\", input(unanswered.flow(), unanswered.node()).writeAny(unanswered.input()));",
     "    } else if (rest instanceof Rest.UnansweredCall call) {",
     "        j.put(\"unanswered\", Json.of(call.interfaceName()));",
     "        j.put(\"node\", Json.of(call.node()));"]
     ++ (if provided.isEmpty then [] else [
     "        Map<String, Json> in = new LinkedHashMap<>();",
     "        int at = 0;",
     "        for (Map.Entry<String, Wire<?>> parameter : providedIn(call.interfaceName()).entrySet()) {",
     "            in.put(parameter.getKey(), parameter.getValue().writeAny(call.arguments().get(at++)));",
     "        }",
     "        j.put(\"in\", Json.object(in));"])
     ++ ["    }", "    return Json.object(j);", "}"]]
  let body := (blocks.map (fun b => indent b)).intersperse [""] |>.flatten
  pure (["/** Each type of the package from JSON and to JSON, as the flow language reads and writes it. */",
    "public final class Codec {", "    private Codec() {}", ""] ++ body ++ ["}"])

end Emit.Java
