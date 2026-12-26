import Emit.Interface
import Emit.Words
/-!
A flow as a command line, as every language builds one: what a binding's command is checked against, how a field is
given as a switch, and the cases a command is tested with. A language writes the module that reads the arguments.
-/
namespace Emit
open Flow
open Lean (Json)

/-- A command, checked against the flows: what a command line and its cases are written from. -/
structure Command where
  name : String
  /-- Its function in the language's command-line module. -/
  function : String
  flow : Flow
  start : Node
  operation : Operation
  /-- The quiet handoffs, each as its flow and its node. -/
  quiet : List (String × String)
  /-- Every handoff a run of the flow can rest at, each as its flow and its node. -/
  handoffs : List (String × String)

/-- How a field is given as a switch. -/
inductive SwitchKind where
  /-- The switch's text is the value. -/
  | text
  /-- The switch and its opposite. -/
  | flag
  /-- The switch's text is read as JSON. -/
  | json
  deriving BEq, Repr

/-- Whether every value of the scalar is written as a JSON string. -/
def scalarIsText (s : Scalar) : Bool :=
  let samples := s.samples 4
  !samples.isEmpty && samples.all (fun v => match s.toJson v with
    | .str _ => true
    | _ => false)

def switchKind (t : Ty) : SwitchKind :=
  match (t.optOf?).getD t with
  | .text => .text
  | .bool => .flag
  | .scalar s => if scalarIsText s then .text else .json
  | _ => .json

/-- A field's switch: `--` and the field's words in small letters, with `-` between. -/
def switchName (field : String) : String := "--" ++ "-".intercalate ((nameWords field).map String.toLower)

/-- The fields of a flow's input that are switches: all but the content field, when the input is a record. -/
def Command.switches (c : Command) : List (String × Ty) :=
  match c.start.inTy with
  | .record fs => fs.toList.filter (fun (f, _) => some f != c.operation.content)
  | _ => []

def Command.isRecord (c : Command) : Bool :=
  match c.start.inTy with
  | .record _ => true
  | _ => false

/-- The binding's commands, or why one can't be. Each word the binding gives is held to the flow: the flow, the
content field, the plain fields, the failing endings and the quiet handoffs. `functionsFor` gives each command's
name the function its language has for it, in the same order. -/
def checkCommands (functionsFor : List String → List String) (b : Binding) (flows emitted : List Flow) : Except String (List Command) := do
  let mut out : List Command := []
  let wanted := (b.interfaces.filter (·.kind == "command")).toArray.qsort (fun x y => x.name < y.name) |>.toList
  let functions := functionsFor (wanted.map (·.name))
  for (i, function) in wanted.zip functions do
    let what := s!"the binding: the command {i.name}"
    let o ← match i.operations with
      | [o] => pure o
      | _ => throw s!"{what}: a command fronts one flow"
    let fronted ← checkOperation what o flows emitted
    let f := fronted.flow
    let start := fronted.start
    -- Each field that is a switch has its own, and none has the command's.
    let fields := match start.inTy with
      | .record fs => fs.names.filter (fun n => some n != o.content)
      | _ => []
    let isBool (g : String) : Bool := match start.inTy with
      | .record fs => (match fs.find? g with | some .bool => true | _ => false)
      | _ => false
    for field in fields do
      let switch := switchName field
      if switch == "--" then throw s!"{what}: the field {field} of {f.name} has no letter or digit to name a switch by"
      if ["--json", "--input", "--help"].contains switch then
        throw s!"{what}: the field {field} of {f.name} would be the switch {switch}, which is the command's own"
      if switch.startsWith "--no-" && fields.any (fun g => isBool g && "--no-" ++ ((switchName g).drop 2).toString == switch) then
        throw s!"{what}: the field {field} of {f.name} would be the switch {switch}, which another field's switch has as its opposite"
      if let some other := fields.find? (fun g => g != field && switchName g == switch) then
        throw s!"{what}: the fields {field} and {other} of {f.name} would both be the switch {switch}"
    out := out ++ [{ name := i.name, function, flow := f, start, operation := o, quiet := fronted.quiet, handoffs := fronted.handoffs }]
  pure out

/-- An input a flow would take, as JSON text with one more field, which holds `number` as it is written. A record's
codec reads past a field it hasn't, so only a rule about the number itself can refuse this. `none` where no run's
input is a record. -/
def withUnread (runs : Json) (number : String) : Option String :=
  let inputs := ((runs.getObjValAs? (Array Json) "cases").toOption.getD #[]).toList.filterMap (fun run => (run.getObjVal? "in").toOption)
  (inputs.find? (fun j => match j with | .obj _ => true | _ => false)).map (fun j =>
    let text := j.compress
    let inner := ((text.drop 1).dropEnd 1).toString
    "{" ++ inner ++ (if inner.isEmpty then "" else ",") ++ s!"\"x-unread\":{number}" ++ "}")

/-- What a command refuses, whatever its flow means: the arguments and standard input, and the exit code. Nothing is
written to standard output, and something to standard error. Every language's command is held to these, so a
command with no case still has them. 2 is for the arguments, and 3 for an input that isn't the flow's. The huge
exponent is in a field the flow hasn't, of an input it would take, wherever a run gives one: then only the rule about
exponents refuses it. -/
def cliRefusals (c : Command) (runs : Json) : List Json :=
  let refusal := fun (name : String) (args : List String) (stdin : Json) (code : Nat) =>
    Json.mkObj [("name", .str name), ("args", .arr (args.map Json.str).toArray), ("stdin", stdin), ("exit", .num code)]
  [refusal "unknown-switch" ["--no-such-switch-as-this"] .null 2]
  ++ (if c.operation.content.isSome then [refusal "json-beside-content" ["--json", "--", "a"] (.str "{}") 2] else [])
  ++ [refusal "not-json" ["--json"] (.str "{") 3,
      -- Read exactly, it would take time that grows with the square of the exponent.
      refusal "huge-exponent" ["--json"] (.str ((withUnread runs "1e2000000").getD "[1e2000000]")) 3]
  ++ (if c.isRecord then [refusal "not-the-input" ["--json"] (.str "[]") 3] else [])

/-- `tests/fixtures/cli/<command>.json`: for each run fixture of the command's flow, how it is given to the command and
what the command must do with it. A run is given as JSON, as switches, and with its content after the switches. A
flow that needs a body or a provided interface has no case: its fixtures were run with answers the command hasn't. -/
def cliFixtures (flows : List Flow) (c : Command) (runs : Json) : Json :=
  let o := c.operation
  let needs := flowNeeds flows c.flow
  let all := if needs.supplied || needs.provided then [] else ((runs.getObjValAs? (Array Json) "cases").toOption.getD #[]).toList
  let cases := all.flatMap (fun run =>
    let name := (run.getObjValAs? String "name").toOption.getD ""
    let input := (run.getObjVal? "in").toOption.getD .null
    let rest := (run.getObjVal? "rest").toOption.getD .null
    let text := fun (j : Json) (k : String) => (j.getObjValAs? String k).toOption
    -- What the command does: `none` where the rest doesn't say which of two handoffs it is.
    let expected : Option (Json × Option (String × Json) × (String × Json)) :=
      match text rest "handedOff", text rest "case" with
      | some node, _ =>
        let named := c.handoffs.filter (·.2.toLower == node.toLower)
        if !named.isEmpty && named.all c.quiet.contains then some (.num 0, none, ("nothing", .bool true))
        else if named.any c.quiet.contains then none
        else some (.num 4, none, ("json", rest))
      | none, some case_ =>
        if (text rest "ended").isNone then some (.num 4, none, ("json", rest))
        else
          let code : Json := if o.fails.contains case_ then .num 1 else .num 0
          let plain := (o.plain.lookup case_).bind (fun field => ((rest.getObjVal? "value").toOption.bind (fun v => (v.getObjVal? field).toOption)))
          some (code, plain.map (fun p => ("plain", p)), ("json", rest))
      | none, none => some (.num 4, none, ("json", rest))
    match expected with
    | none => []
    | some (code, plain, json) =>
      let case_ := fun (suffix : String) (args : List String) (stdin : Json) (out : String × Json) =>
        Json.mkObj [("name", .str s!"{name}-{suffix}"), ("args", .arr (args.map Json.str).toArray), ("stdin", stdin), ("exit", code), out]
      let quietly := json.1 == "nothing"
      let args := c.switches.flatMap (fun (field, t) =>
        match (input.getObjVal? field).toOption.getD .null, switchKind t with
        | .null, _ => []
        | .bool true, .flag => [switchName field]
        | .bool false, .flag => ["--no-" ++ ((switchName field).drop 2).toString]
        | .str s, .text => [s!"{switchName field}={s}"]
        | v, _ => [s!"{switchName field}={v.compress}"])
      let shown := if quietly then json else plain.getD json
      let content := o.content.bind (fun field => text input field)
      [case_ "json" ["--json"] (.str input.compress) json]
      ++ (if !c.isRecord || (content.isNone && args.isEmpty) then []
          else [case_ "switches" args ((content.map (fun t => Json.str (t ++ "\n"))).getD .null) shown])
      ++ (match content with
          | some t => [case_ "words" (args ++ ["--", t]) .null shown]
          | none => []))
  Json.mkObj [("command", .str c.name), ("flow", .str c.flow.name), ("cases", .arr cases.toArray),
    ("refusals", .arr (cliRefusals c runs).toArray)]

end Emit
