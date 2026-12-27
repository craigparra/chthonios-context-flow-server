import Emit.Vocabularies
import Emit.Digest
/-!
The binding: what a flow is emitted as.

A binding names a package and what it exports, and follows a profile's directions. A direction is a term of the
vocabulary `flow-bind` or of a language's, such as `flow-bind-py`. A determined direction is a row of its vocabulary,
and the generator follows it. An instructed one is prose for whoever writes what the generator can't, and decides no byte of
the code. Nothing here is text in a language.

`flow emit --binding` reads the exported binding: the names, and each direction with its term, slot, mode and text.
The flow service writes that file from stored resources and decides nothing in it.
-/
namespace Emit
open Lean (Json)

/-- A set of directions that many bindings share. The defaults are those of the language a flow is emitted in when no
binding names one. -/
structure Profile where
  name : String := "standard"
  language : Term := determined fallback.language "language"
  component : Term := determined "flow-bind:library" "component"
  naming : Term := fallbackStandard.naming
  layout : Term := fallbackStandard.layout
  tests : Term := fallbackStandard.tests
  /-- How a command line is built. Without it, a binding has none. -/
  command : Option Term := none
  /-- How an API is built. Without it, a binding has none. -/
  api : Option Term := none
  /-- How a body is broken to try its examples. Without it, none is. -/
  mutation : Option Term := none
  /-- By the interface's name. One that isn't here takes its vocabulary's `standardAnswer`. -/
  provides : List (String × Term) := []
  /-- For the author of every node the generator can't write. -/
  bodies : List Term := []
  deriving Repr, BEq

/-- A name the package exports, and the flows it stands for. -/
structure Export where
  name : String
  flows : List String
  deriving Repr, BEq

/-- A flow behind an interface, and what the graph can't say of it: the input field that plain text fills, the field
of an ending that is given as plain text, the endings that mean failure, and the handoffs that are a quiet success. -/
structure Operation where
  flow : String
  content : Option String := none
  /-- By the ending's case: the field of its value. -/
  plain : List (String × String) := []
  fails : List String := []
  /-- By a node's name, or `<flow>/<node>` for a node of a flow the operation's flow runs. -/
  quiet : List String := []
  deriving Repr, BEq

/-- A layer over the library: a command line, or an API. Only it knows of content types. -/
structure Interface where
  /-- `command` or `api`. -/
  kind : String
  name : String
  operations : List Operation
  deriving Repr, BEq

/-- One example of what a node's body must do: for this input, exactly this output. A `null` output says the body
gives no answer. `shown` says whether whoever writes the body may see it. -/
structure Example where
  name : String
  input : Json
  out : Json
  shown : Bool := false

instance : BEq Example := ⟨fun a b => a.name == b.name && a.input.compress == b.input.compress && a.out.compress == b.out.compress && a.shown == b.shown⟩
instance : Repr Example := ⟨fun x _ => s!"{x.name}: {x.input.compress} -> {x.out.compress}"⟩

/-- The examples a node's body is judged by, as the resource a binding names holds them. `survivors` is the most
breaks of a body that may still pass every one. -/
structure Examples where
  name : String
  flow : String
  node : String
  examples : List Example
  survivors : Option Nat := none
  deriving Repr, BEq

def Examples.toJson (e : Examples) : Json :=
  Json.mkObj ([("name", .str e.name), ("flow", .str e.flow.toLower), ("node", .str e.node.toLower),
    ("cases", .arr (e.examples.map (fun x => Json.mkObj [("name", .str x.name), ("in", x.input), ("out", x.out), ("shown", .bool x.shown)])).toArray)]
    ++ (e.survivors.map (fun n => [("survivors", Json.num n)])).getD [])

/-- What a flow is emitted as. With a package alone it follows the standard profile of `fallback`. -/
structure Binding where
  package : String
  name : String := ""
  flow : Option String := none
  exports : List Export := []
  /-- By a node's name, or `<flow>/<node>` for a node of a flow the bound one runs. -/
  bodies : List (String × List Term) := []
  /-- By a node's name, as `bodies` is: the examples its body is judged by. -/
  examples : List (String × Examples) := []
  interfaces : List Interface := []
  profile : Profile := {}
  deriving Repr, BEq

/-- The vocabulary of the binding's language. -/
def Binding.vocabulary (b : Binding) : Vocabulary := (vocabularyOf b.profile.language.term).getD fallback

/-- What answers a provided interface. -/
def Binding.answers (b : Binding) (interface : String) : Term :=
  ((b.profile.provides.find? (·.1 == interface)).map (·.2)).getD (b.vocabulary.standardAnswer interface)

/-- The directions for the author of a node's body: the profile's, then the binding's for that node, each once. The
binding names a node of the flow it binds, `top`, by its name alone, and a node of a flow that one runs as
`<flow>/<node>`. -/
def Binding.bodyDirections (b : Binding) (top flow node : String) : List Term :=
  let own := (b.bodies.filter (fun (k, _) =>
    (k.toLower == node.toLower && flow.toLower == top.toLower) || k.toLower == s!"{flow}/{node}".toLower)).flatMap (·.2)
  (b.profile.bodies ++ own).foldl (fun seen t => if seen.any (·.term == t.term) then seen else seen ++ [t]) []

/-- Language, component and package, as the record of an emit holds them. -/
def Binding.words (b : Binding) : Json :=
  Json.mkObj [("language", .str b.vocabulary.word), ("component", .str "library"), ("package", .str b.package)]

private def Term.toJson (t : Term) : Json :=
  if t.mode == "determined" then Json.mkObj [("term", .str t.term)]
  else Json.mkObj [("term", .str t.term), ("label", .str t.label), ("comment", .str t.comment)]

/-- The binding with nothing in it that changes no byte of the package: a determined direction is its term alone,
and a direction that is the standard one isn't listed. Two bindings that say the same have the same JSON. -/
def Binding.toJson (b : Binding) : Json :=
  let p := b.profile
  let sorted := fun (xs : List String) => (xs.toArray.qsort (· < ·)).toList
  let operation := fun (o : Operation) => Json.mkObj ([("flow", Json.str o.flow.toLower)]
    ++ (o.content.map (fun c => [("content", Json.str c)])).getD []
    ++ (if o.plain.isEmpty then [] else [("plain", Json.mkObj (o.plain.map (fun (c, f) => (c, Json.str f))))])
    ++ (if o.fails.isEmpty then [] else [("fails", .arr ((sorted o.fails).map Json.str).toArray)])
    ++ (if o.quiet.isEmpty then [] else [("quiet", .arr ((sorted (o.quiet.map (·.toLower))).map Json.str).toArray)]))
  -- In the order of their kinds and names, so that the order they were written in changes no byte.
  let interfaces := (b.interfaces.toArray.qsort (fun x y => x.kind < y.kind || (x.kind == y.kind && x.name < y.name))).toList.map (fun i =>
    Json.mkObj [("kind", .str i.kind), ("name", .str i.name), ("operations", .arr (i.operations.map operation).toArray)])
  let provides := p.provides.filter (fun (i, t) => t.toJson != (b.vocabulary.standardAnswer i).toJson)
  Json.mkObj ([("binding", .str b.name), ("package", .str b.package),
    ("exports", .arr ((b.exports.toArray.qsort (fun x y => x.name < y.name)).map (fun e =>
      Json.mkObj [("name", .str e.name), ("flows", .arr (e.flows.map Json.str).toArray)]))),
    ("bodies", Json.mkObj (b.bodies.map (fun (k, ts) => (k.toLower, Json.arr (ts.map Term.toJson).toArray)))),
    ("profile", Json.mkObj ([("name", .str p.name), ("language", p.language.toJson), ("component", p.component.toJson),
      ("naming", p.naming.toJson), ("layout", p.layout.toJson), ("tests", p.tests.toJson),
      ("provides", Json.mkObj (provides.map (fun (i, t) => (i, t.toJson)))),
      ("bodies", .arr (p.bodies.map Term.toJson).toArray)]
      ++ (p.command.map (fun t => [("command", t.toJson)])).getD []
      ++ (p.api.map (fun t => [("api", t.toJson)])).getD []
      ++ (p.mutation.map (fun t => [("mutation", t.toJson)])).getD []))]
    ++ (b.flow.map (fun f => [("flow", Json.str f.toLower)])).getD []
    -- A binding with no interface says what it said before there were any, and has the digest it had.
    ++ (if interfaces.isEmpty then [] else [("interfaces", Json.arr interfaces.toArray)])
    -- A binding with no examples says what it said before there were any.
    ++ (if b.examples.isEmpty then [] else [("judgedBy", Json.mkObj (b.examples.map (fun (k, e) => (k.toLower, e.toJson))))]))

/-- The digest of the binding: the SHA-256 of what it says, whatever the order it was written in. -/
def Binding.digest (b : Binding) : String := sha256Text b.toJson.compress

/-- The rows, the interfaces each language's library answers and the core's `supplied`, for
`examples/bindings/rows.json`. -/
def rowsJson : Json :=
  Json.mkObj [
    ("rows", .arr (rows.map (fun r => Json.mkObj ([("term", .str r.term), ("slot", .str r.slot)]
      ++ (r.interface.map (fun i => [("interface", Json.str i)])).getD []))).toArray),
    ("answered", Json.mkObj (vocabularies.map (fun v => (v.group, Json.arr (v.libraryAnswers.map Json.str).toArray)))),
    ("supplied", Json.mkObj [("term", .str suppliedTerm.term), ("slot", .str suppliedTerm.slot), ("mode", .str suppliedTerm.mode),
      ("label", .str suppliedTerm.label), ("comment", .str suppliedTerm.comment)])]

/-- A provided interface's name: two words of small letters, digits and `_`, with a dot between. -/
def isInterfaceName (s : String) : Bool :=
  let word := fun (w : String) => !w.isEmpty && w.toList.all (fun c => c.isLower || c.isDigit || c == '_')
    && (w.toList.head?.map Char.isLower).getD false
  match s.splitOn "." with
  | [a, b] => word a && word b
  | _ => false

private def fieldsOf (what : String) (known : List String) (j : Json) : Except String (List (String × Json)) :=
  match j with
  | .obj kvs => do
    let fields := kvs.toList
    for (k, _) in fields do
      if !known.contains k then throw s!"{what}: unknown field {k}. It has {", ".intercalate known}"
    pure fields
  | _ => throw s!"{what}: expected an object"

private def textOf (what : String) (fields : List (String × Json)) (k : String) (otherwise : Option String := none) :
    Except String String :=
  match fields.lookup k, otherwise with
  | some (.str s), _ => pure s
  | none, some d => pure d
  | none, none => throw s!"{what}: it needs {if "aeiou".toList.contains (k.toList.headD 'x') then "an" else "a"} {k}"
  | some _, _ => throw s!"{what}: {k} must be text"

/-- Whether `s` can name a binding or a profile: letters, digits, `-`, `_` and `.`. A name reaches a docstring, so it
may hold nothing that could end one. -/
def isPlainName (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 253 && s.toList.all (fun c => (c.isAlphanum && c.toNat < 128) || c == '-' || c == '_' || c == '.')

/-- Whether `s` is a term's name: a vocabulary's prefix, a colon and a name. -/
def isTermName (s : String) : Bool :=
  match s.splitOn ":" with
  | [prefix_, name] => isPlainName prefix_ && isPlainName name
  | _ => false

private def readTerm (what : String) (j : Json) : Except String Term := do
  let fields ← fieldsOf what ["term", "slot", "mode", "label", "comment", "interface"] j
  let term ← textOf what fields "term"
  if !isTermName term then
    throw s!"{what}: {(term.take 80).toString.quote} is no term. A term is vocabulary:name, each of letters, digits, -, _ and ."
  let mode ← textOf what fields "mode"
  if !["determined", "instructed"].contains mode then
    throw s!"{what}: the direction {term} has the mode {mode}. A mode is determined or instructed"
  let interface ← match fields.lookup "interface" with
    | none => pure none
    | some (.str s) => pure (some s)
    | some _ => throw s!"{what}: the interface of {term} must be text"
  pure { term, slot := ← textOf what fields "slot", mode, label := ← textOf what fields "label" (some ""),
         comment := ← textOf what fields "comment" (some ""), interface }

/-- Whether the direction may stand in `slot`, among `rows`: a determined one has a row there, and an instructed one
says something. -/
private def checkRows (rows : List Row) (what slot : String) (t : Term) : Except String Unit := do
  match rows.find? (·.term == t.term) with
  | some row =>
    if t.mode != "determined" then
      throw s!"{what}: {t.term} is a determined direction, which the generator follows. It is given as {t.mode}"
    if row.slot != t.slot then throw s!"{what}: {t.term} is a direction for {row.slot}, and is given as one for {t.slot}"
  | none =>
    if t.mode == "determined" then
      let known := (rows.filter (·.slot == slot)).map (·.term)
      throw (s!"{what}: flow emit has no direction {t.term}. For {slot} it has "
        ++ (if known.isEmpty then "none: such a direction is instructed" else ", ".intercalate known))
    if !["provides", "body"].contains slot then
      throw (s!"{what}: {t.term} is an instructed direction for {slot}, and nothing would follow it: the generator "
        ++ "writes all that the slot decides. Only a body and a provided interface take an instructed direction")
    if t.comment.toList.all Char.isWhitespace then
      throw s!"{what}: the direction {t.term} has no comment, and the comment is the instruction"
  if t.slot != slot then throw s!"{what}: {t.term} is a direction for {t.slot}, not for {slot}"

/-- Whether the direction may stand in `slot` of a profile in the language of `voc`: it is of that vocabulary or the
core's, and never of another language's. -/
private def checkTerm (voc : Vocabulary) (what slot : String) (t : Term) : Except String Unit := do
  let group := (t.term.splitOn ":").headD ""
  if group != voc.group && vocabularies.any (·.group == group) then
    throw (s!"{what}: {t.term} is a direction of {group}, and the profile's language, {voc.language}, is of {voc.group}. "
      ++ s!"A profile takes its directions from {voc.group} and from flow-bind")
  checkRows (coreRows ++ voc.rows) what slot t

private def readSlot (voc : Vocabulary) (what slot : String) (fields : List (String × Json)) (otherwise : Option Term) : Except String Term := do
  match fields.lookup slot, otherwise with
  | none, some d => pure d
  | none, none => throw s!"{what}: it needs a {slot}"
  | some j, _ => do
    let t ← readTerm s!"{what}: {slot}" j
    checkTerm voc s!"{what}: {slot}" slot t
    pure t

private def readProvides (voc : Vocabulary) (what : String) (j : Json) : Except String (List (String × Term)) := do
  let fields ← match j with
    | .obj kvs => pure kvs.toList
    | _ => throw s!"{what}: provides: expected an object, from an interface's name to a direction"
  fields.mapM (fun (i, tj) => do
    if !isInterfaceName i then throw s!"{what}: provides: {i} isn't a provided interface's name"
    let here := s!"{what}: provides: {i}"
    let t ← readTerm here tj
    checkTerm voc here "provides" t
    match t.interface with
    | some other => if other != i then throw s!"{here}: {t.term} answers {other}, not {i}"
    | none => pure ()
    -- The row says which interface a determined direction answers, whatever the file says.
    match (voc.rows.find? (·.term == t.term)).bind (·.interface) with
    | some only => if only != i then throw s!"{here}: {t.term} answers {only}, not {i}"
    | none => pure ()
    if let some why := voc.refusesAnswer i t then throw s!"{here}: {why}"
    pure (i, t))

private def readBodies (voc : Vocabulary) (what : String) (j : Json) : Except String (List Term) :=
  match j with
  | .arr ts => ts.toList.mapM (fun tj => do
      let t ← readTerm what tj
      checkTerm voc what "body" t
      pure t)
  | _ => throw s!"{what}: expected a list of directions"

private def readProfile (j : Json) : Except String Profile := do
  let what := "the profile"
  let fields ← fieldsOf what ["name", "language", "component", "naming", "layout", "tests", "command", "api", "mutation", "provides", "bodies"] j
  let name ← textOf what fields "name" (some "standard")
  if !isPlainName name then
    throw s!"{what}: its name, {(name.take 80).toString.quote}, must be of letters, digits, -, _ and ."
  -- The language first: it says which vocabulary the rest are of.
  let language ← match fields.lookup "language" with
    | none => throw s!"{what}: it needs a language"
    | some j => do
      let t ← readTerm s!"{what}: language" j
      checkRows rows s!"{what}: language" "language" t
      pure t
  let voc ← match vocabularyOf language.term with
    | some v => pure v
    | none => throw s!"{what}: language: {language.term} is no language's direction"
  let given := fun (slot : String) => (match fields.lookup slot with
    | none => pure none
    | some _ => some <$> readSlot voc what slot fields none : Except String (Option Term))
  let component ← readSlot voc what "component" fields none
  let naming ← given "naming"
  let layout ← given "layout"
  let tests ← given "tests"
  let command ← given "command"
  let api ← given "api"
  let mutation ← given "mutation"
  let provides ← match fields.lookup "provides" with
    | none => pure []
    | some p => readProvides voc what p
  let bodies ← match fields.lookup "bodies" with
    | none => pure []
    | some bs => readBodies voc s!"{what}: bodies" bs
  -- What the profile leaves out is the language's standard, which a language has once it has an emitter.
  let standard ← match voc.standard with
    | some s => pure s
    | none => throw s!"the binding: flow emit has no emitter for {voc.language} yet"
  pure { name, language, component, naming := naming.getD standard.naming, layout := layout.getD standard.layout,
         tests := tests.getD standard.tests, command, api, mutation, provides, bodies }

private def readExports (j : Json) : Except String (List Export) :=
  match j with
  | .arr es => es.toList.mapM (fun e => do
      let what := "the binding: exports"
      let fields ← fieldsOf what ["name", "flows"] e
      let name ← textOf what fields "name"
      let flows ← match fields.lookup "flows" with
        | some (.arr fs) => fs.toList.mapM (fun f => match f with
            | .str s => pure s
            | _ => throw s!"{what}: the flows of {name} must be names")
        | _ => throw s!"{what}: {name} needs its flows, as a list of names"
      if flows.isEmpty then throw s!"{what}: {name} stands for no flow"
      pure { name, flows : Export })
  | _ => throw "the binding: exports: expected a list"

/-- A name of the flow language as a binding may give it: a field or a case. It reaches generated code only as a
name, and may hold nothing else. -/
def isWordName (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 63 && s.toList.all (fun c => (c.isAlphanum && c.toNat < 128) || c == '_')
    && !(s.toList.head?.map Char.isDigit).getD true

/-- A command's name, which is a script's: small letters, digits and `-`, starting with a letter. -/
def isCommandName (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 63 && s.toList.all (fun c => c.isLower || c.isDigit || c == '-')
    && (s.toList.head?.map Char.isLower).getD false && s.toList.all (·.toNat < 128)

/-- A node, as a binding names it: its name, or `<flow>/<node>`. -/
def isNodeRef (s : String) : Bool :=
  let part := fun (w : String) => isPlainName w && !w.startsWith "."
  match s.splitOn "/" with
  | [n] => part n
  | [f, n] => part f && part n
  | _ => false

private def namesOf (what k : String) (ok : String → Bool) (kind : String) (fields : List (String × Json)) (fold : Bool := false) :
    Except String (List String) := do
  match fields.lookup k with
  | none => pure []
  | some (.arr xs) =>
    let names ← xs.toList.mapM (fun x => match x with
      | .str s => if ok s then pure s else throw s!"{what}: {k}: {(s.take 80).toString.quote} is no {kind}"
      | _ => throw s!"{what}: {k}: expected a list of names")
    for n in names do
      let same := fun (m : String) => if fold then m.toLower == n.toLower else m == n
      if (names.filter same).length > 1 then throw s!"{what}: {k}: {if fold then n.toLower else n} is there twice"
    pure names
  | some _ => throw s!"{what}: {k}: expected a list of names"

private def readOperation (what : String) (j : Json) : Except String Operation := do
  let fields ← fieldsOf what ["flow", "content", "plain", "fails", "quiet"] j
  let flow ← textOf what fields "flow"
  let content ← match fields.lookup "content" with
    | none => pure none
    | some (.str s) => if isWordName s then pure (some s) else throw s!"{what}: content, {(s.take 80).toString.quote}, is no field's name"
    | some _ => throw s!"{what}: content must be a field's name"
  let plain ← match fields.lookup "plain" with
    | none => pure []
    | some (.obj kvs) => kvs.toList.mapM (fun (c, f) => match f with
        | .str s =>
          if !isWordName c then throw s!"{what}: plain: {(c.take 80).toString.quote} is no case's name"
          else if !isWordName s then throw s!"{what}: plain: the field of {c}, {(s.take 80).toString.quote}, is no field's name"
          else pure (c, s)
        | _ => throw s!"{what}: plain: the field of {c} must be a field's name")
    | some _ => throw s!"{what}: plain: expected an object, from an ending's case to a field's name"
  pure { flow, content, plain, fails := ← namesOf what "fails" isWordName "case's name" fields,
         quiet := ← namesOf what "quiet" isNodeRef "node: a node is named by its name, or as flow/node" fields (fold := true) }

private def readInterfaces (profile : Profile) (j : Json) : Except String (List Interface) := do
  let items ← match j with
    | .arr xs => pure xs.toList
    | _ => throw "the binding: interfaces: expected a list"
  let mut out : List Interface := []
  for item in items do
    let what := "the binding: interfaces"
    let fields ← fieldsOf what ["kind", "name", "operations"] item
    let kind ← textOf what fields "kind"
    if !["command", "api"].contains kind then
      throw s!"{what}: {(kind.take 80).toString.quote} is no kind of interface. An interface is a command or an api"
    let name ← textOf what fields "name"
    let shown := (name.take 80).toString.quote
    let isApi := kind == "api"
    -- An API's name is its title. It is free text, and reaches a file only quoted.
    if isApi && (name.isEmpty || name.length > 80 || name.toList.any (fun (c : Char) => c.toNat < 32 || c.toNat == 127)) then
      throw s!"{what}: an API's name is its title: 1 to 80 characters on one line. This one is {shown}"
    if !isApi && !isCommandName name then
      throw s!"{what}: {shown} can't be a command's name. Use small letters, digits and -, starting with a letter, and at most 63"
    let here := if isApi then s!"{what}: the API {name}" else s!"{what}: the command {name}"
    let operations : List Operation ← (match fields.lookup "operations" with
      | some (.arr os) => os.toList.mapM (readOperation here)
      | _ => throw s!"{here}: it needs its operations, as a list" : Except String (List Operation))
    if isApi then
      if operations.isEmpty then throw s!"{here}: an API fronts one flow or more, and this has no operation"
      match operations.find? (fun (o : Operation) => (operations.filter (fun (p : Operation) => p.flow.toLower == o.flow.toLower)).length > 1) with
      | some o => throw s!"{here}: the flow {o.flow.toLower} is there twice. Names ignore case, so give a flow one operation"
      | none => pure ()
      match out.find? (fun (i : Interface) => i.kind == "api") with
      | some first => throw s!"{what}: the APIs {first.name} and {name}: a binding has one API, which fronts as many flows as it names"
      | none => pure ()
      if profile.api.isNone then
        throw s!"{here}: the profile {profile.name} has no api direction, which says how an API is built"
    else
      if operations.length != 1 then
        throw s!"{here}: a command fronts one flow, and this has {operations.length} operations"
      if out.any (fun i => i.kind == kind && i.name == name) then throw s!"{what}: the command {name} is there twice"
      if profile.command.isNone then
        throw s!"{here}: the profile {profile.name} has no command direction, which says how a command is built"
    out := out ++ [({ kind, name, operations } : Interface)]
  pure out

/-- The examples a binding names for one node, as the exporter copies them in. -/
def readExamples (what : String) (j : Json) : Except String Examples := do
  let fields ← fieldsOf what ["name", "flow", "node", "cases", "survivors"] j
  let name ← textOf what fields "name"
  let what := s!"{what}, {name}"
  let cases ← match fields.lookup "cases" with
    | some (.arr cs) => pure cs.toList
    | _ => throw s!"{what}: cases must be a list of examples"
  if cases.isEmpty then throw s!"{what}: it has no example. Give at least one input with the output the body must give"
  let examples ← cases.mapM (fun c => do
    let label := ((c.getObjValAs? String "name").toOption.map (fun n => s!"{what}: the example {n}")).getD s!"{what}: an example"
    let cf ← fieldsOf label ["name", "in", "out", "shown"] c
    let n ← textOf label cf "name"
    let input ← match cf.lookup "in" with
      | some v => pure v
      | none => throw s!"{label}: it has no in, the input the body is given"
    let out ← match cf.lookup "out" with
      | some v => pure v
      | none => throw s!"{label}: it has no out, the output the body must give. null says it gives no answer"
    let shown ← match cf.lookup "shown" with
      | none => pure false
      | some (.bool s) => pure s
      | some _ => throw s!"{label}: shown must be true or false"
    pure ({ name := n, input, out, shown } : Example))
  for x in examples do
    if (examples.filter (·.name == x.name)).length > 1 then throw s!"{what}: the example {x.name} is there twice"
  let survivors ← match fields.lookup "survivors" with
    | none => pure none
    | some j => match j.getNat? with
      | .ok n => pure (some n)
      | .error _ => throw s!"{what}: survivors must be a whole number of 0 or more: the most breaks of a body that may pass every example"
  pure { name, flow := ← textOf what fields "flow", node := ← textOf what fields "node", examples, survivors }

/-- The exported binding in `j`. With none, it is the standard profile and a package named after the flow file. -/
def Binding.read (fileName : String) (j : Option Json) : Except String Binding := do
  let stem := ((fileName.splitOn "/").getLastD fileName).splitOn "." |>.headD fileName
  let b ← match j with
    | none => pure { package := fallback.packageFor stem : Binding }
    | some j =>
      if (j.getObjVal? "profile").isOk then do
        let what := "the binding"
        let fields ← fieldsOf what ["binding", "flow", "package", "exports", "bodies", "judgedBy", "interfaces", "profile"] j
        let profile ← readProfile ((j.getObjVal? "profile").toOption.getD .null)
        let bodies ← match fields.lookup "bodies" with
          | none => pure []
          | some (.obj kvs) => kvs.toList.mapM (fun (node, ts) => do
              pure (node, ← readBodies ((vocabularyOf profile.language.term).getD fallback) s!"{what}: the body of {node}" ts))
          | some _ => throw s!"{what}: bodies: expected an object, from a node's name to its directions"
        let examples ← match fields.lookup "judgedBy" with
          | none => pure []
          | some (.obj kvs) => kvs.toList.mapM (fun (node, e) => do pure (node, ← readExamples s!"{what}: the examples of {node}" e))
          | some _ => throw s!"{what}: judgedBy: expected an object, from a node's name to its examples"
        for (k, _) in examples do
          if (examples.filter (·.1.toLower == k.toLower)).length > 1 then
            throw s!"{what}: judgedBy: {k.toLower} is there twice. Names ignore case, so give a node's examples once"
        let name ← textOf what fields "binding" (some "")
        if !name.isEmpty && !isPlainName name then
          throw s!"{what}: binding, its name, is {(name.take 80).toString.quote}. A name is of letters, digits, -, _ and ."
        for (k, _) in bodies do
          if (bodies.filter (·.1.toLower == k.toLower)).length > 1 then
            throw s!"{what}: bodies: {k.toLower} is there twice. Names ignore case, so give a node's directions once"
        pure { package := ← textOf what fields "package", name,
               flow := ← (match fields.lookup "flow" with
                 | none => pure none
                 | some (.str s) => pure (some s)
                 | some _ => throw s!"{what}: flow must be a flow's name"),
               exports := ← (match fields.lookup "exports" with
                 | none => pure []
                 | some es => readExports es),
               bodies, examples, profile,
               interfaces := ← (match fields.lookup "interfaces" with
                 | none => pure []
                 | some is => readInterfaces profile is) }
      else throw ("the binding: it has no profile, so it isn't an exported binding. An exported binding has binding, flow, "
        ++ "package, exports, bodies, interfaces and profile, and examples/bindings has one for each example")
  if let some why := b.vocabulary.refusesPackage b.package then throw s!"the binding: {why}"
  pure b

end Emit
