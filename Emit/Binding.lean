import Emit.PyProvided
import Emit.Digest
/-!
The binding: what a flow is emitted as.

A binding names a package and what it exports, and follows a profile's directions. A direction is a term of the
vocabulary `flow-bind` or of a language's, `flow-bind-py` here. A determined direction is a row below, and the
generator follows it. An instructed one is prose for whoever writes what the generator can't, and decides no byte of
the code. Nothing here is text in Python.

`flow emit --binding` reads the exported binding: the names, and each direction with its term, slot, mode and text.
The flow service writes that file from stored resources and decides nothing in it.
-/
namespace Emit
open Lean (Json)

/-- A direction, as the exported binding gives it. `comment` is the instruction. -/
structure Term where
  term : String
  slot : String
  mode : String := "determined"
  label : String := ""
  comment : String := ""
  interface : Option String := none
  deriving Repr, BEq

/-- A determined direction the generator follows: its term, its slot, and the one interface it answers. -/
structure Row where
  term : String
  slot : String
  interface : Option String := none
  deriving Repr, BEq

/-- Every determined direction. The vocabularies in `chthonios-context` name the same ones, and
`tools/test_directions.py` fails when they differ. -/
def rows : List Row := [
  ⟨"flow-bind:library", "component", none⟩,
  ⟨"flow-bind-py:argparse", "command", none⟩,
  ⟨"flow-bind-py:earlier-instant", "provides", some "zone.to_instant"⟩,
  ⟨"flow-bind-py:fastapi", "api", none⟩,
  ⟨"flow-bind-py:later-instant", "provides", some "zone.to_instant"⟩,
  ⟨"flow-bind-py:pep-8", "naming", none⟩,
  ⟨"flow-bind-py:python-3-12", "language", none⟩,
  ⟨"flow-bind-py:src-layout", "layout", none⟩,
  ⟨"flow-bind-py:standard-library", "provides", none⟩,
  ⟨"flow-bind-py:unittest", "tests", none⟩]

/-- The interfaces Python's library answers. -/
def libraryAnswers : List String :=
  ["compress.deflate", "compress.inflate", "float.add", "float.div", "float.mul", "float.of_decimal", "float.sqrt",
   "float.sub", "float.to_decimal", "hash.sha256", "regex.matches", "regex.replace", "zone.to_instant", "zone.to_local"]

private def determined (term slot : String) (interface : Option String := none) : Term := { term, slot, interface }

/-- The core's direction for an interface the package doesn't answer, with the vocabulary's own words. -/
def suppliedTerm : Term :=
  { term := "flow-bind:supplied", slot := "provides", mode := "instructed", label := "supplied",
    comment := "The package gives no answer of its own for this interface. Whoever uses or completes the package "
      ++ "supplies one, and the package's tests hold it to the interface's contract." }

/-- What an interface takes when a profile doesn't list it. -/
def standardAnswer (interface : String) : Term :=
  if interface == "zone.to_instant" then determined "flow-bind-py:earlier-instant" "provides" (some interface)
  else if libraryAnswers.contains interface then determined "flow-bind-py:standard-library" "provides"
  else suppliedTerm

/-- A set of directions that many bindings share. The defaults are Python's standard ones. -/
structure Profile where
  name : String := "standard"
  language : Term := determined "flow-bind-py:python-3-12" "language"
  component : Term := determined "flow-bind:library" "component"
  naming : Term := determined "flow-bind-py:pep-8" "naming"
  layout : Term := determined "flow-bind-py:src-layout" "layout"
  tests : Term := determined "flow-bind-py:unittest" "tests"
  /-- How a command line is built. Without it, a binding has none. -/
  command : Option Term := none
  /-- How an API is built. Without it, a binding has none. -/
  api : Option Term := none
  /-- By the interface's name. One that isn't here takes `standardAnswer`. -/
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

/-- What a flow is emitted as. With a package alone it follows Python's standard profile. -/
structure Binding where
  package : String
  name : String := ""
  flow : Option String := none
  exports : List Export := []
  /-- By a node's name, or `<flow>/<node>` for a node of a flow the bound one runs. -/
  bodies : List (String × List Term) := []
  interfaces : List Interface := []
  profile : Profile := {}
  deriving Repr, BEq

/-- What answers a provided interface. -/
def Binding.answers (b : Binding) (interface : String) : Term :=
  ((b.profile.provides.find? (·.1 == interface)).map (·.2)).getD (standardAnswer interface)

/-- The directions for the author of a node's body: the profile's, then the binding's for that node, each once. The
binding names a node of the flow it binds, `top`, by its name alone, and a node of a flow that one runs as
`<flow>/<node>`. -/
def Binding.bodyDirections (b : Binding) (top flow node : String) : List Term :=
  let own := (b.bodies.filter (fun (k, _) =>
    (k.toLower == node.toLower && flow.toLower == top.toLower) || k.toLower == s!"{flow}/{node}".toLower)).flatMap (·.2)
  (b.profile.bodies ++ own).foldl (fun seen t => if seen.any (·.term == t.term) then seen else seen ++ [t]) []

/-- What the package answers an interface with, or none where the direction leaves it to whoever uses the package.
Each determined `provides` row has its Python here. -/
def Binding.default (b : Binding) (interface : String) : Option Default :=
  let t := b.answers interface
  if t.mode != "determined" then none
  else if t.term == "flow-bind-py:later-instant" then some (zoneInstantDefault true)
  else standardDefault interface

/-- Language, component and package, as the record of an emit holds them. -/
def Binding.words (b : Binding) : Json :=
  Json.mkObj [("language", .str "python"), ("component", .str "library"), ("package", .str b.package)]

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
  let provides := p.provides.filter (fun (i, t) => t.toJson != (standardAnswer i).toJson)
  Json.mkObj ([("binding", .str b.name), ("package", .str b.package),
    ("exports", .arr ((b.exports.toArray.qsort (fun x y => x.name < y.name)).map (fun e =>
      Json.mkObj [("name", .str e.name), ("flows", .arr (e.flows.map Json.str).toArray)]))),
    ("bodies", Json.mkObj (b.bodies.map (fun (k, ts) => (k.toLower, Json.arr (ts.map Term.toJson).toArray)))),
    ("profile", Json.mkObj ([("name", .str p.name), ("language", p.language.toJson), ("component", p.component.toJson),
      ("naming", p.naming.toJson), ("layout", p.layout.toJson), ("tests", p.tests.toJson),
      ("provides", Json.mkObj (provides.map (fun (i, t) => (i, t.toJson)))),
      ("bodies", .arr (p.bodies.map Term.toJson).toArray)]
      ++ (p.command.map (fun t => [("command", t.toJson)])).getD []
      ++ (p.api.map (fun t => [("api", t.toJson)])).getD []))]
    ++ (b.flow.map (fun f => [("flow", Json.str f.toLower)])).getD []
    -- A binding with no interface says what it said before there were any, and has the digest it had.
    ++ (if interfaces.isEmpty then [] else [("interfaces", Json.arr interfaces.toArray)]))

/-- The digest of the binding: the SHA-256 of what it says, whatever the order it was written in. -/
def Binding.digest (b : Binding) : String := sha256Text b.toJson.compress

/-- The rows, the interfaces Python's library answers and the core's `supplied`, for `examples/bindings/rows.json`. -/
def rowsJson : Json :=
  Json.mkObj [
    ("rows", .arr (rows.map (fun r => Json.mkObj ([("term", .str r.term), ("slot", .str r.slot)]
      ++ (r.interface.map (fun i => [("interface", Json.str i)])).getD []))).toArray),
    ("answered", .arr (libraryAnswers.map Json.str).toArray),
    ("supplied", Json.mkObj [("term", .str suppliedTerm.term), ("slot", .str suppliedTerm.slot), ("mode", .str suppliedTerm.mode),
      ("label", .str suppliedTerm.label), ("comment", .str suppliedTerm.comment)])]

def isPackageName (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isLower || c.isDigit || c == '_') && !(s.toList.head?.map Char.isDigit).getD true
    && !pyKeywords.contains s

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

/-- Whether the direction may stand in `slot`: a determined one has a row there, and an instructed one says something. -/
private def checkTerm (what slot : String) (t : Term) : Except String Unit := do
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

private def readSlot (what slot : String) (fields : List (String × Json)) (otherwise : Option Term) : Except String Term := do
  match fields.lookup slot, otherwise with
  | none, some d => pure d
  | none, none => throw s!"{what}: it needs a {slot}"
  | some j, _ => do
    let t ← readTerm s!"{what}: {slot}" j
    checkTerm s!"{what}: {slot}" slot t
    pure t

private def readProvides (what : String) (j : Json) : Except String (List (String × Term)) := do
  let fields ← match j with
    | .obj kvs => pure kvs.toList
    | _ => throw s!"{what}: provides: expected an object, from an interface's name to a direction"
  fields.mapM (fun (i, tj) => do
    if !isInterfaceName i then throw s!"{what}: provides: {i} isn't a provided interface's name"
    let here := s!"{what}: provides: {i}"
    let t ← readTerm here tj
    checkTerm here "provides" t
    match t.interface with
    | some other => if other != i then throw s!"{here}: {t.term} answers {other}, not {i}"
    | none => pure ()
    -- The row says which interface a determined direction answers, whatever the file says.
    match (rows.find? (·.term == t.term)).bind (·.interface) with
    | some only => if only != i then throw s!"{here}: {t.term} answers {only}, not {i}"
    | none => pure ()
    if t.term == "flow-bind-py:standard-library" then
      if i == "zone.to_instant" then
        throw s!"{here}: {t.term} doesn't say which instant a local time that comes twice gives. Use flow-bind-py:earlier-instant or flow-bind-py:later-instant"
      if !libraryAnswers.contains i then
        throw s!"{here}: Python's library has no answer for it, so {t.term} can't be its direction. Use flow-bind:supplied"
    pure (i, t))

private def readBodies (what : String) (j : Json) : Except String (List Term) :=
  match j with
  | .arr ts => ts.toList.mapM (fun tj => do
      let t ← readTerm what tj
      checkTerm what "body" t
      pure t)
  | _ => throw s!"{what}: expected a list of directions"

private def readProfile (j : Json) : Except String Profile := do
  let what := "the profile"
  let fields ← fieldsOf what ["name", "language", "component", "naming", "layout", "tests", "command", "api", "provides", "bodies"] j
  let standard : Profile := {}
  let name ← textOf what fields "name" (some standard.name)
  if !isPlainName name then
    throw s!"{what}: its name, {(name.take 80).toString.quote}, must be of letters, digits, -, _ and ."
  pure { name,
         language := ← readSlot what "language" fields none, component := ← readSlot what "component" fields none,
         naming := ← readSlot what "naming" fields (some standard.naming),
         layout := ← readSlot what "layout" fields (some standard.layout),
         tests := ← readSlot what "tests" fields (some standard.tests),
         command := ← (match fields.lookup "command" with
           | none => pure none
           | some _ => some <$> readSlot what "command" fields none),
         api := ← (match fields.lookup "api" with
           | none => pure none
           | some _ => some <$> readSlot what "api" fields none),
         provides := ← (match fields.lookup "provides" with
           | none => pure []
           | some p => readProvides what p),
         bodies := ← (match fields.lookup "bodies" with
           | none => pure []
           | some bs => readBodies s!"{what}: bodies" bs) }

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

/-- The exported binding in `j`. With none, it is the standard profile and a package named after the flow file. -/
def Binding.read (fileName : String) (j : Option Json) : Except String Binding := do
  let stem := ((fileName.splitOn "/").getLastD fileName).splitOn "." |>.headD fileName
  let b ← match j with
    | none => pure { package := snake stem : Binding }
    | some j =>
      if (j.getObjVal? "profile").isOk then do
        let what := "the binding"
        let fields ← fieldsOf what ["binding", "flow", "package", "exports", "bodies", "interfaces", "profile"] j
        let profile ← readProfile ((j.getObjVal? "profile").toOption.getD .null)
        let bodies ← match fields.lookup "bodies" with
          | none => pure []
          | some (.obj kvs) => kvs.toList.mapM (fun (node, ts) => do
              pure (node, ← readBodies s!"{what}: the body of {node}" ts))
          | some _ => throw s!"{what}: bodies: expected an object, from a node's name to its directions"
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
               bodies, profile,
               interfaces := ← (match fields.lookup "interfaces" with
                 | none => pure []
                 | some is => readInterfaces profile is) }
      else throw ("the binding: it has no profile, so it isn't an exported binding. An exported binding has binding, flow, "
        ++ "package, exports, bodies, interfaces and profile, and examples/bindings has one for each example")
  if !isPackageName b.package then
    throw s!"the binding: {b.package} can't be a Python package. Use small letters, digits and _, starting with a letter"
  if stdlibModules.contains b.package then
    throw s!"the binding: {b.package} is a module of Python's own library, which a package of that name would hide. Name another with package"
  pure b

end Emit
