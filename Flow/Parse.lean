import Flow.Syntax
import Flow.Json
import Flow.Ops
import Flow.World
import Flow.Typing
/-!
Text to types and expressions. A hand-written lexer and recursive-descent parser, with no library.

Tags and type names start with a capital letter, and other names with a small one. `none` and `some` are tags.
In an expression a tag takes its payload as a record, `Summarise { name: x }`, or in brackets, `some(x)`.
-/
namespace Flow

abbrev TyEnv := List (String × Ty)

inductive Tok where
  | ident (s : String) | upper (s : String) | int (n : Int) | str (s : String)
  | sym (s : String) | eof
  deriving BEq, Repr, Inhabited

structure Token where
  tok : Tok
  line : Nat
  col : Nat
  deriving Inhabited

def Tok.show : Tok → String
  | .ident s | .upper s | .sym s => s
  | .int n => toString n
  | .str s => s!"\"{s}\""
  | .eof => "the end of the text"

def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'

def symbols : List String :=
  ["=>", "==", "!=", "<=", "++", "{", "}", "(", ")", "[", "]", ",", ":", ".", "|", "?", "=", "<", "+", "-", "*"]

/-- Splits text into tokens, each with its line and column. -/
partial def lex (src : String) : Except String (Array Token) :=
  let cs := src.toList.toArray
  let rec go (i line col : Nat) (acc : Array Token) : Except String (Array Token) :=
    if h : i < cs.size then
      let c := cs[i]
      if c == '\n' then go (i + 1) (line + 1) 1 acc
      else if c.isWhitespace then go (i + 1) line (col + 1) acc
      else if c == '-' && cs[i + 1]? == some '-' then
        let rec skip (j : Nat) : Nat := if j < cs.size && cs[j]! != '\n' then skip (j + 1) else j
        go (skip i) line col acc
      else if c == '"' then
        let rec text (j : Nat) (s : String) : Except String (Nat × String) :=
          match cs[j]? with
          | none => throw s!"line {line}, column {col}: this text never closes"
          | some '"' => pure (j + 1, s)
          | some '\\' =>
            match cs[j + 1]? with
            | some 'n' => text (j + 2) (s.push '\n')
            | some 't' => text (j + 2) (s.push '\t')
            | some '"' => text (j + 2) (s.push '"')
            | some '\\' => text (j + 2) (s.push '\\')
            | _ => throw s!"line {line}, column {col}: after a backslash comes n, t, \" or \\"
          | some '\n' => throw s!"line {line}, column {col}: this text never closes"
          | some ch => text (j + 1) (s.push ch)
        do
          let (j, s) ← text (i + 1) ""
          go j line (col + (j - i)) (acc.push ⟨.str s, line, col⟩)
      else if c.isDigit then
        let rec digits (j : Nat) (n : Nat) : Nat × Nat :=
          match cs[j]? with
          | some d => if d.isDigit then digits (j + 1) (n * 10 + (d.toNat - '0'.toNat)) else (j, n)
          | none => (j, n)
        let (j, n) := digits i 0
        go j line (col + (j - i)) (acc.push ⟨.int n, line, col⟩)
      else if c.isAlpha || c == '_' then
        let rec word (j : Nat) (s : String) : Nat × String :=
          match cs[j]? with
          | some ch => if isIdentChar ch then word (j + 1) (s.push ch) else (j, s)
          | none => (j, s)
        let (j, s) := word i ""
        let tok := if c.isUpper then Tok.upper s else Tok.ident s
        go j line (col + (j - i)) (acc.push ⟨tok, line, col⟩)
      else
        let two := String.ofList ((cs.extract i (i + 2)).toList)
        let one := String.singleton c
        if two.length == 2 && symbols.contains two then go (i + 2) line (col + 2) (acc.push ⟨.sym two, line, col⟩)
        else if symbols.contains one then go (i + 1) line (col + 1) (acc.push ⟨.sym one, line, col⟩)
        else throw s!"line {line}, column {col}: unexpected {one}"
    else pure (acc.push ⟨.eof, line, col⟩)
  go 0 1 1 #[]

/-- What the parser reads: the tokens, the text they came from, and the provided interfaces that may be called.
`contract` is set while a contract is read, where no provided interface may be called. -/
structure PCtx where
  toks : Array Token
  src : String := ""
  provided : List Provided := []
  contract : Bool := false

/-- The parser: what it reads, and the place reached. -/
abbrev P := ReaderT PCtx (StateT Nat (Except String))

def peek : P Token := do return (← read).toks[← get]!
def advance : P Unit := modify (· + 1)
/-- The token `k` after the next. The last token is the end of the text, and those after it are too. -/
def peekAt (k : Nat) : P Token := do
  let toks := (← read).toks
  return toks[min ((← get) + k) (toks.size - 1)]!
/-- The token after the next. -/
def peekNext : P Token := peekAt 1

def failAt (tk : Token) (expected : String) : P α :=
  throw s!"line {tk.line}, column {tk.col}: expected {expected}, found {tk.tok.show}"

def expectSym (s : String) : P Unit := do
  let tk ← peek
  if tk.tok == .sym s then advance else failAt tk s

def expectWord (s : String) : P Unit := do
  let tk ← peek
  if tk.tok == .ident s then advance else failAt tk s

def isSym (s : String) : P Bool := do return (← peek).tok == .sym s
def isWord (s : String) : P Bool := do return (← peek).tok == .ident s

def trySym (s : String) : P Bool := do
  if ← isSym s then advance; return true else return false

def keywords : List String :=
  ["if", "then", "else", "match", "let", "in", "not", "and", "or", "type", "true", "false", "none", "some",
   "map", "filter", "all", "any", "fold", "length"]

/-- A name that may be bound: a small-letter word that isn't a keyword. `in` is the one keyword that is also a name. -/
def name (what : String) : P String := do
  let tk ← peek
  match tk.tok with
  | .ident s => if s == "in" || !keywords.contains s then advance; return s else failAt tk what
  | _ => failAt tk what

def Tok.isWord : Tok → Bool
  | .ident _ => true
  | _ => false

/-- How many single changes turn one text into the other. -/
def editDistance (a b : String) : Nat :=
  let step (row : List Nat) (ca : Char) : List Nat :=
    let first := row.headD 0 + 1
    let rec go (bs : List Char) (above : List Nat) (left : Nat) (acc : List Nat) : List Nat :=
      match bs, above with
      | cb :: bs', diag :: up :: above' =>
        let v := min (min (left + 1) (up + 1)) (diag + (if ca == cb then 0 else 1))
        go bs' (up :: above') v (v :: acc)
      | _, _ => acc.reverse
    first :: go b.toList row first []
  ((a.toList.foldl step (List.range (b.length + 1))).getLast?).getD 0

/-- The name closest to `name`, when one is close enough to be what was meant. -/
def nearest (name : String) (names : List String) : Option String :=
  let scored := names.map (fun n => (editDistance name n, n))
  match scored.foldl (fun best x => match best with
      | none => some x
      | some b => if x.1 < b.1 then some x else some b) (none : Option (Nat × String)) with
  | some (d, n) => if d * 2 ≤ name.length then some n else none
  | none => none

/-- A type as written, before names are replaced. -/
inductive RawTy where
  | bool | int | text | opaque
  | named (n : String) (line col : Nat)
  | list (t : RawTy)
  | map (k v : RawTy) (line col : Nat)
  | set (t : RawTy) (line col : Nat)
  | opt (t : RawTy) (line col : Nat)
  | record (fields : List (String × RawTy)) (line col : Nat)
  | union (cases : List (String × Option RawTy)) (line col : Nat)
  deriving Inhabited

def startsType (t : Tok) : Bool :=
  match t with
  | .upper _ => true
  | .sym "{" | .sym "(" => true
  | _ => false

mutual
partial def rawTy : P RawTy := do
  let tk ← peek
  if tk.tok == .sym "|" then
    let mut cases : List (String × Option RawTy) := []
    while ← trySym "|" do
      let ct ← peek
      match ct.tok with
      | .upper n =>
        advance
        let payload ← if startsType (← peek).tok then some <$> rawPostfix else pure none
        cases := cases ++ [(n, payload)]
      | .ident "none" => advance; cases := cases ++ [("none", none)]
      | .ident "some" => advance; cases := cases ++ [("some", some (← rawPostfix))]
      | _ => failAt ct "the name of a case"
    return .union cases tk.line tk.col
  else rawPostfix
partial def rawPostfix : P RawTy := do
  let tk ← peek
  if tk.tok == .upper "List" then
    advance
    return .list (← rawPostfix)
  -- `Map K V` and `Set T`. A flow's own type of either name is that type where no type follows it.
  if tk.tok == .upper "Map" || tk.tok == .upper "Set" then
    let s ← get
    advance
    if startsType (← peek).tok then
      if tk.tok == .upper "Map" then
        let k ← rawPostfix
        return .map k (← rawPostfix) tk.line tk.col
      else return .set (← rawPostfix) tk.line tk.col
    else set s
  let mut t ← rawAtom
  repeat
    let q ← peek
    if q.tok == .sym "?" then advance; t := .opt t q.line q.col else break
  return t
partial def rawAtom : P RawTy := do
  let tk ← peek
  match tk.tok with
  | .upper "Bool" => advance; return .bool
  | .upper "Int" => advance; return .int
  | .upper "Text" => advance; return .text
  | .upper "Opaque" => advance; return .opaque
  | .upper n => advance; return .named n tk.line tk.col
  | .sym "(" =>
    advance
    let t ← rawTy
    expectSym ")"
    return t
  | .sym "{" =>
    advance
    let mut fields : List (String × RawTy) := []
    if !(← isSym "}") then
      repeat
        let f ← name "the name of a field"
        expectSym ":"
        fields := fields ++ [(f, ← rawTy)]
        if !(← trySym ",") then break
    expectSym "}"
    return .record fields tk.line tk.col
  | _ => failAt tk "a type"
end

def firstRepeat (names : List String) : Option String :=
  let rec go (seen : List String) : List String → Option String
    | [] => none
    | n :: rest => if seen.contains n then some n else go (n :: seen) rest
  go [] names

/-- Replaces names with their definitions. `lookup` gives a name's type, or an error. -/
partial def resolve (lookup : String → Nat → Nat → Except String Ty) : RawTy → Except String Ty
  | .bool => pure .bool
  | .int => pure .int
  | .text => pure .text
  | .opaque => pure .opaque
  | .named n line col =>
    -- A type the flow defines keeps its name. Otherwise the name may be a scalar's, `Rounding`, or `Json`.
    match lookup n line col, Scalar.ofName? n with
    | .ok t, _ => pure t
    | .error _, some s => pure (.scalar s)
    | .error e, none => if n == "Rounding" then pure Ty.rounding else if n == "Json" then pure .opaque else throw e
  | .list t => do pure (.list (← resolve lookup t))
  | .map k v line col => do
    let kt ← resolve lookup k
    let vt ← resolve lookup v
    if !kt.isKey then
      throw s!"line {line}, column {col}: a Map's key is an integer, Text, a Date, a Time, an Instant, a Duration, a Uuid or a Uri, found {kt.show}"
    pure (.map kt vt)
  | .set t line col => do
    let et ← resolve lookup t
    if !et.isKey then
      throw s!"line {line}, column {col}: a Set's element is an integer, Text, a Date, a Time, an Instant, a Duration, a Uuid or a Uri, found {et.show}"
    pure (.set et)
  | .opt t line col => do
    let inner ← resolve lookup t
    if (Ty.optOf? inner).isSome then
      throw s!"line {line}, column {col}: a type can't have ? twice. Give the inner optional a case of its own"
    pure (Ty.opt inner)
  | .record fields line col => do
    if let some f := firstRepeat (fields.map (·.1)) then
      throw s!"line {line}, column {col}: the field {f} appears twice"
    let fs ← fields.mapM (fun (n, t) => do pure (n, ← resolve lookup t))
    pure (Ty.recordOf fs)
  | .union cases line col => do
    if let some c := firstRepeat (cases.map (·.1)) then
      throw s!"line {line}, column {col}: the case {c} appears twice"
    let cs ← cases.mapM (fun (n, t) => do
      match t with
      | some t => pure (n, ← resolve lookup t)
      | none => pure (n, Ty.unit))
    pure (Ty.cases cs)

def runP (p : P α) (src : String) (provided : List Provided := []) : Except String α := do
  let toks ← lex src
  let (a, i) ← (p.run { toks, src, provided }).run 0
  let tk := toks[i]!
  if tk.tok == .eof then pure a
  else throw s!"line {tk.line}, column {tk.col}: unexpected {tk.tok.show}"

/-- A type, with the names in `env` replaced by their definitions. -/
def parseTy (env : TyEnv) (src : String) : Except String Ty := do
  let raw ← runP rawTy src
  resolve (fun n line col =>
    match env.lookup n with
    | some t => pure t
    | none => throw s!"line {line}, column {col}: no type is called {n}") raw

/-- The version of the language this program reads, as major and minor. A minor adds to the language and changes
nothing a flow already says. A major may change what a flow means. -/
def languageVersion : Nat × Nat := (1, 0)

/-- A flow's declarations may begin with `language MAJOR` or `language MAJOR.MINOR`. A flow needn't say: without it
the flow is read as this program's language. A version this program doesn't read is refused, so that a flow written
for a later language is never misread by an earlier program. -/
def languageDecl : P Unit := do
  if (← peek).tok == .ident "language" then
    advance
    let tk ← peek
    let number : P Nat := do
      match (← peek).tok with
      | .int n => if n < 0 then failAt tk "a version, as major.minor" else advance; return n.toNat
      | _ => failAt tk "a version, as major.minor"
    let major ← number
    let minor ← if (← peek).tok == .sym "." then (do advance; number) else pure 0
    let (ours, oursMinor) := languageVersion
    let reads := s!"This program reads language {ours}.{oursMinor}"
    if major == 0 then
      throw s!"line {tk.line}, column {tk.col}: language {major}.{minor} isn't a version of the flow language. {reads}"
    if major > ours || (major == ours && minor > oursMinor) then
      throw s!"line {tk.line}, column {tk.col}: language {major}.{minor} is newer than this program. {reads}"

def unitExpr : Expr := .record .nil

mutual
partial def expr : P Expr := do
  let tk ← peek
  match tk.tok with
  | .ident "if" =>
    advance
    let c ← expr
    expectWord "then"
    let t ← expr
    expectWord "else"
    return .ite c t (← expr)
  | .ident "let" =>
    advance
    let x ← name "a name"
    expectSym "="
    let e ← expr
    expectWord "in"
    return .letIn x e (← expr)
  | _ => orExpr
partial def orExpr : P Expr := do
  let mut l ← andExpr
  while ← isWord "or" do
    advance
    l := .bin .or l (← andExpr)
  return l
partial def andExpr : P Expr := do
  let mut l ← cmpExpr
  while ← isWord "and" do
    advance
    l := .bin .and l (← cmpExpr)
  return l
partial def cmpExpr : P Expr := do
  let l ← concatExpr
  let tk ← peek
  let op : Option BinOp := match tk.tok with
    | .sym "==" => some .eq | .sym "!=" => some .ne | .sym "<" => some .lt | .sym "<=" => some .le | _ => none
  match op with
  | some op => advance; return .bin op l (← concatExpr)
  | none => return l
partial def concatExpr : P Expr := do
  let mut l ← addExpr
  while ← isSym "++" do
    advance
    l := .bin .concat l (← addExpr)
  return l
partial def addExpr : P Expr := do
  let mut l ← mulExpr
  repeat
    if ← trySym "+" then l := .bin .add l (← mulExpr)
    else if ← trySym "-" then l := .bin .sub l (← mulExpr)
    else break
  return l
partial def mulExpr : P Expr := do
  let mut l ← notExpr
  while ← isSym "*" do
    advance
    l := .bin .mul l (← notExpr)
  return l
partial def notExpr : P Expr := do
  if ← isWord "not" then
    advance
    return .not (← notExpr)
  else accessExpr
partial def accessExpr : P Expr := do
  let mut e ← primary
  while ← isSym "." do
    advance
    e := .field e (← name "the name of a field")
  return e
partial def tagPayload : P Expr := do
  if ← isSym "{" then recordExpr
  else if ← trySym "(" then
    let e ← expr
    expectSym ")"
    return e
  else return unitExpr
partial def recordExpr : P Expr := do
  expectSym "{"
  let mut fields : List (String × Expr) := []
  if !(← isSym "}") then
    repeat
      let f ← name "the name of a field"
      expectSym ":"
      fields := fields ++ [(f, ← expr)]
      if !(← trySym ",") then break
  expectSym "}"
  return .record (fields.foldr (fun (n, e) rest => .cons n e rest) .nil)
partial def primary : P Expr := do
  let tk ← peek
  match tk.tok with
  | .int n => advance; return .lit (.int n)
  | .sym "-" =>
    advance
    let nt ← peek
    match nt.tok with
    | .int n => advance; return .lit (.int (-n))
    | _ => failAt nt "a number"
  | .str s => advance; return .lit (.text s)
  | .ident "true" => advance; return .lit (.bool true)
  | .ident "false" => advance; return .lit (.bool false)
  | .ident "none" => advance; return .tag "none" unitExpr
  | .ident "some" => advance; return .tag "some" (← tagPayload)
  | .upper t =>
    advance
    let nt ← peek
    match nt.tok with
    | .str text =>
      -- A literal of a scalar type: the type and its JSON text.
      advance
      match Scalar.ofName? t with
      | none => throw s!"line {tk.line}, column {tk.col}: {t} isn't a type whose values are written as text"
      | some s =>
        match Scalar.ofLiteral s text with
        | .ok v => return .scalar s v
        | .error e => throw s!"line {tk.line}, column {tk.col}: {e}"
    | _ => return .tag t (← tagPayload)
  | .sym "(" =>
    advance
    let e ← expr
    expectSym ")"
    return e
  | .sym "{" => recordExpr
  | .sym "[" =>
    advance
    let mut es : List Expr := []
    if !(← isSym "]") then
      repeat
        es := es ++ [← expr]
        if !(← trySym ",") then break
    expectSym "]"
    return .listLit (es.foldr .cons .nil)
  | .ident "if" | .ident "let" => expr
  | .ident "match" =>
    advance
    let e ← expr
    expectSym "{"
    let mut arms : List (String × String × Expr) := []
    while !(← isSym "}") do
      let at_ ← peek
      let t ← match at_.tok with
        | .upper t => advance; pure t
        | .ident "none" => advance; pure "none"
        | .ident "some" => advance; pure "some"
        | _ => failAt at_ "the name of a case"
      let x ← if ← isSym "=>" then pure "_" else name "a name for the case's payload"
      expectSym "=>"
      arms := arms ++ [(t, x, ← expr)]
    expectSym "}"
    return .matchOn e (arms.foldr (fun (t, x, b) rest => .cons t x b rest) .nil)
  | .ident "length" =>
    advance
    expectSym "("
    let xs ← expr
    expectSym ")"
    return .length xs
  | .ident "fold" =>
    advance
    expectSym "("
    let xs ← expr
    expectSym ","
    let init ← expr
    expectSym ","
    let acc ← name "a name for the value so far"
    expectSym ","
    let x ← name "a name for the element"
    expectSym "=>"
    let body ← expr
    expectSym ")"
    return .fold xs init acc x body
  | .ident w =>
    let op : Option ListOp := match w with
      | "map" => some .map | "filter" => some .filter | "all" => some .all | "any" => some .any | _ => none
    match op with
    | some op =>
      advance
      expectSym "("
      let xs ← expr
      expectSym ","
      let x ← name "a name for the element"
      expectSym "=>"
      let body ← expr
      expectSym ")"
      return .listOp op xs x body
    | none =>
      -- A name with a bracket after it calls an operation. Without one it is a name, as it always was.
      if w == "sort_by" && (← peekNext).tok == .sym "(" then
        advance
        advance
        let xs ← expr
        expectSym ","
        let x ← name "a name for the element"
        expectSym "=>"
        let body ← expr
        expectSym ")"
        return .listOp .sortBy xs x body
      else if (← peekNext).tok == .sym "." && (← peekAt 3).tok == .sym "(" && (← peekAt 2).tok.isWord then
        -- `group.name(` calls a provided interface. Nothing else is written so: a field isn't followed by a bracket.
        let full := w ++ "." ++ (← peekAt 2).tok.show
        let ctx ← read
        if ctx.contract then
          throw s!"line {tk.line}, column {tk.col}: a contract may not call a provided interface, and this calls {full}"
        match ctx.provided.find? (·.name == full) with
        | none =>
          let near := match nearest full (ctx.provided.map (·.name)) with
            | some n => s!". The nearest is {n}"
            | none => ""
          throw s!"line {tk.line}, column {tk.col}: no provided interface is called {full}{near}"
        | some d =>
          advance; advance; advance; advance
          let mut args : List Expr := []
          if !(← isSym ")") then
            repeat
              args := args ++ [← expr]
              if !(← trySym ",") then break
          expectSym ")"
          return .provided d.name d.params d.res (args.foldr .cons .nil)
      else if (← peekNext).tok == .sym "(" then
        match Op.ofName? w with
        | none => throw s!"line {tk.line}, column {tk.col}: no operation is called {w}"
        | some op =>
          advance
          advance
          let mut args : List Expr := []
          if !(← isSym ")") then
            repeat
              args := args ++ [← expr]
              if !(← trySym ",") then break
          expectSym ")"
          return .call op (args.foldr .cons .nil)
      else return .var (← name "an expression")
  | _ => failAt tk "an expression"
end

/-- An expression. It may call the provided interfaces given, and no other. -/
def parseExpr (src : String) (provided : List Provided := []) : Except String Expr := runP expr src provided

/-- A provided interface as written, before the names of its types are replaced. -/
structure RawProvided where
  name : String
  line : Nat
  col : Nat
  exact : Bool
  params : List (String × RawTy)
  res : RawTy
  /-- The contract, and its place among the tokens: where it starts and where it stops. -/
  ensures : Option (Expr × Nat × Nat)

/-- A line without its comment: `--` to the end, unless it is inside a text, as `lex` reads it. -/
def withoutComment (line : String) : String :=
  let rec go (cs : List Char) (inText : Bool) (kept : List Char) : List Char :=
    match cs, inText with
    | [], _ => kept
    | '\\' :: c :: rest, true => go rest true (c :: '\\' :: kept)
    | '"' :: rest, _ => go rest (!inText) ('"' :: kept)
    | '-' :: '-' :: _, false => kept
    | c :: rest, _ => go rest inText (c :: kept)
  String.ofList (go line.toList false []).reverse

/-- The text from one token up to another, on one line and without comments. It is only shown: nothing reads it
again. -/
def textBetween (src : String) (toks : Array Token) (i j : Nat) : String :=
  let lines := src.splitOn "\n"
  let a := toks[i]!
  let b := toks[j]!
  let piece (line : Nat) : String :=
    let text := withoutComment (lines.getD (line - 1) "")
    let start := if line == a.line then a.col - 1 else 0
    let stop := if line == b.line then b.col - 1 else text.length
    String.ofList ((text.toList.drop start).take (stop - start))
  (" ".intercalate (((List.range (b.line + 1 - a.line)).map (fun k => (piece (a.line + k)).trimAscii.toString)).filter (· != "")))

/-- The declarations among a flow's types: `type Name = T`, and
`provided [exact] group.name(param: T, …): T`, with `ensures expr` after it when it has a contract. -/
def decls : P (List (String × RawTy × Nat × Nat) × List RawProvided) := do
  languageDecl
  let mut defs := []
  let mut provided : List RawProvided := []
  repeat
    let tk ← peek
    if tk.tok == .eof then break
    if tk.tok == .ident "provided" then
      advance
      let exact ← if (← peek).tok == .ident "exact" && (← peekNext).tok.isWord then (do advance; pure true) else pure false
      let nt ← peek
      let group ← match nt.tok with
        | .ident g => advance; pure g
        | _ => failAt nt "the name of a provided interface, as group.name"
      expectSym "."
      let lt ← peek
      let last ← match lt.tok with
        | .ident n => advance; pure n
        | _ => failAt lt "the name of a provided interface, as group.name"
      expectSym "("
      let mut params : List (String × RawTy) := []
      if !(← isSym ")") then
        repeat
          let p ← name "the name of a parameter"
          expectSym ":"
          params := params ++ [(p, ← rawTy)]
          if !(← trySym ",") then break
      expectSym ")"
      expectSym ":"
      let res ← rawTy
      let ensures ← if (← peek).tok == .ident "ensures" then (do
          advance
          let i ← get
          let e ← withReader (fun c => { c with contract := true }) expr
          pure (some (e, i, ← get))) else pure none
      provided := provided ++ [{ name := group ++ "." ++ last, line := nt.line, col := nt.col, exact, params, res, ensures }]
    else
      if tk.tok != .ident "type" then failAt tk "type or provided"
      advance
      let nt ← peek
      match nt.tok with
      | .upper n =>
        advance
        expectSym "="
        defs := defs ++ [(n, ← rawTy, nt.line, nt.col)]
      | _ => failAt nt "the name of a type, starting with a capital letter"
  return (defs, provided)

/-- A flow's declarations: its types, each with its names replaced, and the provided interfaces it may call, which
are those in `before` and then its own. A type may not refer to itself. -/
def parseDecls (src : String) (before : List Provided := []) : Except String (TyEnv × List Provided) := do
  let toks ← lex src
  let (defs, raws) ← runP decls src
  if let some n := firstRepeat (defs.map (·.1)) then
    throw s!"the type {n} is defined twice"
  let rec expand (path : List String) (fuel : Nat) (n : String) (line col : Nat) : Except String Ty :=
    match fuel with
    | 0 => throw s!"the type {n} refers to itself"
    | fuel + 1 =>
      if path.contains n then throw s!"line {line}, column {col}: the type {n} refers to itself"
      else match defs.find? (·.1 == n) with
        | some (_, raw, _, _) => resolve (expand (n :: path) fuel) raw
        | none => throw s!"line {line}, column {col}: no type is called {n}"
  let types ← defs.mapM (fun (n, _, line, col) => do pure (n, ← expand [] (defs.length + 1) n line col))
  let lookup := fun (n : String) (line col : Nat) =>
    match types.lookup n with
    | some t => pure t
    | none => throw s!"line {line}, column {col}: no type is called {n}"
  let mut all := before
  for r in raws do
    let at_ := s!"line {r.line}, column {r.col}: the provided interface {r.name}"
    if before.any (·.name == r.name) then throw s!"{at_} is in the standard set, and can't be declared again"
    if all.any (·.name == r.name) then throw s!"{at_} is declared twice"
    if let some p := firstRepeat (r.params.map (·.1)) then throw s!"{at_} has the parameter {p} twice"
    if r.params.any (·.1 == "out") then throw s!"{at_} has a parameter called out, which is the name of its result"
    let params ← r.params.mapM (fun (n, t) => do pure (n, ← resolve lookup t))
    let res ← resolve lookup r.res
    if !res.inhabited then throw s!"{at_}: no value has its result type, {res.show}"
    let (ensures, ensuresText) ← match r.ensures with
      | none => pure (none, "")
      | some (e, i, j) =>
        -- The expression is the one parsed where it stands. Reading its text again would read a comment as code.
        let text := textBetween src toks i j
        match typeOf (("out", res) :: params) (some .bool) e with
        | .ok _ => pure (some e, text)
        | .error e => throw s!"{at_}, ensures: it must be a Bool over the parameters and out: {e}"
    all := all ++ [{ name := r.name, params := Fields.ofList params, res, ensures, ensuresText, exact := r.exact }]
  pure (types, all)

/-- A flow's type definitions alone. -/
def parseTypes (src : String) : Except String TyEnv := (·.1) <$> parseDecls src



end Flow
