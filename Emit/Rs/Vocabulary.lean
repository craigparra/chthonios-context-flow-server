import Emit.Vocabulary
import Emit.Words
/-! Rust as the binding's reader needs it: the directions of `flow-bind-rs`, and Rust's rule for a package's name. -/
namespace Emit.Rs

/-- The words Rust reserves, in every edition up to 2024. -/
def rsKeywords : List String :=
  ["as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in", "let",
   "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super", "trait",
   "true", "type", "unsafe", "use", "where", "while", "async", "await", "dyn", "abstract", "become", "box", "do", "final",
   "macro", "override", "priv", "typeof", "unsized", "virtual", "yield", "try", "gen"]

/-- The crates a direction can add to a package, each with its exact version. -/
def crates : List (String × String) :=
  [("axum", "0.8.9"), ("chrono", "0.4.46"), ("chrono-tz", "0.10.4"), ("clap", "4.6.10"), ("flate2", "1.1.11"),
   ("http-body-util", "0.1.5"), ("num-bigint", "0.5.1"), ("regex", "1.13.2"), ("sha2", "0.11.3"), ("tokio", "1.55.0"), ("tower", "0.5.3")]

/-- Each family of interfaces, and the direction that answers it when a profile names none. -/
def families : List (String × String) :=
  [("float.", "flow-bind-rs:standard-library"), ("regex.", "flow-bind-rs:regex-crate"), ("hash.sha256", "flow-bind-rs:sha2-crate"),
   ("compress.", "flow-bind-rs:flate2-crate"), ("zone.", "flow-bind-rs:chrono-tz-earlier-instant")]

/-- The interfaces Rust's directions answer: the ones Python's library does. -/
def libraryAnswers : List String :=
  ["compress.deflate", "compress.inflate", "float.add", "float.div", "float.mul", "float.of_decimal", "float.sqrt",
   "float.sub", "float.to_decimal", "hash.sha256", "regex.matches", "regex.replace", "zone.to_instant", "zone.to_local"]

/-- What an interface takes when a profile doesn't list it. -/
def standardAnswer (interface : String) : Term :=
  if !libraryAnswers.contains interface then suppliedTerm
  else match families.find? (fun (prefix_, _) => interface.startsWith prefix_) with
    | some (_, term) => determined term "provides"
    | none => suppliedTerm

/-- Whether a direction of Rust's answers an interface. The two of `chrono-tz` both answer `zone.*`. -/
def answersWith (interface term : String) : Bool :=
  libraryAnswers.contains interface && (families.any (fun (prefix_, t) => interface.startsWith prefix_ &&
    (t == term || (prefix_ == "zone." && term == "flow-bind-rs:chrono-tz-later-instant"))))

/-- A crate's name: small letters, digits, `_` and `-`, starting with a letter. -/
def isCrateName (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isLower || c.isDigit || c == '_' || c == '-') && (s.toList.head?.map Char.isLower).getD false

/-- The library's name for a package's: `_` for `-`. -/
def libName (package : String) : String := package.replace "-" "_"

/-- The names a package can't have, because Rust or one of a package's crates has them. -/
def takenNames : List String :=
  rsKeywords ++ ["std", "core", "alloc", "test", "proc_macro"] ++ crates.map (fun (c, _) => libName c)

def isPackageName (s : String) : Bool := isCrateName s && !takenNames.contains (libName s)

def standard : Standard :=
  { naming := determined "flow-bind-rs:rust-api-guidelines" "naming", layout := determined "flow-bind-rs:cargo" "layout",
    tests := determined "flow-bind-rs:cargo-test" "tests" }

/-- `Fading Echo` as `fading-echo`. -/
def packageFor (name : String) : String :=
  let s := "-".intercalate ((nameWords name).map String.toLower)
  if (s.toList.head?.map Char.isLower).getD false then s else "n" ++ s

def vocabulary : Vocabulary :=
  { language := "flow-bind-rs:rust-2021", group := "flow-bind-rs", word := "rust",
    rows := [
      ⟨"flow-bind-rs:axum", "api", none⟩,
      ⟨"flow-bind-rs:cargo", "layout", none⟩,
      ⟨"flow-bind-rs:cargo-test", "tests", none⟩,
      ⟨"flow-bind-rs:chrono-tz-earlier-instant", "provides", none⟩,
      ⟨"flow-bind-rs:chrono-tz-later-instant", "provides", none⟩,
      ⟨"flow-bind-rs:clap", "command", none⟩,
      ⟨"flow-bind-rs:flate2-crate", "provides", none⟩,
      ⟨"flow-bind-rs:regex-crate", "provides", none⟩,
      ⟨"flow-bind-rs:rust-2021", "language", none⟩,
      ⟨"flow-bind-rs:rust-api-guidelines", "naming", none⟩,
      ⟨"flow-bind-rs:sha2-crate", "provides", none⟩,
      ⟨"flow-bind-rs:standard-library", "provides", none⟩,
      ⟨"flow-bind-rs:token-mutation", "mutation", none⟩],
    libraryAnswers, standardAnswer, standard := some standard,
    refusesAnswer := fun i t =>
      if !t.term.startsWith "flow-bind-rs:" || answersWith i t.term then none
      else if i == "zone.to_instant" then
        some s!"{t.term} doesn't say which instant a local time that comes twice gives. Use flow-bind-rs:chrono-tz-earlier-instant or flow-bind-rs:chrono-tz-later-instant"
      else
        let use := (standardAnswer i).term
        if use == suppliedTerm.term then
          some s!"No direction of Rust's answers {i}, so {t.term} can't be its direction. Use flow-bind:supplied"
        else some s!"{t.term} doesn't answer {i}. Use {use}, or flow-bind:supplied",
    refusesPackage := fun p =>
      if !isCrateName p then
        some s!"{p} can't be a Rust package. Use small letters, digits, _ and -, starting with a letter"
      else if takenNames.contains (libName p) then
        some s!"{p} is a name Rust or one of the package's crates has already. Name another with package"
      else none,
    packageFor,
    -- `install` fetches every crate the package names, for every target and feature, and writes `Cargo.lock`. The
    -- commands after it are offline, so that a crate that can't be had is a failed install and never a failed test.
    testing := { image := "rust:1.100.1-slim", install := ["cargo", "fetch", "--quiet"], tests := ["cargo", "test", "--quiet", "--offline"],
                 examples := ["cargo", "run", "--quiet", "--offline", "--example", "examples"],
                 mutation := [("flow-bind-rs:token-mutation", ["cargo", "run", "--quiet", "--offline", "--example", "mutation"])],
                 fixtures := "tests/fixtures" } }

end Emit.Rs
