import Emit.Command
import Emit.Rs.Checks
import Emit.Rs.Provided
/-!
A flow as a command line.

The library works with Rust's types and knows no content type. `cli.rs` is the layer that does: it turns arguments
and standard input into a flow's input, runs the flow through the library, and turns how the run rested into text
and an exit code. What the graph can't say, the binding does: which field plain text fills, which field of an ending
is given as plain text, which endings mean failure, and which handoffs are a quiet success.

The arguments are read with clap's builder, from switches that are plain data here. The module goes through JSON
alone to build an input, and names a flow's input type only to read it. It is behind the feature `cli`, and nothing
of the library names it.
-/
namespace Emit.Rs
open Flow
open Lean (Json)

/-- The names `cli.rs` has at its top, which a command's function can't take. -/
def cliNames : List String :=
  ["Arg", "ArgAction", "ArgMatches", "Command", "ErrorKind", "OsString", "Read", "Write", "Context", "Fault", "Rest", "Wire",
   "Provided", "flows", "json", "rt", "types", "Kind", "Switch", "Shape", "Run", "Refused", "Unanswered",
   "parser", "stopped", "fault", "read", "decoded", "parsed", "whole", "switched", "input", "finish", "serve"]

/-- The names Cargo keeps in the folder it builds into, which no binary may have. -/
def cargoFolders : List String := ["build", "deps", "examples", "incremental"]

/-- A name as a function's: in snake_case, and a word Rust reserves gains a line, so that the name is one a caller
writes as it is. -/
def functionName (name : String) : String :=
  let s := snake name
  if rsKeywords.contains s then s ++ "_" else s

/-- The binding's commands, each with its function in `cli.rs`. A command is a binary of the package, so its name
is one Cargo lets a binary have. -/
def checkCommands (b : Binding) (flows emitted : List Flow) : Except String (List Command) := do
  for i in b.interfaces.filter (·.kind == "command") do
    if cargoFolders.contains i.name then
      throw s!"the binding: the command {i.name}: Cargo keeps the name {i.name} for a folder of its own, so no binary can have it. Name the command another way"
  Emit.checkCommands (fun names => distinctBy "_" (names.map functionName) cliNames) b flows emitted

/-- The path of a command's binary. -/
def binPath (c : Command) : String := s!"src/bin/{c.name}.rs"

private def rsBool (b : Bool) : String := if b then "true" else "false"

private def pairs (xs : List (String × String)) : String :=
  "&[" ++ ", ".intercalate (xs.map (fun (a, b) => s!"({rsString a}, {rsString b})")) ++ "]"

/-- A command's switches, each as a line of data: its field, its switch, how its text is read, and its help. -/
def switchLines (c : Command) : List String :=
  (c.switches.zip (List.range c.switches.length)).map (fun ((field, t), i) =>
    let long := ((switchName field).drop 2).toString
    let optional := if t.optOf?.isSome then " It needn't be given." else ""
    let (kind, help) := match switchKind t with
      | .text => ("Kind::Text", s!"the input's {field}.{optional}")
      | .json => ("Kind::Json", s!"the input's {field}, as JSON.{optional}")
      | .flag => (s!"Kind::Flag " ++ "{ " ++ s!"no_id: {rsString s!"no_field_{i}"}, no_long: {rsString s!"no-{long}"}, "
          ++ s!"no_help: {rsString s!"the input's {field} is false."}" ++ " }", s!"the input's {field} is true.{optional}")
    "Switch { " ++ s!"field: {rsString field}, id: {rsString s!"field_{i}"}, long: {rsString long}, kind: {kind}, "
      ++ s!"required: {rsBool t.optOf?.isNone}, help: {rsString help}" ++ " },")

/-- One command's function. `inT` is the Rust type of its flow's input, and `cx` the Rust for the context it runs
with. -/
def commandFunction (mods : List (String × String)) (cx : String) (c : Command) (inT : String) : List String :=
  let o := c.operation
  let content := match o.content with
    | some field => s!"Some(({rsString field}, {rsString s!"the input's {field}. Without it, standard input is read."}))"
    | none => "None"
  let fails := "&[" ++ ", ".intercalate ((o.fails.toArray.qsort (· < ·)).toList.map rsString) ++ "]"
  let quiet := pairs ((c.quiet.toArray.qsort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2))).toList)
  [s!"/// The command {docText c.name}: runs {docText c.flow.name}, and gives the exit code.", "///",
   "/// 0: the run ended, or handed off quietly. 1: it ended at an ending that means failure. 2: the arguments are wrong.",
   "/// 3: the input isn't the flow's. 4: the run rests without ending, and the rest is written as JSON. 5: a node has",
   "/// no body yet. 141: whoever was reading the result stopped reading.",
   s!"pub fn {c.function}<I, T>(args: I, stdin: &mut dyn Read, stdout: &mut dyn Write, stderr: &mut dyn Write) -> i32",
   "where", "    I: IntoIterator<Item = T>,", "    T: Into<OsString>,", "{",
   "    static SHAPE: Shape = Shape {",
   s!"        name: {rsString c.name},",
   s!"        about: {rsString s!"Runs the flow {c.flow.name}."},",
   s!"        record: {rsBool c.isRecord},",
   s!"        content: {content},"]
  ++ (if c.switches.isEmpty then ["        switches: &[],"] else ["        switches: &["] ++ indent (indent (indent (switchLines c))) ++ ["        ],"])
  ++ [s!"        plain: {pairs o.plain},",
   s!"        fails: {fails},",
   s!"        quiet: {quiet},",
   "    };",
   s!"    let cx = {cx};",
   "    serve(&SHAPE, args.into_iter().map(Into::into).collect(), stdin, stdout, stderr, &|j| {",
   s!"        let input = <{inT} as Wire>::from_json(j)?;",
   s!"        Ok(flows::{ident (flowMod mods c.flow.name)}::run(&input, &cx))",
   "    })", "}"]

/-- What answers the provided interfaces for a layer that is given no answers of its own: the library's answer for
each interface that has one, and none for the rest. `lacking` is a method for each interface that has no default. -/
def unanswered (lacking : List (List String)) : List String :=
  ["/// What answers the provided interfaces: the library's own answer where it has one. An interface that is supplied",
   "/// has no answer here, and a run that asks it rests there, unanswered.", "struct Unanswered;", "",
   "impl Provided for Unanswered {\n" ++ "\n\n".intercalate (lacking.map (fun b => "\n".intercalate (indent b))) ++ "\n}"]

/-- A method with no answer, for each provided interface that has no default. -/
def lackingMethods (ds : List Provided) (defaultOf : String → Option Default) : M (List (List String)) := do
  let mut lacking : List (List String) := []
  for d in ds do
    if (defaultOf d.name).isNone then lacking := lacking ++ [[(← providedSig d) ++ " {", "    None", "}"]]
  pure lacking

/-- `cli.rs`, without its header: a function for each command. `standard` is whether every provided interface has
an answer of the library's. -/
def cliModule (b : Binding) (mods : List (String × String)) (cs : List (Command × String)) (standard : Bool)
    (lacking : List (List String)) : String :=
  let head := [s!"//! The command lines of {docText b.package}, as its binding gives them.", "//!",
    "//! Only this module knows of arguments, streams and exit codes. Each command reads its input, runs its flow through",
    "//! the library, and writes how the run rested. The arguments are read with clap's builder.", allowed, "",
    "use crate::provided::Provided;", "use crate::rest::{Context, Fault, Rest};", "use crate::rt::Wire;", "use crate::{flows, json, rt, types};",
    "use clap::error::ErrorKind;", "use clap::{Arg, ArgAction, ArgMatches, Command};", "use std::ffi::OsString;", "use std::io::{Read, Write};"]
  let cx := if standard then "Context::standard()" else "Context::with(&Unanswered)"
  "\n".intercalate head ++ "\n\n" ++ cliSource
    ++ (if standard then "" else "\n" ++ "\n".intercalate (unanswered lacking) ++ "\n")
    ++ String.join (cs.map (fun (c, inT) => "\n" ++ "\n".intercalate (commandFunction mods cx c inT) ++ "\n"))

/-- A command's binary, without its header: it calls the command's function, and exits with its code. -/
def binModule (lib : String) (c : Command) : String :=
  "\n".intercalate [s!"//! The command {docText c.name}: it runs {docText c.flow.name}. All it does is in the library's module `cli`.", "",
    "fn main() {",
    s!"    let code = ::{lib}::cli::{c.function}(",
    "        std::env::args_os().skip(1),",
    "        &mut std::io::stdin().lock(),",
    "        &mut std::io::stdout().lock(),",
    "        &mut std::io::stderr().lock(),",
    "    );",
    "    std::process::exit(code);", "}"] ++ "\n"

/-- A layer over the library, as `Cargo.toml` holds it: its feature, the crates behind the feature, each with its
line, and the crates its tests add. -/
structure Layer where
  feature : String
  crates : List (String × String)
  dev : List (String × String) := []

private def pinned (c : String) (more : String) : String × String :=
  (c, s!"{c} = " ++ "{ " ++ s!"version = \"={(crates.lookup c).getD "0.0.0"}\", {more}" ++ " }")

/-- The command's layer: clap, with what its builder, its help and its messages need, and no more. -/
def cliLayer : Layer :=
  { feature := "cli",
    crates := [pinned "clap" "optional = true, default-features = false, features = [\"error-context\", \"help\", \"std\", \"usage\"]"] }

/-- `[features]`: each layer's feature, on by default, with its crates behind it. -/
def featureTable (layers : List Layer) : List String :=
  if layers.isEmpty then [] else
    let sorted := (layers.toArray.qsort (fun x y => x.feature < y.feature)).toList
    ["", "[features]", "default = [" ++ ", ".intercalate (sorted.map (fun l => rsString l.feature)) ++ "]"]
    ++ sorted.map (fun l => s!"{l.feature} = [" ++ ", ".intercalate (l.crates.map (fun (c, _) => rsString s!"dep:{c}")) ++ "]")

/-- `[dev-dependencies]`: the crates the layers' tests add. -/
def devTable (layers : List Layer) : List String :=
  let dev := ((layers.flatMap (·.dev)).toArray.qsort (fun x y => x.1 < y.1)).toList
  if dev.isEmpty then [] else ["", "[dev-dependencies]"] ++ dev.map (·.2)

/-- What `Cargo.toml` says of a command's binary. -/
def binTable (c : Command) : List String :=
  ["", "[[bin]]", s!"name = {rsString c.name}", s!"path = {rsString (binPath c)}", "required-features = [\"cli\"]"]

/-- `tests/cli.rs`, without its header: each command, held to its cases. The test compares, and decides nothing.
A command whose flow needs a body or a supplied interface has no case, so each run fixture's input is given to it
instead, and it must stop as a command does: with a code of its own, and with the node's name where a body isn't
written. -/
def cliTestModule (lib : String) (flows : List Flow) (mods : List (String × String)) (inputOf : Flow → String) (cs : List Command) : String :=
  let names := distinctBy "_" (cs.map (·.function))
  let tests := (cs.zip names).flatMap (fun (c, name) =>
    let entry := s!"&|args, stdin, stdout, stderr| cli::{c.function}(args, stdin, stdout, stderr)"
    let needs := flowNeeds flows c.flow
    let longs := c.switches.map (fun (field, _) => switchName field)
    -- Arguments that give one field of the input: the content, or else the first switch with a value it takes.
    let other : List String := if !c.isRecord then [] else if c.operation.content.isSome then ["text"] else
      match c.switches.head? with
      | none => []
      | some (field, t) => match switchKind t with
        | .flag => [switchName field]
        | .json => [switchName field, "null"]
        | .text => [switchName field, "text"]
    [fileTest s!"{name}_cases" s!"The command {c.name}, given each run of {c.flow.name} that Lean's evaluator ran." s!"cli/{c.name}.json"
      [s!"check({entry}, case)"],
     [s!"/// The command {docText c.name} says how it is used, and refuses what it can't take, each with its exit code.", "#[test]",
      s!"fn {name}_arguments() " ++ "{", s!"    arguments({entry}, &[{", ".intercalate (longs.map rsString)}], &[{", ".intercalate (other.map rsString)}]);", "}"]]
    ++ [[s!"/// The command {docText c.name} refuses what Lean lists for it, each with its exit code, nothing written, and a message.", "#[test]",
      s!"fn {name}_refusals() " ++ "{", s!"    listed({rsString s!"cli/{c.name}.json"}, {entry});", "}"]]
    ++ (if needs.supplied || needs.provided then
      [[s!"/// {docText c.flow.name} needs what the command hasn't, so Lean has no case for it. Given each input Lean ran, the command",
        "/// stops as the library does on the same input: with exactly 5 and the node's name where a body isn't written.", "#[test]",
        s!"fn {name}_without_answers() " ++ "{",
        s!"    each({rsString s!"{c.flow.name}/run.json"}, &|file, case| " ++ "{",
        s!"        unanswered({rsString c.name}, {entry}, case, &|j| " ++ "{",
        s!"            let input = <{inputOf c.flow} as Wire>::from_json(j)?;",
        s!"            Ok(flows::{ident (flowMod mods c.flow.name)}::run(&input, &Context::with(&common::Defaults)))",
        "        })", "    });", "}"]]
      else []))
  let head := ["//! The command lines, held to the cases Lean derived from their flows' run fixtures: the arguments and standard",
    "//! input each is given, the exit code it gives, and what it writes.", "#![cfg(feature = \"cli\")]", testAllowed, "", "mod common;", "",
    "use common::{each, part, same};", s!"use ::{lib}::rest::" ++ "{Context, Fault, Rest};", s!"use ::{lib}::rt::Wire;",
    s!"use ::{lib}::" ++ "{cli, flows, json, rt, types};", "use std::io::{Read, Write};"]
  "\n".intercalate head ++ "\n\n" ++ cliTestSource ++ "\n" ++ "\n\n".intercalate (tests.map (fun b => "\n".intercalate b)) ++ "\n"

end Emit.Rs
