import Tests.Harness
import Tests.Values
import Tests.Parse
import Tests.Eval
import Tests.Structure
import Tests.Exec
import Tests.Check
import Tests.Review
import Tests.Command
import Tests.Outline
import Tests.Trace
import Tests.Goal
import Tests.Proofs
import Tests.Prove
import Tests.Ops
import Tests.Types
import Tests.Provided
import Tests.Answers
import Tests.Emit
import Tests.EmitRest
import Tests.Binding
import Tests.Examples
import Tests.Judge
import Tests.Cli
import Tests.OpenApi
import Tests.Api
import Tests.JavaVocabulary
import Tests.JavaEmit
import Tests.JavaCli
import Tests.JavaApi
import Tests.JsVocabulary
import Tests.JsEmit
import Tests.JsCli
import Tests.JsApi
import Tests.RsVocabulary
import Tests.RsEmit
import Tests.RsCli
import Tests.RsApi
open Tests

/-- Every test, by name, in the order they run. -/
unsafe def suites : List (String × IO Unit) := [
  ("Values.run", Tests.Values.run),
  ("Parse.run", Tests.Parse.run),
  ("Eval.run", Tests.Eval.run),
  ("Structure.run", Tests.Structure.run),
  ("Exec.run", Tests.Exec.run),
  ("Check.run", Tests.Check.run),
  ("Review.run", Tests.Review.run),
  ("Command.run", Tests.Command.run),
  ("Outline.run", Tests.Outline.run),
  ("Trace.run", Tests.Trace.run),
  ("Trace.runReport", Tests.Trace.runReport),
  ("Goal.run", Tests.Goal.run),
  ("Prove.run", Tests.Prove.run),
  ("Prove.runStored", Tests.Prove.runStored),
  ("Prove.runRefused", Tests.Prove.runRefused),
  ("Prove.runSettle", Tests.Prove.runSettle),
  ("Prove.runDead", Tests.Prove.runDead),
  ("Ops.run", Tests.Ops.run),
  ("Types.run", Tests.Types.run),
  ("Provided.run", Tests.Provided.run),
  ("Provided.runParse", Tests.Provided.runParse),
  ("Provided.runProve", Tests.Provided.runProve),
  ("Answers.run", Tests.Answers.run),
  ("Emit.runDigest", Tests.Emit.runDigest),
  ("Emit.runNames", Tests.Emit.runNames),
  ("Emit.runExpr", Tests.Emit.runExpr),
  ("Emit.runRun", Tests.Emit.runRun),
  ("Emit.runCodec", Tests.Emit.runCodec),
  ("Emit.runFixtureTests", Tests.Emit.runFixtureTests),
  ("Emit.runPackage", Tests.Emit.runPackage),
  ("Emit.runWrite", Tests.Emit.runWrite),
  ("Emit.runReview", Tests.Emit.runReview),
  ("Emit.runLanguages", Tests.Emit.runLanguages),
  ("EmitRest.runLoop", Tests.EmitRest.runLoop),
  ("EmitRest.runSupplied", Tests.EmitRest.runSupplied),
  ("EmitRest.runAnswers", Tests.EmitRest.runAnswers),
  ("EmitRest.runEach", Tests.EmitRest.runEach),
  ("EmitRest.runMidReview", Tests.EmitRest.runMidReview),
  ("EmitRest.runScalars", Tests.EmitRest.runScalars),
  ("EmitRest.runCollections", Tests.EmitRest.runCollections),
  ("EmitRest.runOps", Tests.EmitRest.runOps),
  ("EmitRest.runProvided", Tests.EmitRest.runProvided),
  ("EmitRest.runNothingRefused", Tests.EmitRest.runNothingRefused),
  ("EmitRest.runReply", Tests.EmitRest.runReply),
  ("Binding.run", Tests.Binding.run),
  ("Examples.run", Tests.Examples.run),
  ("Judge.run", Tests.Judge.run),
  ("Judge.rust", Tests.Judge.rust),
  ("Binding.runProvided", Tests.Binding.runProvided),
  ("Binding.runExports", Tests.Binding.runExports),
  ("Binding.runDirections", Tests.Binding.runDirections),
  ("Binding.runInterfaces", Tests.Binding.runInterfaces),
  ("Binding.runGolden", Tests.Binding.runGolden),
  ("Binding.runReview", Tests.Binding.runReview),
  ("Cli.run", Tests.Cli.run),
  ("Cli.runCases", Tests.Cli.runCases),
  ("OpenApi.run", Tests.OpenApi.run),
  ("Api.run", Tests.Api.run),
  ("JavaVocabulary.run", Tests.JavaVocabulary.run),
  ("JavaEmit.run", Tests.JavaEmit.run),
  ("JavaCli.run", Tests.JavaCli.run),
  ("JavaApi.run", Tests.JavaApi.run),
  ("JsVocabulary.run", Tests.JsVocabulary.run),
  ("JsEmit.run", Tests.JsEmit.run),
  ("JsCli.run", Tests.JsCli.run),
  ("JsApi.run", Tests.JsApi.run),
  ("RsVocabulary.run", Tests.RsVocabulary.run),
  ("RsEmit.run", Tests.RsEmit.run),
  ("RsCli.run", Tests.RsCli.run),
  ("RsApi.run", Tests.RsApi.run)]

/-- Runs every test, or only those named: `Emit` names each `Emit.run…`, and `-Emit` leaves them out. -/
unsafe def main (args : List String) : IO UInt32 := do
  let names := fun (arg name : String) => name == arg || name.startsWith (arg ++ ".")
  let (without, only) := args.partition (·.startsWith "-")
  let without := without.map (fun a => (a.drop 1).toString)
  for arg in only ++ without do
    if !suites.any (fun (name, _) => names arg name) then
      IO.println s!"no test is called {arg}"
      return 1
  for (name, run) in suites do
    if (only.isEmpty || only.any (names · name)) && !without.any (names · name) then run
  finish
