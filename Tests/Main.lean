import Tests.Harness
import Tests.Values
import Tests.Parse
import Tests.Eval
import Tests.Structure
import Tests.Exec
import Tests.Check
import Tests.Review
import Tests.Command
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

unsafe def main : IO UInt32 := do
  Tests.Values.run
  Tests.Parse.run
  Tests.Eval.run
  Tests.Structure.run
  Tests.Exec.run
  Tests.Check.run
  Tests.Review.run
  Tests.Command.run
  Tests.Goal.run
  Tests.Prove.run
  Tests.Ops.run
  Tests.Types.run
  Tests.Provided.run
  Tests.Provided.runParse
  Tests.Provided.runProve
  Tests.Answers.run
  Tests.Emit.runDigest
  Tests.Emit.runNames
  Tests.Emit.runExpr
  Tests.Emit.runRun
  Tests.Emit.runCodec
  Tests.Emit.runFixtureTests
  Tests.Emit.runPackage
  Tests.Emit.runWrite
  Tests.Emit.runReview
  Tests.Emit.runLanguages
  Tests.EmitRest.runLoop
  Tests.EmitRest.runSupplied
  Tests.EmitRest.runAnswers
  Tests.EmitRest.runEach
  Tests.EmitRest.runMidReview
  Tests.EmitRest.runScalars
  Tests.EmitRest.runCollections
  Tests.EmitRest.runOps
  Tests.EmitRest.runProvided
  Tests.EmitRest.runNothingRefused
  Tests.EmitRest.runReply
  Tests.Binding.run
  Tests.Examples.run
  Tests.Judge.run
  Tests.Judge.rust
  Tests.Binding.runProvided
  Tests.Binding.runExports
  Tests.Binding.runDirections
  Tests.Binding.runInterfaces
  Tests.Binding.runGolden
  Tests.Binding.runReview
  Tests.Cli.run
  Tests.Cli.runCases
  Tests.OpenApi.run
  Tests.Api.run
  Tests.JavaVocabulary.run
  Tests.JavaEmit.run
  Tests.JavaCli.run
  Tests.JavaApi.run
  Tests.JsVocabulary.run
  Tests.JsEmit.run
  Tests.JsCli.run
  Tests.JsApi.run
  Tests.RsVocabulary.run
  Tests.RsEmit.run
  Tests.RsCli.run
  Tests.RsApi.run
  finish
