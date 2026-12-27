import Emit.Java.Cli
import Emit.Examples
/-!
What a judge runs in a Java package: the check of each judged body against its examples, and what breaks a body to
try them. The classes that do the work are real Java under `Emit/Java/tests/judge`, read when this module is built.
The class written here names the judged bodies, and is what Maven's exec plugin runs.
-/
namespace Emit.Java
open Flow

def examplesSource : String := include_str "tests/judge/Examples.java"
def examplesTestSource : String := include_str "tests/judge/ExamplesTest.java"
def mutationSource : String := include_str "tests/judge/Mutation.java"
def mutationTestSource : String := include_str "tests/judge/MutationTest.java"

/-- The class a judge's commands run, in the package's `judge`. -/
def examplesMain (package : String) : String := s!"{package}.judge.ExamplesCheck"

/-- `judge/ExamplesCheck.java`, after its package and imports. Each judged body is its flow, its node, its file in the
package, the body between the codec's JSON of its input and of its output, and the method that holds one to the other. `mutation` is whether the profile has
a mutation direction. -/
def examplesCheckClass (package : String) (bodies : List (String × String × String × String × String × String × String)) (mutation : Bool) :
    List String :=
  let rows := bodies.map (fun (flow, node, file, call, inW, outW, keeps) =>
    [s!"new Examples.Judged({javaString flow}, {javaString node}, {javaString file}, in -> " ++ "{",
     s!"    var answer = {call}({inW}.read(in));",
     s!"    return answer.isEmpty() ? Json.NULL : {outW}.write(answer.get());",
     "}, " ++ s!"{package}.JudgedContracts::{keeps})"])
  let listed := (rows.zipIdx.flatMap (fun (row, i) =>
    let last := row.getLast?.getD ""
    row.dropLast ++ [last ++ (if i + 1 == rows.length then ");" else ",")]))
  ["/**", s!" * What a judge runs in {package}: each body that has examples, held to them. Maven's `test` doesn't run this, so a",
   " * body that isn't written fails here and not there. The last line it prints is the result, and its exit says",
   " * whether every example passed and every body kept its contract. Given `examples`, it runs the examples alone." ++ (if mutation then " Given `mutation`, it breaks each body and runs the examples on each break." else ""),
   " */",
   "public final class ExamplesCheck {",
   "    private ExamplesCheck() {}",
   "",
   "    /** The judged bodies. No other body is run, and no other file is broken. */",
   "    static final List<Examples.Judged> BODIES = List.of("] ++ indent (indent listed) ++ [
   "",
   "    public static void main(String[] args) {"]
   ++ (if mutation then [
   "        if (args.length == 1 && args[0].equals(\"mutation\")) {",
   "            Mutation.report(Examples.only(BODIES), ExamplesCheck.class);",
   "            return;",
   "        }"] else []) ++ [
   "        Examples.report(Examples.only(BODIES), args.length == 1 && args[0].equals(\"examples\"));",
   "    }",
   "}"]

/-- `JudgedContracts.java`, after its package and imports: each judged node's ensures, on the codec's JSON. It is in the
flows' own package, where the ensures are. A row is the method's name, the input's type and codec, the output's, the
call, and whether that asks a provided interface. -/
def contractsClass (rows : List (String × String × String × String × String × String × Bool)) : List String :=
  let methods := rows.map (fun (name, inT, inW, outT, outW, call, asks) =>
    ["/** Whether an output keeps what its node ensures. An interface with no answer here can't say no. */",
     s!"public static boolean {name}(Json in, Json out) " ++ "{", s!"    {inT} input = {inW}.read(in);", s!"    {outT} output = {outW}.read(out);"]
    ++ (if asks then ["    try {", s!"        return {call}(input, output, new Standard());", "    } catch (NoAnswer none) {", "        return true;", "    }"]
        else [s!"    return {call}(input, output);"]) ++ ["}"])
  ["/** What each judged node ensures, for the examples check. */", "public final class JudgedContracts {", "    private JudgedContracts() {}", ""]
    ++ ((methods.map indent).intersperse [""] |>.flatten) ++ ["}"]

end Emit.Java
