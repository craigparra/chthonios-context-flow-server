import Emit.Vocabulary
import Emit.Java.Text
/-! Java as the binding's reader needs it: the directions of `flow-bind-java`, and Java's rule for a package's name. -/
namespace Emit.Java

/-- The exec plugin, pinned. It runs a class of the package's tests with the tests' class path, in Maven's own
process, so the class can print the last line and give the exit code. -/
def execPlugin : String := "org.codehaus.mojo:exec-maven-plugin:3.6.3"

/-- Fetches what the tests, the examples and the mutation need: it runs one test of the runtime, so Maven resolves the
package's dependencies and every plugin the tests use, and it loads the exec plugin. A body decides nothing here: a
source that doesn't compile and a test that fails are both let pass, and are the tests' to find. -/
def installCommand : List String :=
  ["mvn", "-q", "-B", "test", s!"{execPlugin}:help", "-Dtest=RuntimeTest", "-Dsurefire.failIfNoSpecifiedTests=false",
   "-Dmaven.compiler.failOnError=false", "-Dmaven.test.failure.ignore=true"]

/-- Runs the class the pom names in `exec.mainClass`. Maven's `test` doesn't run it. -/
def examplesCommand : List String := ["mvn", "-q", "-B", "test-compile", s!"{execPlugin}:java", "-Dexec.classpathScope=test"]
def mutationCommand : List String := examplesCommand ++ ["-Dexec.args=mutation"]

/-- The interfaces Java's library answers, each with the JDK alone. -/
def libraryAnswers : List String :=
  ["compress.deflate", "compress.inflate", "float.add", "float.div", "float.mul", "float.of_decimal", "float.sqrt",
   "float.sub", "float.to_decimal", "hash.sha256", "regex.matches", "regex.replace", "zone.to_instant", "zone.to_local"]

/-- What an interface takes when a profile doesn't list it. -/
def standardAnswer (interface : String) : Term :=
  if interface == "zone.to_instant" then determined "flow-bind-java:earlier-instant" "provides" (some interface)
  else if libraryAnswers.contains interface then determined "flow-bind-java:standard-library" "provides"
  else suppliedTerm

/-- The folders a package keeps for its own files, beside its classes. A package's name with one as a segment could
make a class's path read as a body's, which is made once and never written again. -/
def ownFolders : List String := ["bodies", "runtime"]

/-- A segment of a package's name: small letters and digits, starting with a letter, and no word Java keeps. -/
def isSegment (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => (c.isLower || c.isDigit) && c.toNat < 128)
    && (s.toList.head?.map Char.isLower).getD false && !javaKeywords.contains s && !ownFolders.contains s

/-- A Java package's name, of two segments or more: `flows.fadingecho`. The Maven group is all but the last segment,
and the artifact is the last. -/
def isPackageName (s : String) : Bool :=
  let segments := s.splitOn "."
  segments.length ≥ 2 && segments.all isSegment

def standard : Standard :=
  { naming := determined "flow-bind-java:java-conventions" "naming", layout := determined "flow-bind-java:maven" "layout",
    tests := determined "flow-bind-java:junit-5" "tests" }

/-- A package's name for a flow file's, when no binding gives one: `flows.` and the file's letters and digits. -/
def packageFor (stem : String) : String :=
  let s := String.ofList ((stem.toList.filter (fun c => c.isAlphanum && c.toNat < 128)).map Char.toLower)
  let s := if (s.toList.head?.map Char.isDigit).getD true then "p" ++ s else s
  "flows." ++ (if javaKeywords.contains s || ownFolders.contains s then s ++ "flow" else s)

def vocabulary : Vocabulary :=
  { language := "flow-bind-java:java-21", group := "flow-bind-java", word := "java",
    rows := [
      ⟨"flow-bind-java:compiler-tree-mutation", "mutation", none⟩,
      ⟨"flow-bind-java:earlier-instant", "provides", some "zone.to_instant"⟩,
      ⟨"flow-bind-java:java-21", "language", none⟩,
      ⟨"flow-bind-java:java-conventions", "naming", none⟩,
      ⟨"flow-bind-java:junit-5", "tests", none⟩,
      ⟨"flow-bind-java:later-instant", "provides", some "zone.to_instant"⟩,
      ⟨"flow-bind-java:maven", "layout", none⟩,
      ⟨"flow-bind-java:picocli", "command", none⟩,
      ⟨"flow-bind-java:spring-boot", "api", none⟩,
      ⟨"flow-bind-java:standard-library", "provides", none⟩],
    libraryAnswers, standardAnswer, standard := some standard,
    refusesAnswer := fun i t =>
      if t.term != "flow-bind-java:standard-library" then none
      else if i == "zone.to_instant" then
        some s!"{t.term} doesn't say which instant a local time that comes twice gives. Use flow-bind-java:earlier-instant or flow-bind-java:later-instant"
      else if !libraryAnswers.contains i then
        some s!"Java's library has no answer for it, so {t.term} can't be its direction. Use flow-bind:supplied"
      else none,
    refusesPackage := fun p =>
      if !isPackageName p then
        some s!"{(p.take 80).toString.quote} can't be a Java package. Use two segments or more with a dot between, such as flows.fadingecho, each of small letters and digits, starting with a letter, and none a word Java keeps, nor bodies or runtime, which the package has folders of"
      else none,
    packageFor,
    testing := { image := "maven:3.9.16-eclipse-temurin-21", install := installCommand, tests := ["mvn", "-q", "-B", "test"],
                 examples := examplesCommand, mutation := [("flow-bind-java:compiler-tree-mutation", mutationCommand)],
                 fixtures := "src/test/resources/fixtures" } }

end Emit.Java
