import Tests.JavaCli
import Emit.Java.Api
open Tests Flow

/-! `flow emit` for Java, with an API: the starter's files, its description, and that the library is as it was. -/
namespace Tests.JavaApi
open Lean (Json)
open Tests.Emit (has readFile)
open Tests.Review (flowsOf)
open Tests.JavaEmit (bindingOf text imports localeSensitive)

def lineOf (content : String) (n : Nat) : String := ((content.splitOn "\n").drop n).headD ""

def run : IO Unit := do
  let path := "examples/fading-echo.json"
  let file ← readFile path
  let echo ← flowsOf path
  let b ← bindingOf "fading-echo"
  let main := "src/main/java/flows/fadingecho/"
  let test := "src/test/java/flows/fadingecho/"
  let resources := "src/main/resources/"
  let got := b.bind (fun b => Emit.package file echo "echo-text" b "sound")
  let files := got.toOption.getD []
  check s!"the echo is emitted with its API ({match got with | .ok _ => "" | .error e => e})" got.isOk
  let layer := [main ++ "api/EchoTextRunner.java", main ++ "api/FadingechoAutoConfiguration.java", main ++ "api/FadingechoController.java",
    main ++ "api/FadingechoProperties.java", main ++ "api/Serving.java",
    resources ++ "META-INF/spring/org.springframework.boot.autoconfigure.AutoConfiguration.imports", resources ++ "application.yml",
    resources ++ "flows/fadingecho/openapi.json", test ++ "ApiPropertiesTest.java", test ++ "ApiRunnerTest.java", test ++ "ApiTest.java",
    test ++ "ApiTogetherTest.java", test ++ "api/ServingTest.java", test ++ "api/app/Application.java", "src/test/resources/fixtures/api/flows.fadingecho.json"]
  expectEq "a binding with an API has the starter's files, the description and the fixture" (layer.filter (fun p => !files.any (·.path == p))) []
  let noApi := fun (b : Emit.Binding) => { b with interfaces := b.interfaces.filter (·.kind != "api") }
  let bare := (b.bind (fun b => Emit.package file echo "echo-text" (noApi b) "sound")).toOption.getD []
  check "a binding without one has none of them"
    (!bare.isEmpty && !bare.any (fun f => layer.contains f.path || has f.path "/api/" || f.path.startsWith resources))
  expectEq "and every other file but pom.xml, the manifest and the directions is byte for byte the same with an API and without"
    ((bare.filter (fun f => !["pom.xml", "flow-manifest.json", "flow-directions.json"].contains f.path && text files f.path != f.content)).map (·.path)) []
  expectEq "the API adds only its own files" (((files.filter (fun f => !bare.any (·.path == f.path))).map (·.path)).filter (!layer.contains ·)) []
  let library := (b.bind (fun b => Emit.package file echo "echo-text" { b with interfaces := [] } "sound")).toOption.getD []
  check "a package with no interface has no dependency but JUnit, and no parent"
    (!has (text library "pom.xml") "spring" && !has (text library "pom.xml") "<parent>" && !has (text library "pom.xml") "picocli"
      && ((text library "pom.xml").splitOn "<dependency>").length == 2)
  let pom := text files "pom.xml"
  check "Spring Boot is in pom.xml only with an API, at its pinned version"
    (has pom s!"<artifactId>spring-boot-starter-parent</artifactId>\n    <version>{Emit.Java.springBootVersion}</version>"
      && has pom "<artifactId>spring-boot-starter-web</artifactId>" && !has (text bare "pom.xml") "spring")
  check "the jar plugin is pinned with an API, and only then"
    (has pom "<artifactId>maven-jar-plugin</artifactId>\n        <version>3.5.0</version>" && !has (text bare "pom.xml") "maven-jar-plugin")
  check "no plugin repackages the jar" (!has pom "spring-boot-maven-plugin" && has pom "<packaging>jar</packaging>")
  check "each file of the starter says it is generated, but the description, which says it inside"
    (layer.all (fun p => has (lineOf (text files p) 0 ++ lineOf (text files p) 1 ++ lineOf (text files p) 2) "enerated" || (p.endsWith ".json" && has (text files p) "\"generated\":")))
  expectEq "no library file imports Spring, Jakarta or Jackson, and none is in api"
    ((files.filter (fun f => f.path.startsWith "src/main/java/" && !has f.path "/api/")).filter (fun f =>
      has f.content "springframework" || has f.content "jakarta." || has f.content "jackson")).length 0
  expectEq "a file of api imports only Java's own, the package's, Spring's and the servlet's"
    ((files.filter (fun f => has f.path "/api/" && f.path.startsWith "src/main/java/")).flatMap (fun f => (imports f.content).filter (fun l =>
      !(l.startsWith "import java." || l.startsWith "import flows.fadingecho." || l.startsWith "import org.springframework."
        || l.startsWith "import jakarta.servlet.")))) []
  check "Jackson reads and writes nothing: no file of the package names it, and none has a model for it"
    (files.all (fun f => !has f.content "jackson" && !has f.content "ObjectMapper" && !has f.content "@RequestBody" && !has f.content "@JsonProperty"))
  expectEq "nor does a file of api call what writes text as the machine's locale would"
    ((files.filter (fun f => has f.path "/api/")).flatMap (fun f => (localeSensitive.filter (has f.content)).map (fun c => s!"{f.path}: {c}"))) []
  let configuration := text files (main ++ "api/FadingechoAutoConfiguration.java")
  check "the auto-configuration is one, and is listed where Spring Boot looks"
    (has configuration "@AutoConfiguration\n" && has configuration "public class FadingechoAutoConfiguration {"
      && lineOf (text files (resources ++ "META-INF/spring/org.springframework.boot.autoconfigure.AutoConfiguration.imports")) 1
        == "flows.fadingecho.api.FadingechoAutoConfiguration")
  check "it offers what runs the flow, and gives way to an application's own"
    (has configuration "@Bean(name = \"flows.fadingecho.api.EchoTextRunner\")\n    @ConditionalOnMissingBean\n    public EchoTextRunner echoTextRunner() {"
      && has configuration "return input -> flows.fadingecho.EchoText.run(input);")
  let properties := text files (main ++ "api/FadingechoProperties.java")
  check "the properties are a record under the package's own prefix"
    (has properties "@ConfigurationProperties(\"flows.fadingecho\")\npublic record FadingechoProperties(@DefaultValue(\"\") String basePath, @DefaultValue(\"true\") boolean openapi) {")
  let yml := text files (resources ++ "application.yml")
  expectEq "application.yml holds exactly those properties, each with its default"
    ((yml.splitOn "\n").filter (fun l => !(l.trimAsciiStart.toString.startsWith "#") && !l.isEmpty))
    ["flows:", "  \"fadingecho\":", "    base-path: \"\"", "    openapi: true"]
  let controller := text files (main ++ "api/FadingechoController.java")
  check "the controller has a route for the operation, which reads the request with the codec"
    (has controller "@RequestMapping(path = \"/echo-text\", method = {RequestMethod.GET, RequestMethod.HEAD, RequestMethod.POST, RequestMethod.PUT, RequestMethod.PATCH, RequestMethod.DELETE, RequestMethod.OPTIONS})\n    public ResponseEntity<byte[]> echoText(HttpServletRequest request) throws IOException {"
      && has controller "var input = Codec.SPLIT_TEXT_INPUT.read(j);" && has controller "return () -> echoTextRunner.run(input);")
  check "what the binding says of an operation is in the controller"
    (has controller "new Serving.Operation(\"text\"," && has controller "Map.ofEntries(Map.entry(\"Spoken\", \"text\"))"
      && has controller "Set.of(List.of(\"echo-words\", \"silent\"))")
  -- The description is the neutral module's, with Java's names.
  match b with
  | .ok b =>
    match Emit.Java.checkApi b echo echo with
    | .ok (some a) =>
      expectEq "an operation's method is named in Java's way" (a.ops.map (·.function)) ["echoText"]
      let held := (Json.parse (text files (resources ++ "flows/fadingecho/openapi.json"))).toOption.getD .null
      check "the description says which graph it was generated from" ((held.getObjValD "x-generated").getObjVal? "graph" |>.isOk)
      check "its version is the package's, as Python's is" (has (((held.getObjValD "info").getObjValD "version").getStr?.toOption.getD "") "0.0.0+")
      let schemas := ((held.getObjValD "components").getObjValD "schemas")
      check "its types are named as the package's classes are" ((schemas.getObjVal? "SplitTextInput").isOk)
      let fixture := (Json.parse (text files "src/test/resources/fixtures/api/flows.fadingecho.json")).toOption.getD .null
      check "the fixture has cases, each with a path, a status and what is sent"
        (((fixture.getObjValD "cases").getArr?.toOption.getD #[]).size > 10 &&
          ((fixture.getObjValD "cases").getArr?.toOption.getD #[]).all (fun c =>
            (c.getObjVal? "path").isOk && (c.getObjVal? "status").isOk && (c.getObjVal? "body").isOk))
      expectEq "every path of the fixture is a path of the description"
        ((((fixture.getObjValD "cases").getArr?.toOption.getD #[]).toList.map (fun c => (c.getObjValD "path").getStr?.toOption.getD "")).eraseDups.filter
          (fun p => ((held.getObjValD "paths").getObjVal? p).isOk == false)) []
    | .ok none => check "the echo has an API" false
    | .error e => check s!"the echo's API is sound ({e})" false
  | .error e => check s!"the echo's binding is read ({e})" false
  check "the description says where the routes are from the request's context path and the base path"
    (has controller "public ResponseEntity<byte[]> openapi(HttpServletRequest request) {" && has controller "request.getContextPath() + basePath")
  check "two packages that would serve one description stop the application with a sentence that names their properties"
    (has configuration "public static BeanFactoryPostProcessor" && has configuration "would both serve "
      && has configuration "\"flows.fadingecho\"")
  let apiTest := text files (test ++ "ApiTest.java")
  check "the API's test refuses an input of another type and one with its needed field left out, and reads a context path"
    (has apiTest "new Refusal(\"/echo-text\", \"[]\")" && has apiTest "new Refusal(\"/echo-text\", \"{}\")" && has apiTest ".contextPath(\"/ctx\")")
  check "the API's test reads the neutral refusals, and fails where there is none"
    (has apiTest "Fixtures.file(\"api/flows.fadingecho.json\").at(\"refusals\")" && has apiTest "holds no refusal"
      && has apiTest "Stream<DynamicTest> refused()")
  let runnerTest := text files (test ++ "ApiRunnerTest.java")
  check "a runner of the test's own shows what a node with no body and a broken contract reply"
    (has runnerTest "has no body yet" && has runnerTest "assertEquals(501," && has runnerTest "new ContractBroken(" && has runnerTest "assertEquals(422,")
  check "what every route does is tested in the package's api"
    (has (text files (test ++ "api/ServingTest.java")) "package flows.fadingecho.api;")
  -- A package whose last segment starts the name of a class the starter imports.
  for segment in ["rest", "configuration", "auto", "serving", "request", "http"] do
    let got := b.bind (fun b => Emit.package file echo "echo-text" { b with package := s!"flows.{segment}" } "sound")
    let api := (got.toOption.getD []).filter (fun f => f.path.startsWith s!"src/main/java/flows/{segment}/api/")
    let classes := api.map (fun f => ((f.path.splitOn "/").getLast?.getD "").replace ".java" "")
    let imported := (api.flatMap (fun f => (imports f.content).map (fun l => (((l.replace ";" "").splitOn ".").getLast?.getD "")))).eraseDups
    expectEq s!"flows.{segment}: no class of the starter is named as a class it imports" (classes.filter imported.contains) []
    check s!"flows.{segment}: the starter has its five classes ({classes})" (classes.length == 5)
  -- A flow that needs an interface takes it as a bean.
  let spath := "examples/emitted/shapes.json"
  let sfile ← readFile spath
  let shapes ← flowsOf spath
  let sfiles := ((← bindingOf "shapes").bind (fun b => Emit.package sfile shapes "json" b "open")).toOption.getD []
  let sconf := text sfiles "src/main/java/flows/shapes/api/ShapesAutoConfiguration.java"
  check "a provided interface is taken from the application, and is Standard without one"
    (has sconf "public WeighRunner weighRunner(ObjectProvider<flows.shapes.Provided> provided) {"
      && has sconf "flows.shapes.Provided answers = provided.getIfAvailable(flows.shapes.Standard::new);"
      && has sconf "return input -> flows.shapes.Weigh.run(input, answers);")
  check "and a test supplies it as a bean" (has (text sfiles "src/test/java/flows/shapes/ApiSuppliedTest.java") "flows.shapes.Provided provided() {")
  let cpath := "examples/corpus-check.json"
  let cfile ← readFile cpath
  let corpus ← flowsOf cpath
  let echoProfile := (← bindingOf "fading-echo").toOption.map (·.profile)
  let cb := (← bindingOf "corpus-check").map (fun b => { b with
    profile := echoProfile.getD b.profile,
    interfaces := [{ kind := "api", name := "Corpus check", operations := [{ flow := "corpus-check" }] }] })
  let cgot := cb.bind (fun b => Emit.package cfile corpus "corpus-check" b "sound")
  let cfiles := cgot.toOption.getD []
  check s!"a flow with effect nodes is emitted with an API ({match cgot with | .ok _ => "" | .error e => e})" cgot.isOk
  let cconf := text cfiles "src/main/java/flows/corpuscheck/api/CorpuscheckAutoConfiguration.java"
  check "a supplied interface is taken from the application, and is the body files without one"
    (has cconf "ObjectProvider<flows.corpuscheck.CorpusCheck.Supplied> supplied"
      && has cconf "flows.corpuscheck.CorpusCheck.Supplied nodes = supplied.getIfAvailable(flows.corpuscheck.CorpusCheck::bodies);")
  check "and a test supplies it as a bean"
    (has (text cfiles "src/test/java/flows/corpuscheck/ApiSuppliedTest.java") "flows.corpuscheck.CorpusCheck.Supplied corpusCheckSupplied() {")
  let capi := text cfiles "src/test/java/flows/corpuscheck/ApiTest.java"
  check "an API with no case has no test of its cases, which would pass with nothing run"
    (!capi.isEmpty && !has capi "Stream<DynamicTest> cases()")
  check "an API with no case is still held to the neutral refusals"
    (has capi "Fixtures.file(\"api/flows.corpuscheck.json\").at(\"refusals\")")
  check "and is held to the library instead: where a run reaches a node with no body, the reply is 501 and says which"
    (has capi "Stream<DynamicTest> corpusCheckWithoutABody()" && has capi "assertEquals(501, reply.getStatus()")
  expectEq "the test of what every route does is held as its source file"
    (← IO.FS.readFile "Emit/Java/tests/api/ServingTest.java") Emit.Java.servingTestSource
  expectEq "what every route does is held as its source file" (← IO.FS.readFile "Emit/Java/api/Serving.java") Emit.Java.servingSource

end Tests.JavaApi
