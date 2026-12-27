import Emit.OpenApi
import Emit.Java.Cli
/-!
A flow as an API: a Spring Boot starter in the package's `api`.

An auto-configuration offers what runs each flow, a controller with a route for each operation, and the properties a
deployment may set. `api/Serving.java` holds what every route does, and is the same in every package. It and the
controller are the only classes that know of content types and statuses.

The controller reads a request's bytes and gives them to the library's own codec, and the codec writes every reply.
Jackson never reads or writes a value of a flow, so the package has no models for it. The description the controller
serves is `openapi.json`, which the generator wrote from the flow's types.

A file here names a class of the package in full, and imports only the runtime's and `Codec`: a flow may have a type
named as one of Spring's is.
-/
namespace Emit.Java
open Flow
open Lean (Json)

/-- The Spring Boot parent's version, which the direction `flow-bind-java:spring-boot` names. -/
def springBootVersion : String := "3.5.16"

/-- What every route does, whatever its flow: a class of the package's `api`, held as its source. -/
def servingSource : String := include_str "api/Serving.java"

instance : Coe Named TypeNames := ⟨fun nm => { records := nm.records, cases := nm.cases, unions := nm.unions }⟩

/-- The names the controller has already, which a route's method can't take. -/
def apiMembers : List String := objectMethods ++ ["openapi", "described"]

/-- The binding's API, each operation with its route's method in the controller. -/
def checkApi (b : Binding) (flows emitted : List Flow) : Except String (Option Api) :=
  Emit.checkApi (fun flows => apart (flows.map (fun f => safe (memberCase f))) apiMembers) b flows emitted

/-- The last segment of the package's name: `fadingecho` of `flows.fadingecho`. -/
def apiSegment (b : Binding) : String := (b.package.splitOn ".").getLast?.getD b.package

/-- The prefix of the properties a deployment sets: `flows.fadingecho`. -/
def apiPrefix (b : Binding) : String := s!"flows.{apiSegment b}"

/-- What the starter's files import, each whole. -/
def apiImports : List String :=
  ["jakarta.servlet.http.HttpServletRequest", "java.io.IOException", "java.io.InputStream", "java.io.UncheckedIOException",
   "java.nio.ByteBuffer", "java.nio.charset.CharacterCodingException", "java.nio.charset.CodingErrorAction",
   "java.nio.charset.StandardCharsets", "java.util.function.Function", "java.util.function.Supplier",
   "org.springframework.beans.factory.ObjectProvider", "org.springframework.beans.factory.config.BeanFactoryPostProcessor",
   "org.springframework.boot.autoconfigure.AutoConfiguration",
   "org.springframework.boot.autoconfigure.condition.ConditionalOnMissingBean",
   "org.springframework.boot.autoconfigure.condition.ConditionalOnWebApplication",
   "org.springframework.boot.context.properties.ConfigurationProperties",
   "org.springframework.boot.context.properties.EnableConfigurationProperties",
   "org.springframework.boot.context.properties.bind.DefaultValue", "org.springframework.context.annotation.Bean",
   "org.springframework.core.env.Environment", "org.springframework.http.HttpHeaders", "org.springframework.http.HttpStatus",
   "org.springframework.http.ResponseEntity", "org.springframework.web.bind.annotation.GetMapping",
   "org.springframework.web.bind.annotation.RequestMapping", "org.springframework.web.bind.annotation.RequestMethod",
   "org.springframework.web.bind.annotation.RestController", "org.springframework.web.method.HandlerTypePredicate",
   "org.springframework.web.server.ResponseStatusException",
   "org.springframework.web.servlet.config.annotation.PathMatchConfigurer",
   "org.springframework.web.servlet.config.annotation.WebMvcConfigurer"]

/-- Every simple name a file of the starter may read as a class that isn't the package's: what it imports, the
runtime's classes, `Codec`, and Java's own. A class of the starter named as one of these wouldn't compile:
`RestController` of the package `flows.rest` would meet the annotation. -/
def apiImported : List String :=
  (apiImports.map (fun i => (i.splitOn ".").getLast?.getD i)) ++ runtimeTypes ++ libraryTypes.map (·.1) ++ javaTypes ++ ["Codec"]

/-- The classes of an API: the controller, the properties, the auto-configuration, and for each operation what runs
its flow. -/
structure ApiNames where
  controller : String
  properties : String
  configuration : String
  runners : List String

def apiNames (b : Binding) (nm : Named) (a : Api) : ApiNames :=
  let stem := classCase (apiSegment b)
  let taken := apiImported ++ ["Serving"]
  let own := apart [stem ++ "Controller", stem ++ "Properties", stem ++ "AutoConfiguration"] taken
  { controller := own.getD 0 (stem ++ "Controller"), properties := own.getD 1 (stem ++ "Properties"),
    configuration := own.getD 2 (stem ++ "AutoConfiguration"),
    runners := apart (a.ops.map (fun o => flowClass nm o.fronted.flow ++ "Runner")) (own ++ taken) }

/-- A Java type with each class of the package named in full, so that a file outside the package's own folder needs
no import of it. -/
def qualified (package : String) (nm : Named) (type : String) : String :=
  let own := nm.typeNames
  let close := fun (word : List Char) =>
    let w := String.ofList word.reverse
    if own.contains w then s!"{package}.{w}" else w
  let (out, word) := type.toList.foldl (fun (acc : String × List Char) c =>
    if c.isAlphanum || c == '_' then (acc.1, c :: acc.2) else (acc.1 ++ close acc.2 ++ c.toString, [])) ("", [])
  out ++ close word

private def javaFlag (b : Bool) : String := if b then "true" else "false"

/-- What runs a flow for the API: an interface of one method, which the auto-configuration offers a bean of. -/
def runnerInterface (b : Binding) (nm : Named) (o : ApiOp) (runner : String) : Except String (List String) := do
  let f := o.fronted.flow
  let inT := qualified b.package nm (← javaTypeOf nm o.fronted.start.inTy)
  pure ["/**", s!" * What runs the flow {docText f.name} for the API. The auto-configuration offers one, which runs the flow through the",
    " * library, and an application's own bean of this type takes its place.", " */",
    "@FunctionalInterface", s!"public interface {runner} " ++ "{",
    s!"    /** Runs {docText f.name} until the run rests. */", s!"    Rest run({inT} input);", "}"]

/-- The properties a deployment sets, as a record. -/
def propertiesRecord (b : Binding) (names : ApiNames) : List String :=
  let pre := apiPrefix b
  ["/**", s!" * What a deployment sets for the API of {b.package}, under `{pre}`. Nothing the binding decides is here: a route's",
   " * shape and a field's name are the flow's.", " *",
   s!" * @param basePath `{pre}.base-path`: the path before each route. It is empty, or segments of letters, digits, `.`, `_`,",
   " *     `~` and `-`, each after a `/`.",
   s!" * @param openapi `{pre}.openapi`: whether the OpenAPI description is served, at `openapi.json` under the base path.", " */",
   s!"@ConfigurationProperties({javaString pre})",
   s!"public record {names.properties}(@DefaultValue(\"\") String basePath, @DefaultValue(\"true\") boolean openapi) " ++ "{",
   s!"    public {names.properties} " ++ "{",
   "        if (!basePath.matches(\"(/[A-Za-z0-9._~-]+)*\")) {",
   s!"            throw new IllegalArgumentException({javaString s!"{pre}.base-path is "} + basePath",
   "                + \": it must be empty, or segments of letters, digits, ., _, ~ and -, each after a /\");",
   "        }", "    }", "}"]

def propertiesImports : List String :=
  ["org.springframework.boot.context.properties.ConfigurationProperties", "org.springframework.boot.context.properties.bind.DefaultValue"]

/-- Where the description is, on the class path. -/
def openApiResource (b : Binding) : String := s!"{packagePath b.package}/openapi.json"

/-- The methods a route answers itself: it takes a POST, and says so of each other. TRACE and a method HTTP doesn't
have never reach a route: the servlet container and Spring answer those. -/
def everyMethod : String :=
  ", ".intercalate (["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"].map (fun m => s!"RequestMethod.{m}"))

/-- The controller: a route for each operation, and the description. -/
def controllerClass (b : Binding) (nm : Named) (a : Api) (names : ApiNames) : Except String (List String) := do
  let ops := a.ops.zip names.runners
  let constants := apart (a.ops.map (fun o => constantCase o.function))
  let fieldOf := fun (o : ApiOp) => o.function ++ "Runner"
  let operations := (a.ops.zip constants).flatMap (fun (o, const) =>
    let op := o.fronted.operation
    let query := o.query.map (fun (g, t) => s!"new Serving.Query({javaString g}, {javaFlag t.optOf?.isNone}, {javaFlag (switchKind (unOpt t) != .text)})")
    [s!"private static final Serving.Operation {const} = new Serving.Operation({(op.content.map javaString).getD "null"},",
     s!"    List.of({", ".intercalate query}), {javaTextMap op.plain}, {javaTextSet op.fails},",
     s!"    {javaQuietSet o.fronted.quiet});", ""])
  let fields := ops.map (fun (o, runner) => s!"private final {runner} {fieldOf o};")
  let params := ops.map (fun (o, runner) => s!", {runner} {fieldOf o}")
  let resource := "/" ++ openApiResource b
  let mut routes : List (List String) := []
  for ((o, _), const) in ops.zip constants do
    let reads ← readsLines nm o.fronted.start (fun input => s!"{fieldOf o}.run({input})")
    routes := routes ++ [[s!"/** Runs the flow {docText o.fronted.flow.name}. */", s!"@RequestMapping(path = {javaString o.path}, method = " ++ "{" ++ everyMethod ++ "})",
      s!"public ResponseEntity<byte[]> {o.function}(HttpServletRequest request) throws IOException " ++ "{",
      s!"    return Serving.serve(request, {const}, j -> " ++ "{"] ++ indent (indent reads) ++ ["    });", "}"]]
  let blocks : List (List String) := [
    [s!"/** With what a deployment set, and what runs each flow. */",
     s!"public {names.controller}({names.properties} properties{String.join params}) " ++ "{"]
      ++ indent (a.ops.map (fun o => s!"this.{fieldOf o} = {fieldOf o};")
        ++ ["this.basePath = properties.basePath();", "this.description = properties.openapi() ? written() : null;"]) ++ ["}"],
    ["/** The description the generator wrote. */",
     "private static byte[] written() {",
     s!"    try (InputStream in = {names.controller}.class.getResourceAsStream({javaString resource})) " ++ "{",
     "        if (in == null) {",
     s!"            throw new IllegalStateException({javaString s!"{openApiResource b} isn't on the class path"});",
     "        }",
     "        return in.readAllBytes();",
     "    } catch (IOException unread) {",
     "        throw new UncheckedIOException(unread);",
     "    }", "}"]]
    ++ routes ++ [
    ["/** The OpenAPI description of the API: the document the generator wrote from the flow's types, and none that Spring derives.",
     "Where the routes aren't at the root, it also says where they are: after the application's context path and the base path. */",
     "@GetMapping(\"/openapi.json\")",
     "public ResponseEntity<byte[]> openapi(HttpServletRequest request) {",
     "    if (description == null) {",
     "        throw new ResponseStatusException(HttpStatus.NOT_FOUND);",
     "    }",
     "    String before = request.getContextPath() + basePath;",
     "    byte[] body = description;",
     "    if (!before.isEmpty()) {",
     "        Map<String, Json> document = new LinkedHashMap<>(Json.parse(new String(description, StandardCharsets.UTF_8)).asObject().orElseThrow());",
     "        document.put(\"servers\", Json.array(List.of(Json.object(Map.of(\"url\", Json.of(before))))));",
     "        body = Json.object(document).text().getBytes(StandardCharsets.UTF_8);",
     "    }",
     "    return ResponseEntity.ok().header(HttpHeaders.CONTENT_TYPE, Serving.JSON).body(body);", "}"]]
  pure (["/**", s!" * The API of {b.package}, as its binding gives it: a route for each operation, and the description of them all.", " *",
    " * <p>Each route reads its flow's input from the request's own bytes with the library's codec, runs the flow, and replies with",
    " * how the run rested, written by the codec. `Serving` says what each status means. The auto-configuration makes this",
    " * controller, and puts the base path a deployment set before each route.", " */",
    "@RestController", s!"public class {names.controller} " ++ "{"]
    ++ indent (operations ++ fields ++ ["private final String basePath;", "private final byte[] description;"])
    ++ (blocks.flatMap (fun block => [""] ++ indent block)) ++ ["}"])

def controllerImports (b : Binding) (text : List String) : List String :=
  let words := wordsIn ("\n".intercalate text)
  (if words.contains "Codec" then [s!"{b.package}.Codec"] else [])
    ++ ["jakarta.servlet.http.HttpServletRequest", "java.io.IOException", "java.io.InputStream", "java.io.UncheckedIOException",
        "java.nio.charset.StandardCharsets", "org.springframework.http.HttpHeaders", "org.springframework.http.HttpStatus",
        "org.springframework.http.ResponseEntity", "org.springframework.web.bind.annotation.GetMapping",
        "org.springframework.web.bind.annotation.RequestMapping", "org.springframework.web.bind.annotation.RequestMethod",
        "org.springframework.web.bind.annotation.RestController",
        "org.springframework.web.server.ResponseStatusException"]

/-- The auto-configuration: what runs each flow, the controller, and the base path. An application's own bean of a
type takes the place of the one offered here. -/
def configurationClass (b : Binding) (nm : Named) (flows : List Flow) (a : Api) (names : ApiNames) : List String :=
  let p := b.package
  let named := fun (cls : String) => javaString s!"{p}.api.{cls}"
  let fieldOf := fun (o : ApiOp) => o.function ++ "Runner"
  let runners := (a.ops.zip names.runners).map (fun (o, runner) =>
    let f := o.fronted.flow
    let cls := s!"{p}.{flowClass nm f}"
    let needs := flowNeeds flows f
    let params := (if needs.supplied then [s!"ObjectProvider<{cls}.Supplied> supplied"] else [])
      ++ (if needs.provided then [s!"ObjectProvider<{p}.Provided> provided"] else [])
    let body := (if needs.supplied then [s!"{cls}.Supplied nodes = supplied.getIfAvailable({cls}::bodies);"] else [])
      ++ (if needs.provided then [s!"{p}.Provided answers = provided.getIfAvailable({p}.Standard::new);"] else [])
      ++ [s!"return input -> {cls}.run({", ".intercalate (["input"] ++ (if needs.supplied then ["nodes"] else []) ++ (if needs.provided then ["answers"] else []))});"]
    let doc := s!"What runs {docText f.name}: the library's own run."
      ++ (if needs.supplied then s!" An effect or relation node is answered by the application's bean of {flowClass nm f}.Supplied, or, with none, by the body files." else "")
      ++ (if needs.provided then " A provided interface is answered by the application's bean of Provided, or, with none, by Standard." else "")
    [s!"/** {doc} */", s!"@Bean(name = {named runner})", "@ConditionalOnMissingBean",
     s!"public {runner} {fieldOf o}({", ".intercalate params}) " ++ "{"] ++ indent body ++ ["}"])
  let params := String.join ((a.ops.zip names.runners).map (fun (o, runner) => s!", {runner} {fieldOf o}"))
  let args := String.join (a.ops.map (fun o => s!", {fieldOf o}"))
  let pre := apiPrefix b
  let together := [
    "/**", " * Stops an application in which another flow package would serve its description where this one does. Each package",
    " * serves `openapi.json` under its own base path, and two at one path would be one route.", " */",
    s!"@Bean(name = {javaString s!"{p}.api.together"})",
    "public static BeanFactoryPostProcessor together(Environment environment) {",
    "    return beans -> {",
    s!"        String mine = environment.getProperty({javaString s!"{pre}.base-path"}, \"\");",
    s!"        if (!environment.getProperty({javaString s!"{pre}.openapi"}, Boolean.class, true)) " ++ "{",
    "            return;",
    "        }",
    "        for (String name : beans.getBeanDefinitionNames()) {",
    s!"            if (!name.endsWith(\".api.paths\") || name.equals({javaString s!"{p}.api.paths"})) " ++ "{",
    "                continue;",
    "            }",
    "            String other = name.substring(0, name.length() - \".api.paths\".length());",
    "            String theirs = \"flows.\" + other.substring(other.lastIndexOf('.') + 1);",
    "            if (environment.getProperty(theirs + \".openapi\", Boolean.class, true)",
    "                    && mine.equals(environment.getProperty(theirs + \".base-path\", \"\"))) {",
    s!"                throw new IllegalStateException({javaString s!"{p} and "} + other + \" would both serve \" + mine + \"/openapi.json: \"",
    s!"                    + (theirs.equals({javaString pre})",
    s!"                        ? {javaString s!"both read their properties under {pre}, so only one of them can be in an application that serves a description: set {pre}.openapi to false"}",
    s!"                        : {javaString s!"set {pre}.base-path or "} + theirs + {javaString s!".base-path so that they differ, or set {pre}.openapi or "} + theirs + \".openapi to false\"));",
    "            }",
    "        }",
    "    };", "}"]
  let blocks := runners ++ [
    ["/** The controller, with a route for each operation. */", s!"@Bean(name = {named names.controller})", "@ConditionalOnMissingBean",
     s!"public {names.controller} controller({names.properties} properties{params}) " ++ "{",
     s!"    return new {names.controller}(properties{args});", "}"],
    ["/** Puts the base path a deployment set before each route of the controller, and before no other. */",
     s!"@Bean(name = {javaString s!"{p}.api.paths"})",
     s!"public WebMvcConfigurer paths({names.properties} properties) " ++ "{",
     "    return new WebMvcConfigurer() {", "        @Override",
     "        public void configurePathMatch(PathMatchConfigurer configurer) {",
     "            if (!properties.basePath().isEmpty()) {",
     s!"                configurer.addPathPrefix(properties.basePath(), HandlerTypePredicate.forAssignableType({names.controller}.class));",
     "            }", "        }", "    };", "}"],
    together]
  ["/**", s!" * Offers the API of {b.package} to a Spring Boot application that has the package on its class path: what runs each",
   " * flow, the controller, and the properties a deployment sets. What runs a flow, and the controller, each give way to",
   " * an application's own bean of the type.", " */",
   "@AutoConfiguration", "@ConditionalOnWebApplication(type = ConditionalOnWebApplication.Type.SERVLET)",
   s!"@EnableConfigurationProperties({names.properties}.class)", s!"public class {names.configuration} " ++ "{"]
   ++ ((blocks.map indent).intersperse [""] |>.flatten) ++ ["}"]

def configurationImports (text : List String) : List String :=
  let words := wordsIn ("\n".intercalate text)
  (if words.contains "ObjectProvider" then ["org.springframework.beans.factory.ObjectProvider"] else [])
    ++ ["org.springframework.beans.factory.config.BeanFactoryPostProcessor", "org.springframework.boot.autoconfigure.AutoConfiguration",
        "org.springframework.boot.autoconfigure.condition.ConditionalOnMissingBean",
        "org.springframework.boot.autoconfigure.condition.ConditionalOnWebApplication",
        "org.springframework.boot.context.properties.EnableConfigurationProperties", "org.springframework.context.annotation.Bean",
        "org.springframework.core.env.Environment", "org.springframework.web.method.HandlerTypePredicate",
        "org.springframework.web.servlet.config.annotation.PathMatchConfigurer",
        "org.springframework.web.servlet.config.annotation.WebMvcConfigurer"]

/-- The first line of a generated file whose comments start with `#`. -/
def hashHeader (digest : String) : String :=
  s!"# Generated by flow emit {version} from the graph {digest}. Change the flow or the binding, and emit again."

/-- `application.yml`: the properties a deployment may set, each with its default, and no other. -/
def applicationYml (digest : String) (b : Binding) : String :=
  "\n".intercalate [hashHeader digest,
    s!"# What a deployment may set for the API of {b.package}, each with its default.",
    "flows:", s!"  \"{apiSegment b}\":",
    "    # The path before each route, such as /echo. Empty, or segments of letters, digits, \".\", \"_\", \"~\" and \"-\", each after a \"/\".",
    "    base-path: \"\"",
    "    # Whether the OpenAPI description is served, at openapi.json under the base path.",
    "    openapi: true", ""]

/-- Where Spring Boot looks for the auto-configurations a jar offers. -/
def importsPath : String := "src/main/resources/META-INF/spring/org.springframework.boot.autoconfigure.AutoConfiguration.imports"

def importsFile (digest : String) (b : Binding) (names : ApiNames) : String :=
  "\n".intercalate [hashHeader digest, s!"{b.package}.api.{names.configuration}", ""]

/-- What `pom.xml` gains for an API: Spring Boot's parent, which gives every artifact of Spring's its version. -/
def apiParent : List String := [
  "  <parent>", "    <groupId>org.springframework.boot</groupId>", "    <artifactId>spring-boot-starter-parent</artifactId>",
  s!"    <version>{springBootVersion}</version>", "    <relativePath/>", "  </parent>", ""]

/-- What `pom.xml` pins for an API beside the library's plugins. Spring Boot's parent gives the jar plugin a version
that refuses the package's fixed timestamp, so the package names the version Maven itself uses without the parent. -/
def apiPlugins : List String := [
  "      <plugin>", "        <artifactId>maven-jar-plugin</artifactId>", "        <version>3.5.0</version>", "      </plugin>"]

/-- The API's dependency: Spring MVC, as Spring Boot starts it. -/
def apiDependency : List String := [
  "    <dependency>", "      <groupId>org.springframework.boot</groupId>", "      <artifactId>spring-boot-starter-web</artifactId>",
  "    </dependency>"]

/-- What the API's tests need beside JUnit: Spring's test context and `MockMvc`. The parent gives each its version. -/
def apiTestDependencies : List String := [
  "    <dependency>", "      <groupId>org.springframework.boot</groupId>", "      <artifactId>spring-boot-test-autoconfigure</artifactId>",
  "      <scope>test</scope>", "    </dependency>",
  "    <dependency>", "      <groupId>org.springframework</groupId>", "      <artifactId>spring-test</artifactId>",
  "      <scope>test</scope>", "    </dependency>"]

/-- The application the tests start: one that has the package on its class path and nothing of its own. It is in a
package of its own, so that it finds the API as any application does, through the auto-configuration. -/
def applicationClass (b : Binding) : List String :=
  ["/**", s!" * An application with {b.package} on its class path and nothing of its own. The tests start it, and its `main` serves",
   " * the API by hand. It finds the API as any application does: through the auto-configuration.", " */",
   "@SpringBootApplication", "public class Application {", "    public static void main(String[] args) {",
   "        SpringApplication.run(Application.class, args);", "    }", "}"]

def applicationImports : List String :=
  ["org.springframework.boot.SpringApplication", "org.springframework.boot.autoconfigure.SpringBootApplication"]

private def lines (s : String) : List String :=
  let all := (s.splitOn "\n").dropWhile (·.isEmpty)
  (all.reverse.dropWhile (·.isEmpty)).reverse

/-- What every test of the API shares: how a request is sent, and what a reply holds. -/
def apiTestHelpers : String := r#"
/** Sends a body, and gives the reply. */
static MockHttpServletResponse send(MockMvc mvc, String method, String path, String contentType, byte[] body) throws Exception {
    MockHttpServletRequestBuilder request = MockMvcRequestBuilders.request(HttpMethod.valueOf(method), URI.create(path)).content(body);
    if (contentType != null) {
        request.header("Content-Type", contentType);
    }
    return mvc.perform(request).andReturn().getResponse();
}

/** A reply's body as JSON. */
static Json json(MockHttpServletResponse reply) throws Exception {
    return Json.parse(reply.getContentAsString(StandardCharsets.UTF_8));
}

/** The description the generator wrote, as the package holds it. */
static Json described() throws Exception {
    try (InputStream in = @TEST@.class.getResourceAsStream("@RESOURCE@")) {
        return Json.parse(new String(in.readAllBytes(), StandardCharsets.UTF_8));
    }
}
"#

/-- The annotations every test of the API starts its application with. `more` are properties and classes of its own. -/
def bootTest (classes : List String) (properties : List String) : List String :=
  let quiet := ["spring.main.banner-mode=off", "logging.level.root=WARN"]
  [s!"@SpringBootTest(classes = {if classes.length == 1 then classes.headD "" else "{" ++ ", ".intercalate classes ++ "}"},",
   s!"    properties = " ++ "{" ++ ", ".intercalate ((quiet ++ properties).map javaString) ++ "})", "@AutoConfigureMockMvc"]

/-- What `ApiTest.java` holds whatever its operations are. -/
def apiCasesBody : String := r#"
/** The API, held to the cases Lean derived from its flows' run fixtures: what is sent, the status, and the body. */
@TestFactory
Stream<DynamicTest> cases() {
    return Fixtures.tests("@FIXTURES@", (file, fixture) -> {
        MockHttpServletRequestBuilder request = MockMvcRequestBuilders.post(URI.create(Fixtures.text(fixture, "path")))
            .header("Content-Type", Fixtures.text(fixture, "contentType"))
            .content(Fixtures.text(fixture, "body").getBytes(StandardCharsets.UTF_8));
        if (!fixture.at("accept").isNull()) {
            request.header("Accept", Fixtures.text(fixture, "accept"));
        }
        for (Map.Entry<String, Json> query : fixture.at("query").asObject().orElseThrow().entrySet()) {
            request.queryParam(query.getKey(), query.getValue().asText().orElseThrow());
        }
        MockHttpServletResponse reply = mvc.perform(request).andReturn().getResponse();
        assertEquals(fixture.at("status").asInt().orElseThrow().intValue(), reply.getStatus(), reply.getContentAsString(StandardCharsets.UTF_8));
        if (fixture.get("plain").isPresent()) {
            assertEquals("text/plain", reply.getContentType().split(";")[0]);
            assertArrayEquals(Fixtures.text(fixture, "plain").getBytes(StandardCharsets.UTF_8), reply.getContentAsByteArray());
        } else if (fixture.get("json").isPresent()) {
            assertEquals("application/json", reply.getContentType());
            Fixtures.same(json(reply), fixture.at("json"));
        } else {
            assertEquals(0, reply.getContentAsByteArray().length);
        }
    });
}
"#

/-- What `ApiTest.java` holds whatever its operations are. -/
def apiTestBody : String := r#"
/** The description served is the one the generator wrote. */
@Test
void theDescriptionServedIsTheOneGenerated() throws Exception {
    MockHttpServletResponse reply = send(mvc, "GET", "/openapi.json", null, new byte[0]);
    assertEquals(200, reply.getStatus());
    assertEquals("application/json", reply.getContentType());
    Fixtures.same(json(reply), described());
}

/** Under an application's context path, the description served says where the routes are. Nothing else of it changes. */
@Test
void underAContextPathTheDescriptionSaysWhereTheRoutesAre() throws Exception {
    MockHttpServletResponse reply = mvc.perform(MockMvcRequestBuilders.get(URI.create("/ctx/openapi.json")).contextPath("/ctx"))
        .andReturn().getResponse();
    assertEquals(200, reply.getStatus());
    Map<String, Json> served = new LinkedHashMap<>(json(reply).asObject().orElseThrow());
    Fixtures.same(served.remove("servers"), Json.parse("[{\"url\":\"/ctx\"}]"));
    Fixtures.same(Json.object(served), described());
}

/** The API, held to what every language's API refuses: the neutral refusals of its fixture file. Each gives a
request, and the status of its reply. A file with no refusal fails: a test of none would pass with nothing run. */
@TestFactory
Stream<DynamicTest> refused() {
    List<Json> refusals = Fixtures.file("@FIXTURES@").at("refusals").asList().orElseThrow();
    assertFalse(refusals.isEmpty(), "@FIXTURES@ holds no refusal");
    return refusals.stream().map(refusal -> DynamicTest.dynamicTest(Fixtures.text(refusal, "name"), () -> {
        String contentType = refusal.at("contentType").isNull() ? null : Fixtures.text(refusal, "contentType");
        MockHttpServletResponse reply = send(mvc, Fixtures.text(refusal, "method"), Fixtures.text(refusal, "path"), contentType,
            Fixtures.text(refusal, "body").getBytes(StandardCharsets.UTF_8));
        assertEquals(refusal.at("status").asInt().orElseThrow().intValue(), reply.getStatus(),
            "refusal " + Fixtures.text(refusal, "name") + ": " + reply.getContentAsString(StandardCharsets.UTF_8));
    }));
}

/** Each path the description has is a route that takes a POST, and refuses a body of a content type it doesn't take. */
@TestFactory
Stream<DynamicTest> eachPathDescribedHasItsRoute() throws Exception {
    return described().at("paths").asObject().orElseThrow().keySet().stream().map(path -> DynamicTest.dynamicTest(path, () -> {
        MockHttpServletResponse reply = send(mvc, "POST", path, "application/x-www-form-urlencoded", "a=b".getBytes(StandardCharsets.UTF_8));
        assertEquals(415, reply.getStatus(), reply.getContentAsString(StandardCharsets.UTF_8));
        Fixtures.same(json(reply).at("detail").asList().orElseThrow().get(0).at("loc"), Json.parse("[\"header\",\"content-type\"]"));
        assertEquals(415, send(mvc, "POST", path, null, new byte[0]).getStatus());
    }));
}

/** A route takes a POST, and says so of any other method. */
@TestFactory
Stream<DynamicTest> aRouteTakesAPostAlone() throws Exception {
    return described().at("paths").asObject().orElseThrow().keySet().stream().map(path -> DynamicTest.dynamicTest(path, () -> {
        for (String method : List.of("GET", "HEAD", "PUT", "DELETE", "PATCH", "OPTIONS")) {
            MockHttpServletResponse reply = send(mvc, method, path, "application/json", "{}".getBytes(StandardCharsets.UTF_8));
            assertEquals(405, reply.getStatus(), method);
            assertEquals("POST", reply.getHeader("Allow"), method);
        }
    }));
}

/** A body that is no JSON is refused: cut short, not UTF-8, and empty. */
@TestFactory
Stream<DynamicTest> aBodyThatIsNoJsonIsRefused() throws Exception {
    return described().at("paths").asObject().orElseThrow().keySet().stream().map(path -> DynamicTest.dynamicTest(path, () -> {
        for (byte[] body : List.of("{".getBytes(StandardCharsets.UTF_8), new byte[] {(byte) 0xff}, new byte[0])) {
            MockHttpServletResponse reply = send(mvc, "POST", path, "application/json", body);
            assertEquals(422, reply.getStatus(), reply.getContentAsString(StandardCharsets.UTF_8));
            assertEquals("application/json", reply.getContentType());
            assertFalse(json(reply).at("detail").asList().orElseThrow().get(0).at("msg").asText().orElseThrow().isBlank());
        }
    }));
}

/** A number with a huge exponent is refused unread. */
@TestFactory
Stream<DynamicTest> aNumberWithAHugeExponentIsRefused() throws Exception {
    return described().at("paths").asObject().orElseThrow().keySet().stream().map(path -> DynamicTest.dynamicTest(path, () -> {
        for (String body : List.of("[1e2000000]", "[1e20000]", "[1E-20000]")) {
            MockHttpServletResponse reply = send(mvc, "POST", path, "application/json", body.getBytes(StandardCharsets.UTF_8));
            assertEquals(422, reply.getStatus(), reply.getContentAsString(StandardCharsets.UTF_8));
            assertTrue(json(reply).at("detail").asList().orElseThrow().get(0).at("msg").asText().orElseThrow().contains("exponent"), body);
        }
    }));
}
"#

/-- `ApiTest.java`, after its package and imports: the application, held to its cases and to what it refuses. The
test compares, and decides nothing. -/
def apiTestClass (b : Binding) (nm : Named) (flows : List Flow) (a : Api) (hasCases : Bool) (cls : String) :
    Except String (List String) := do
  let helpers := lines ((apiTestHelpers.replace "@TEST@" cls).replace "@RESOURCE@" ("/" ++ openApiResource b))
  let cases := if hasCases then lines (apiCasesBody.replace "@FIXTURES@" s!"api/{b.package}.json") ++ [""] else []
  let body := lines (apiTestBody.replace "@FIXTURES@" s!"api/{b.package}.json")
  -- An input of another type, and one with a needed field left out, for each operation whose input is a record.
  let refusals := a.ops.flatMap (fun o => match o.fronted.start.inTy with
    | .record fs => [s!"new Refusal({javaString o.path}, \"[]\")"]
        ++ (if fs.toList.any (fun (_, t) => t.optOf?.isNone) then [s!"new Refusal({javaString o.path}, \"\{}\")"] else [])
    | _ => [])
  let refused := if refusals.isEmpty then [] else [[
    "/** A route's path, and a body that is JSON and isn't the flow's input. */", "record Refusal(String path, String body) {}"],
    ["/** An input of another type, and one with a field that is needed left out, are refused, and the reply says why. */", "@TestFactory",
     "Stream<DynamicTest> anInputThatIsNotTheFlowsIsRefused() {",
     "    return Stream.of("] ++ (refusals.zipIdx.map (fun (r, k) => s!"        {r}{if k + 1 == refusals.length then ")" else ","}")) ++ [
     "        .map(refusal -> DynamicTest.dynamicTest(refusal.path() + \" \" + refusal.body(), () -> {",
     "            MockHttpServletResponse reply = send(mvc, \"POST\", refusal.path(), \"application/json\", refusal.body().getBytes(StandardCharsets.UTF_8));",
     "            assertEquals(422, reply.getStatus(), reply.getContentAsString(StandardCharsets.UTF_8));",
     "            assertEquals(\"application/json\", reply.getContentType());",
     "            Json detail = json(reply).at(\"detail\").asList().orElseThrow().get(0);",
     "            assertEquals(\"value_error\", detail.at(\"type\").asText().orElseThrow());",
     "            Fixtures.same(detail.at(\"loc\"), Json.parse(\"[\\\"body\\\"]\"));",
     "            assertFalse(detail.at(\"msg\").asText().orElseThrow().isBlank());",
     "        }));", "}"]]
  let supplied := a.ops.filter (fun o => (flowNeeds flows o.fronted.flow).supplied)
  let names := apart (supplied.map (fun o => o.function ++ "WithoutABody"))
    (classMembers ++ ["send", "json", "described", "mvc", "cases", "refused", "Refusal"])
  let mut bare : List (List String) := []
  for (o, name) in supplied.zip names do
    let f := o.fronted.flow
    let wire ← wireFor nm o.fronted.start.inTy
    bare := bare ++ [[
      s!"/** Where a run of {docText f.name} reaches a node with no body, the reply is 501 and names the node as the library does. A run",
      "that reaches none is skipped: its bodies are written. */", "@TestFactory",
      s!"Stream<DynamicTest> {name}() " ++ "{",
      s!"    return Fixtures.tests({javaString s!"{f.name}/run.json"}, (file, fixture) -> " ++ "{",
      "        String said = null;",
      "        try {",
      s!"            {b.package}.{flowClass nm f}.run({wire}.read(fixture.at(\"in\")));",
      "        } catch (UnsupportedOperationException none) {",
      "            said = none.getMessage();",
      "        } catch (RuntimeException other) {",
      "            said = null;",
      "        }",
      "        Assumptions.assumeTrue(said != null && said.endsWith(\" has no body yet\"), \"every node this run reaches has a body\");",
      s!"        MockHttpServletResponse reply = send(mvc, \"POST\", {javaString o.path}, \"application/json\", fixture.at(\"in\").text().getBytes(StandardCharsets.UTF_8));",
      "        assertEquals(501, reply.getStatus(), reply.getContentAsString(StandardCharsets.UTF_8));",
      "        Json detail = json(reply).at(\"detail\").asList().orElseThrow().get(0);",
      "        assertEquals(\"not_implemented\", detail.at(\"type\").asText().orElseThrow());",
      "        assertEquals(said, detail.at(\"msg\").asText().orElseThrow());",
      "    });", "}"]]
  pure ([s!"/** The API of {b.package}, started as a Spring Boot application, and held to what Lean's evaluator gives for each flow it fronts. */"]
    ++ bootTest [s!"{b.package}.api.app.Application.class"] []
    ++ [s!"class {cls} " ++ "{", "    @Autowired", "    MockMvc mvc;", ""] ++ indent helpers ++ [""] ++ indent (cases ++ body)
    ++ ((refused ++ bare).flatMap (fun block => [""] ++ indent block)) ++ ["}"])

/-- What a test of the API imports beside JUnit's and the runtime's. -/
def apiTestImports (text : List String) : List String :=
  let words := wordsIn ("\n".intercalate text)
  let when := fun (word : String) (names : List String) => if words.contains word then names else []
  ["org.springframework.beans.factory.annotation.Autowired", "org.springframework.boot.test.autoconfigure.web.servlet.AutoConfigureMockMvc",
   "org.springframework.boot.test.context.SpringBootTest", "org.springframework.test.web.servlet.MockMvc"]
    ++ when "MockHttpServletResponse" ["org.springframework.mock.web.MockHttpServletResponse"]
    ++ when "MockHttpServletRequestBuilder" ["org.springframework.test.web.servlet.request.MockHttpServletRequestBuilder"]
    ++ when "MockMvcRequestBuilders" ["org.springframework.test.web.servlet.request.MockMvcRequestBuilders"]
    ++ when "HttpMethod" ["org.springframework.http.HttpMethod"]
    ++ when "URI" ["java.net.URI"] ++ when "InputStream" ["java.io.InputStream"]
    ++ when "StandardCharsets" ["java.nio.charset.StandardCharsets"]
    ++ when "assertArrayEquals" ["static org.junit.jupiter.api.Assertions.assertArrayEquals"]
    ++ when "TestConfiguration" ["org.springframework.boot.test.context.TestConfiguration"]
    ++ when "Bean" ["org.springframework.context.annotation.Bean"]
    ++ when "AtomicReference" ["java.util.concurrent.atomic.AtomicReference"]
    ++ when "Proxy" ["java.lang.reflect.Proxy", "java.lang.reflect.InvocationTargetException"]
    ++ when "Supplier" ["java.util.function.Supplier"]

/-- `ApiRunnerTest.java`: an application's own bean takes the place of what the package offers, and a property a
deployment sets is followed. -/
def apiRunnerTestClass (b : Binding) (a : Api) (names : ApiNames) (cls : String) : List String :=
  let helpers := lines ((apiTestHelpers.replace "@TEST@" cls).replace "@RESOURCE@" ("/" ++ openApiResource b))
  let first := (a.ops.zip names.runners).head?
  let replaced := match first with
    | none => []
    | some (o, runner) =>
      let f := o.fronted.flow
      let send := [
        s!"    List<Json> runs = Fixtures.file({javaString s!"{f.name}/run.json"}).at(\"cases\").asList().orElseThrow();",
        "    Assumptions.assumeFalse(runs.isEmpty(), \"the flow has no run to send\");",
        s!"    MockHttpServletResponse reply = send(mvc, \"POST\", {javaString o.path}, \"application/json\", runs.get(0).at(\"in\").text().getBytes(StandardCharsets.UTF_8));"]
      [["/** What the application's runner does at its next call. */",
        s!"static final AtomicReference<Supplier<Rest>> NEXT = new AtomicReference<>(() -> new Rest.Waiting({javaString f.name}, \"elsewhere\"));"],
       ["/** What the application offers in the package's place. */", "@TestConfiguration(proxyBeanMethods = false)", "static class Beans {",
        s!"    /** Runs nothing of the flow, and does what the test says next. */", "    @Bean",
        s!"    {b.package}.api.{runner} runner() " ++ "{",
        s!"        return input -> NEXT.get().get();", "    }", "}"],
       [s!"/** The application's own bean of {runner} runs {docText f.name}, and the package's doesn't. */", "@Test",
        "void anApplicationsOwnRunnerTakesThePackagesPlace() throws Exception {",
        s!"    NEXT.set(() -> new Rest.Waiting({javaString f.name}, \"elsewhere\"));"] ++ send ++ [
        "    assertEquals(202, reply.getStatus(), reply.getContentAsString(StandardCharsets.UTF_8));",
        "    Fixtures.same(json(reply), Json.parse(\"{\\\"waiting\\\":\\\"elsewhere\\\"}\"));", "}"],
       ["/** A run that reaches a node with no body is 501, and the reply names the node. */", "@Test",
        "void aNodeWithNoBodyIsNotImplementedAndIsNamed() throws Exception {",
        "    NEXT.set(() -> {",
        s!"        throw new UnsupportedOperationException({javaString s!"elsewhere of {f.name} has no body yet"});",
        "    });"] ++ send ++ [
        "    assertEquals(501, reply.getStatus(), reply.getContentAsString(StandardCharsets.UTF_8));",
        "    assertEquals(\"application/json\", reply.getContentType());",
        s!"    Fixtures.same(json(reply), Json.parse({javaString ("{\"detail\":[{\"type\":\"not_implemented\",\"loc\":[],\"msg\":" ++ (Json.str s!"elsewhere of {f.name} has no body yet").compress ++ "}]}")}));",
        "}"],
       ["/** A run that breaks a node's contract is 422, and the reply says which node. */", "@Test",
        "void aBrokenContractIsUnprocessable() throws Exception {",
        "    NEXT.set(() -> {",
        s!"        throw new ContractBroken({javaString f.name}, \"elsewhere\", \"given\", \"answered\");",
        "    });"] ++ send ++ [
        "    assertEquals(422, reply.getStatus(), reply.getContentAsString(StandardCharsets.UTF_8));",
        "    Json detail = json(reply).at(\"detail\").asList().orElseThrow().get(0);",
        "    assertEquals(\"value_error\", detail.at(\"type\").asText().orElseThrow());",
        s!"    assertTrue(detail.at(\"msg\").asText().orElseThrow().startsWith({javaString s!"{f.name}, node elsewhere: "}));",
        "}"]]
  let blocks := replaced ++ [
    [s!"/** With `{apiPrefix b}.openapi` false, the description isn't served. */", "@Test",
     "void theDescriptionIsNotServedWhenADeploymentSaysSo() throws Exception {",
     "    assertEquals(404, send(mvc, \"GET\", \"/openapi.json\", null, new byte[0]).getStatus());", "}"]]
  [s!"/** The API of {b.package} in an application that offers a bean of its own, and sets a property. */"]
    ++ bootTest ([s!"{b.package}.api.app.Application.class"] ++ (if first.isSome then [s!"{cls}.Beans.class"] else [])) [s!"{apiPrefix b}.openapi=false"]
    ++ [s!"class {cls} " ++ "{", "    @Autowired", "    MockMvc mvc;", ""] ++ indent helpers
    ++ (blocks.flatMap (fun block => [""] ++ indent block)) ++ ["}"]

/-- What `ApiPropertiesTest.java` holds whatever its operations are. -/
def apiPropertiesTestBody : String := r#"
/** Each route is under the base path, and no longer where it was. */
@TestFactory
Stream<DynamicTest> eachRouteIsUnderTheBasePath() throws Exception {
    return described().at("paths").asObject().orElseThrow().keySet().stream().map(path -> DynamicTest.dynamicTest(path, () -> {
        byte[] body = "a=b".getBytes(StandardCharsets.UTF_8);
        assertEquals(415, send(mvc, "POST", "/moved/here" + path, "application/x-www-form-urlencoded", body).getStatus());
        assertEquals(404, send(mvc, "POST", path, "application/x-www-form-urlencoded", body).getStatus());
    }));
}

/** The description is under the base path too, and says where the routes are. Nothing else of it changes. */
@Test
void theDescriptionSaysWhereTheRoutesAre() throws Exception {
    assertEquals(404, send(mvc, "GET", "/openapi.json", null, new byte[0]).getStatus());
    MockHttpServletResponse reply = send(mvc, "GET", "/moved/here/openapi.json", null, new byte[0]);
    assertEquals(200, reply.getStatus());
    Map<String, Json> served = new LinkedHashMap<>(json(reply).asObject().orElseThrow());
    Fixtures.same(served.remove("servers"), Json.parse("[{\"url\":\"/moved/here\"}]"));
    Fixtures.same(Json.object(served), described());
}

/** Under an application's context path, the routes are after it and the base path, and the description says so. */
@Test
void theContextPathComesBeforeTheBasePath() throws Exception {
    MockHttpServletResponse reply = mvc.perform(MockMvcRequestBuilders.get(URI.create("/ctx/moved/here/openapi.json")).contextPath("/ctx"))
        .andReturn().getResponse();
    assertEquals(200, reply.getStatus());
    Fixtures.same(json(reply).at("servers"), Json.parse("[{\"url\":\"/ctx/moved/here\"}]"));
}
"#

/-- `ApiPropertiesTest.java`: the base path a deployment sets, in the test's own properties. -/
def apiPropertiesTestClass (b : Binding) (cls : String) : List String :=
  let helpers := lines ((apiTestHelpers.replace "@TEST@" cls).replace "@RESOURCE@" ("/" ++ openApiResource b))
  let body := lines apiPropertiesTestBody
  [s!"/** The API of {b.package} in a deployment that sets `{apiPrefix b}.base-path`. */"]
    ++ bootTest [s!"{b.package}.api.app.Application.class"] [s!"{apiPrefix b}.base-path=/moved/here"]
    ++ [s!"class {cls} " ++ "{", "    @Autowired", "    MockMvc mvc;", ""] ++ indent helpers ++ [""] ++ indent body ++ ["}"]

/-- `ApiTogetherTest.java`: the package beside another flow package in one application. The other is stood for by the
bean every package's auto-configuration has. -/
def apiTogetherTestClass (b : Binding) (cls : String) : List String :=
  let pre := apiPrefix b
  let other := if b.package == "flows.other" then "flows.another" else "flows.other"
  let theirs := "flows." ++ ((other.splitOn ".").getLast?.getD other)
  [s!"/** The API of {b.package} beside another flow package in one application. Each serves `openapi.json` under its own base path. */",
   s!"class {cls} " ++ "{",
   s!"    /** Stands for the package {other}: the bean every flow package's auto-configuration has. */",
   "    @Configuration(proxyBeanMethods = false)", "    static class Other {",
   s!"        @Bean(name = {javaString s!"{other}.api.paths"})", "        Object paths() {", "            return new Object();", "        }", "    }",
   "",
   "    /** Starts the application with both packages, and with what a deployment sets. */",
   "    static ConfigurableApplicationContext start(String... set) {",
   "        List<String> args = new ArrayList<>(List.of(\"--server.port=0\", \"--spring.main.banner-mode=off\", \"--logging.level.root=OFF\"));",
   "        args.addAll(List.of(set));",
   s!"        return new SpringApplication({b.package}.api.app.Application.class, Other.class).run(args.toArray(new String[0]));",
   "    }",
   "",
   "    /** Two packages at one base path would both serve `openapi.json`. The application stops, and one sentence names the properties to set. */",
   "    @Test",
   "    void twoPackagesThatWouldServeOneDescriptionStopTheApplication() {",
   "        RuntimeException stopped = assertThrows(RuntimeException.class, () -> start().close());",
   "        StringBuilder said = new StringBuilder();",
   "        for (Throwable cause = stopped; cause != null; cause = cause.getCause()) {",
   "            said.append(cause.getMessage()).append('\\n');",
   "        }",
   s!"        assertTrue(said.toString().contains({javaString s!"{b.package} and {other} would both serve /openapi.json: set {pre}.base-path or {theirs}.base-path so that they differ, or set {pre}.openapi or {theirs}.openapi to false"}), said.toString());",
   "    }",
   "",
   "    /** A base path of its own for either, or no description from either, lets both start. */",
   "    @Test",
   "    void aBasePathOfItsOwnOrNoDescriptionLetsBothStart() {",
   s!"        for (String set : List.of({", ".intercalate ([s!"--{theirs}.base-path=/other", s!"--{pre}.base-path=/mine", s!"--{theirs}.openapi=false", s!"--{pre}.openapi=false"].map javaString)})) " ++ "{",
   "            start(set).close();",
   "        }",
   "    }", "}"]

def apiTogetherTestImports : List String :=
  ["org.junit.jupiter.api.Test", "org.springframework.boot.SpringApplication", "org.springframework.context.ConfigurableApplicationContext",
   "org.springframework.context.annotation.Bean", "org.springframework.context.annotation.Configuration"]

/-- What every route does, held with an operation of the test's own: a test class of the package's `api`, held as its
source. -/
def servingTestSource : String := include_str "tests/api/ServingTest.java"

/-- The operations whose flow needs something supplied: an answer for a node, or for a provided interface. -/
def suppliedOps (flows : List Flow) (a : Api) : List ApiOp :=
  a.ops.filter (fun o => (flowNeeds flows o.fronted.flow).supplied || (flowNeeds flows o.fronted.flow).provided)

/-- `ApiSuppliedTest.java`: an application gives what a flow needs as beans, and each run of the flow's fixtures then
rests through the API as Lean's evaluator says it does. `given` is the method of `Given` for each flow. -/
def apiSuppliedTestClass (b : Binding) (nm : Named) (flows : List Flow) (a : Api) (givens : List (String × String)) (cls : String) :
    List String :=
  let helpers := lines ((apiTestHelpers.replace "@TEST@" cls).replace "@RESOURCE@" ("/" ++ openApiResource b))
  let ops := suppliedOps flows a
  let anyProvided := ops.any (fun o => (flowNeeds flows o.fronted.flow).provided)
  let supplied := ops.filter (fun o => (flowNeeds flows o.fronted.flow).supplied)
  let beanNames := apart (supplied.map (fun o => o.function ++ "Supplied")) ["provided", "standing"]
  let beans := (supplied.zip beanNames).map (fun (o, name) =>
      let f := o.fronted.flow
      let type := s!"{b.package}.{flowClass nm f}.Supplied"
      ["", s!"/** Answers each effect and relation node of {docText f.name} as the running case's fixture does. */", "@Bean",
       s!"{type} {name}() " ++ "{", s!"    return standing({type}.class, () -> Given.{(givens.lookup f.name).getD "given"}(ANSWERS.get()));", "}"])
    ++ (if anyProvided then [["", "/** Answers each provided interface as the running case's fixture does. */", "@Bean",
       s!"{b.package}.Provided provided() " ++ "{", s!"    return standing({b.package}.Provided.class, () -> Given.provided(PROVIDED.get()));", "}"]] else [])
  let names := apart (ops.map (·.function)) (classMembers ++ ["send", "json", "described", "standing", "mvc", "Beans"])
  let tests := (ops.zip names).map (fun (o, name) =>
    let f := o.fronted.flow
    [s!"/** Each run of {docText f.name}, sent to its route, rests as Lean's evaluator says, with the answers its fixture carries. */", "@TestFactory",
     s!"Stream<DynamicTest> {name}() " ++ "{",
     s!"    return Fixtures.tests({javaString s!"{f.name}/run.json"}, (file, fixture) -> " ++ "{",
     "        ANSWERS.set(fixture.get(\"answers\").orElse(Json.object(Map.of())));",
     "        PROVIDED.set(fixture.get(\"provided\").orElse(file.get(\"provided\").orElse(Json.object(Map.of()))));",
     s!"        MockHttpServletResponse reply = send(mvc, \"POST\", {javaString o.path}, \"application/json\", fixture.at(\"in\").text().getBytes(StandardCharsets.UTF_8));",
     "        if (fixture.get(\"broken\").isPresent()) {",
     "            assertEquals(422, reply.getStatus(), reply.getContentAsString(StandardCharsets.UTF_8));",
     "        } else if (reply.getStatus() == 204) {",
     "            assertEquals(0, reply.getContentAsByteArray().length);",
     "        } else {",
     "            Fixtures.same(json(reply), fixture.at(\"rest\"));",
     "        }", "    });", "}"])
  let blocks : List (List String) := [
    ["/** The answers of the case that is running: for the nodes, and for the provided interfaces. */",
     "static final AtomicReference<Json> ANSWERS = new AtomicReference<>(Json.object(Map.of()));",
     "static final AtomicReference<Json> PROVIDED = new AtomicReference<>(Json.object(Map.of()));"],
    ["/** What the application supplies: a bean for each thing a flow needs. */", "@TestConfiguration(proxyBeanMethods = false)", "static class Beans {",
     "    /** One object that stands for whatever `now` gives at each call, so that one bean serves every case. */",
     "    static <T> T standing(Class<T> type, Supplier<T> now) {",
     "        return type.cast(Proxy.newProxyInstance(type.getClassLoader(), new Class<?>[] {type}, (self, method, arguments) -> {",
     "            try {", "                return method.invoke(now.get(), arguments);",
     "            } catch (InvocationTargetException thrown) {", "                throw thrown.getCause();", "            }",
     "        }));", "    }"] ++ indent beans.flatten ++ ["}"]] ++ tests
  [s!"/** The API of {b.package} in an application that supplies what its flows need, as beans. */"]
    ++ bootTest [s!"{b.package}.api.app.Application.class", s!"{cls}.Beans.class"] []
    ++ [s!"class {cls} " ++ "{", "    @Autowired", "    MockMvc mvc;", ""] ++ indent helpers
    ++ (blocks.flatMap (fun block => [""] ++ indent block)) ++ ["}"]

end Emit.Java
