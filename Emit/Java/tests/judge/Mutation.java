package flows.demo.judge;

import com.sun.source.tree.AnnotationTree;
import com.sun.source.tree.BinaryTree;
import com.sun.source.tree.CompilationUnitTree;
import com.sun.source.tree.ConditionalExpressionTree;
import com.sun.source.tree.DoWhileLoopTree;
import com.sun.source.tree.ExpressionTree;
import com.sun.source.tree.ForLoopTree;
import com.sun.source.tree.IfTree;
import com.sun.source.tree.LiteralTree;
import com.sun.source.tree.ParenthesizedTree;
import com.sun.source.tree.ReturnTree;
import com.sun.source.tree.Tree;
import com.sun.source.tree.WhileLoopTree;
import com.sun.source.util.JavacTask;
import com.sun.source.util.SourcePositions;
import com.sun.source.util.TreeScanner;
import com.sun.source.util.Trees;
import flows.demo.runtime.Json;
import java.io.File;
import java.io.IOException;
import java.io.StringWriter;
import java.net.URISyntaxException;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.concurrent.TimeUnit;
import java.util.stream.Stream;
import javax.tools.JavaCompiler;
import javax.tools.JavaFileObject;
import javax.tools.StandardJavaFileManager;
import javax.tools.ToolProvider;

/**
 * Breaks each judged body in small ways, one at a time, and runs the examples on each.
 *
 * <p>A break that every example still passes is a survivor: the examples don't tell that body from the right one.
 * A body is read with the JDK's own compiler, and each break of it is written and compiled in a folder of its own,
 * outside the package, so nothing here is changed. Only the judged bodies' files are broken. A break that doesn't
 * compile, or whose examples don't finish, is counted and hasn't survived.
 */
public final class Mutation {
    private Mutation() {}

    /** How long the examples may take on one break. */
    static final int SECONDS = 30;

    /** One break of a body: its line, what was changed, and the broken source. */
    record Break(long line, String change, String source) {}

    /** A place in a source to write other text: from, to, the text, and what the change is called. */
    private record Edit(long from, long to, String text, String change) {}

    private static final Map<Tree.Kind, String> SIGN = signs();
    /** What each sign is changed to. */
    private static final Map<Tree.Kind, Tree.Kind> OTHER = others();

    private static Map<Tree.Kind, String> signs() {
        Map<Tree.Kind, String> signs = new LinkedHashMap<>();
        signs.put(Tree.Kind.EQUAL_TO, "==");
        signs.put(Tree.Kind.NOT_EQUAL_TO, "!=");
        signs.put(Tree.Kind.LESS_THAN, "<");
        signs.put(Tree.Kind.GREATER_THAN_EQUAL, ">=");
        signs.put(Tree.Kind.GREATER_THAN, ">");
        signs.put(Tree.Kind.LESS_THAN_EQUAL, "<=");
        signs.put(Tree.Kind.CONDITIONAL_AND, "&&");
        signs.put(Tree.Kind.CONDITIONAL_OR, "||");
        signs.put(Tree.Kind.PLUS, "+");
        signs.put(Tree.Kind.MINUS, "-");
        signs.put(Tree.Kind.MULTIPLY, "*");
        signs.put(Tree.Kind.DIVIDE, "/");
        signs.put(Tree.Kind.REMAINDER, "%");
        return signs;
    }

    private static Map<Tree.Kind, Tree.Kind> others() {
        Map<Tree.Kind, Tree.Kind> others = new LinkedHashMap<>();
        others.put(Tree.Kind.EQUAL_TO, Tree.Kind.NOT_EQUAL_TO);
        others.put(Tree.Kind.NOT_EQUAL_TO, Tree.Kind.EQUAL_TO);
        others.put(Tree.Kind.LESS_THAN, Tree.Kind.GREATER_THAN_EQUAL);
        others.put(Tree.Kind.GREATER_THAN_EQUAL, Tree.Kind.LESS_THAN);
        others.put(Tree.Kind.GREATER_THAN, Tree.Kind.LESS_THAN_EQUAL);
        others.put(Tree.Kind.LESS_THAN_EQUAL, Tree.Kind.GREATER_THAN);
        others.put(Tree.Kind.CONDITIONAL_AND, Tree.Kind.CONDITIONAL_OR);
        others.put(Tree.Kind.CONDITIONAL_OR, Tree.Kind.CONDITIONAL_AND);
        others.put(Tree.Kind.PLUS, Tree.Kind.MINUS);
        others.put(Tree.Kind.MINUS, Tree.Kind.PLUS);
        others.put(Tree.Kind.MULTIPLY, Tree.Kind.PLUS);
        others.put(Tree.Kind.DIVIDE, Tree.Kind.MULTIPLY);
        others.put(Tree.Kind.REMAINDER, Tree.Kind.DIVIDE);
        return others;
    }

    /** Each break of a body's source, in order of line. No two are the same source, and none is the source itself. */
    static List<Break> breaks(String name, String source) {
        JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();
        if (compiler == null) {
            throw new IllegalStateException("this Java has no compiler: run it with a JDK");
        }
        List<Edit> edits = new ArrayList<>();
        CompilationUnitTree unit;
        try (StandardJavaFileManager manager = compiler.getStandardFileManager(null, null, StandardCharsets.UTF_8)) {
            JavaFileObject file = new Source(name, source);
            JavacTask task = (JavacTask) compiler.getTask(new StringWriter(), manager, problem -> { }, List.of("-proc:none"), null, List.of(file));
            unit = task.parse().iterator().next();
            SourcePositions places = Trees.instance(task).getSourcePositions();
            CompilationUnitTree whole = unit;
            new TreeScanner<Void, Void>() {
                long from(Tree tree) {
                    return places.getStartPosition(whole, tree);
                }

                long to(Tree tree) {
                    return places.getEndPosition(whole, tree);
                }

                /** An annotation's values are no part of what a body does. */
                @Override
                public Void visitAnnotation(AnnotationTree tree, Void none) {
                    return null;
                }

                @Override
                public Void visitBinary(BinaryTree tree, Void none) {
                    Tree.Kind other = OTHER.get(tree.getKind());
                    long from = to(tree.getLeftOperand());
                    long to = from(tree.getRightOperand());
                    if (other != null && from >= 0 && to >= from) {
                        String sign = SIGN.get(tree.getKind());
                        int at = signAt(source, (int) from, (int) to, sign);
                        if (at >= 0) {
                            edits.add(new Edit(at, at + sign.length(), SIGN.get(other), sign + " to " + SIGN.get(other)));
                        }
                    }
                    return super.visitBinary(tree, none);
                }

                @Override
                public Void visitLiteral(LiteralTree tree, Void none) {
                    long from = from(tree);
                    long to = to(tree);
                    if (from >= 0 && to > from) {
                        String text = source.substring((int) from, (int) to);
                        Object value = tree.getValue();
                        if (value instanceof Boolean flag) {
                            edits.add(new Edit(from, to, String.valueOf(!flag), flag + " to " + !flag));
                        } else if (value instanceof Integer || value instanceof Long) {
                            edits.add(new Edit(from, to, "(" + text + " + 1)", text + " to " + text + " + 1"));
                        } else if (value instanceof String word) {
                            String other = word.isEmpty() ? "\"x\"" : "\"\"";
                            String shown = text.length() > 60 ? text.substring(0, 60) : text;
                            edits.add(new Edit(from, to, other, shown.replace('\n', ' ') + " to " + other));
                        }
                    }
                    return null;
                }

                private void opposite(ExpressionTree condition) {
                    ExpressionTree inner = condition instanceof ParenthesizedTree held ? held.getExpression() : condition;
                    long from = from(inner);
                    long to = to(inner);
                    if (from >= 0 && to > from) {
                        edits.add(new Edit(from, to, "!(" + source.substring((int) from, (int) to) + ")", "the condition to its opposite"));
                    }
                }

                @Override
                public Void visitIf(IfTree tree, Void none) {
                    opposite(tree.getCondition());
                    return super.visitIf(tree, none);
                }

                @Override
                public Void visitWhileLoop(WhileLoopTree tree, Void none) {
                    opposite(tree.getCondition());
                    return super.visitWhileLoop(tree, none);
                }

                @Override
                public Void visitDoWhileLoop(DoWhileLoopTree tree, Void none) {
                    opposite(tree.getCondition());
                    return super.visitDoWhileLoop(tree, none);
                }

                @Override
                public Void visitForLoop(ForLoopTree tree, Void none) {
                    if (tree.getCondition() != null) {
                        opposite(tree.getCondition());
                    }
                    return super.visitForLoop(tree, none);
                }

                @Override
                public Void visitConditionalExpression(ConditionalExpressionTree tree, Void none) {
                    opposite(tree.getCondition());
                    return super.visitConditionalExpression(tree, none);
                }

                @Override
                public Void visitReturn(ReturnTree tree, Void none) {
                    ExpressionTree value = tree.getExpression();
                    if (value != null && value.getKind() != Tree.Kind.NULL_LITERAL) {
                        long from = from(value);
                        long to = to(value);
                        if (from >= 0 && to > from) {
                            edits.add(new Edit(from, to, "null", "the return to null"));
                        }
                    }
                    return super.visitReturn(tree, none);
                }
            }.scan(unit, null);
        } catch (IOException unread) {
            throw new IllegalStateException(unread);
        }
        List<Break> out = new ArrayList<>();
        Set<String> seen = new LinkedHashSet<>();
        seen.add(source);
        for (Edit edit : edits) {
            String broken = source.substring(0, (int) edit.from()) + edit.text() + source.substring((int) edit.to());
            if (seen.add(broken)) {
                out.add(new Break(unit.getLineMap().getLineNumber(edit.from()), edit.change(), broken));
            }
        }
        out.sort(Comparator.comparingLong(Break::line));
        return out;
    }

    /** Where a sign is between two operands, past any comment, or -1. */
    static int signAt(String source, int from, int to, String sign) {
        int at = from;
        while (at < to) {
            if (source.startsWith("/*", at)) {
                int end = source.indexOf("*/", at + 2);
                at = end < 0 ? to : end + 2;
            } else if (source.startsWith("//", at)) {
                int end = source.indexOf('\n', at);
                at = end < 0 ? to : end + 1;
            } else if (source.startsWith(sign, at)) {
                return at + sign.length() <= to ? at : -1;
            } else {
                at++;
            }
        }
        return -1;
    }

    /** A source held in memory, under a file's name. */
    private static final class Source extends javax.tools.SimpleJavaFileObject {
        private final String text;

        Source(String name, String text) {
            super(Path.of(name).toUri(), Kind.SOURCE);
            this.text = text;
        }

        @Override
        public CharSequence getCharContent(boolean ignoreEncodingErrors) {
            return text;
        }
    }

    /** The class path this was started with: the one it was loaded from, where what started it made one of its own. */
    static String classPath(Class<?> from) {
        List<String> entries = new ArrayList<>();
        for (ClassLoader loader = from.getClassLoader(); loader != null; loader = loader.getParent()) {
            if (loader instanceof URLClassLoader urls) {
                for (URL url : urls.getURLs()) {
                    try {
                        entries.add(Path.of(url.toURI()).toString());
                    } catch (URISyntaxException | IllegalArgumentException other) {
                        // not a file, so nothing a compiler reads
                    }
                }
                break;
            }
        }
        return entries.isEmpty() ? System.getProperty("java.class.path") : String.join(File.pathSeparator, entries);
    }

    /** Compiles one source into a folder. Whether it compiled. */
    static boolean compile(Path source, Path into, String classPath) throws IOException {
        JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();
        try (StandardJavaFileManager manager = compiler.getStandardFileManager(null, null, StandardCharsets.UTF_8)) {
            List<String> options = List.of("-d", into.toString(), "-cp", classPath, "-proc:none", "-nowarn", "-implicit:none");
            Boolean done = compiler.getTask(new StringWriter(), manager, problem -> { }, options, null, manager.getJavaFileObjects(source)).call();
            return Boolean.TRUE.equals(done);
        }
    }

    /** What the examples give with the classes of a folder before the package's own, or nothing when they don't
    finish or print no result. */
    static Optional<Json> examples(Class<?> main, Path first, String classPath, Path work) throws IOException {
        String java = Path.of(System.getProperty("java.home"), "bin", "java").toString();
        Path out = Files.createTempFile(work, "examples", ".out");
        Process process = new ProcessBuilder(java, "-cp", first + File.pathSeparator + classPath, main.getName(), "examples")
            .redirectOutput(out.toFile()).redirectError(ProcessBuilder.Redirect.DISCARD).redirectInput(ProcessBuilder.Redirect.from(new File("/dev/null")))
            .start();
        try {
            if (!process.waitFor(SECONDS, TimeUnit.SECONDS)) {
                process.destroyForcibly().waitFor();
                return Optional.empty();
            }
        } catch (InterruptedException stopped) {
            process.destroyForcibly();
            Thread.currentThread().interrupt();
            return Optional.empty();
        }
        List<String> lines = Files.readAllLines(out, StandardCharsets.UTF_8).stream().filter(line -> !line.isBlank()).toList();
        Files.delete(out);
        return lines.isEmpty() ? Optional.empty() : Json.tryParse(lines.get(lines.size() - 1));
    }

    private static boolean allPass(Optional<Json> found, Json whole) {
        return found.isPresent() && found.get().asObject().isPresent()
            && found.get().get("failed").flatMap(Json::asList).map(List::isEmpty).orElse(false)
            && found.get().get("of").map(of -> of.text().equals(whole.at("of").text())).orElse(false);
    }

    private static void clear(Path folder) throws IOException {
        if (Files.exists(folder)) {
            try (Stream<Path> files = Files.walk(folder)) {
                for (Path file : files.sorted(Comparator.reverseOrder()).toList()) {
                    Files.delete(file);
                }
            }
        }
    }

    /** Breaks each body's file in turn, and gives the line a judge reads, or nothing when the examples don't all pass
    on the bodies as they are. `main` is the class that runs the examples, and `root` the package's folder. */
    static Optional<String> run(List<Examples.Judged> bodies, Class<?> main, Path root) throws IOException {
        String classPath = classPath(main);
        Path work = Files.createTempDirectory("flow-mutation-");
        try {
            Path classes = Files.createDirectories(work.resolve("classes"));
            Optional<Json> whole = examples(main, classes, classPath, work);
            if (whole.isEmpty() || !allPass(whole, whole.get()) || whole.get().at("of").text().equals("0")) {
                return Optional.empty();
            }
            int count = 0;
            List<Json> survivors = new ArrayList<>();
            for (String file : bodies.stream().map(Examples.Judged::file).distinct().toList()) {
                String name = Path.of(file).getFileName().toString();
                String source = Files.readString(root.resolve(file), StandardCharsets.UTF_8);
                for (Break broken : breaks(name, source)) {
                    count++;
                    clear(classes);
                    Files.createDirectories(classes);
                    Path written = Files.createDirectories(work.resolve("source")).resolve(name);
                    Files.writeString(written, broken.source(), StandardCharsets.UTF_8);
                    if (compile(written, classes, classPath) && allPass(examples(main, classes, classPath, work), whole.get())) {
                        Map<String, Json> survivor = new LinkedHashMap<>();
                        survivor.put("file", Json.of(file));
                        survivor.put("line", Json.of(broken.line()));
                        survivor.put("change", Json.of(broken.change()));
                        survivors.add(Json.object(survivor));
                    }
                }
            }
            Map<String, Json> result = new LinkedHashMap<>();
            result.put("breaks", Json.of(count));
            result.put("survivors", Json.array(survivors));
            return Optional.of(Json.object(result).text());
        } finally {
            clear(work);
        }
    }

    /** Breaks the bodies, and prints the result as the last line of standard output. It ends the process: with 0
    whether or not a break survived, and with 2 when the examples don't all pass on the bodies as they are. */
    public static void report(List<Examples.Judged> bodies, Class<?> main) {
        Optional<String> line;
        try {
            line = run(bodies, main, Path.of(System.getProperty("user.dir")));
        } catch (IOException | RuntimeException failed) {
            System.err.println("the bodies could not be broken: " + failed);
            Examples.end(null, 3);
            return;
        }
        if (line.isEmpty()) {
            System.err.println("the examples don't all pass as the body is, so there is nothing to break");
            Examples.end(null, 2);
            return;
        }
        Examples.end(line.get(), 0);
    }
}
