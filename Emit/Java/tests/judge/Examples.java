package flows.demo.judge;

import flows.demo.runtime.Json;
import java.io.IOException;
import java.io.InputStream;
import java.io.UncheckedIOException;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.function.BiPredicate;
import java.util.function.Function;

/**
 * Runs each judged body on its examples: for this input, exactly this output.
 *
 * <p>An output is compared as the codec writes it: two are the same when their JSON is the same text. A body that
 * gives no answer gives {@code null}. A body that throws, or that isn't written, fails its example, and the rest
 * still run. What a hidden example asks for is never printed.
 *
 * <p>Then, when every example passes, each body runs on the inputs of its node's own fixtures, and what it gives is
 * held to the node's types and its ensures. A body that isn't written for one of them fails here, where the generated
 * tests skip it.
 */
public final class Examples {
    private Examples() {}

    /** A judged body: its flow and node, its file in the package, and the body from the JSON of an input to the JSON
    of its output, {@code null} where it gives no answer. {@code keeps} is whether an output, for an input, keeps the node's
    ensures. */
    public record Judged(String flow, String node, String file, Function<Json, Json> body, BiPredicate<Json, Json> keeps) {}

    /** What the examples found: how many passed, each that failed as {@code <flow>/<node>/<name>}, each input of the
    fixtures on which a body doesn't keep its contract, and what to tell a reader of each failure. */
    public record Result(int passed, List<String> failed, List<String> contract, List<String> notes) {
        boolean good() {
            return failed.isEmpty() && contract.isEmpty();
        }

        /** The line a judge reads. */
        public String line() {
            Map<String, Json> j = new LinkedHashMap<>();
            j.put("passed", Json.of(passed));
            j.put("of", Json.of(passed + failed.size()));
            j.put("failed", Json.array(failed.stream().map(Json::of).toList()));
            j.put("contract", Json.array(contract.stream().map(Json::of).toList()));
            j.put("notes", Json.array(notes.stream().map(Json::of).toList()));
            return Json.object(j).text();
        }
    }

    /** The bodies to judge: with {@code FLOW_JUDGE_ONLY}, a judged node as {@code <flow>/<node>}, that one alone. A name
    that is none of them ends the process with 2. */
    public static List<Judged> only(List<Judged> bodies) {
        String only = System.getenv("FLOW_JUDGE_ONLY");
        List<Judged> found = only(bodies, only);
        if (found.isEmpty()) {
            end(Json.object(Map.of("error", Json.of(only + " is no node of this package that has examples"))).text(), 2);
        }
        return found;
    }

    static List<Judged> only(List<Judged> bodies, String only) {
        return only == null || only.isEmpty() ? bodies
            : bodies.stream().filter(judged -> (judged.flow() + "/" + judged.node()).equals(only)).toList();
    }

    /** A node's examples, as the package holds them among its fixtures. */
    static List<Json> examplesOf(String flow, String node) {
        return fixture("/fixtures/examples/" + flow + "/" + node + ".json", "examples");
    }

    /** The inputs the generated tests give a node's body. */
    static List<Json> casesOf(String flow, String node) {
        return fixture("/fixtures/" + flow + "/nodes/" + node + ".json", "cases");
    }

    private static List<Json> fixture(String path, String part) {
        try (InputStream in = Examples.class.getResourceAsStream(path)) {
            if (in == null) {
                throw new IllegalStateException("the package has no " + path);
            }
            return Json.parse(new String(in.readAllBytes(), StandardCharsets.UTF_8)).at(part).asList().orElseThrow();
        } catch (IOException unread) {
            throw new UncheckedIOException(unread);
        }
    }

    /** Why no body may satisfy the examples, when one asks for what its node's ensures refuses. */
    static Optional<String> impossible(Judged judged, List<Json> examples) {
        for (Json example : examples) {
            Json out = example.at("out");
            if (!out.text().equals("null") && !judged.keeps().test(example.at("in"), out)) {
                return Optional.of("the example " + judged.flow() + "/" + judged.node() + "/" + example.at("name").asText().orElseThrow()
                    + " asks for an output that breaks what " + judged.node() + " ensures, so no body may give it");
            }
        }
        return Optional.empty();
    }

    /** Holds one body to its node's types and ensures on the inputs of the node's own fixtures. */
    static void contract(Judged judged, List<Json> cases, List<String> failed, List<String> notes) {
        for (Json one : cases) {
            String why = null;
            try {
                Json output = judged.body().apply(one.at("in"));
                if (output != null && !output.text().equals("null") && !judged.keeps().test(one.at("in"), output)) {
                    why = "it gave " + output.text() + ", which breaks what " + judged.node() + " ensures";
                }
            } catch (Throwable thrown) {
                why = thrown.getClass().getSimpleName() + ": " + thrown.getMessage();
            }
            if (why != null) {
                String name = judged.flow() + "/" + judged.node() + "/" + one.at("name").asText().orElseThrow();
                failed.add(name);
                notes.add(name + ", an input of the generated tests: " + why);
            }
        }
    }

    /** Holds one body to its examples, and adds what it finds to the counts. */
    static int check(Judged judged, List<Json> examples, List<String> failed, List<String> notes) {
        int passed = 0;
        for (Json example : examples) {
            String name = judged.flow() + "/" + judged.node() + "/" + example.at("name").asText().orElseThrow();
            String want = example.at("out").text();
            String why;
            try {
                Json output = judged.body().apply(example.at("in"));
                String got = (output == null ? Json.NULL : output).text();
                why = got.equals(want) ? null : "it gave " + got + ", not " + want;
            } catch (Throwable thrown) {
                why = thrown.getClass().getSimpleName() + ": " + thrown.getMessage();
            }
            if (why == null) {
                passed++;
            } else {
                failed.add(name);
                boolean shown = example.get("shown").flatMap(Json::asBool).orElse(false);
                notes.add(shown ? name + ": " + why : name + ": failed");
            }
        }
        return passed;
    }

    /** Holds each body to the examples the package has for it. */
    public static Result run(List<Judged> bodies) {
        int passed = 0;
        List<String> failed = new ArrayList<>();
        List<String> notes = new ArrayList<>();
        for (Judged judged : bodies) {
            passed += check(judged, examplesOf(judged.flow(), judged.node()), failed, notes);
        }
        return new Result(passed, failed, List.of(), notes);
    }

    /** Runs the examples, and when they all pass, the inputs of the nodes' own fixtures. */
    static Result whole(List<Judged> bodies) {
        Result result = run(bodies);
        if (!result.failed().isEmpty()) {
            return result;
        }
        List<String> contract = new ArrayList<>();
        List<String> notes = new ArrayList<>();
        for (Judged judged : bodies) {
            contract(judged, casesOf(judged.flow(), judged.node()), contract, notes);
        }
        return new Result(result.passed(), result.failed(), contract, notes);
    }

    /** Runs the examples, tells a reader of each failure on standard error, and prints the result as the last line of
    standard output. It ends the process: with 0 when every example passed and every body kept its contract, with 1
    otherwise, and with 2 when no body may satisfy an example. Nothing is printed after the result, whatever started
    this. With {@code alone}, only the examples run. */
    public static void report(List<Judged> bodies, boolean alone) {
        for (Judged judged : alone ? List.<Judged>of() : bodies) {
            Optional<String> why = impossible(judged, examplesOf(judged.flow(), judged.node()));
            if (why.isPresent()) {
                end(Json.object(Map.of("error", Json.of(why.get()))).text(), 2);
            }
        }
        Result result = alone ? run(bodies) : whole(bodies);
        for (String note : result.notes()) {
            System.err.println(note);
        }
        end(result.line(), result.good() ? 0 : 1);
    }

    /** Prints a last line, when there is one, and ends the process at once. A body may have printed a line it didn't
    end. */
    static void end(String line, int code) {
        System.err.flush();
        if (line != null) {
            System.out.println();
            System.out.println(line);
        }
        System.out.flush();
        Runtime.getRuntime().halt(code);
    }
}
