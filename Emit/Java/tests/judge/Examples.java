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
import java.util.function.Function;

/**
 * Runs each judged body on its examples: for this input, exactly this output.
 *
 * <p>An output is compared as the codec writes it: two are the same when their JSON is the same text. A body that
 * gives no answer gives {@code null}. A body that throws, or that isn't written, fails its example, and the rest
 * still run. What a hidden example asks for is never printed.
 */
public final class Examples {
    private Examples() {}

    /** A judged body: its flow and node, its file in the package, and the body from the JSON of an input to the JSON
    of its output, {@code null} where it gives no answer. */
    public record Judged(String flow, String node, String file, Function<Json, Json> body) {}

    /** What the examples found: how many passed, each that failed as {@code <flow>/<node>/<name>}, and what to tell a
    reader of each failure. */
    public record Result(int passed, List<String> failed, List<String> notes) {
        /** The line a judge reads. */
        public String line() {
            Map<String, Json> j = new LinkedHashMap<>();
            j.put("passed", Json.of(passed));
            j.put("of", Json.of(passed + failed.size()));
            j.put("failed", Json.array(failed.stream().map(Json::of).toList()));
            return Json.object(j).text();
        }
    }

    /** A node's examples, as the package holds them among its fixtures. */
    static List<Json> examplesOf(String flow, String node) {
        String path = "/fixtures/examples/" + flow + "/" + node + ".json";
        try (InputStream in = Examples.class.getResourceAsStream(path)) {
            if (in == null) {
                throw new IllegalStateException("the package has no " + path);
            }
            return Json.parse(new String(in.readAllBytes(), StandardCharsets.UTF_8)).at("examples").asList().orElseThrow();
        } catch (IOException unread) {
            throw new UncheckedIOException(unread);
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
        return new Result(passed, failed, notes);
    }

    /** Runs the examples, tells a reader of each failure on standard error, and prints the result as the last line of
    standard output. It ends the process: with 0 when every example passed, and with 1 otherwise. Nothing is printed
    after the result, whatever started this. */
    public static void report(List<Judged> bodies) {
        Result result = run(bodies);
        for (String note : result.notes()) {
            System.err.println(note);
        }
        end(result.line(), result.failed().isEmpty() ? 0 : 1);
    }

    /** Prints a last line, when there is one, and ends the process at once. */
    static void end(String line, int code) {
        System.err.flush();
        if (line != null) {
            System.out.println(line);
        }
        System.out.flush();
        Runtime.getRuntime().halt(code);
    }
}
