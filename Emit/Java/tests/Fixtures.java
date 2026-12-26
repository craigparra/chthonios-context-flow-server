package flows.demo;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;

import flows.demo.runtime.Json;
import java.io.IOException;
import java.io.InputStream;
import java.io.UncheckedIOException;
import java.nio.charset.StandardCharsets;
import java.util.List;
import java.util.stream.Stream;
import org.junit.jupiter.api.DynamicTest;

/** The fixtures: what Lean's evaluator gave, which the tests hold the package to. */
final class Fixtures {
    private Fixtures() {}

    /** What a test does with one case of a fixture file. */
    interface Check {
        void check(Json file, Json fixture) throws Exception;
    }

    /** A fixture file, by its path under the fixtures folder. */
    static Json file(String path) {
        try (InputStream in = Fixtures.class.getResourceAsStream("/fixtures/" + path)) {
            if (in == null) {
                throw new IllegalStateException("no fixture file " + path);
            }
            return Json.parse(new String(in.readAllBytes(), StandardCharsets.UTF_8));
        } catch (IOException unread) {
            throw new UncheckedIOException(unread);
        }
    }

    /** A test for each case of a fixture file, named after the case. A failure names the file and the case too. */
    static Stream<DynamicTest> tests(String path, Check check) {
        Json file = file(path);
        return file.at("cases").asList().orElseThrow().stream()
            .map(fixture -> DynamicTest.dynamicTest(text(fixture, "name"), () -> {
                try {
                    check.check(file, fixture);
                } catch (AssertionError failed) {
                    throw new AssertionError(path + ", case " + text(fixture, "name") + ": " + failed.getMessage(), failed);
                }
            }));
    }

    /** The text a fixture holds under a name. */
    static String text(Json fixture, String name) {
        return fixture.at(name).asText().orElseThrow();
    }

    /** Whether a fixture says so. */
    static boolean flag(Json fixture, String name) {
        return fixture.at(name).asBool().orElseThrow();
    }

    /** Two JSON values are the same when the flow language writes them as the same text. */
    static void same(Json got, Json want) {
        assertEquals(want.text(), got.text());
    }

    /** The edges whose guards hold are the one edge the fixture names, or, where it names none, not one edge. */
    static void edge(List<String> edges, Json want) {
        if (want.isNull()) {
            assertNotEquals(1, edges.size(), edges.toString());
        } else {
            assertEquals(List.of(want.asText().orElseThrow()), edges);
        }
    }
}
