package flows.demo.judge;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import flows.demo.runtime.Json;
import java.util.ArrayList;
import java.util.List;
import java.util.function.Function;
import org.junit.jupiter.api.Test;

/** How a body's output is held to an example's: as the codec writes both. Each language's check compares the same
way, so a body passes in one exactly when it passes in another. */
class ExamplesTest {
    /** Two texts of JSON, and how Python's codec writes each. Where the two are written the same, an output of one
    passes an example that asks for the other. */
    record Written(String a, String b, String first, String second) {}

    static final List<Written> PYTHONS = List.of(
        // A record's fields in another order are the same output.
        new Written("{\"b\":1,\"a\":2}", "{\"a\":2,\"b\":1}", "{\"a\":2,\"b\":1}", "{\"a\":2,\"b\":1}"),
        new Written("{\"a\":{\"y\":[],\"x\":null}}", "{\"a\":{\"x\":null,\"y\":[]}}", "{\"a\":{\"x\":null,\"y\":[]}}", "{\"a\":{\"x\":null,\"y\":[]}}"),
        new Written("{\"tag\":\"Judged\",\"value\":{\"verdict\":{\"tag\":\"Passed\"}}}", "{\"value\":{\"verdict\":{\"tag\":\"Passed\"}},\"tag\":\"Judged\"}",
            "{\"tag\":\"Judged\",\"value\":{\"verdict\":{\"tag\":\"Passed\"}}}", "{\"tag\":\"Judged\",\"value\":{\"verdict\":{\"tag\":\"Passed\"}}}"),
        // A Decimal is text on the wire, and keeps its zeros: 1.10 is not 1.1.
        new Written("\"1.10\"", "\"1.1\"", "\"1.10\"", "\"1.1\""),
        // A JSON number has one form, however it was written.
        new Written("1.10", "1.1", "1.1", "1.1"),
        new Written("1.0", "1", "1", "1"),
        new Written("1e2", "100", "100", "100"),
        new Written("100", "1E+2", "100", "100"),
        new Written("0.0", "0", "0", "0"),
        new Written("-0", "0", "0", "0"),
        new Written("-0.0", "0.0", "0", "0"),
        new Written("12345678901234567890123", "12345678901234567890123.0", "12345678901234567890123", "12345678901234567890123"),
        // A field that is null is not a field that is absent.
        new Written("{\"a\":null}", "{}", "{\"a\":null}", "{}"),
        // A list keeps its order.
        new Written("[1,2]", "[2,1]", "[1,2]", "[2,1]"),
        // Text is its characters, however they were escaped, and is not made one form.
        new Written("\"\\u00e9\"", "\"\u00e9\"", "\"\u00e9\"", "\"\u00e9\""),
        new Written("\"a\\/b\"", "\"a/b\"", "\"a/b\"", "\"a/b\""),
        new Written("\"\\ud83d\\ude00\"", "\"\uD83D\uDE00\"", "\"\uD83D\uDE00\"", "\"\uD83D\uDE00\""),
        new Written("\"e\\u0301\"", "\"\u00e9\"", "\"e\u0301\"", "\"\u00e9\""));

    @Test
    void oneNodeIsJudgedAloneByItsFlowAndName() {
        List<Examples.Judged> bodies = List.of(new Examples.Judged("f", "n", "N.java", in -> in, (in, out) -> true),
            new Examples.Judged("f", "m", "M.java", in -> in, (in, out) -> true));
        assertEquals(bodies, Examples.only(bodies, null));
        assertEquals(List.of(bodies.get(1)), Examples.only(bodies, "f/m"));
        assertEquals(List.of(), Examples.only(bodies, "g/m"));
    }

    @Test
    void theCodecWritesEachValueAsPythonsDoes() {
        for (Written written : PYTHONS) {
            assertEquals(written.first(), Json.parse(written.a()).text(), written.a());
            assertEquals(written.second(), Json.parse(written.b()).text(), written.b());
        }
    }

    /** What the check finds when an example asks for `want` and the body gives `gives`. */
    static boolean passes(String want, String gives) {
        Json example = Json.parse("{\"name\":\"one\",\"in\":{},\"out\":" + want + ",\"shown\":true}");
        List<String> failed = new ArrayList<>();
        int passed = Examples.check(new Examples.Judged("f", "n", "F.java", in -> Json.parse(gives), (in, out) -> true), List.of(example), failed, new ArrayList<>());
        assertEquals(1, passed + failed.size());
        return passed == 1;
    }

    @Test
    void anOutputPassesExactlyWhenPythonsCheckWouldPassIt() {
        for (Written written : PYTHONS) {
            boolean same = written.first().equals(written.second());
            assertEquals(same, passes(written.a(), written.b()), written.a() + " asked for, " + written.b() + " given");
            assertEquals(same, passes(written.b(), written.a()), written.b() + " asked for, " + written.a() + " given");
            assertTrue(passes(written.a(), written.a()), written.a());
        }
    }

    static Json examples(String... each) {
        return Json.parse("[" + String.join(",", each) + "]");
    }

    static Examples.Result checked(Function<Json, Json> body, Json examples) {
        List<String> failed = new ArrayList<>();
        List<String> notes = new ArrayList<>();
        int passed = Examples.check(new Examples.Judged("f", "n", "F.java", body, (in, out) -> true), examples.asList().orElseThrow(), failed, notes);
        return new Examples.Result(passed, failed, List.of(), notes);
    }

    @Test
    void aBodyThatGivesNoAnswerGivesNull() {
        Json asked = examples("{\"name\":\"none\",\"in\":1,\"out\":null,\"shown\":true}", "{\"name\":\"some\",\"in\":2,\"out\":2,\"shown\":true}");
        assertEquals(List.of(), checked(in -> in.text().equals("1") ? Json.NULL : in, asked).failed());
        assertEquals(List.of(), checked(in -> in.text().equals("1") ? null : in, asked).failed());
        assertEquals(List.of("f/n/none"), checked(in -> in, asked).failed());
        assertEquals(List.of("f/n/some"), checked(in -> Json.NULL, asked).failed());
    }

    @Test
    void aBodyThatThrowsFailsItsExampleAndTheRestStillRun() {
        Json asked = examples("{\"name\":\"first\",\"in\":1,\"out\":1,\"shown\":true}", "{\"name\":\"second\",\"in\":2,\"out\":2,\"shown\":false}",
            "{\"name\":\"third\",\"in\":3,\"out\":3,\"shown\":true}");
        Examples.Result unwritten = checked(in -> {
            throw new UnsupportedOperationException("n of f has no body yet");
        }, asked);
        assertEquals(0, unwritten.passed());
        assertEquals(List.of("f/n/first", "f/n/second", "f/n/third"), unwritten.failed());
        assertEquals("f/n/first: UnsupportedOperationException: n of f has no body yet", unwritten.notes().get(0));
        Examples.Result once = checked(in -> {
            if (in.text().equals("1")) {
                throw new StackOverflowError();
            }
            return in;
        }, asked);
        assertEquals(2, once.passed());
        assertEquals(List.of("f/n/first"), once.failed());
    }

    @Test
    void whatAHiddenExampleAsksForIsNeverTold() {
        Json asked = examples("{\"name\":\"seen\",\"in\":1,\"out\":\"shown-answer\",\"shown\":true}",
            "{\"name\":\"hidden\",\"in\":\"hidden-question\",\"out\":\"hidden-answer\",\"shown\":false}",
            "{\"name\":\"unsaid\",\"in\":3,\"out\":\"unsaid-answer\"}");
        Examples.Result wrong = checked(in -> Json.of("other"), asked);
        assertEquals(List.of("f/n/seen: it gave \"other\", not \"shown-answer\"", "f/n/hidden: failed", "f/n/unsaid: failed"), wrong.notes());
        Examples.Result thrown = checked(in -> {
            throw new IllegalStateException("saw " + in.text());
        }, asked);
        assertEquals("f/n/hidden: failed", thrown.notes().get(1));
        assertFalse(String.join("\n", thrown.notes()).contains("hidden-"));
        assertFalse(wrong.line().contains("hidden-") || wrong.line().contains("unsaid-"));
    }

    @Test
    void theResultIsOneLineThatAJudgeReads() {
        Examples.Result result = new Examples.Result(6, List.of("f/n/a", "f/n/b"), List.of(), List.of("f/n/a: failed"));
        assertEquals("{\"contract\":[],\"failed\":[\"f/n/a\",\"f/n/b\"],\"notes\":[\"f/n/a: failed\"],\"of\":8,\"passed\":6}", result.line());
        assertFalse(result.good());
        assertFalse(new Examples.Result(1, List.of(), List.of("f/n/case"), List.of()).good());
        assertTrue(new Examples.Result(1, List.of(), List.of(), List.of()).good());
    }

    @Test
    void anExampleThatBreaksTheNodesEnsuresIsNoBodysFault() {
        List<Json> asked = examples("{\"name\":\"none\",\"in\":1,\"out\":null}", "{\"name\":\"same\",\"in\":1,\"out\":1}", "{\"name\":\"other\",\"in\":1,\"out\":2}")
            .asList().orElseThrow();
        Examples.Judged judged = new Examples.Judged("f", "n", "F.java", in -> in, (in, out) -> in.text().equals(out.text()));
        assertTrue(Examples.impossible(judged, asked.subList(0, 2)).isEmpty());
        assertTrue(Examples.impossible(judged, asked).orElseThrow().contains("f/n/other"));
    }

    @Test
    void aBodyIsHeldToItsContractOnTheInputsThatAreNoExample() {
        List<Json> cases = examples("{\"name\":\"a\",\"in\":1}", "{\"name\":\"b\",\"in\":2}", "{\"name\":\"c\",\"in\":3}", "{\"name\":\"d\",\"in\":4}").asList().orElseThrow();
        List<String> failed = new ArrayList<>();
        List<String> notes = new ArrayList<>();
        Examples.contract(new Examples.Judged("f", "n", "F.java", in -> {
            if (in.text().equals("2")) {
                throw new UnsupportedOperationException("n of f has no body yet");
            }
            return in.text().equals("4") ? null : in;
        }, (in, out) -> !out.text().equals("3")), cases, failed, notes);
        assertEquals(List.of("f/n/b", "f/n/c"), failed);
        assertTrue(notes.get(0).contains("no body yet"));
    }
}
