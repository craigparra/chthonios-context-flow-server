package flows.demo.cli;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import flows.demo.runtime.ContractBroken;
import flows.demo.runtime.Json;
import flows.demo.runtime.Rest;
import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.OutputStream;
import java.nio.charset.StandardCharsets;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Supplier;
import org.junit.jupiter.api.Test;
import picocli.CommandLine.Command;
import picocli.CommandLine.Option;
import picocli.CommandLine.Parameters;

/**
 * What every command does, whatever its flow, held with a command of the test's own: what it does with a run that
 * can't go on, with arguments it can't take, and with a reader that has gone.
 */
class InvocationTest {
    /** A command with a switch of text that is needed, a switch that is a flag, and words. What runs is the test's. */
    @Command(name = "stub", sortOptions = false)
    static final class Stub extends Invocation {
        @Option(names = "--word", paramLabel = "TEXT")
        String word;

        @Option(names = "--loud", negatable = true, arity = "0")
        Boolean loud;

        @Parameters(paramLabel = "TEXT", arity = "0..*")
        List<String> content;

        final Supplier<Rest> run;
        String encoding = "UTF-8";
        Json seen;

        Stub(byte[] stdin, OutputStream stdout, OutputStream stderr, Supplier<Rest> run) {
            super(new ByteArrayInputStream(stdin), stdout, stderr);
            this.run = run;
        }

        @Override
        String encoding() {
            return encoding;
        }

        @Override
        Json given() {
            if (whole()) {
                return wholeInput();
            }
            Map<String, Json> j = new LinkedHashMap<>();
            j.put("word", text("--word", word, true));
            j.put("loud", flag("--loud", loud, false));
            j.put("text", Json.of(content(content)));
            return Json.object(j);
        }

        @Override
        Supplier<Rest> reads(Json input) {
            seen = input;
            return run;
        }

        @Override
        Map<String, String> plain() {
            return Map.of();
        }

        @Override
        Set<String> fails() {
            return Set.of();
        }

        @Override
        Set<List<String>> quiet() {
            return Set.of();
        }
    }

    /** What a call did: its exit code, what it wrote, and the input it gave the flow. */
    record Done(int code, String out, String err, Json seen) {}

    static final Supplier<Rest> WAITS = () -> new Rest.Waiting("f", "a");

    static Done call(Supplier<Rest> run, String stdin, String... args) {
        return under("UTF-8", run, stdin, args);
    }

    /** Runs the command as on a machine whose locale has an encoding. */
    static Done under(String encoding, Supplier<Rest> run, String stdin, String... args) {
        ByteArrayOutputStream out = new ByteArrayOutputStream();
        ByteArrayOutputStream err = new ByteArrayOutputStream();
        Stub stub = new Stub(stdin.getBytes(StandardCharsets.UTF_8), out, err, run);
        stub.encoding = encoding;
        int code = Invocation.commandLine(stub, out, err).execute(args);
        return new Done(code, out.toString(StandardCharsets.UTF_8), err.toString(StandardCharsets.UTF_8), stub.seen);
    }

    static void same(String want, Json got) {
        assertEquals(Json.parse(want).text(), got == null ? null : got.text());
    }

    @Test
    void aRunThatRestsWithoutEndingIsFourAndItsRestIsWritten() {
        Done done = call(WAITS, "", "--word", "w", "x");
        assertEquals(4, done.code(), done.err());
        assertEquals("{\"waiting\":\"a\"}\n", done.out());
        assertEquals("", done.err());
    }

    @Test
    void aNodeWithNoBodyIsFiveAndIsNamed() {
        Done done = call(() -> {
            throw new UnsupportedOperationException("a of f has no body yet");
        }, "", "--word", "w", "x");
        assertEquals(5, done.code(), done.err());
        assertEquals("", done.out());
        assertEquals("stub: a of f has no body yet\n", done.err());
    }

    @Test
    void aBrokenContractIsThreeAndSaysWhich() {
        Done done = call(() -> {
            throw new ContractBroken("f", "a", "in", "out");
        }, "", "--word", "w", "x");
        assertEquals(3, done.code(), done.err());
        assertEquals("", done.out());
        assertTrue(done.err().startsWith("stub: f, node a: "), done.err());
        assertFalse(done.err().contains("\tat "), done.err());
    }

    @Test
    void aReaderThatHasGoneIsOneHundredAndFortyOne() {
        OutputStream gone = new OutputStream() {
            @Override
            public void write(int b) throws IOException {
                throw new IOException("Broken pipe");
            }
        };
        ByteArrayOutputStream err = new ByteArrayOutputStream();
        Stub stub = new Stub(new byte[0], gone, err, WAITS);
        assertEquals(141, Invocation.commandLine(stub, gone, err).execute("--word", "w", "x"));
    }

    @Test
    void standardInputLosesOneFinalNewlineAndNoMore() {
        same("{\"word\":\"w\",\"loud\":null,\"text\":\"a\\n\"}", call(WAITS, "a\n\n", "--word", "w").seen());
        same("{\"word\":\"w\",\"loud\":null,\"text\":\"a\"}", call(WAITS, "a\n", "--word", "w").seen());
        same("{\"word\":\"w\",\"loud\":null,\"text\":\"a\"}", call(WAITS, "a", "--word", "w").seen());
        same("{\"word\":\"w\",\"loud\":null,\"text\":\"\"}", call(WAITS, "", "--word", "w").seen());
    }

    @Test
    void wordsAreJoinedByASpaceAndStandardInputIsLeftUnread() {
        same("{\"word\":\"w\",\"loud\":null,\"text\":\"a b  c\"}", call(WAITS, "unread", "--word", "w", "a", "b  c").seen());
    }

    @Test
    void aSwitchGivenTwiceKeepsTheLast() {
        Done done = call(WAITS, "", "--word", "first", "--word=last", "x");
        assertEquals(4, done.code(), done.err());
        same("{\"word\":\"last\",\"loud\":null,\"text\":\"x\"}", done.seen());
    }

    @Test
    void aSwitchThatIsNeededIsAskedFor() {
        Done done = call(WAITS, "", "x");
        assertEquals(2, done.code(), done.err());
        assertEquals("", done.out());
        assertTrue(done.err().startsWith("--word is needed\n"), done.err());
        assertEquals(null, done.seen());
    }

    @Test
    void aFlagIsGivenOrItsOppositeIs() {
        same("{\"word\":\"w\",\"loud\":true,\"text\":\"x\"}", call(WAITS, "", "--word", "w", "--loud", "x").seen());
        same("{\"word\":\"w\",\"loud\":false,\"text\":\"x\"}", call(WAITS, "", "--word", "w", "--no-loud", "x").seen());
        same("{\"word\":\"w\",\"loud\":false,\"text\":\"x\"}", call(WAITS, "", "--word", "w", "--loud", "--no-loud", "x").seen());
    }

    @Test
    void aFlagTakesNoValue() {
        for (String flag : List.of("--json=true", "--json=false", "--loud=false", "--loud=true", "--no-loud=true", "--help=true")) {
            Done done = call(WAITS, "{}", "--word", "w", flag);
            assertEquals(2, done.code(), flag + ": " + done.err());
            assertEquals("", done.out(), flag);
            assertEquals(null, done.seen(), flag);
        }
    }

    @Test
    void theWholeInputIsReadAsJson() {
        Done done = call(WAITS, "{\"b\":1,\"a\":[\"x\"]}", "--json");
        assertEquals(4, done.code(), done.err());
        same("{\"a\":[\"x\"],\"b\":1}", done.seen());
    }

    @Test
    void aNumberOfMoreDigitsThanTheCommandReadsIsRefusedUnread() {
        String most = "7".repeat(Invocation.DIGITS);
        Done read = call(WAITS, "[" + most + ",-" + most + ",0." + "7".repeat(Invocation.DIGITS - 1) + ",\"" + most + "7\"]", "--json");
        assertEquals(4, read.code(), read.err());
        for (String number : List.of(most + "7", "-" + most + "7", "0." + most, most + "7e1", "1." + most + "E-3")) {
            Done done = call(WAITS, "{\"n\":[" + number + "]}", "--json");
            assertEquals(3, done.code(), done.err());
            assertEquals("", done.out());
            assertTrue(done.err().contains("digits"), done.err());
            assertTrue(done.err().length() < 400, "the message doesn't repeat the number");
            assertEquals(null, done.seen());
        }
    }

    @Test
    void anArgumentIsRefusedOnlyWhenTheMachinesEncodingCouldNotReadIt() {
        assertTrue(Invocation.unreadable("caf\uFFFD", "ANSI_X3.4-1968"));
        assertTrue(Invocation.unreadable("\uFFFD", "ISO-8859-1"));
        assertTrue(Invocation.unreadable("\uFFFD", null));
        assertFalse(Invocation.unreadable("caf\uFFFD", "UTF-8"));
        assertFalse(Invocation.unreadable("caf\uFFFD", "utf8"));
        assertFalse(Invocation.unreadable("café", "ANSI_X3.4-1968"));
        assertFalse(Invocation.unreadable("", null));
    }

    @Test
    void anArgumentTheMachineCouldNotReadIsThreeAndSaysWhereToGiveIt() {
        for (String[] args : List.of(new String[] {"--word", "w", "caf\uFFFD"}, new String[] {"--word", "caf\uFFFD", "x"})) {
            Done done = under("ANSI_X3.4-1968", WAITS, "", args);
            assertEquals(3, done.code(), done.err());
            assertEquals("", done.out());
            assertTrue(done.err().contains("give it on standard input, or as JSON"), done.err());
            assertEquals(null, done.seen());
        }
    }

    @Test
    void theReplacementCharacterIsTextWhereTheMachineReadsUtf8() {
        Done done = under("UTF-8", WAITS, "", "--word", "w", "caf\uFFFD");
        assertEquals(4, done.code(), done.err());
        same("{\"word\":\"w\",\"loud\":null,\"text\":\"caf\uFFFD\"}", done.seen());
    }
}
