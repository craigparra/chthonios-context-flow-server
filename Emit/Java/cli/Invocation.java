package flows.demo.cli;

import flows.demo.Codec;
import flows.demo.runtime.ContractBroken;
import flows.demo.runtime.Json;
import flows.demo.runtime.Ops;
import flows.demo.runtime.Rest;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.io.OutputStreamWriter;
import java.io.PrintWriter;
import java.nio.ByteBuffer;
import java.nio.charset.CharacterCodingException;
import java.nio.charset.CodingErrorAction;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.InvalidPathException;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.Callable;
import java.util.function.Supplier;
import picocli.CommandLine;
import picocli.CommandLine.Model.CommandSpec;
import picocli.CommandLine.Option;
import picocli.CommandLine.ParameterException;
import picocli.CommandLine.Spec;

/**
 * One call of a command: what every command does with its arguments, its streams and its exit code. A command of
 * `Cli` says the rest: its switches, how they make the flow's input, and what runs the flow.
 *
 * <p>The exit code is 0 when the run ended or handed off quietly, 1 when it ended at an ending that means failure,
 * 2 when the arguments are wrong, 3 when the input isn't the flow's, 4 when the run rests without ending, with the
 * rest written as JSON, 5 when a node has no body yet, and 141 when whoever was reading the result stopped reading.
 */
abstract class Invocation implements Callable<Integer> {
    @Spec
    CommandSpec spec;

    @Option(names = "--json", arity = "0", description = "read the whole input as JSON, from standard input or --input, and write the result as JSON")
    boolean json;

    @Option(names = "--input", paramLabel = "FILE", description = "read the whole input as JSON from FILE")
    String input;

    @Option(names = "--help", arity = "0", usageHelp = true, description = "show this help and exit")
    boolean help;

    /** The most digits a number of the input may have, in JSON. Reading a longer one takes time that grows with the
    square of its length, and the flow language's own fixtures hold none near as long. */
    static final int DIGITS = 100000;

    private final InputStream stdin;
    private final OutputStream stdout;
    private final OutputStream stderr;

    Invocation(InputStream stdin, OutputStream stdout, OutputStream stderr) {
        this.stdin = stdin;
        this.stdout = stdout;
        this.stderr = stderr;
    }

    /** The command line of a command, which writes to the command's own streams, as UTF-8 whatever the locale says. */
    static CommandLine commandLine(Invocation command, OutputStream stdout, OutputStream stderr) {
        CommandLine line = new CommandLine(command);
        line.setOut(new PrintWriter(new OutputStreamWriter(stdout, StandardCharsets.UTF_8), true));
        line.setErr(new PrintWriter(new OutputStreamWriter(stderr, StandardCharsets.UTF_8), true));
        line.setColorScheme(CommandLine.Help.defaultColorScheme(CommandLine.Help.Ansi.OFF));
        // An argument that starts with @ is text, and names no file of more arguments.
        line.setExpandAtFiles(false);
        line.setInterpolateVariables(false);
        // A switch given twice keeps the last, as it does in a shell alias with a switch added.
        line.setOverwrittenOptionsAllowed(true);
        return line;
    }

    /** The flow's input as JSON, from the switches, the words after them and standard input. */
    abstract Json given();

    /** Reads the flow's input from its JSON, and gives what runs the flow with it. */
    abstract Supplier<Rest> reads(Json input);

    /** By the case of an ending: the field of its value that is written as plain text. */
    abstract Map<String, String> plain();

    /** The endings, by case, that mean failure. */
    abstract Set<String> fails();

    /** The handoffs that are a quiet success, each as its flow and its node. */
    abstract Set<List<String>> quiet();

    @Override
    public final Integer call() {
        Supplier<Rest> run;
        try {
            for (String argument : spec.commandLine().getParseResult().originalArgs()) {
                if (!Json.of(argument).asText().orElseThrow().equals(argument)) {
                    throw new IllegalArgumentException("an argument isn't text: it holds half of a character");
                }
                if (unreadable(argument, encoding())) {
                    throw new IllegalArgumentException(
                        "an argument isn't text in the encoding of this machine's locale: give it on standard input, or as JSON");
                }
            }
            run = reads(given());
        } catch (IllegalArgumentException fault) {
            return fault(fault.getMessage(), 3);
        } catch (StackOverflowError deep) {
            return fault("the input nests deeper than this machine's stack holds", 3);
        }
        Rest rest;
        try {
            rest = run.get();
        } catch (ContractBroken fault) {
            return fault(fault.getMessage(), 3);
        } catch (UnsupportedOperationException fault) {
            if (fault.getMessage() == null || !fault.getMessage().endsWith(" has no body yet")) {
                throw fault;
            }
            return fault(fault.getMessage(), 5);
        }
        return finish(rest);
    }

    /** The encoding in which this machine gave the arguments. */
    String encoding() {
        return System.getProperty("sun.jnu.encoding", System.getProperty("native.encoding"));
    }

    /** Whether the machine couldn't read an argument. Java replaces what it can't read with U+FFFD. Under UTF-8 that
    character is text like any other, and under any other encoding nobody could have typed it. */
    static boolean unreadable(String argument, String encoding) {
        if (argument.indexOf('\uFFFD') < 0) {
            return false;
        }
        String name = encoding == null ? "" : Ops.lower(encoding);
        return !(name.equals("utf-8") || name.equals("utf8"));
    }

    /** Whether the whole input is given as JSON. */
    boolean whole() {
        return json || input != null;
    }

    /** What is wrong with the arguments. The command line says it, with how the command is used, and the exit code is 2. */
    ParameterException usage(String message) {
        return new ParameterException(spec.commandLine(), message);
    }

    /** The whole input as JSON, from the file --input names, or from standard input. */
    Json wholeInput() {
        return json(text(input == null ? read() : file(input)), "the input");
    }

    /** What a switch of text gives its field. A field that needn't be given is null without its switch. */
    Json text(String name, String value, boolean required) {
        return value == null ? absent(name, required) : Json.of(value);
    }

    /** What a switch whose text is read as JSON gives its field. */
    Json parsed(String name, String value, boolean required) {
        return value == null ? absent(name, required) : json(value, name);
    }

    /** What a switch and its opposite give their field. */
    Json flag(String name, Boolean value, boolean required) {
        return value == null ? absent(name, required) : Json.of(value.booleanValue());
    }

    /** The content: the words after the switches with a space between, or, with none, the text on standard input,
    less one final newline, which is what a shell's echo adds. */
    String content(List<String> words) {
        if (words != null && !words.isEmpty()) {
            return String.join(" ", words);
        }
        String text = text(read());
        return text.endsWith("\n") ? text.substring(0, text.length() - 1) : text;
    }

    private Json absent(String name, boolean required) {
        if (required) {
            throw usage(name + " is needed");
        }
        return Json.NULL;
    }

    private byte[] read() {
        try {
            return stdin.readAllBytes();
        } catch (IOException unread) {
            throw new IllegalArgumentException("standard input can't be read: " + unread.getMessage());
        }
    }

    private byte[] file(String path) {
        try {
            return Files.readAllBytes(Path.of(path));
        } catch (IOException | InvalidPathException unread) {
            throw usage("--input: " + unread);
        }
    }

    /** The bytes as text. They are UTF-8, whatever the locale says. */
    private static String text(byte[] data) {
        try {
            return StandardCharsets.UTF_8.newDecoder().onMalformedInput(CodingErrorAction.REPORT)
                .onUnmappableCharacter(CodingErrorAction.REPORT).decode(ByteBuffer.wrap(data)).toString();
        } catch (CharacterCodingException notText) {
            throw new IllegalArgumentException("the input isn't UTF-8");
        }
    }

    private static Json json(String text, String what) {
        try {
            bounded(text);
            return Json.parse(text);
        } catch (IllegalArgumentException fault) {
            throw new IllegalArgumentException(what + " isn't JSON the flow can read: " + fault.getMessage());
        }
    }

    /** Refuses a number of more digits than the command reads, in text that is JSON, before anything reads it. */
    private static void bounded(String text) {
        boolean quoted = false;
        int digits = 0;
        for (int i = 0; i < text.length(); i++) {
            char c = text.charAt(i);
            if (quoted) {
                if (c == '\\') {
                    i++;
                } else if (c == '"') {
                    quoted = false;
                }
            } else if (c == '"') {
                quoted = true;
            } else if (c >= '0' && c <= '9') {
                digits++;
                if (digits > DIGITS) {
                    throw new IllegalArgumentException("a number has more than " + DIGITS + " digits");
                }
            } else if (c != '.') {
                digits = 0;
            }
        }
    }

    private int fault(String message, int code) {
        try {
            stderr.write((spec.name() + ": " + message + "\n").getBytes(StandardCharsets.UTF_8));
            stderr.flush();
        } catch (IOException gone) {
            // Nobody is reading what is wrong. The exit code still says it.
        }
        return code;
    }

    /** Writes how the run rested, and gives the exit code. A quiet handoff writes nothing: it is an acknowledgement. */
    private int finish(Rest rest) {
        int code = 4;
        String field = null;
        if (rest instanceof Rest.HandedOff handed && quiet().contains(List.of(handed.flow(), handed.node()))) {
            return 0;
        }
        if (rest instanceof Rest.Ended ended) {
            code = fails().contains(ended.caseName()) ? 1 : 0;
            field = json ? null : plain().get(ended.caseName());
        }
        Json j = Codec.restJson(rest);
        String text = field == null ? j.text() : j.at("value").at(field).asText().orElseThrow();
        try {
            stdout.write((text + "\n").getBytes(StandardCharsets.UTF_8));
            stdout.flush();
        } catch (IOException gone) {
            // Whoever was reading has stopped.
            return 141;
        }
        return code;
    }
}
