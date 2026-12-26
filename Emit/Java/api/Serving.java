package flows.demo.api;

import flows.demo.Codec;
import flows.demo.runtime.ContractBroken;
import flows.demo.runtime.Json;
import flows.demo.runtime.Ops;
import flows.demo.runtime.Rest;
import jakarta.servlet.http.HttpServletRequest;
import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.charset.CharacterCodingException;
import java.nio.charset.CodingErrorAction;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
import java.util.function.Supplier;
import org.springframework.http.HttpHeaders;
import org.springframework.http.ResponseEntity;

/**
 * What every route does with a request: it reads the flow's input from the body as the library's codec reads it, runs
 * the flow, and replies with how the run rested, written by the codec. No other class of the package knows of content
 * types and statuses, and nothing but the codec ever reads or writes a value of the flow.
 *
 * <p>The status is 200 when the run ended, 204 when it handed off quietly, 400 when it ended at an ending that means
 * failure, 202 when it rests waiting or handed off, 415 when the content type isn't one the operation takes, 422 when
 * the input isn't the flow's, and 501 when the run rests where nothing answers yet.
 */
final class Serving {
    private Serving() {}

    /** The most digits a number of a request may have, in JSON. Reading a longer one takes time that grows with the
    square of its length. */
    static final int DIGITS = 4300;

    static final String JSON = "application/json";
    static final String TEXT = "text/plain";

    /** A field of the input that a query parameter carries, for a request of plain text. */
    record Query(String name, boolean required, boolean asJson) {}

    /**
     * What the binding says of an operation: the field of the input that plain text fills, or null; the query
     * parameters that carry the other fields; by the case of an ending, the field given as plain text; the endings
     * that mean failure; and the handoffs that are a quiet success, each as its flow and its node.
     */
    record Operation(String content, List<Query> query, Map<String, String> plain, Set<String> fails, Set<List<String>> quiet) {}

    /** The request is refused, with this reply. */
    private static final class Refused extends RuntimeException {
        private static final long serialVersionUID = 1L;

        private final transient ResponseEntity<byte[]> reply;

        Refused(ResponseEntity<byte[]> reply) {
            super(null, null, false, false);
            this.reply = reply;
        }
    }

    /** A reply of JSON, as the codec writes it. */
    static ResponseEntity<byte[]> reply(int status, Json j) {
        return ResponseEntity.status(status).header(HttpHeaders.CONTENT_TYPE, JSON).body(j.text().getBytes(StandardCharsets.UTF_8));
    }

    /** What is wrong with a request: its kind, where in the request it is, and a sentence. */
    static ResponseEntity<byte[]> problem(int status, String kind, List<String> where, String message) {
        List<Json> place = new ArrayList<>();
        for (String part : where) {
            place.add(Json.of(part));
        }
        Map<String, Json> one = new LinkedHashMap<>();
        one.put("type", Json.of(kind));
        one.put("loc", Json.array(place));
        one.put("msg", Json.of(message == null ? "" : message));
        return reply(status, Json.object(Map.of("detail", Json.array(List.of(Json.object(one))))));
    }

    /** Reads the flow's input from the request, runs the flow through the library, and replies with how it rested.
    `reads` reads the input from its JSON and gives what runs the flow with it. */
    static ResponseEntity<byte[]> serve(HttpServletRequest request, Operation operation, Function<Json, Supplier<Rest>> reads)
            throws IOException {
        if (!"POST".equals(request.getMethod())) {
            return ResponseEntity.status(405).header(HttpHeaders.ALLOW, "POST").header(HttpHeaders.CONTENT_TYPE, JSON)
                .body(Json.object(Map.of("detail", Json.of("Method Not Allowed"))).text().getBytes(StandardCharsets.UTF_8));
        }
        String kind = named(request.getContentType());
        Supplier<Rest> run;
        try {
            run = reads.apply(input(request, kind, operation));
        } catch (Refused refused) {
            return refused.reply;
        } catch (IllegalArgumentException fault) {
            return problem(422, "value_error", List.of("body"), fault.getMessage());
        } catch (StackOverflowError deep) {
            return problem(422, "value_error", List.of("body"), "the input nests deeper than this machine's stack holds");
        }
        Rest rest;
        try {
            rest = run.get();
        } catch (ContractBroken fault) {
            return problem(422, "value_error", List.of("body"), fault.getMessage());
        } catch (UnsupportedOperationException fault) {
            if (fault.getMessage() == null || !fault.getMessage().endsWith(" has no body yet")) {
                throw fault;
            }
            return problem(501, "not_implemented", List.of(), fault.getMessage());
        }
        return finish(rest, wantsText(request, kind), operation);
    }

    /** A content type without its parameters, in small letters. */
    private static String named(String header) {
        String type = header == null ? "" : header;
        int end = type.indexOf(';');
        return Ops.lower((end < 0 ? type : type.substring(0, end)).strip());
    }

    /** Whether the reply is plain text. The Accept header decides when it names one of text and JSON. When it names
    neither or both, the reply is in the request's own content type. */
    private static boolean wantsText(HttpServletRequest request, String kind) {
        String accept = request.getHeader(HttpHeaders.ACCEPT);
        boolean text = false;
        boolean structured = false;
        for (String part : (accept == null ? "" : accept).split(",")) {
            String name = named(part);
            text = text || name.equals(TEXT) || name.equals("text/*");
            structured = structured || name.equals(JSON) || name.equals("application/*");
        }
        return text != structured ? text : kind.equals(TEXT);
    }

    /** The flow's input as JSON, from a body of JSON, or from a body of plain text and the query. */
    private static Json input(HttpServletRequest request, String kind, Operation operation) throws IOException {
        if (kind.equals(JSON)) {
            return parsed(decoded(request.getInputStream().readAllBytes()), List.of("body"));
        }
        if (kind.equals(TEXT) && operation.content() != null) {
            String text = decoded(request.getInputStream().readAllBytes());
            Map<String, Json> j = new LinkedHashMap<>();
            for (Query query : operation.query()) {
                // A parameter given twice keeps the last.
                String[] values = request.getParameterValues(query.name());
                String value = values == null || values.length == 0 ? null : values[values.length - 1];
                if (value == null) {
                    if (query.required()) {
                        throw new Refused(problem(422, "missing", List.of("query", query.name()), "Field required"));
                    }
                    j.put(query.name(), Json.NULL);
                } else {
                    j.put(query.name(), query.asJson() ? parsed(value, List.of("query", query.name())) : Json.of(value));
                }
            }
            // One final newline is the sender's, as a shell's echo adds one.
            j.put(operation.content(), Json.of(text.endsWith("\n") ? text.substring(0, text.length() - 1) : text));
            return Json.object(j);
        }
        String takes = operation.content() != null ? JSON + " or " + TEXT : JSON;
        throw new Refused(problem(415, "content_type", List.of("header", "content-type"),
            "the operation takes " + takes + ", and this is " + (kind.isEmpty() ? "not said" : kind)));
    }

    private static String decoded(byte[] data) {
        try {
            return StandardCharsets.UTF_8.newDecoder().onMalformedInput(CodingErrorAction.REPORT)
                .onUnmappableCharacter(CodingErrorAction.REPORT).decode(ByteBuffer.wrap(data)).toString();
        } catch (CharacterCodingException notText) {
            throw new Refused(problem(422, "string_unicode", List.of("body"), "the body isn't UTF-8"));
        }
    }

    private static Json parsed(String text, List<String> where) {
        try {
            bounded(text);
            return Json.parse(text);
        } catch (IllegalArgumentException | StackOverflowError fault) {
            throw new Refused(problem(422, "json_invalid", where, "it isn't JSON the flow can read: " + fault.getMessage()));
        }
    }

    /** Refuses a number of more digits than a request may hold, and one with an exponent of five digits or more, in
    text that is JSON, before anything reads it. The library reads either exactly, and what it then does can take time
    and room far beyond the few bytes that asked for it. */
    private static void bounded(String text) {
        boolean quoted = false;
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
            } else if (digit(c)) {
                int at = i;
                int digits = 0;
                while (at < text.length() && (digit(text.charAt(at)) || text.charAt(at) == '.')) {
                    if (digit(text.charAt(at))) {
                        digits++;
                    }
                    at++;
                }
                if (digits > DIGITS) {
                    throw new IllegalArgumentException("a number has more than " + DIGITS + " digits, which is more than a request may hold");
                }
                if (at < text.length() && (text.charAt(at) == 'e' || text.charAt(at) == 'E')) {
                    int from = at + 1;
                    if (from < text.length() && (text.charAt(from) == '+' || text.charAt(from) == '-')) {
                        from++;
                    }
                    int end = from;
                    while (end < text.length() && digit(text.charAt(end))) {
                        end++;
                    }
                    if (end - from > 4) {
                        String number = text.substring(i, end);
                        throw new IllegalArgumentException(
                            "the exponent of " + (number.length() > 40 ? number.substring(0, 40) : number) + " is too large for a request");
                    }
                    at = end;
                }
                i = at - 1;
            }
        }
    }

    private static boolean digit(char c) {
        return c >= '0' && c <= '9';
    }

    /** How the run rested, as a reply. A quiet handoff has nothing to say: it is an acknowledgement. */
    private static ResponseEntity<byte[]> finish(Rest rest, boolean asText, Operation operation) {
        if (rest instanceof Rest.HandedOff handed && operation.quiet().contains(List.of(handed.flow(), handed.node()))) {
            return ResponseEntity.status(204).build();
        }
        Json j = Codec.restJson(rest);
        if (rest instanceof Rest.Ended ended) {
            if (operation.fails().contains(ended.caseName())) {
                return reply(400, j);
            }
            String field = asText ? operation.plain().get(ended.caseName()) : null;
            if (field != null) {
                return ResponseEntity.status(200).header(HttpHeaders.CONTENT_TYPE, TEXT + ";charset=UTF-8")
                    .body(j.at("value").at(field).asText().orElseThrow().getBytes(StandardCharsets.UTF_8));
            }
            return reply(200, j);
        }
        if (rest instanceof Rest.HandedOff || rest instanceof Rest.Waiting) {
            return reply(202, j);
        }
        return reply(501, j);
    }
}
