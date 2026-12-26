package flows.demo.api;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import flows.demo.runtime.ContractBroken;
import flows.demo.runtime.Json;
import flows.demo.runtime.Rest;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Supplier;
import org.junit.jupiter.api.Test;
import org.springframework.http.ResponseEntity;
import org.springframework.mock.web.MockHttpServletRequest;

/**
 * What every route does, whatever its flow, held with an operation of the test's own: what it makes of a request,
 * and what it replies when the run can't go on or the request can't be read.
 */
class ServingTest {
    /** An operation whose plain text fills `text`, with a query parameter of text that is needed and one of JSON. */
    static final Serving.Operation OPERATION = new Serving.Operation("text",
        List.of(new Serving.Query("word", true, false), new Serving.Query("count", false, true)), Map.of(), Set.of(), Set.of());

    static final Supplier<Rest> WAITS = () -> new Rest.Waiting("f", "a");

    /** A reply, and the input the flow was given. */
    record Done(int status, String type, String body, List<String> allow, Json seen) {
        Json detail() {
            return Json.parse(body).at("detail").asList().orElseThrow().get(0);
        }
    }

    static MockHttpServletRequest request(String method, String type, byte[] body) {
        MockHttpServletRequest request = new MockHttpServletRequest(method, "/route");
        if (type != null) {
            request.setContentType(type);
        }
        request.setContent(body);
        return request;
    }

    static MockHttpServletRequest plain(String body) {
        MockHttpServletRequest request = request("POST", "text/plain", body.getBytes(StandardCharsets.UTF_8));
        request.setParameter("word", "w");
        return request;
    }

    static MockHttpServletRequest json(String body) {
        return request("POST", "application/json", body.getBytes(StandardCharsets.UTF_8));
    }

    static Done serve(MockHttpServletRequest request, Supplier<Rest> run) throws Exception {
        List<Json> seen = new ArrayList<>();
        ResponseEntity<byte[]> reply = Serving.serve(request, OPERATION, j -> {
            seen.add(j);
            return run;
        });
        return new Done(reply.getStatusCode().value(), reply.getHeaders().getFirst("Content-Type"),
            reply.getBody() == null ? "" : new String(reply.getBody(), StandardCharsets.UTF_8), reply.getHeaders().get("Allow"),
            seen.isEmpty() ? null : seen.get(0));
    }

    static void same(String want, Json got) {
        assertEquals(Json.parse(want).text(), got == null ? null : got.text());
    }

    @Test
    void aRunThatRestsWaitingIsAcceptedAndItsRestIsTheBody() throws Exception {
        Done done = serve(json("{\"b\":1,\"a\":[\"x\"]}"), WAITS);
        assertEquals(202, done.status(), done.body());
        assertEquals("application/json", done.type());
        assertEquals("{\"waiting\":\"a\"}", done.body());
        same("{\"a\":[\"x\"],\"b\":1}", done.seen());
    }

    @Test
    void aNodeWithNoBodyIsNotImplementedAndIsNamed() throws Exception {
        Done done = serve(json("{}"), () -> {
            throw new UnsupportedOperationException("a of f has no body yet");
        });
        assertEquals(501, done.status(), done.body());
        assertEquals("application/json", done.type());
        same("{\"type\":\"not_implemented\",\"loc\":[],\"msg\":\"a of f has no body yet\"}", done.detail());
    }

    @Test
    void aBrokenContractIsUnprocessableAndSaysWhich() throws Exception {
        Done done = serve(json("{}"), () -> {
            throw new ContractBroken("f", "a", "in", "out");
        });
        assertEquals(422, done.status(), done.body());
        assertEquals("value_error", done.detail().at("type").asText().orElseThrow());
        assertTrue(done.detail().at("msg").asText().orElseThrow().startsWith("f, node a: "), done.body());
    }

    @Test
    void anInputTheFlowCannotReadIsUnprocessable() throws Exception {
        ResponseEntity<byte[]> reply = Serving.serve(json("{}"), OPERATION, j -> {
            throw new IllegalArgumentException("$.text: expected Text, got 1");
        });
        assertEquals(422, reply.getStatusCode().value());
        same("{\"detail\":[{\"type\":\"value_error\",\"loc\":[\"body\"],\"msg\":\"$.text: expected Text, got 1\"}]}",
            Json.parse(new String(reply.getBody(), StandardCharsets.UTF_8)));
    }

    @Test
    void aPlainBodyLosesOneFinalNewlineAndNoMore() throws Exception {
        same("{\"word\":\"w\",\"count\":null,\"text\":\"a\\n\"}", serve(plain("a\n\n"), WAITS).seen());
        same("{\"word\":\"w\",\"count\":null,\"text\":\"a\"}", serve(plain("a\n"), WAITS).seen());
        same("{\"word\":\"w\",\"count\":null,\"text\":\"a\"}", serve(plain("a"), WAITS).seen());
        same("{\"word\":\"w\",\"count\":null,\"text\":\"\"}", serve(plain(""), WAITS).seen());
        same("{\"word\":\"w\",\"count\":null,\"text\":\"a\\r\"}", serve(plain("a\r\n"), WAITS).seen());
    }

    @Test
    void theQueryCarriesTheOtherFields() throws Exception {
        MockHttpServletRequest request = plain("a");
        request.setParameter("word", "first", "last");
        request.setParameter("count", "[1, 2]");
        request.setParameter("unknown", "ignored");
        same("{\"word\":\"last\",\"count\":[1,2],\"text\":\"a\"}", serve(request, WAITS).seen());
    }

    @Test
    void aQueryParameterReadWithAReplacementCharacterIsText() throws Exception {
        MockHttpServletRequest request = plain("a");
        request.setParameter("word", "caf\uFFFD");
        Done done = serve(request, WAITS);
        assertEquals(202, done.status(), done.body());
        same("{\"word\":\"caf\uFFFD\",\"count\":null,\"text\":\"a\"}", done.seen());
    }

    @Test
    void aQueryParameterThatIsNeededIsAskedFor() throws Exception {
        MockHttpServletRequest request = plain("a");
        request.removeParameter("word");
        Done done = serve(request, WAITS);
        assertEquals(422, done.status(), done.body());
        same("{\"type\":\"missing\",\"loc\":[\"query\",\"word\"],\"msg\":\"Field required\"}", done.detail());
        assertEquals(null, done.seen());
    }

    @Test
    void aQueryParameterOfJsonThatIsNoJsonIsRefused() throws Exception {
        MockHttpServletRequest request = plain("a");
        request.setParameter("count", "one");
        Done done = serve(request, WAITS);
        assertEquals(422, done.status(), done.body());
        assertEquals("json_invalid", done.detail().at("type").asText().orElseThrow());
        same("[\"query\",\"count\"]", done.detail().at("loc"));
    }

    @Test
    void aContentTypeTheOperationDoesNotTakeIsRefused() throws Exception {
        for (String type : new String[] {null, "", "application/xml", "text/html", "application/x-www-form-urlencoded"}) {
            Done done = serve(request("POST", type, "{}".getBytes(StandardCharsets.UTF_8)), WAITS);
            assertEquals(415, done.status(), type);
            same("[\"header\",\"content-type\"]", done.detail().at("loc"));
            assertEquals(null, done.seen(), type);
        }
        assertEquals(202, serve(request("POST", "Application/JSON; charset=utf-8", "{}".getBytes(StandardCharsets.UTF_8)), WAITS).status());
    }

    @Test
    void anyMethodButPostIsRefusedAndSaysWhichIsTaken() throws Exception {
        for (String method : List.of("GET", "HEAD", "PUT", "PATCH", "DELETE", "OPTIONS")) {
            Done done = serve(request(method, "application/json", "{}".getBytes(StandardCharsets.UTF_8)), WAITS);
            assertEquals(405, done.status(), method);
            assertEquals(List.of("POST"), done.allow(), method);
            assertEquals(null, done.seen(), method);
        }
    }

    @Test
    void aBodyThatIsNotUtf8OrNotJsonIsRefused() throws Exception {
        Done bytes = serve(request("POST", "application/json", new byte[] {(byte) 0xff}), WAITS);
        assertEquals(422, bytes.status());
        assertEquals("string_unicode", bytes.detail().at("type").asText().orElseThrow());
        Done text = serve(request("POST", "text/plain", new byte[] {'a', (byte) 0xe9}), WAITS);
        assertEquals(422, text.status());
        Done cut = serve(json("{"), WAITS);
        assertEquals(422, cut.status());
        assertEquals("json_invalid", cut.detail().at("type").asText().orElseThrow());
    }

    @Test
    void aNumberOfMoreDigitsThanARequestMayHoldIsRefusedUnread() throws Exception {
        String most = "7".repeat(Serving.DIGITS);
        Done read = serve(json("[" + most + ",-" + most + ",0." + "7".repeat(Serving.DIGITS - 1) + ",\"" + most + "7\",1e9999]"), WAITS);
        assertEquals(202, read.status(), read.body());
        for (String number : List.of(most + "7", "-" + most + "7", "0." + most, most + "7e1", "1." + most + "E-3", "1e10000", "1E-10000")) {
            Done done = serve(json("{\"n\":[" + number + "]}"), WAITS);
            assertEquals(422, done.status(), done.body());
            assertEquals("json_invalid", done.detail().at("type").asText().orElseThrow());
            assertTrue(done.body().length() < 400, "the message doesn't repeat the number");
            assertEquals(null, done.seen());
        }
        MockHttpServletRequest request = plain("a");
        request.setParameter("count", most + "7");
        Done query = serve(request, WAITS);
        assertEquals(422, query.status(), query.body());
        same("[\"query\",\"count\"]", query.detail().at("loc"));
        assertFalse(query.body().contains(most));
    }
}
