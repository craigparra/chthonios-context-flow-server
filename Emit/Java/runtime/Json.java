package flows.demo.runtime;

import java.math.BigDecimal;
import java.math.BigInteger;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.TreeMap;

/**
 * Any JSON, as the flow language reads and writes it. Two are equal when their compact texts are: an object's names
 * are in order, and each number has one form. A number with a point or an exponent is kept exactly. Text that isn't
 * JSON, and an object with a name twice, aren't read.
 */
public final class Json {
    /** What kind of JSON a value is. */
    public enum Kind { NULL, BOOL, NUMBER, TEXT, ARRAY, OBJECT }

    public static final Json NULL = new Json(Kind.NULL, null);
    public static final Json TRUE = new Json(Kind.BOOL, Boolean.TRUE);
    public static final Json FALSE = new Json(Kind.BOOL, Boolean.FALSE);

    private final Kind kind;
    private final Object held;
    private String text;

    private Json(Kind kind, Object held) {
        this.kind = kind;
        this.held = held;
    }

    public static Json of(boolean value) {
        return value ? TRUE : FALSE;
    }

    public static Json of(String value) {
        return new Json(Kind.TEXT, sound(value));
    }

    public static Json of(BigInteger value) {
        return new Json(Kind.NUMBER, new BigDecimal(value));
    }

    public static Json of(BigDecimal value) {
        return new Json(Kind.NUMBER, value);
    }

    public static Json of(long value) {
        return new Json(Kind.NUMBER, BigDecimal.valueOf(value));
    }

    public static Json array(List<Json> items) {
        return new Json(Kind.ARRAY, List.copyOf(items));
    }

    /** An object. Its names are kept in the order of their code points, whatever order they are given in. */
    public static Json object(Map<String, Json> fields) {
        TreeMap<String, Json> sorted = new TreeMap<>(Json::compareText);
        for (Map.Entry<String, Json> field : fields.entrySet()) {
            sorted.put(sound(field.getKey()), field.getValue());
        }
        return new Json(Kind.OBJECT, Collections.unmodifiableMap(new LinkedHashMap<>(sorted)));
    }

    public Kind kind() {
        return kind;
    }

    public boolean isNull() {
        return kind == Kind.NULL;
    }

    public Optional<Boolean> asBool() {
        return kind == Kind.BOOL ? Optional.of((Boolean) held) : Optional.empty();
    }

    public Optional<BigDecimal> asNumber() {
        return kind == Kind.NUMBER ? Optional.of((BigDecimal) held) : Optional.empty();
    }

    /** The whole number, when this is a number that is whole however it is written: 1.0 is 1. */
    public Optional<BigInteger> asInt() {
        if (kind != Kind.NUMBER) {
            return Optional.empty();
        }
        BigDecimal number = (BigDecimal) held;
        return number.remainder(BigDecimal.ONE).signum() == 0 ? Optional.of(number.toBigInteger()) : Optional.empty();
    }

    public Optional<String> asText() {
        return kind == Kind.TEXT ? Optional.of((String) held) : Optional.empty();
    }

    @SuppressWarnings("unchecked")
    public Optional<List<Json>> asList() {
        return kind == Kind.ARRAY ? Optional.of((List<Json>) held) : Optional.empty();
    }

    /** An object's fields, in the order of their names. */
    @SuppressWarnings("unchecked")
    public Optional<Map<String, Json>> asObject() {
        return kind == Kind.OBJECT ? Optional.of((Map<String, Json>) held) : Optional.empty();
    }

    /** The value of an object's name, or nothing when this isn't an object or has no such name. */
    public Optional<Json> get(String name) {
        return asObject().flatMap(fields -> Optional.ofNullable(fields.get(name)));
    }

    /** The value of an object's name, which a file the generator wrote always has. */
    public Json at(String name) {
        return get(name).orElseThrow(() -> new IllegalArgumentException("no " + name + " in " + shown()));
    }

    /** How deep arrays and objects nest, at most, as in Lean. */
    private static final int DEEPEST = 10_000;

    /** The highest exponent of a number, as in Lean. One below zero has no limit but what a `BigDecimal` holds. */
    private static final BigInteger HIGHEST = BigInteger.valueOf(100_000);

    /** The JSON a text holds. Text that isn't JSON is refused. */
    public static Json parse(String text) {
        Reader reader = new Reader(text);
        reader.space();
        Json found = reader.value();
        reader.space();
        if (reader.at < text.length()) {
            throw reader.wrong("expected the end of the JSON");
        }
        return found;
    }

    /** The JSON a text holds, or nothing when it isn't JSON. */
    public static Optional<Json> tryParse(String text) {
        try {
            return Optional.of(parse(text));
        } catch (IllegalArgumentException notJson) {
            return Optional.empty();
        }
    }

    /** The compact text: no space, an object's names in order, and each number in one form. */
    public String text() {
        if (text == null) {
            StringBuilder out = new StringBuilder();
            write(out);
            text = out.toString();
        }
        return text;
    }

    /** The compact text, cut short for a message. */
    public String shown() {
        String all = text();
        return all.codePointCount(0, all.length()) > 60 ? all.substring(0, all.offsetByCodePoints(0, 60)) + "…" : all;
    }

    @Override
    public boolean equals(Object other) {
        return other instanceof Json json && text().equals(json.text());
    }

    @Override
    public int hashCode() {
        return text().hashCode();
    }

    @Override
    public String toString() {
        return text();
    }

    /** Writes the compact text. It keeps what is still to write in a list of its own and never calls itself, so a
    value that nests deep can't use up the machine's stack. */
    @SuppressWarnings("unchecked")
    private void write(StringBuilder out) {
        ArrayDeque<Object> waiting = new ArrayDeque<>();
        waiting.push(this);
        while (!waiting.isEmpty()) {
            Object next = waiting.pop();
            if (next instanceof String mark) {
                out.append(mark);
                continue;
            }
            Json json = (Json) next;
            switch (json.kind) {
                case NULL -> out.append("null");
                case BOOL -> out.append((Boolean) json.held ? "true" : "false");
                case NUMBER -> out.append(numberText((BigDecimal) json.held));
                case TEXT -> writeText(out, (String) json.held);
                case ARRAY -> {
                    List<Json> items = (List<Json>) json.held;
                    out.append('[');
                    waiting.push("]");
                    for (int i = items.size() - 1; i >= 0; i--) {
                        waiting.push(items.get(i));
                        if (i > 0) {
                            waiting.push(",");
                        }
                    }
                }
                case OBJECT -> {
                    List<Map.Entry<String, Json>> fields = new ArrayList<>(((Map<String, Json>) json.held).entrySet());
                    out.append('{');
                    waiting.push("}");
                    for (int i = fields.size() - 1; i >= 0; i--) {
                        StringBuilder name = new StringBuilder(i > 0 ? "," : "");
                        writeText(name, fields.get(i).getKey());
                        waiting.push(fields.get(i).getValue());
                        waiting.push(name.append(':').toString());
                    }
                }
            }
        }
    }

    private static void writeText(StringBuilder out, String value) {
        out.append('"');
        for (int i = 0; i < value.length(); i++) {
            char c = value.charAt(i);
            switch (c) {
                case '"' -> out.append("\\\"");
                case '\\' -> out.append("\\\\");
                case '\n' -> out.append("\\n");
                case '\r' -> out.append("\\r");
                default -> {
                    if (c < ' ') {
                        out.append("\\u00").append(Character.forDigit(c >> 4, 16)).append(Character.forDigit(c & 15, 16));
                    } else {
                        out.append(c);
                    }
                }
            }
        }
        out.append('"');
    }

    /** A number as the flow language writes one: its digits whole when it is whole, and no zero at the end. */
    static String numberText(BigDecimal number) {
        if (number.signum() == 0) {
            return "0";
        }
        if (number.scale() <= 0) {
            return number.toBigIntegerExact().toString();
        }
        BigInteger mantissa = number.unscaledValue();
        int exponent = number.scale();
        String sign = mantissa.signum() < 0 ? "-" : "";
        BigInteger size = mantissa.abs();
        int shift = Math.min(9 + size.toString().length() - exponent, 0);
        BigInteger unit = BigInteger.TEN.pow(exponent + shift);
        BigInteger[] parts = size.divideAndRemainder(unit);
        if (parts[1].signum() == 0 && shift == 0) {
            return sign + parts[0];
        }
        String low = unit.add(parts[1]).toString().substring(1);
        int end = low.length();
        while (end > 0 && low.charAt(end - 1) == '0') {
            end--;
        }
        return sign + parts[0] + "." + low.substring(0, end) + (shift != 0 ? "e" + shift : "");
    }

    /** The text with U+FFFD for each half of a surrogate pair that came without its other half. */
    static String sound(String value) {
        boolean whole = true;
        for (int i = 0; i < value.length(); i++) {
            char c = value.charAt(i);
            if (Character.isHighSurrogate(c) && i + 1 < value.length() && Character.isLowSurrogate(value.charAt(i + 1))) {
                i++;
            } else if (Character.isSurrogate(c)) {
                whole = false;
                break;
            }
        }
        if (whole) {
            return value;
        }
        StringBuilder out = new StringBuilder();
        for (int i = 0; i < value.length(); i++) {
            char c = value.charAt(i);
            if (Character.isHighSurrogate(c) && i + 1 < value.length() && Character.isLowSurrogate(value.charAt(i + 1))) {
                out.append(c).append(value.charAt(++i));
            } else {
                out.append(Character.isSurrogate(c) ? '\ufffd' : c);
            }
        }
        return out.toString();
    }

    /** The order of two texts by their code points, which isn't the order of Java's `char`s. */
    public static int compareText(String a, String b) {
        int i = 0;
        int j = 0;
        while (i < a.length() && j < b.length()) {
            int x = a.codePointAt(i);
            int y = b.codePointAt(j);
            if (x != y) {
                return Integer.compare(x, y);
            }
            i += Character.charCount(x);
            j += Character.charCount(y);
        }
        return Integer.compare(a.length() - i, b.length() - j);
    }

    private static final class Reader {
        private final String text;
        private int at;

        Reader(String text) {
            this.text = text;
        }

        IllegalArgumentException wrong(String what) {
            return new IllegalArgumentException("not JSON, at " + at + ": " + what);
        }

        void space() {
            while (at < text.length() && " \t\n\r".indexOf(text.charAt(at)) >= 0) {
                at++;
            }
        }

        /** An object or an array that is still being read. */
        private static final class Unclosed {
            final TreeMap<String, Json> fields;
            final List<Json> items;
            String name;

            Unclosed(boolean object) {
                fields = object ? new TreeMap<>(Json::compareText) : null;
                items = object ? null : new ArrayList<>();
            }
        }

        /** One value. It keeps what is unclosed in a list of its own and never calls itself, so text that nests deep
        can't use up the machine's stack. */
        Json value() {
            ArrayDeque<Unclosed> unclosed = new ArrayDeque<>();
            while (true) {
                space();
                if (at >= text.length()) {
                    throw wrong("it ends too soon");
                }
                char c = text.charAt(at);
                Json found;
                if (c == '{' || c == '[') {
                    if (unclosed.size() >= DEEPEST) {
                        throw wrong("it nests deeper than " + DEEPEST + " levels");
                    }
                    at++;
                    space();
                    if (at < text.length() && text.charAt(at) == (c == '{' ? '}' : ']')) {
                        at++;
                        found = c == '{' ? new Json(Kind.OBJECT, Collections.unmodifiableMap(new LinkedHashMap<String, Json>()))
                            : new Json(Kind.ARRAY, List.of());
                    } else {
                        Unclosed inner = new Unclosed(c == '{');
                        unclosed.push(inner);
                        if (inner.fields != null) {
                            name(inner);
                        }
                        continue;
                    }
                } else {
                    found = plain(c);
                }
                while (true) {
                    Unclosed outer = unclosed.peek();
                    if (outer == null) {
                        return found;
                    }
                    if (outer.fields != null) {
                        if (outer.fields.put(outer.name, found) != null) {
                            throw wrong("the name " + outer.name + " comes twice in an object");
                        }
                        space();
                        if (at < text.length() && text.charAt(at) == ',') {
                            at++;
                            name(outer);
                            break;
                        } else if (at < text.length() && text.charAt(at) == '}') {
                            at++;
                            unclosed.pop();
                            found = new Json(Kind.OBJECT, Collections.unmodifiableMap(new LinkedHashMap<>(outer.fields)));
                        } else {
                            throw wrong("expected a comma or the end of the object");
                        }
                    } else {
                        outer.items.add(found);
                        space();
                        if (at < text.length() && text.charAt(at) == ',') {
                            at++;
                            break;
                        } else if (at < text.length() && text.charAt(at) == ']') {
                            at++;
                            unclosed.pop();
                            found = new Json(Kind.ARRAY, List.copyOf(outer.items));
                        } else {
                            throw wrong("expected a comma or the end of the array");
                        }
                    }
                }
            }
        }

        /** The name of an object's next field, and its colon. */
        void name(Unclosed object) {
            space();
            if (at >= text.length() || text.charAt(at) != '"') {
                throw wrong("expected a name");
            }
            object.name = string();
            space();
            if (at >= text.length() || text.charAt(at) != ':') {
                throw wrong("expected a colon");
            }
            at++;
        }

        /** A value that holds no other. */
        Json plain(char c) {
            if (c == '"') {
                return new Json(Kind.TEXT, string());
            }
            if (c == '-' || (c >= '0' && c <= '9')) {
                return number();
            }
            if (text.startsWith("true", at)) {
                at += 4;
                return TRUE;
            }
            if (text.startsWith("false", at)) {
                at += 5;
                return FALSE;
            }
            if (text.startsWith("null", at)) {
                at += 4;
                return NULL;
            }
            throw wrong("unexpected " + c);
        }

        String string() {
            at++;
            StringBuilder out = new StringBuilder();
            while (true) {
                if (at >= text.length()) {
                    throw wrong("the text has no end");
                }
                char c = text.charAt(at++);
                if (c == '"') {
                    return sound(out.toString());
                }
                if (c < ' ') {
                    throw wrong("a control character in text");
                }
                if (c != '\\') {
                    out.append(c);
                    continue;
                }
                if (at >= text.length()) {
                    throw wrong("the text has no end");
                }
                char escaped = text.charAt(at++);
                switch (escaped) {
                    case '"' -> out.append('"');
                    case '\\' -> out.append('\\');
                    case '/' -> out.append('/');
                    case 'b' -> out.append('\b');
                    case 'f' -> out.append('\f');
                    case 'n' -> out.append('\n');
                    case 'r' -> out.append('\r');
                    case 't' -> out.append('\t');
                    case 'u' -> {
                        if (at + 4 > text.length()) {
                            throw wrong("an escape that is cut short");
                        }
                        int code = 0;
                        for (int i = 0; i < 4; i++) {
                            int digit = Character.digit(text.charAt(at + i), 16);
                            if (digit < 0 || text.charAt(at + i) > 'f') {
                                throw wrong("an escape that isn't four hex digits");
                            }
                            code = code * 16 + digit;
                        }
                        at += 4;
                        out.append((char) code);
                    }
                    default -> throw wrong("an escape JSON doesn't have");
                }
            }
        }

        Json number() {
            int start = at;
            if (text.charAt(at) == '-') {
                at++;
            }
            if (at >= text.length()) {
                throw wrong("a number that is cut short");
            }
            if (text.charAt(at) == '0') {
                at++;
            } else if (text.charAt(at) >= '1' && text.charAt(at) <= '9') {
                digits();
            } else {
                throw wrong("expected a digit");
            }
            if (at < text.length() && text.charAt(at) == '.') {
                at++;
                digits();
            }
            if (at < text.length() && (text.charAt(at) == 'e' || text.charAt(at) == 'E')) {
                at++;
                boolean below = at < text.length() && text.charAt(at) == '-';
                if (at < text.length() && (text.charAt(at) == '+' || text.charAt(at) == '-')) {
                    at++;
                }
                int exponent = at;
                digits();
                if (!below && new BigInteger(text.substring(exponent, at)).compareTo(HIGHEST) > 0) {
                    throw wrong("a number whose exponent is above " + HIGHEST);
                }
            }
            try {
                return new Json(Kind.NUMBER, new BigDecimal(text.substring(start, at)));
            } catch (NumberFormatException tooLong) {
                throw wrong("a number whose exponent is out of reach");
            }
        }

        void digits() {
            int start = at;
            while (at < text.length() && text.charAt(at) >= '0' && text.charAt(at) <= '9') {
                at++;
            }
            if (at == start) {
                throw wrong("expected a digit");
            }
        }
    }
}
