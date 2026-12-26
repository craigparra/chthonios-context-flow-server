package flows.demo.runtime;

import java.math.BigDecimal;
import java.math.BigInteger;
import java.time.Instant;
import java.time.LocalDate;
import java.time.LocalTime;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.UUID;
import java.util.function.Function;
import java.util.regex.Pattern;

/**
 * A type from JSON and to JSON, as the flow language reads and writes it. `read` refuses JSON that isn't a value of
 * the type with an `IllegalArgumentException` that says where, by a path from `$`.
 */
public interface Wire<T> {
    T read(Json j, String path);

    Json write(T value);

    /** A value from JSON, the path starting at `$`. */
    default T read(Json j) {
        return read(j, "$");
    }

    /** Whether a value is one of the type all the way down: it is written, and what is written is read. */
    default boolean holds(T value) {
        try {
            read(write(value), "$");
            return true;
        } catch (RuntimeException notOne) {
            return false;
        }
    }

    /** Writes a value this wire is known to be for, where the compiler can't see that it is. */
    @SuppressWarnings("unchecked")
    default Json writeAny(Object value) {
        return write((T) value);
    }

    static IllegalArgumentException wrong(String path, String expected, Json found) {
        return new IllegalArgumentException(path + ": expected " + expected + ", got " + found.shown());
    }

    /** A wire from the two functions. */
    static <T> Wire<T> of(java.util.function.BiFunction<Json, String, T> read, Function<T, Json> write) {
        return new Wire<>() {
            @Override
            public T read(Json j, String path) {
                return read.apply(j, path);
            }

            @Override
            public Json write(T value) {
                return write.apply(value);
            }
        };
    }

    /** A wire for a type that reads its own text: a scalar that JSON holds as text. */
    private static <T> Wire<T> texted(String expected, Function<String, Optional<T>> parse, Function<T, String> text) {
        return of((j, path) -> j.asText().flatMap(parse).orElseThrow(() -> wrong(path, expected, j)), value -> Json.of(text.apply(value)));
    }

    Wire<Boolean> BOOL = of((j, path) -> j.asBool().orElseThrow(() -> wrong(path, "a Bool", j)), Json::of);

    Wire<String> TEXT = of((j, path) -> j.asText().orElseThrow(() -> wrong(path, "Text", j)), Json::of);

    /** Any JSON. */
    Wire<Json> JSON = of((j, path) -> j, value -> value);

    /** A whole number of any size is exact in JSON up to this, either way. Beyond it, it is written as its digits in text. */
    BigInteger EXACT = BigInteger.TWO.pow(53);

    Pattern DIGITS = Pattern.compile("-?(0|[1-9][0-9]*)");

    /** A whole number: a JSON number with no fraction, or, beyond 2**53 either way, its digits as text. */
    Wire<BigInteger> INT = of(
        (j, path) -> {
            if (j.asInt().isPresent()) {
                return j.asInt().get();
            }
            if (j.asText().isPresent() && DIGITS.matcher(j.asText().get()).matches() && !j.asText().get().equals("-0")) {
                BigInteger found = new BigInteger(j.asText().get());
                if (found.abs().compareTo(EXACT) > 0) {
                    return found;
                }
            }
            throw wrong(path, "an Int", j);
        },
        value -> value.abs().compareTo(EXACT) <= 0 ? Json.of(value) : Json.of(value.toString()));

    /** A whole number from `least` to `greatest`. */
    static Wire<BigInteger> sized(String name, String least, String greatest) {
        BigInteger low = new BigInteger(least);
        BigInteger high = new BigInteger(greatest);
        return of(
            (j, path) -> {
                BigInteger number = INT.read(j, path);
                if (number.compareTo(low) < 0 || number.compareTo(high) > 0) {
                    throw new IllegalArgumentException(
                        path + ": expected " + name + ", from " + least + " to " + greatest + ", got " + number + ", which is outside it");
                }
                return number;
            },
            INT::write);
    }

    Wire<BigInteger> INT8 = sized("Int8", "-128", "127");
    Wire<BigInteger> INT16 = sized("Int16", "-32768", "32767");
    Wire<BigInteger> INT32 = sized("Int32", "-2147483648", "2147483647");
    Wire<BigInteger> INT64 = sized("Int64", "-9223372036854775808", "9223372036854775807");
    Wire<BigInteger> UINT8 = sized("UInt8", "0", "255");
    Wire<BigInteger> UINT16 = sized("UInt16", "0", "65535");
    Wire<BigInteger> UINT32 = sized("UInt32", "0", "4294967295");
    Wire<BigInteger> UINT64 = sized("UInt64", "0", "18446744073709551615");

    Wire<BigDecimal> DECIMAL = texted("a Decimal as text, like \"12.50\"", Scalars::parseDecimal, Scalars::decimalText);

    Wire<Double> FLOAT64 = of(
        (j, path) -> {
            try {
                return Scalars.float64OfJson(j);
            } catch (IllegalArgumentException refused) {
                throw new IllegalArgumentException(path + ": " + refused.getMessage());
            }
        },
        Scalars::float64Json);

    Wire<Float> FLOAT32 = of(
        (j, path) -> {
            try {
                return Scalars.float32OfJson(j);
            } catch (IllegalArgumentException refused) {
                throw new IllegalArgumentException(path + ": " + refused.getMessage());
            }
        },
        Scalars::float32Json);

    Wire<Bytes> BYTES = texted("Bytes, as Base64 with its padding", Bytes::fromBase64, Bytes::toBase64);
    Wire<LocalDate> DATE = texted("a Date, as \"2026-12-23\"", Scalars::parseDate, Scalars::dateText);
    Wire<LocalTime> TIME = texted("a Time, as \"13:05:00\" or \"13:05:00.5\"", Scalars::parseTime, Scalars::timeText);
    Wire<Instant> INSTANT =
        texted("an Instant, as \"2026-12-23T13:05:00Z\", in years 1 to 9999", Scalars::parseInstant, Scalars::instantText);
    Wire<Duration> DURATION = texted("a Duration, as \"PT90S\" or \"-PT0.5S\"", Duration::parse, Duration::toString);
    Wire<UUID> UUID = texted("a Uuid, as \"123e4567-e89b-12d3-a456-426614174000\"", Scalars::parseUuid, java.util.UUID::toString);
    Wire<Uri> URI = texted("a Uri: a scheme, a colon, and no space or control character", Uri::parse, Uri::text);

    static <T> Wire<List<T>> list(Wire<T> item) {
        return of(
            (j, path) -> {
                List<Json> items = j.asList().orElseThrow(() -> wrong(path, "a list", j));
                List<T> found = new ArrayList<>(items.size());
                for (int i = 0; i < items.size(); i++) {
                    found.add(item.read(items.get(i), path + "[" + i + "]"));
                }
                return List.copyOf(found);
            },
            values -> {
                List<Json> written = new ArrayList<>(values.size());
                for (T value : values) {
                    written.add(item.write(value));
                }
                return Json.array(written);
            });
    }

    /** An optional: null for none. */
    static <T> Wire<Optional<T>> optional(Wire<T> inner) {
        return of(
            (j, path) -> j.isNull() ? Optional.<T>empty() : Optional.of(inner.read(j, path)),
            value -> value.isPresent() ? inner.write(value.get()) : Json.NULL);
    }

    /** A set, from an array in any order. No element comes twice. It is written in the order of its elements. */
    static <T> Wire<Set<T>> set(Wire<T> item) {
        return of(
            (j, path) -> {
                List<Json> items = j.asList().orElseThrow(() -> wrong(path, "an array", j));
                List<T> found = new ArrayList<>(items.size());
                for (int i = 0; i < items.size(); i++) {
                    found.add(item.read(items.get(i), path + "[" + i + "]"));
                }
                Set<T> set = Ops.toSet(found);
                if (set.size() != found.size()) {
                    throw new IllegalArgumentException(path + ": an element appears twice");
                }
                return set;
            },
            values -> {
                List<Json> written = new ArrayList<>(values.size());
                for (T value : Ops.toSet(new ArrayList<>(values))) {
                    written.add(item.write(value));
                }
                return Json.array(written);
            });
    }

    /** A map: an object when its keys are text (`named`), or else an array of keys and values. No key comes twice.
    It is written in the order of its keys. */
    static <K, V> Wire<Map<K, V>> map(Wire<K> key, Wire<V> value, boolean named) {
        return of(
            (j, path) -> {
                Map<K, V> found = new LinkedHashMap<>();
                if (named) {
                    for (Map.Entry<String, Json> entry : object(j, path).entrySet()) {
                        K k = key.read(Json.of(entry.getKey()), path + "." + entry.getKey());
                        if (found.containsKey(k)) {
                            throw new IllegalArgumentException(path + ": the key " + k + " appears twice");
                        }
                        found.put(k, value.read(entry.getValue(), path + "." + entry.getKey()));
                    }
                } else {
                    List<Json> entries = j.asList().orElseThrow(() -> wrong(path, "an array of keys and values", j));
                    for (int i = 0; i < entries.size(); i++) {
                        Json entry = entries.get(i);
                        if (entry.get("key").isEmpty() || entry.get("value").isEmpty()) {
                            throw wrong(path + "[" + i + "]", "an object with a key and a value", entry);
                        }
                        K k = key.read(entry.at("key"), path + "[" + i + "].key");
                        V v = value.read(entry.at("value"), path + "[" + i + "].value");
                        if (found.containsKey(k)) {
                            throw new IllegalArgumentException(path + ": the key " + k + " appears twice");
                        }
                        found.put(k, v);
                    }
                }
                return Ops.toMap(found);
            },
            values -> {
                Map<K, V> ordered = Ops.toMap(values);
                if (named) {
                    Map<String, Json> written = new LinkedHashMap<>();
                    for (Map.Entry<K, V> entry : ordered.entrySet()) {
                        written.put(key.write(entry.getKey()).asText().orElseThrow(), value.write(entry.getValue()));
                    }
                    return Json.object(written);
                }
                List<Json> written = new ArrayList<>(ordered.size());
                for (Map.Entry<K, V> entry : ordered.entrySet()) {
                    Map<String, Json> one = new LinkedHashMap<>();
                    one.put("key", key.write(entry.getKey()));
                    one.put("value", value.write(entry.getValue()));
                    written.add(Json.object(one));
                }
                return Json.array(written);
            });
    }

    /** The fields of an object. */
    static Map<String, Json> object(Json j, String path) {
        return j.asObject().orElseThrow(() -> wrong(path, "an object", j));
    }

    /** A field every value has. */
    static <T> T field(Map<String, Json> o, String name, String path, Wire<T> read) {
        Json held = o.get(name);
        if (held == null) {
            throw new IllegalArgumentException(path + ": the field " + name + " is missing");
        }
        return read.read(held, path + "." + name);
    }

    /** An optional field, which may be left out. */
    static <T> Optional<T> optionalField(Map<String, Json> o, String name, String path, Wire<T> read) {
        Json held = o.get(name);
        return held == null || held.isNull() ? Optional.empty() : Optional.of(read.read(held, path + "." + name));
    }

    /** The case of a union: the tag of an object that has one of these. */
    static String tagged(Json j, String path, List<String> cases) {
        Optional<String> tag = j.get("tag").flatMap(Json::asText);
        if (tag.isEmpty()) {
            throw wrong(path, "an object with a tag, one of " + cases, j);
        }
        if (!cases.contains(tag.get())) {
            throw new IllegalArgumentException(path + ": unknown case " + tag.get() + ": expected one of " + cases);
        }
        return tag.get();
    }

    /** What a case carries. */
    static <T> T carried(Json j, String name, String path, Wire<T> read) {
        Json held = j.get("value").orElseThrow(() -> new IllegalArgumentException(path + ": the case " + name + " needs a value"));
        return read.read(held, path + ".value");
    }

    /** A case that carries nothing, as JSON. */
    static Json tag(String name) {
        return Json.object(Map.of("tag", Json.of(name)));
    }

    /** A case and what it carries, as JSON. */
    static Json tag(String name, Json value) {
        return Json.object(Map.of("tag", Json.of(name), "value", value));
    }
}
