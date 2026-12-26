package flows.demo.runtime;

import java.math.BigDecimal;
import java.math.BigInteger;
import java.math.RoundingMode;
import java.time.Instant;
import java.time.LocalDate;
import java.time.LocalTime;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.UUID;
import java.util.function.BiFunction;
import java.util.function.Function;

/**
 * The flow language's built-in operations, each as the flow language computes it. Every one is total: where there
 * is no answer, it gives an empty `Optional`. Text is counted and cut in code points, never in Java's `char`s, and
 * `upper` and `lower` change only a to z.
 */
public final class Ops {
    private Ops() {}

    private static final BigInteger BILLION = BigInteger.valueOf(1_000_000_000L);

    /** A whole number brought into 0 to `length`. */
    static int clamp(BigInteger at, int length) {
        if (at.signum() <= 0) {
            return 0;
        }
        return at.compareTo(BigInteger.valueOf(length)) >= 0 ? length : at.intValue();
    }

    /** `a / b` rounded down. `b` isn't 0. */
    static BigInteger floorDiv(BigInteger a, BigInteger b) {
        BigInteger[] parts = a.divideAndRemainder(b);
        return parts[1].signum() != 0 && parts[1].signum() != b.signum() ? parts[0].subtract(BigInteger.ONE) : parts[0];
    }

    // Text

    /** How many code points a text has. */
    public static BigInteger size(String text) {
        return BigInteger.valueOf(text.codePointCount(0, text.length()));
    }

    public static BigInteger size(Bytes bytes) {
        return BigInteger.valueOf(bytes.length());
    }

    public static BigInteger size(Map<?, ?> entries) {
        return BigInteger.valueOf(entries.size());
    }

    public static BigInteger size(Set<?> items) {
        return BigInteger.valueOf(items.size());
    }

    public static BigInteger size(List<?> items) {
        return BigInteger.valueOf(items.size());
    }

    public static String concat(String a, String b) {
        return a + b;
    }

    public static Bytes concat(Bytes a, Bytes b) {
        return a.concat(b);
    }

    public static <T> List<T> concat(List<T> a, List<T> b) {
        List<T> both = new ArrayList<>(a.size() + b.size());
        both.addAll(a);
        both.addAll(b);
        return Collections.unmodifiableList(both);
    }

    /** The pieces between each delimiter, empty ones too. An empty delimiter gives the text whole. */
    public static List<String> split(String text, String delimiter) {
        if (delimiter.isEmpty()) {
            return List.of(text);
        }
        List<String> pieces = new ArrayList<>();
        int from = 0;
        while (true) {
            int at = text.indexOf(delimiter, from);
            if (at < 0) {
                pieces.add(text.substring(from));
                return Collections.unmodifiableList(pieces);
            }
            pieces.add(text.substring(from, at));
            from = at + delimiter.length();
        }
    }

    public static String join(List<String> parts, String delimiter) {
        return String.join(delimiter, parts);
    }

    /** The text without the spaces, tabs and line ends at its two ends. */
    public static String trim(String text) {
        int start = 0;
        int end = text.length();
        while (start < end && " \t\r\n".indexOf(text.charAt(start)) >= 0) {
            start++;
        }
        while (end > start && " \t\r\n".indexOf(text.charAt(end - 1)) >= 0) {
            end--;
        }
        return text.substring(start, end);
    }

    /** The text with each `old`, left to right, become `fresh`. An empty `old` changes nothing. */
    public static String replace(String text, String old, String fresh) {
        return old.isEmpty() ? text : text.replace(old, fresh);
    }

    /** The code points from `start` up to and not `end`, each brought into what is there. */
    public static String slice(String text, BigInteger start, BigInteger end) {
        int count = text.codePointCount(0, text.length());
        int from = clamp(start, count);
        int to = clamp(end, count);
        return from >= to ? "" : text.substring(text.offsetByCodePoints(0, from), text.offsetByCodePoints(0, to));
    }

    public static Bytes slice(Bytes bytes, BigInteger start, BigInteger end) {
        return bytes.slice(start, end);
    }

    /** Where `part` first starts in the text, counting code points from 0, or nothing when it is nowhere. */
    public static Optional<BigInteger> indexOf(String text, String part) {
        int at = text.indexOf(part);
        return at < 0 ? Optional.empty() : Optional.of(BigInteger.valueOf(text.codePointCount(0, at)));
    }

    /** Where `item` first is in the list, counting from 0, or nothing when it is nowhere. */
    public static <T> Optional<BigInteger> indexOf(List<T> items, T item) {
        int at = items.indexOf(item);
        return at < 0 ? Optional.empty() : Optional.of(BigInteger.valueOf(at));
    }

    /** Each code point of the text, as a text of its own. */
    public static List<String> chars(String text) {
        List<String> each = new ArrayList<>();
        for (int i = 0; i < text.length(); ) {
            int point = text.codePointAt(i);
            each.add(new String(Character.toChars(point)));
            i += Character.charCount(point);
        }
        return Collections.unmodifiableList(each);
    }

    /** The text with a to z as A to Z, and every other character as it is. */
    public static String upper(String text) {
        StringBuilder out = new StringBuilder(text.length());
        for (int i = 0; i < text.length(); i++) {
            char c = text.charAt(i);
            out.append(c >= 'a' && c <= 'z' ? (char) (c - 32) : c);
        }
        return out.toString();
    }

    /** The text with A to Z as a to z, and every other character as it is. */
    public static String lower(String text) {
        StringBuilder out = new StringBuilder(text.length());
        for (int i = 0; i < text.length(); i++) {
            char c = text.charAt(i);
            out.append(c >= 'A' && c <= 'Z' ? (char) (c + 32) : c);
        }
        return out.toString();
    }

    public static String toText(BigInteger number) {
        return number.toString();
    }

    public static String toText(boolean value) {
        return value ? "true" : "false";
    }

    public static String toText(Json j) {
        return j.text();
    }

    public static String toText(BigDecimal value) {
        return Scalars.decimalText(value);
    }

    public static String toText(UUID id) {
        return id.toString();
    }

    public static String toText(Uri uri) {
        return uri.text();
    }

    /** The whole number the text spells with the digits 0 to 9, after a `-` or none, or nothing. */
    public static Optional<BigInteger> parseInt(String text) {
        String digits = text.startsWith("-") ? text.substring(1) : text;
        if (digits.isEmpty()) {
            return Optional.empty();
        }
        for (int i = 0; i < digits.length(); i++) {
            if (digits.charAt(i) < '0' || digits.charAt(i) > '9') {
                return Optional.empty();
            }
        }
        return Optional.of(new BigInteger(text));
    }

    // Lists

    /** The element at `at`, counting from 0, or nothing when there is none there. */
    public static <T> Optional<T> get(List<T> items, BigInteger at) {
        return at.signum() >= 0 && at.compareTo(BigInteger.valueOf(items.size())) < 0 ? Optional.of(items.get(at.intValue())) : Optional.empty();
    }

    public static <T> Optional<T> first(List<T> items) {
        return items.isEmpty() ? Optional.empty() : Optional.of(items.get(0));
    }

    public static <T> Optional<T> last(List<T> items) {
        return items.isEmpty() ? Optional.empty() : Optional.of(items.get(items.size() - 1));
    }

    /** The first `count`, `count` being brought into the list. */
    public static <T> List<T> take(List<T> items, BigInteger count) {
        return List.copyOf(items.subList(0, clamp(count, items.size())));
    }

    /** All but the first `count`, `count` being brought into the list. */
    public static <T> List<T> drop(List<T> items, BigInteger count) {
        return List.copyOf(items.subList(clamp(count, items.size()), items.size()));
    }

    public static <T> List<T> reverse(List<T> items) {
        List<T> turned = new ArrayList<>(items);
        Collections.reverse(turned);
        return Collections.unmodifiableList(turned);
    }

    /** The list in order. Equal elements keep the order they had. */
    public static <T> List<T> sort(List<T> items) {
        List<T> sorted = new ArrayList<>(items);
        sorted.sort(Order::compare);
        return Collections.unmodifiableList(sorted);
    }

    /** The list in the order of its keys, `keys` being as long as it. Elements with equal keys keep the order they had. */
    public static <T> List<T> sortBy(List<T> items, List<?> keys) {
        List<Integer> places = new ArrayList<>(items.size());
        for (int i = 0; i < items.size(); i++) {
            places.add(i);
        }
        places.sort((a, b) -> Order.compare(keys.get(a), keys.get(b)));
        List<T> sorted = new ArrayList<>(items.size());
        for (int place : places) {
            sorted.add(items.get(place));
        }
        return Collections.unmodifiableList(sorted);
    }

    /** The whole numbers from `from` up to and not `to`. */
    public static List<BigInteger> range(BigInteger from, BigInteger to) {
        List<BigInteger> numbers = new ArrayList<>();
        for (BigInteger at = from; at.compareTo(to) < 0; at = at.add(BigInteger.ONE)) {
            numbers.add(at);
        }
        return Collections.unmodifiableList(numbers);
    }

    public static BigInteger sum(List<BigInteger> numbers) {
        BigInteger total = BigInteger.ZERO;
        for (BigInteger number : numbers) {
            total = total.add(number);
        }
        return total;
    }

    public static <T> List<T> flatten(List<List<T>> lists) {
        List<T> all = new ArrayList<>();
        for (List<T> list : lists) {
            all.addAll(list);
        }
        return Collections.unmodifiableList(all);
    }

    /** The list without the later copies of an element. */
    public static <T> List<T> distinct(List<T> items) {
        List<T> kept = new ArrayList<>();
        for (T item : items) {
            if (!kept.contains(item)) {
                kept.add(item);
            }
        }
        return Collections.unmodifiableList(kept);
    }

    /** A pair of each element of the two lists, as far as the shorter goes. */
    public static <A, B, P> List<P> zip(List<A> firsts, List<B> seconds, BiFunction<A, B, P> pair) {
        List<P> pairs = new ArrayList<>();
        for (int i = 0; i < firsts.size() && i < seconds.size(); i++) {
            pairs.add(pair.apply(firsts.get(i), seconds.get(i)));
        }
        return Collections.unmodifiableList(pairs);
    }

    // Whole numbers

    /** `a` divided by `b` and rounded down, or nothing when `b` is 0. */
    public static Optional<BigInteger> div(BigInteger a, BigInteger b) {
        return b.signum() == 0 ? Optional.empty() : Optional.of(floorDiv(a, b));
    }

    /** What is left of `a` after `div(a, b)` of `b`, with the sign of `b`, or nothing when `b` is 0. */
    public static Optional<BigInteger> mod(BigInteger a, BigInteger b) {
        return b.signum() == 0 ? Optional.empty() : Optional.of(a.subtract(floorDiv(a, b).multiply(b)));
    }

    private static Optional<BigInteger> within(BigInteger number, String least, String greatest) {
        return number.compareTo(new BigInteger(least)) >= 0 && number.compareTo(new BigInteger(greatest)) <= 0
            ? Optional.of(number) : Optional.empty();
    }

    /** The number as an Int8, or nothing when it is outside -128 to 127. */
    public static Optional<BigInteger> toInt8(BigInteger number) {
        return within(number, "-128", "127");
    }

    public static Optional<BigInteger> toInt16(BigInteger number) {
        return within(number, "-32768", "32767");
    }

    public static Optional<BigInteger> toInt32(BigInteger number) {
        return within(number, "-2147483648", "2147483647");
    }

    public static Optional<BigInteger> toInt64(BigInteger number) {
        return within(number, "-9223372036854775808", "9223372036854775807");
    }

    public static Optional<BigInteger> toUInt8(BigInteger number) {
        return within(number, "0", "255");
    }

    public static Optional<BigInteger> toUInt16(BigInteger number) {
        return within(number, "0", "65535");
    }

    public static Optional<BigInteger> toUInt32(BigInteger number) {
        return within(number, "0", "4294967295");
    }

    public static Optional<BigInteger> toUInt64(BigInteger number) {
        return within(number, "0", "18446744073709551615");
    }

    // Dates and times

    /** The day that many days on, or nothing when it is outside years 1 to 9999. */
    public static Optional<LocalDate> addDays(LocalDate day, BigInteger days) {
        BigInteger at = BigInteger.valueOf(day.toEpochDay()).add(days);
        return at.compareTo(BigInteger.valueOf(Scalars.LEAST_DAY)) >= 0 && at.compareTo(BigInteger.valueOf(Scalars.GREATEST_DAY)) <= 0
            ? Optional.of(LocalDate.ofEpochDay(at.longValue())) : Optional.empty();
    }

    /** The days from `a` to `b`: below zero when `b` is the earlier. */
    public static BigInteger daysBetween(LocalDate a, LocalDate b) {
        return BigInteger.valueOf(b.toEpochDay() - a.toEpochDay());
    }

    public static BigInteger year(LocalDate day) {
        return BigInteger.valueOf(day.getYear());
    }

    public static BigInteger month(LocalDate day) {
        return BigInteger.valueOf(day.getMonthValue());
    }

    public static BigInteger day(LocalDate day) {
        return BigInteger.valueOf(day.getDayOfMonth());
    }

    /** The day of the week, 1 for Monday to 7 for Sunday. */
    public static BigInteger weekday(LocalDate day) {
        return BigInteger.valueOf(day.getDayOfWeek().getValue());
    }

    public static BigInteger hour(LocalTime time) {
        return BigInteger.valueOf(time.getHour());
    }

    public static BigInteger minute(LocalTime time) {
        return BigInteger.valueOf(time.getMinute());
    }

    public static BigInteger second(LocalTime time) {
        return BigInteger.valueOf(time.getSecond());
    }

    public static BigInteger nanosecond(LocalTime time) {
        return BigInteger.valueOf(time.getNano());
    }

    /** The day of an instant, at UTC. */
    public static LocalDate dateOf(Instant moment) {
        return LocalDate.ofEpochDay(Math.floorDiv(moment.getEpochSecond(), Scalars.SECONDS_PER_DAY));
    }

    /** The time of day of an instant, at UTC. */
    public static LocalTime timeOf(Instant moment) {
        return LocalTime.ofNanoOfDay(Math.floorMod(moment.getEpochSecond(), Scalars.SECONDS_PER_DAY) * Scalars.NANOS_PER_SECOND + moment.getNano());
    }

    /** The instant of a time of a day, at UTC. */
    public static Instant instant(LocalDate day, LocalTime time) {
        return Instant.ofEpochSecond(day.toEpochDay() * Scalars.SECONDS_PER_DAY + time.toSecondOfDay(), time.getNano());
    }

    /** The instant that long after, or nothing when it is outside years 1 to 9999. */
    public static Optional<Instant> addDuration(Instant moment, Duration length) {
        return Scalars.instantOfNanos(Scalars.nanosOf(moment).add(length.nanos()));
    }

    public static Duration seconds(BigInteger number) {
        return Duration.ofSeconds(number);
    }

    public static Duration nanoseconds(BigInteger number) {
        return Duration.ofNanos(number);
    }

    /** Whole seconds, rounded down. */
    public static BigInteger toSeconds(Duration length) {
        return length.seconds();
    }

    public static BigInteger toNanoseconds(Duration length) {
        return length.nanos();
    }

    // Maps and sets. Each is kept in the order of its keys or elements, and none can be changed.

    /** A map of these entries, in the order of its keys. */
    public static <K, V> Map<K, V> toMap(Map<K, V> entries) {
        List<K> keys = new ArrayList<>(entries.keySet());
        keys.sort(Order::compare);
        Map<K, V> ordered = new LinkedHashMap<>();
        for (K key : keys) {
            ordered.put(key, entries.get(key));
        }
        return Collections.unmodifiableMap(ordered);
    }

    /** A map of a list of entries. A later entry with a key takes the place of an earlier one. */
    public static <E, K, V> Map<K, V> toMap(List<E> entries, Function<E, K> key, Function<E, V> value) {
        Map<K, V> found = new LinkedHashMap<>();
        for (E entry : entries) {
            found.put(key.apply(entry), value.apply(entry));
        }
        return toMap(found);
    }

    /** A set of these elements, in order, each once. */
    public static <T> Set<T> toSet(List<T> items) {
        List<T> sorted = new ArrayList<>(new LinkedHashSet<>(items));
        sorted.sort(Order::compare);
        return Collections.unmodifiableSet(new LinkedHashSet<>(sorted));
    }

    public static <K, V> Optional<V> lookup(Map<K, V> entries, K key) {
        return Optional.ofNullable(entries.get(key));
    }

    /** The map with the key at the value, in place of any value it had. */
    public static <K, V> Map<K, V> put(Map<K, V> entries, K key, V value) {
        Map<K, V> more = new LinkedHashMap<>(entries);
        more.put(key, value);
        return toMap(more);
    }

    /** The map without the key. */
    public static <K, V> Map<K, V> remove(Map<K, V> entries, K key) {
        Map<K, V> fewer = new LinkedHashMap<>(entries);
        fewer.remove(key);
        return Collections.unmodifiableMap(fewer);
    }

    public static <T> Set<T> remove(Set<T> items, T item) {
        Set<T> fewer = new LinkedHashSet<>(items);
        fewer.remove(item);
        return Collections.unmodifiableSet(fewer);
    }

    public static <K, V> List<K> keys(Map<K, V> entries) {
        return List.copyOf(entries.keySet());
    }

    /** The map's values, in the order of their keys. */
    public static <K, V> List<V> values(Map<K, V> entries) {
        return List.copyOf(entries.values());
    }

    /** The map's entries, in the order of their keys. */
    public static <K, V, E> List<E> entries(Map<K, V> entries, BiFunction<K, V, E> entry) {
        List<E> all = new ArrayList<>(entries.size());
        for (Map.Entry<K, V> one : entries.entrySet()) {
            all.add(entry.apply(one.getKey(), one.getValue()));
        }
        return Collections.unmodifiableList(all);
    }

    public static <T> Set<T> add(Set<T> items, T item) {
        List<T> more = new ArrayList<>(items);
        more.add(item);
        return toSet(more);
    }

    public static <T> Set<T> union(Set<T> a, Set<T> b) {
        List<T> both = new ArrayList<>(a);
        both.addAll(b);
        return toSet(both);
    }

    public static <T> Set<T> intersect(Set<T> a, Set<T> b) {
        Set<T> shared = new LinkedHashSet<>(a);
        shared.retainAll(b);
        return Collections.unmodifiableSet(shared);
    }

    public static <T> List<T> toList(Set<T> items) {
        return List.copyOf(items);
    }

    // JSON

    /** The value of an object's name, or nothing when the JSON isn't an object or has no such name. */
    public static Optional<Json> get(Json j, String name) {
        return j.get(name);
    }

    /** The element of an array at `at`, counting from 0, or nothing when the JSON isn't an array or is too short. */
    public static Optional<Json> jsonAt(Json j, BigInteger at) {
        return j.asList().flatMap(items -> get(items, at));
    }

    public static Optional<String> asText(Json j) {
        return j.asText();
    }

    public static Optional<BigInteger> asInt(Json j) {
        return j.asInt();
    }

    public static Optional<Boolean> asBool(Json j) {
        return j.asBool();
    }

    public static Optional<List<Json>> asList(Json j) {
        return j.asList();
    }

    /** The JSON a text holds, or nothing when it isn't JSON. */
    public static Optional<Json> toJson(String text) {
        return Json.tryParse(text);
    }

    // Decimals

    private static RoundingMode mode(String name) {
        switch (name) {
            case "HalfEven": return RoundingMode.HALF_EVEN;
            case "HalfUp": return RoundingMode.HALF_UP;
            case "Down": return RoundingMode.DOWN;
            case "Up": return RoundingMode.UP;
            case "Floor": return RoundingMode.FLOOR;
            case "Ceiling": return RoundingMode.CEILING;
            default: throw new IllegalArgumentException("not a way to round: " + name);
        }
    }

    /** The decimal at `scale` places, or nothing when no `BigDecimal` holds that many: a scale is an `int`, and the
    digits are of a `BigInteger`. A scale below 0 is 0. */
    public static Optional<BigDecimal> rounded(BigDecimal value, BigInteger scale, String mode) {
        if (scale.signum() > 0 && scale.bitLength() > 31) {
            return Optional.empty();
        }
        try {
            return Optional.of(value.setScale(Math.max(scale.intValue(), 0), mode(mode)));
        } catch (ArithmeticException tooLong) {
            return Optional.empty();
        }
    }

    /** The decimal at `scale` places, rounded as the mode says: HalfEven, HalfUp, Down, Up, Floor or Ceiling. A scale
    below 0 is 0, and a larger scale adds zeros. Lean's answer at a scale past a `BigDecimal`'s reach is a number no
    machine holds, and `round` has no other to give, so it says so. */
    public static BigDecimal round(BigDecimal value, BigInteger scale, String mode) {
        return rounded(value, scale, mode).orElseThrow(
            () -> new ArithmeticException("round to " + scale + " places gives more digits than a BigDecimal holds"));
    }

    /** `a / b` at `scale` places, rounded as the mode says, or nothing when `b` is zero. A scale below 0 is 0. There is
    nothing, too, at a scale past a `BigDecimal`'s reach. */
    public static Optional<BigDecimal> divide(BigDecimal a, BigDecimal b, BigInteger scale, String mode) {
        if (b.signum() == 0 || (scale.signum() > 0 && scale.bitLength() > 31)) {
            return Optional.empty();
        }
        try {
            return Optional.of(a.divide(b, Math.max(scale.intValue(), 0), mode(mode)));
        } catch (ArithmeticException tooLong) {
            return Optional.empty();
        }
    }

    /** The whole number as a decimal with no places. */
    public static BigDecimal toDecimal(BigInteger number) {
        return new BigDecimal(number);
    }

    public static BigInteger scale(BigDecimal value) {
        return BigInteger.valueOf(value.scale());
    }
}
