package flows.demo.runtime;

import java.math.BigDecimal;
import java.math.BigInteger;
import java.math.MathContext;
import java.math.RoundingMode;
import java.time.Instant;
import java.time.LocalDate;
import java.time.LocalTime;
import java.util.Optional;
import java.util.UUID;
import java.util.function.Predicate;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * The scalar types as text and as JSON, each as the flow language reads and writes it. A `parse` gives nothing for
 * a text the flow language doesn't read. The function named after a type takes the text of a literal, and refuses
 * any other.
 */
public final class Scalars {
    private Scalars() {}

    static final long NANOS_PER_SECOND = 1_000_000_000L;
    static final long SECONDS_PER_DAY = 86_400L;
    /** 0001-01-01 and 9999-12-31, as days from 1970-01-01. */
    static final long LEAST_DAY = -719_162L;
    static final long GREATEST_DAY = 2_932_896L;
    private static final BigInteger BILLION = BigInteger.valueOf(NANOS_PER_SECOND);

    private static final Pattern DECIMAL = Pattern.compile("(-?)(0|[1-9][0-9]*)(?:\\.([0-9]+))?");
    private static final Pattern DATE = Pattern.compile("([0-9]{4})-([0-9]{2})-([0-9]{2})");
    private static final Pattern TIME = Pattern.compile("([0-9]{2}):([0-9]{2}):([0-9]{2})(?:\\.([0-9]{1,9}))?");
    private static final Pattern INSTANT = Pattern.compile(
        "([0-9]{4}-[0-9]{2}-[0-9]{2})T([0-9]{2}:[0-9]{2}:[0-9]{2}(?:\\.[0-9]{1,9})?)(?:Z|([+-])([0-9]{2}):([0-9]{2}))");
    private static final Pattern NUMBER = Pattern.compile("-?(0|[1-9][0-9]*)(\\.[0-9]+)?([eE][+-]?[0-9]+)?");
    private static final Pattern UUID_TEXT =
        Pattern.compile("[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}");

    private static IllegalArgumentException wrong(String expected, String text) {
        return new IllegalArgumentException("expected " + expected + ", got " + text);
    }

    // A decimal

    /** The decimal a text writes, or nothing: digits, with a point and more digits if there are any after it. */
    public static Optional<BigDecimal> parseDecimal(String text) {
        Matcher found = DECIMAL.matcher(text);
        if (!found.matches()) {
            return Optional.empty();
        }
        String fraction = found.group(3) == null ? "" : found.group(3);
        BigInteger number = new BigInteger(found.group(2) + fraction);
        boolean negative = !found.group(1).isEmpty();
        if (negative && number.signum() == 0) {
            return Optional.empty();
        }
        return Optional.of(new BigDecimal(negative ? number.negate() : number, fraction.length()));
    }

    public static BigDecimal decimal(String text) {
        return parseDecimal(text).orElseThrow(() -> wrong("a Decimal, as digits with a point, like \"12.50\"", text));
    }

    /** A decimal's text, with every digit of its scale: 1.10 stays 1.10. */
    public static String decimalText(BigDecimal value) {
        return value.toPlainString();
    }

    // A date, a time, an instant, a duration

    /** A whole number that isn't negative, in ASCII digits, with zeros before it up to a width. It is written by hand:
    `String.format` writes the digits of the machine's locale, which the flow language doesn't read. */
    static String padded(long number, int width) {
        String digits = Long.toString(number);
        return "0".repeat(Math.max(0, width - digits.length())) + digits;
    }

    /** A point and the nanoseconds without zeros at the end, or nothing when there are none. */
    static String fractionText(int nanos) {
        if (nanos == 0) {
            return "";
        }
        String digits = padded(nanos, 9);
        int end = digits.length();
        while (digits.charAt(end - 1) == '0') {
            end--;
        }
        return "." + digits.substring(0, end);
    }

    /** The day a text writes, as "2026-12-23", in years 1 to 9999, or nothing. */
    public static Optional<LocalDate> parseDate(String text) {
        Matcher found = DATE.matcher(text);
        if (!found.matches()) {
            return Optional.empty();
        }
        int year = Integer.parseInt(found.group(1));
        int month = Integer.parseInt(found.group(2));
        int day = Integer.parseInt(found.group(3));
        if (year < 1 || month < 1 || month > 12 || day < 1 || day > java.time.YearMonth.of(year, month).lengthOfMonth()) {
            return Optional.empty();
        }
        return Optional.of(LocalDate.of(year, month, day));
    }

    public static LocalDate date(String text) {
        return parseDate(text).orElseThrow(() -> wrong("a Date, as \"2026-12-23\"", text));
    }

    public static String dateText(LocalDate day) {
        return padded(day.getYear(), 4) + "-" + padded(day.getMonthValue(), 2) + "-" + padded(day.getDayOfMonth(), 2);
    }

    /** Whether a day is in years 1 to 9999. */
    public static boolean holdsDate(LocalDate day) {
        return day.toEpochDay() >= LEAST_DAY && day.toEpochDay() <= GREATEST_DAY;
    }

    /** The time of day a text writes, as "13:05:00" or "13:05:00.5", or nothing. No leap second, and no 24:00:00. */
    public static Optional<LocalTime> parseTime(String text) {
        Matcher found = TIME.matcher(text);
        if (!found.matches()) {
            return Optional.empty();
        }
        int hour = Integer.parseInt(found.group(1));
        int minute = Integer.parseInt(found.group(2));
        int second = Integer.parseInt(found.group(3));
        if (hour >= 24 || minute >= 60 || second >= 60) {
            return Optional.empty();
        }
        int nanos = found.group(4) == null ? 0 : Integer.parseInt((found.group(4) + "000000000").substring(0, 9));
        return Optional.of(LocalTime.of(hour, minute, second, nanos));
    }

    public static LocalTime time(String text) {
        return parseTime(text).orElseThrow(() -> wrong("a Time, as \"13:05:00\" or \"13:05:00.5\"", text));
    }

    public static String timeText(LocalTime time) {
        return padded(time.getHour(), 2) + ":" + padded(time.getMinute(), 2) + ":" + padded(time.getSecond(), 2) + fractionText(time.getNano());
    }

    /** Whether an instant is on a day in years 1 to 9999. */
    public static boolean holdsInstant(Instant moment) {
        long day = Math.floorDiv(moment.getEpochSecond(), SECONDS_PER_DAY);
        return day >= LEAST_DAY && day <= GREATEST_DAY;
    }

    /** The instant a text writes: a date, T, a time, and Z or an offset like +01:00, brought to UTC. */
    public static Optional<Instant> parseInstant(String text) {
        Matcher found = INSTANT.matcher(text);
        if (!found.matches()) {
            return Optional.empty();
        }
        Optional<LocalDate> day = parseDate(found.group(1));
        Optional<LocalTime> clock = parseTime(found.group(2));
        if (day.isEmpty() || clock.isEmpty()) {
            return Optional.empty();
        }
        long offset = 0;
        if (found.group(3) != null) {
            int hours = Integer.parseInt(found.group(4));
            int minutes = Integer.parseInt(found.group(5));
            if (hours >= 24 || minutes >= 60) {
                return Optional.empty();
            }
            offset = (hours * 60L + minutes) * 60L * (found.group(3).equals("-") ? -1 : 1);
        }
        long seconds = day.get().toEpochDay() * SECONDS_PER_DAY + clock.get().toSecondOfDay() - offset;
        Instant moment = Instant.ofEpochSecond(seconds, clock.get().getNano());
        return holdsInstant(moment) ? Optional.of(moment) : Optional.empty();
    }

    public static Instant instant(String text) {
        return parseInstant(text).orElseThrow(() -> wrong("an Instant, as \"2026-12-23T13:05:00Z\", in years 1 to 9999", text));
    }

    public static String instantText(Instant moment) {
        long day = Math.floorDiv(moment.getEpochSecond(), SECONDS_PER_DAY);
        long second = Math.floorMod(moment.getEpochSecond(), SECONDS_PER_DAY);
        return dateText(LocalDate.ofEpochDay(day)) + "T" + timeText(LocalTime.ofNanoOfDay(second * NANOS_PER_SECOND + moment.getNano())) + "Z";
    }

    /** An instant as nanoseconds from 1970-01-01T00:00:00Z. */
    public static BigInteger nanosOf(Instant moment) {
        return BigInteger.valueOf(moment.getEpochSecond()).multiply(BILLION).add(BigInteger.valueOf(moment.getNano()));
    }

    /** The instant that many nanoseconds from 1970-01-01T00:00:00Z, or nothing when it is outside years 1 to 9999. */
    public static Optional<Instant> instantOfNanos(BigInteger nanos) {
        BigInteger[] parts = nanos.divideAndRemainder(BILLION);
        BigInteger seconds = parts[1].signum() < 0 ? parts[0].subtract(BigInteger.ONE) : parts[0];
        BigInteger rest = parts[1].signum() < 0 ? parts[1].add(BILLION) : parts[1];
        if (seconds.bitLength() > 62) {
            return Optional.empty();
        }
        Instant moment = Instant.ofEpochSecond(seconds.longValue(), rest.longValue());
        return holdsInstant(moment) ? Optional.of(moment) : Optional.empty();
    }

    public static Duration duration(String text) {
        return Duration.parse(text).orElseThrow(() -> wrong("a Duration, as \"PT90S\" or \"-PT0.5S\"", text));
    }

    // Identifiers

    /** The UUID a text writes in either case, or nothing: 8-4-4-4-12 hex digits. */
    public static Optional<UUID> parseUuid(String text) {
        String lowered = Ops.lower(text);
        return UUID_TEXT.matcher(lowered).matches() ? Optional.of(UUID.fromString(lowered)) : Optional.empty();
    }

    public static UUID uuid(String text) {
        return parseUuid(text).orElseThrow(() -> wrong("a Uuid, as \"123e4567-e89b-12d3-a456-426614174000\"", text));
    }

    public static Uri uri(String text) {
        return new Uri(text);
    }

    // Floats. One is a double or a float, and is equal to another when their bits are: a NaN equals itself, and -0.0
    // isn't 0.0, which is what `Double.equals`, `Float.equals` and a record's `equals` say too.

    /** The 64-bit float nearest a number as JSON writes one, ties to even. One past the greatest float is refused. */
    private static Optional<Double> nearest64(String number) {
        try {
            double found = new BigDecimal(number).doubleValue();
            return Double.isInfinite(found) ? Optional.empty() : Optional.of(found);
        } catch (NumberFormatException | ArithmeticException tooLong) {
            return Optional.empty();
        }
    }

    private static Optional<Float> nearest32(String number) {
        try {
            float found = new BigDecimal(number).floatValue();
            return Float.isInfinite(found) ? Optional.empty() : Optional.of(found);
        } catch (NumberFormatException | ArithmeticException tooLong) {
            return Optional.empty();
        }
    }

    /** The float a literal's text names: a number as JSON writes one, or NaN, Infinity, -Infinity or -0.0. */
    public static Optional<Double> parseFloat64(String text) {
        switch (text) {
            case "NaN": return Optional.of(Double.NaN);
            case "Infinity": return Optional.of(Double.POSITIVE_INFINITY);
            case "-Infinity": return Optional.of(Double.NEGATIVE_INFINITY);
            case "-0.0": return Optional.of(-0.0d);
            default: return NUMBER.matcher(text).matches() ? nearest64(text) : Optional.empty();
        }
    }

    public static Optional<Float> parseFloat32(String text) {
        switch (text) {
            case "NaN": return Optional.of(Float.NaN);
            case "Infinity": return Optional.of(Float.POSITIVE_INFINITY);
            case "-Infinity": return Optional.of(Float.NEGATIVE_INFINITY);
            case "-0.0": return Optional.of(-0.0f);
            default: return NUMBER.matcher(text).matches() ? nearest32(text) : Optional.empty();
        }
    }

    public static double float64(String text) {
        return parseFloat64(text).orElseThrow(() -> wrong("a Float64 as a number", text));
    }

    public static float float32(String text) {
        return parseFloat32(text).orElseThrow(() -> wrong("a Float32 as a number", text));
    }

    private static final String NAMED = "a number, \"NaN\", \"Infinity\", \"-Infinity\" or \"-0.0\"";

    /** A float from JSON: a number, or "NaN", "Infinity", "-Infinity" or "-0.0", since a JSON number has no negative zero. */
    public static double float64OfJson(Json j) {
        if (j.asText().isPresent()) {
            String text = j.asText().get();
            if (text.equals("NaN") || text.equals("Infinity") || text.equals("-Infinity") || text.equals("-0.0")) {
                return float64(text);
            }
        } else if (j.asNumber().isPresent()) {
            BigDecimal number = j.asNumber().get();
            if (number.signum() == 0) {
                return 0.0d;
            }
            double found = number.doubleValue();
            if (Double.isInfinite(found)) {
                throw new IllegalArgumentException("the number " + j.shown() + " is too large for Float64");
            }
            return found;
        }
        throw wrong("Float64: " + NAMED, j.shown());
    }

    public static float float32OfJson(Json j) {
        if (j.asText().isPresent()) {
            String text = j.asText().get();
            if (text.equals("NaN") || text.equals("Infinity") || text.equals("-Infinity") || text.equals("-0.0")) {
                return float32(text);
            }
        } else if (j.asNumber().isPresent()) {
            BigDecimal number = j.asNumber().get();
            if (number.signum() == 0) {
                return 0.0f;
            }
            float found = number.floatValue();
            if (Float.isInfinite(found)) {
                throw new IllegalArgumentException("the number " + j.shown() + " is too large for Float32");
            }
            return found;
        }
        throw wrong("Float32: " + NAMED, j.shown());
    }

    /** The fewest digits that read back to a float above zero. Each count of digits is tried with the float rounded to
    it, up to `most`, which always reads back. */
    private static BigDecimal shortest(BigDecimal exact, int most, Predicate<BigDecimal> readsBack) {
        for (int count = 1; count < most; count++) {
            BigDecimal tried = exact.round(new MathContext(count, RoundingMode.HALF_EVEN));
            if (readsBack.test(tried)) {
                return tried;
            }
        }
        return exact.round(new MathContext(most, RoundingMode.HALF_EVEN));
    }

    /** A float to JSON: a number with the fewest digits that read back to the same bits, or the text of what no
    number is. */
    public static Json float64Json(double value) {
        if (Double.isNaN(value)) {
            return Json.of("NaN");
        }
        if (Double.isInfinite(value)) {
            return Json.of(value < 0 ? "-Infinity" : "Infinity");
        }
        if (value == 0) {
            return Double.doubleToRawLongBits(value) == 0 ? Json.of(0) : Json.of("-0.0");
        }
        double size = Math.abs(value);
        BigDecimal digits = shortest(new BigDecimal(size), 17, tried -> tried.doubleValue() == size);
        return Json.of(value < 0 ? digits.negate() : digits);
    }

    public static Json float32Json(float value) {
        if (Float.isNaN(value)) {
            return Json.of("NaN");
        }
        if (Float.isInfinite(value)) {
            return Json.of(value < 0 ? "-Infinity" : "Infinity");
        }
        if (value == 0) {
            return Float.floatToRawIntBits(value) == 0 ? Json.of(0) : Json.of("-0.0");
        }
        float size = Math.abs(value);
        BigDecimal digits = shortest(new BigDecimal(size), 9, tried -> tried.floatValue() == size);
        return Json.of(value < 0 ? digits.negate() : digits);
    }
}
