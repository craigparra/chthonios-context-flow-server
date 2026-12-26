package flows.demo;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import flows.demo.runtime.Duration;
import flows.demo.runtime.Json;
import flows.demo.runtime.Ops;
import flows.demo.runtime.Order;
import flows.demo.runtime.Scalars;
import java.math.BigDecimal;
import java.math.BigInteger;
import java.time.Instant;
import java.time.LocalDate;
import java.time.LocalTime;
import java.util.List;
import java.util.Locale;
import java.util.Optional;
import org.junit.jupiter.api.Test;

/** The runtime, where no fixture reaches: what depends on the machine, and inputs too large for a fixture file. */
class RuntimeTest {
    /** Text is the same whatever the machine's locale: a locale with digits of its own writes ASCII digits still. */
    @Test
    void textIgnoresTheLocale() {
        Locale before = Locale.getDefault();
        Locale.setDefault(Locale.forLanguageTag("ar-EG"));
        try {
            assertEquals("2026-12-23", Scalars.dateText(LocalDate.of(2026, 12, 23)));
            assertEquals("0001-01-01", Scalars.dateText(LocalDate.of(1, 1, 1)));
            assertEquals("13:05:00.5", Scalars.timeText(LocalTime.of(13, 5, 0, 500_000_000)));
            assertEquals("2026-12-23T13:05:00.000000001Z", Scalars.instantText(Instant.parse("2026-12-23T13:05:00.000000001Z")));
            assertEquals("PT90.5S", Duration.ofNanos(BigInteger.valueOf(90_500_000_000L)).toString());
            assertEquals("\"\\u001f\"", Json.of("\u001f").text());
            assertEquals(Optional.of(LocalDate.of(2026, 12, 23)), Scalars.parseDate(Scalars.dateText(LocalDate.of(2026, 12, 23))));
            assertEquals(Optional.of(LocalTime.of(13, 5, 0, 500_000_000)), Scalars.parseTime(Scalars.timeText(LocalTime.of(13, 5, 0, 500_000_000))));
            assertEquals("12", Ops.toText(BigInteger.valueOf(12)));
            assertEquals("1.50", Ops.toText(new BigDecimal("1.50")));
        } finally {
            Locale.setDefault(before);
        }
    }

    /** A NaN the machine computes has its sign bit set on some processors. It is the one NaN still, and sorts last. */
    @Test
    void aComputedNaNSortsLast() {
        double computed = Double.longBitsToDouble(0xfff8000000000000L);
        assertTrue(Order.compare(computed, 1.0) > 0);
        assertFalse(Order.compare(computed, 1.0) < 0);
        assertEquals(0, Order.compare(computed, Double.NaN));
        assertTrue(Order.compare(Double.POSITIVE_INFINITY, computed) < 0);
        assertEquals(List.of(Double.NEGATIVE_INFINITY, 1.0, computed), Ops.sort(List.of(computed, 1.0, Double.NEGATIVE_INFINITY)));
        float small = Float.intBitsToFloat(0xffc00000);
        assertTrue(Order.compare(small, 1.0f) > 0);
        assertFalse(Order.compare(small, 1.0f) < 0);
        assertEquals(List.of(1.0f, small), Ops.sort(List.of(small, 1.0f)));
    }

    /** JSON nests 10,000 deep and no deeper, as Lean reads it, and text that nests too deep is refused like any other. */
    @Test
    void jsonNestsAsDeepAsLeanReads() {
        String deepest = "[".repeat(10_000) + "]".repeat(10_000);
        assertEquals(deepest, Json.parse(deepest).text());
        String named = "{\"a\":".repeat(10_000) + "1" + "}".repeat(10_000);
        assertEquals(named, Json.parse(named).text());
        assertThrows(IllegalArgumentException.class, () -> Json.parse("[" + deepest + "]"));
        assertThrows(IllegalArgumentException.class, () -> Json.parse("{\"a\":" + named + "}"));
        assertThrows(IllegalArgumentException.class, () -> Json.parse("[".repeat(1_000_000)));
        assertEquals(Optional.empty(), Json.tryParse("[".repeat(1_000_000) + "]".repeat(1_000_000)));
    }

    /** A number's exponent is at most 100,000 above zero, as Lean reads it, and as far below as it is written. */
    @Test
    void jsonExponentsAreLeans() {
        assertEquals("1" + "0".repeat(100_000), Json.parse("1e100000").text());
        assertEquals(Json.parse("1e100000"), Json.parse("1E+0100000"));
        assertEquals("1" + "0".repeat(100_001), Json.parse("10e100000").text());
        for (String refused : List.of("1e100001", "1E+100001", "0e100001", "1e99999999999999999999")) {
            assertThrows(IllegalArgumentException.class, () -> Json.parse(refused), refused);
        }
        assertEquals("0.0000000001e-99991", Json.parse("1e-100001").text());
        assertEquals("0.0000000001e-999990", Json.parse("1e-1000000").text());
        // Lean reads this one. No BigDecimal holds it, so it is refused, as text that isn't JSON is.
        assertThrows(IllegalArgumentException.class, () -> Json.parse("1e-99999999999999999999"));
    }

    /** A scale no BigDecimal can hold: `divide` has no answer, and `round`, whose type has none to give, says why. */
    @Test
    void aScaleBeyondAnIntIsNotAFault() {
        BigInteger far = BigInteger.ONE.shiftLeft(40);
        assertEquals(Optional.empty(), Ops.divide(BigDecimal.ONE, BigDecimal.TEN, far, "HalfEven"));
        assertEquals(Optional.empty(), Ops.divide(BigDecimal.ONE, BigDecimal.ZERO, far, "HalfEven"));
        ArithmeticException refused = assertThrows(ArithmeticException.class, () -> Ops.round(BigDecimal.ONE, far, "HalfEven"));
        assertTrue(refused.getMessage().contains("places"), refused.getMessage());
        assertEquals(new BigDecimal("1"), Ops.round(new BigDecimal("1.4"), far.negate(), "HalfEven"));
        assertEquals(Optional.of(new BigDecimal("0")), Ops.divide(BigDecimal.ONE, BigDecimal.TEN, far.negate(), "HalfEven"));
    }
}
