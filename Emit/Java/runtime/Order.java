package flows.demo.runtime;

import java.math.BigDecimal;
import java.math.BigInteger;
import java.time.Instant;
import java.time.LocalDate;
import java.time.LocalTime;
import java.util.UUID;

/**
 * The one order the flow language has for values that have an order: whole numbers as numbers, text by code point,
 * a decimal by its number, a float in the total order of IEEE 754, and a date, a time, an instant and a duration
 * from the earlier or shorter. A map's keys and a set's elements are kept in it.
 */
public final class Order {
    private Order() {}

    /** Below zero when `a` comes first, above when `b` does, and zero when neither does. */
    public static int compare(Object a, Object b) {
        if (a instanceof BigInteger x && b instanceof BigInteger y) {
            return x.compareTo(y);
        }
        if (a instanceof String x && b instanceof String y) {
            return Json.compareText(x, y);
        }
        if (a instanceof BigDecimal x && b instanceof BigDecimal y) {
            return x.compareTo(y);
        }
        if (a instanceof Double x && b instanceof Double y) {
            return compare(x.doubleValue(), y.doubleValue());
        }
        if (a instanceof Float x && b instanceof Float y) {
            return compare(x.floatValue(), y.floatValue());
        }
        if (a instanceof LocalDate x && b instanceof LocalDate y) {
            return x.compareTo(y);
        }
        if (a instanceof LocalTime x && b instanceof LocalTime y) {
            return x.compareTo(y);
        }
        if (a instanceof Instant x && b instanceof Instant y) {
            return x.compareTo(y);
        }
        if (a instanceof Duration x && b instanceof Duration y) {
            return x.compareTo(y);
        }
        if (a instanceof UUID x && b instanceof UUID y) {
            return Json.compareText(x.toString(), y.toString());
        }
        if (a instanceof Uri x && b instanceof Uri y) {
            return Json.compareText(x.text(), y.text());
        }
        return 0;
    }

    /** Two 64-bit floats in the total order: -Infinity, the numbers below zero, -0, +0, the numbers above it, Infinity,
    NaN. There is one NaN, whatever bits the machine gave it: a processor may set the sign of one it computes. */
    public static int compare(double a, double b) {
        return Long.compare(key(Double.doubleToLongBits(a)), key(Double.doubleToLongBits(b)));
    }

    public static int compare(float a, float b) {
        return Long.compare(key(((long) Float.floatToIntBits(a)) << 32), key(((long) Float.floatToIntBits(b)) << 32));
    }

    private static long key(long bits) {
        return bits >= 0 ? bits : -(bits & Long.MAX_VALUE) - 1;
    }
}
