package flows.demo.runtime;

import java.math.BigInteger;
import java.time.Instant;
import java.util.Optional;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * A length of time: nanoseconds, of either sign and of any size. `java.time.Duration` holds only what fits in 64 bits
 * of seconds, and the flow language has no such limit, so this is the package's own class. `toJava` and `of` pass
 * between the two.
 */
public final class Duration implements Comparable<Duration> {
    private static final BigInteger NANOS_PER_SECOND = BigInteger.valueOf(1_000_000_000L);
    private static final Pattern TEXT =
        Pattern.compile("(-?)PT(?:([0-9]+)H)?(?:([0-9]+)M)?(?:([0-9]+)(?:\\.([0-9]{1,9}))?S)?");

    public static final Duration ZERO = new Duration(BigInteger.ZERO);

    private final BigInteger nanos;

    private Duration(BigInteger nanos) {
        this.nanos = nanos;
    }

    public static Duration ofNanos(BigInteger nanos) {
        return new Duration(nanos);
    }

    public static Duration ofSeconds(BigInteger seconds) {
        return new Duration(seconds.multiply(NANOS_PER_SECOND));
    }

    /** The same length as `java.time` holds it. */
    public static Duration of(java.time.Duration length) {
        return new Duration(BigInteger.valueOf(length.getSeconds()).multiply(NANOS_PER_SECOND).add(BigInteger.valueOf(length.getNano())));
    }

    /** From `start` to `end`: below zero when `end` is the earlier. */
    public static Duration between(Instant start, Instant end) {
        return new Duration(Scalars.nanosOf(end).subtract(Scalars.nanosOf(start)));
    }

    public BigInteger nanos() {
        return nanos;
    }

    /** Whole seconds, rounded down. */
    public BigInteger seconds() {
        return Ops.floorDiv(nanos, NANOS_PER_SECOND);
    }

    /** The same length as `java.time` holds it. A length too long for it is refused. */
    public java.time.Duration toJava() {
        BigInteger[] parts = nanos.divideAndRemainder(NANOS_PER_SECOND);
        return java.time.Duration.ofSeconds(parts[0].longValueExact(), parts[1].longValueExact());
    }

    public Duration add(Duration other) {
        return new Duration(nanos.add(other.nanos));
    }

    public Duration subtract(Duration other) {
        return new Duration(nanos.subtract(other.nanos));
    }

    public Duration multiply(BigInteger times) {
        return new Duration(nanos.multiply(times));
    }

    /** The length a text writes, as "PT90S", "PT1H30M" or "-PT0.5S", or nothing. Days aren't read. */
    public static Optional<Duration> parse(String text) {
        Matcher found = TEXT.matcher(text);
        if (!found.matches() || (found.group(2) == null && found.group(3) == null && found.group(4) == null)) {
            return Optional.empty();
        }
        BigInteger hours = found.group(2) == null ? BigInteger.ZERO : new BigInteger(found.group(2));
        BigInteger minutes = found.group(3) == null ? BigInteger.ZERO : new BigInteger(found.group(3));
        BigInteger total = hours.multiply(BigInteger.valueOf(60)).add(minutes).multiply(BigInteger.valueOf(60)).multiply(NANOS_PER_SECOND);
        if (found.group(4) != null) {
            total = total.add(new BigInteger(found.group(4)).multiply(NANOS_PER_SECOND));
            if (found.group(5) != null) {
                total = total.add(new BigInteger((found.group(5) + "000000000").substring(0, 9)));
            }
        }
        return Optional.of(new Duration(found.group(1).isEmpty() ? total : total.negate()));
    }

    /** Seconds only: PT90S, PT0.5S, -PT1S. */
    @Override
    public String toString() {
        BigInteger[] parts = nanos.abs().divideAndRemainder(NANOS_PER_SECOND);
        return (nanos.signum() < 0 ? "-" : "") + "PT" + parts[0] + Scalars.fractionText(parts[1].intValue()) + "S";
    }

    @Override
    public int compareTo(Duration other) {
        return nanos.compareTo(other.nanos);
    }

    @Override
    public boolean equals(Object other) {
        return other instanceof Duration duration && nanos.equals(duration.nanos);
    }

    @Override
    public int hashCode() {
        return nanos.hashCode();
    }
}
