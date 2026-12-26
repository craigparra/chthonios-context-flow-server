package flows.demo.runtime;

import java.math.BigInteger;
import java.util.Arrays;
import java.util.Base64;
import java.util.Optional;

/** Bytes, as the flow language holds them. Two are equal when they hold the same bytes in the same order. */
public final class Bytes {
    private static final String HEX = "0123456789abcdef";

    private final byte[] held;

    private Bytes(byte[] held) {
        this.held = held;
    }

    /** These bytes. The array is copied, so a later change to it changes nothing here. */
    public static Bytes of(byte[] bytes) {
        return new Bytes(bytes.clone());
    }

    /** A copy of the bytes. */
    public byte[] toArray() {
        return held.clone();
    }

    public int length() {
        return held.length;
    }

    /** These bytes and then the other's. */
    public Bytes concat(Bytes other) {
        byte[] both = Arrays.copyOf(held, held.length + other.held.length);
        System.arraycopy(other.held, 0, both, held.length, other.held.length);
        return new Bytes(both);
    }

    /** The bytes from `start` up to and not `end`, each brought into what is there. */
    public Bytes slice(BigInteger start, BigInteger end) {
        int from = Ops.clamp(start, held.length);
        int to = Ops.clamp(end, held.length);
        return new Bytes(from >= to ? new byte[0] : Arrays.copyOfRange(held, from, to));
    }

    /** Two hex digits for each byte, in lower case. */
    public String toHex() {
        StringBuilder out = new StringBuilder(held.length * 2);
        for (byte b : held) {
            out.append(HEX.charAt((b >> 4) & 15)).append(HEX.charAt(b & 15));
        }
        return out.toString();
    }

    /** The bytes a text writes as two hex digits each, in either case, or nothing. */
    public static Optional<Bytes> fromHex(String text) {
        if (text.length() % 2 != 0) {
            return Optional.empty();
        }
        byte[] found = new byte[text.length() / 2];
        for (int i = 0; i < found.length; i++) {
            int high = hexDigit(text.charAt(2 * i));
            int low = hexDigit(text.charAt(2 * i + 1));
            if (high < 0 || low < 0) {
                return Optional.empty();
            }
            found[i] = (byte) (high * 16 + low);
        }
        return Optional.of(new Bytes(found));
    }

    /** The bytes hex digits write. Text that isn't hex digits in pairs is refused. */
    public static Bytes ofHex(String text) {
        return fromHex(text).orElseThrow(() -> new IllegalArgumentException("expected hex digits in pairs, got " + text));
    }

    private static int hexDigit(char c) {
        if (c >= '0' && c <= '9') {
            return c - '0';
        }
        if (c >= 'a' && c <= 'f') {
            return c - 'a' + 10;
        }
        if (c >= 'A' && c <= 'F') {
            return c - 'A' + 10;
        }
        return -1;
    }

    /** Base64, in the standard alphabet with padding. */
    public String toBase64() {
        return Base64.getEncoder().encodeToString(held);
    }

    /** The bytes a text writes as Base64, or nothing. Only the one text `toBase64` gives for the bytes is read. */
    public static Optional<Bytes> fromBase64(String text) {
        byte[] found;
        try {
            found = Base64.getDecoder().decode(text);
        } catch (IllegalArgumentException notBase64) {
            return Optional.empty();
        }
        return Base64.getEncoder().encodeToString(found).equals(text) ? Optional.of(new Bytes(found)) : Optional.empty();
    }

    @Override
    public boolean equals(Object other) {
        return other instanceof Bytes bytes && Arrays.equals(held, bytes.held);
    }

    @Override
    public int hashCode() {
        return Arrays.hashCode(held);
    }

    @Override
    public String toString() {
        return toHex();
    }
}
