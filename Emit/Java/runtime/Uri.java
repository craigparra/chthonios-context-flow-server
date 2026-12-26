package flows.demo.runtime;

import java.util.Optional;

/**
 * A URI as the flow language holds one: a scheme, a colon, and no space or control character. It is kept as its
 * text, exactly. `java.net.URI` refuses some of these and rewrites none, so this is the package's own class.
 */
public record Uri(String text) {
    public Uri {
        if (!holds(text)) {
            throw new IllegalArgumentException("expected a Uri: a scheme, a colon, and no space or control character, got " + text);
        }
    }

    /** Whether a text is a URI. */
    public static boolean holds(String text) {
        int colon = text.indexOf(':');
        if (colon < 1 || !letter(text.charAt(0))) {
            return false;
        }
        for (int i = 1; i < colon; i++) {
            char c = text.charAt(i);
            if (!(letter(c) || (c >= '0' && c <= '9') || c == '+' || c == '.' || c == '-')) {
                return false;
            }
        }
        for (int i = 0; i < text.length(); i++) {
            char c = text.charAt(i);
            if (c <= ' ' || c == 0x7f) {
                return false;
            }
        }
        return true;
    }

    /** The URI a text writes, or nothing. */
    public static Optional<Uri> parse(String text) {
        return holds(text) ? Optional.of(new Uri(text)) : Optional.empty();
    }

    private static boolean letter(char c) {
        return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z');
    }

    @Override
    public String toString() {
        return text;
    }
}
