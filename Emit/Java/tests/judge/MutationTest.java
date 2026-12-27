package flows.demo.judge;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.List;
import org.junit.jupiter.api.Test;

/** How a body is broken: one small change at a time, each to the body's own statements. */
class MutationTest {
    static final String SOURCE = String.join("\n",
        "package p;",
        "import java.util.List;",
        "public final class B {",
        "    @SuppressWarnings(\"unchecked\")",
        "    public static String b(List<String> words, int n) {",
        "        if (n == 0 /* a == b */ && words.isEmpty()) {",
        "            return \"none\";",
        "        }",
        "        int rest = n % 3;",
        "        return rest < 2 ? \"\" : null;",
        "    }",
        "}",
        "");

    static List<String> changes() {
        return Mutation.breaks("B.java", SOURCE).stream().map(b -> b.line() + ": " + b.change()).toList();
    }

    @Test
    void eachBreakIsOneChangeInOrderOfLine() {
        assertEquals(List.of(
            "6: the condition to its opposite", "6: && to ||", "6: == to !=", "6: 0 to 0 + 1",
            "7: the return to null", "7: \"none\" to \"\"",
            "9: % to /", "9: 3 to 3 + 1",
            "10: the return to null", "10: the condition to its opposite", "10: < to >=", "10: 2 to 2 + 1", "10: \"\" to \"x\""),
            changes());
    }

    @Test
    void aBreakChangesNothingElse() {
        List<Mutation.Break> breaks = Mutation.breaks("B.java", SOURCE);
        Mutation.Break sign = breaks.stream().filter(b -> b.change().equals("== to !=")).findFirst().orElseThrow();
        assertEquals(SOURCE.replace("n == 0 /* a == b */", "n != 0 /* a == b */"), sign.source());
        Mutation.Break opposite = breaks.stream().filter(b -> b.line() == 10 && b.change().startsWith("the condition")).findFirst().orElseThrow();
        assertEquals(SOURCE.replace("rest < 2 ?", "!(rest < 2) ?"), opposite.source());
        for (Mutation.Break one : breaks) {
            assertFalse(one.source().equals(SOURCE));
            assertTrue(one.source().contains("@SuppressWarnings(\"unchecked\")"), one.change());
            assertTrue(one.source().contains("List<String> words"), one.change());
        }
        assertEquals(breaks.size(), breaks.stream().map(Mutation.Break::source).distinct().count());
    }

    @Test
    void aSignIsFoundPastAComment() {
        assertEquals(14, Mutation.signAt("a /* a - b */ - b", 1, 16, "-"));
        assertEquals(10, Mutation.signAt("a // a+b\n + b", 1, 12, "+"));
        assertEquals(-1, Mutation.signAt("a /* + */ b", 1, 10, "+"));
    }
}
