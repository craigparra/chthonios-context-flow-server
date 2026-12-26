package flows.demo;

import static org.junit.jupiter.api.Assertions.assertThrows;

import flows.demo.runtime.Wire;
import java.util.stream.Stream;
import org.junit.jupiter.api.DynamicTest;
import org.junit.jupiter.api.TestFactory;

/** A node's input as a caller might send it: what Lean reads is read to the same value, and what Lean refuses is refused. */
class ReadsTest {
    @TestFactory
    Stream<DynamicTest> reads() {
        return Fixtures.tests("reads.json", (file, fixture) -> {
            Wire<?> wire = Codec.input(Fixtures.text(fixture, "flow"), Fixtures.text(fixture, "node"));
            if (Fixtures.flag(fixture, "refused")) {
                assertThrows(IllegalArgumentException.class, () -> wire.read(fixture.at("json")));
                return;
            }
            Fixtures.same(wire.writeAny(wire.read(fixture.at("json"))), fixture.at("value"));
        });
    }
}
