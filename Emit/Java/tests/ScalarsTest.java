package flows.demo;

import static org.junit.jupiter.api.Assertions.assertThrows;

import flows.demo.runtime.Wire;
import java.util.stream.Stream;
import org.junit.jupiter.api.DynamicTest;
import org.junit.jupiter.api.TestFactory;

/** Each scalar type's JSON: what Lean reads is read to the same value, and what Lean refuses is refused. */
class ScalarsTest {
    @TestFactory
    Stream<DynamicTest> scalars() {
        return Fixtures.tests("scalars.json", (file, fixture) -> {
            Wire<?> wire = Codec.scalar(Fixtures.text(fixture, "type"));
            if (Fixtures.flag(fixture, "refused")) {
                assertThrows(IllegalArgumentException.class, () -> wire.read(fixture.at("json")));
                return;
            }
            Fixtures.same(wire.writeAny(wire.read(fixture.at("json"))), fixture.at("value"));
        });
    }
}
