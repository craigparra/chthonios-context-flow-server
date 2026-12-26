// Made once by flow emit, and never written again. This file is yours: write the body of pick here.
package flows.shapes.bodies.choose;

import flows.shapes.CountInput;
import flows.shapes.Picked;
import java.util.Optional;

/**
 * The relation node pick of choose. Give an empty Optional when there is no answer: the run then rests
 * at this node, unanswered. Until the body is written it throws, and so does a run that reaches it.
 *
 * Directions, from the binding shapes-java:
 * - flow-bind-example:awkward-text: Text that is hard to carry: a "quote", a \ backslash, three quotes """ in a row, a second line, é ☃ 😀, and a tab.
 */
public final class PickBody {
    private PickBody() {}

    public static Optional<Picked> pick(CountInput input) {
        throw new UnsupportedOperationException("pick of choose has no body yet");
    }
}
