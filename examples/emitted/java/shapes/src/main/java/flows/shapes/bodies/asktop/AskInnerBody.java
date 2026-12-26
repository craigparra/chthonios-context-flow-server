// Made once by flow emit, and never written again. This file is yours: write the body of ask-inner here.
package flows.shapes.bodies.asktop;

import flows.shapes.AskInput;
import flows.shapes.Go;
import java.util.Optional;

/**
 * The relation node ask-inner of ask-top. Give an empty Optional when there is no answer: the run then rests
 * at this node, unanswered.
 */
public final class AskInnerBody {
    private AskInnerBody() {}

    public static Optional<Go> askInner(AskInput input) {
        return Optional.empty();
    }
}
