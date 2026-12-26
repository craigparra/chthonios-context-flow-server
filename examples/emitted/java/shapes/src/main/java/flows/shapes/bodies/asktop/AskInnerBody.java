// Made once by flow emit, and never written again. This file is yours: write the body of ask-inner here.
package flows.shapes.bodies.asktop;

import flows.shapes.AskInput;
import flows.shapes.Go;
import java.util.Optional;

/**
 * The relation node ask-inner of ask-top. Give an empty Optional when there is no answer: the run then rests
 * at this node, unanswered. Until the body is written it throws, and so does a run that reaches it.
 */
public final class AskInnerBody {
    private AskInnerBody() {}

    public static Optional<Go> askInner(AskInput input) {
        throw new UnsupportedOperationException("ask-inner of ask-top has no body yet");
    }
}
