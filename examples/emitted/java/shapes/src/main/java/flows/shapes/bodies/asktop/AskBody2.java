// Made once by flow emit, and never written again. This file is yours: write the body of ask here.
package flows.shapes.bodies.asktop;

import flows.shapes.AskInput;
import flows.shapes.AskOutput;
import java.util.Optional;

/**
 * The effect node ask of ask-top. Give an empty Optional when there is no answer: the run then rests
 * at this node, unanswered. Until the body is written it throws, and so does a run that reaches it.
 */
public final class AskBody2 {
    private AskBody2() {}

    public static Optional<AskOutput> ask(AskInput input) {
        throw new UnsupportedOperationException("ask of ask-top has no body yet");
    }
}
