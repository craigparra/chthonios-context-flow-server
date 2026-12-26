// Made once by flow emit, and never written again. This file is yours: write the body of ask here.
package flows.shapes.bodies.asktop;

import flows.shapes.AskInput;
import flows.shapes.AskOutput;
import java.util.Optional;

/**
 * The effect node ask of ask-top. Give an empty Optional when there is no answer: the run then rests
 * at this node, unanswered.
 */
public final class AskBody2 {
    private AskBody2() {}

    public static Optional<AskOutput> ask(AskInput input) {
        return Optional.empty();
    }
}
