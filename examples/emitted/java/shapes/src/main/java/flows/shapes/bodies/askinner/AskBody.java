// Made once by flow emit, and never written again. This file is yours: write the body of ask here.
package flows.shapes.bodies.askinner;

import flows.shapes.AskInput;
import flows.shapes.AskOutput;
import java.util.Optional;

/**
 * The effect node ask of ask-inner. Give an empty Optional when there is no answer: the run then rests
 * at this node, unanswered.
 */
public final class AskBody {
    private AskBody() {}

    public static Optional<AskOutput> ask(AskInput input) {
        return Optional.empty();
    }
}
