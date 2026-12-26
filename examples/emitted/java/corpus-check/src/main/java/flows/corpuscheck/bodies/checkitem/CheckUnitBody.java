// Made once by flow emit, and never written again. This file is yours: write the body of check-unit here.
package flows.corpuscheck.bodies.checkitem;

import flows.corpuscheck.CheckClaimOutput;
import flows.corpuscheck.ClaimValue;
import java.util.Optional;

/**
 * The effect node check-unit of check-item. Give an empty Optional when there is no answer: the run then rests
 * at this node, unanswered. Until the body is written it throws, and so does a run that reaches it.
 *
 * Directions, from the binding corpus-check-java:
 * - flow-bind-java:standard-library-only: Write the body with the JDK's own library alone. Use nothing that has to be added as a dependency.
 */
public final class CheckUnitBody {
    private CheckUnitBody() {}

    public static Optional<CheckClaimOutput> checkUnit(ClaimValue input) {
        throw new UnsupportedOperationException("check-unit of check-item has no body yet");
    }
}
