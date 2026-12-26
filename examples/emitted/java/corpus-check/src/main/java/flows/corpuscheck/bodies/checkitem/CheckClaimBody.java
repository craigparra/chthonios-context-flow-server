// Made once by flow emit, and never written again. This file is yours: write the body of check-claim here.
package flows.corpuscheck.bodies.checkitem;

import flows.corpuscheck.CheckClaimOutput;
import flows.corpuscheck.ClaimValue;
import java.util.Optional;

/**
 * The effect node check-claim of check-item. Give an empty Optional when there is no answer: the run then rests
 * at this node, unanswered. Until the body is written it throws, and so does a run that reaches it.
 *
 * Directions, from the binding corpus-check-java:
 * - flow-bind-java:standard-library-only: Write the body with the JDK's own library alone. Use nothing that has to be added as a dependency.
 * - flow-bind-java:no-network: The body opens no network connection of any kind and looks up no host name. Whatever it needs from outside arrives in its input.
 */
public final class CheckClaimBody {
    private CheckClaimBody() {}

    public static Optional<CheckClaimOutput> checkClaim(ClaimValue input) {
        throw new UnsupportedOperationException("check-claim of check-item has no body yet");
    }
}
