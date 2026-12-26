// Made once by flow emit, and never written again. This file is yours: write the body of summarise-check here.
package flows.corpuscheck.bodies.corpuscheck;

import flows.corpuscheck.SummariseCheckOutput;
import flows.corpuscheck.SummariseValue;
import java.util.Optional;

/**
 * The effect node summarise-check of corpus-check. Give an empty Optional when there is no answer: the run then rests
 * at this node, unanswered. Until the body is written it throws, and so does a run that reaches it.
 *
 * Directions, from the binding corpus-check-java:
 * - flow-bind-java:standard-library-only: Write the body with the JDK's own library alone. Use nothing that has to be added as a dependency.
 * - flow-bind-java:idempotent: Running the body twice with one input leaves the world as running it once does, and gives the same output both times.
 */
public final class SummariseCheckBody {
    private SummariseCheckBody() {}

    public static Optional<SummariseCheckOutput> summariseCheck(SummariseValue input) {
        throw new UnsupportedOperationException("summarise-check of corpus-check has no body yet");
    }
}
