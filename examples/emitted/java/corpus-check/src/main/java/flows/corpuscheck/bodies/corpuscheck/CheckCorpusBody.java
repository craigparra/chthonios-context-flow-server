// Made once by flow emit, and never written again. This file is yours: write the body of check-corpus here.
package flows.corpuscheck.bodies.corpuscheck;

import flows.corpuscheck.CheckCorpusInput;
import flows.corpuscheck.CheckCorpusOutput;
import java.util.Optional;

/**
 * The effect node check-corpus of corpus-check. Give an empty Optional when there is no answer: the run then rests
 * at this node, unanswered. Until the body is written it throws, and so does a run that reaches it.
 *
 * Directions, from the binding corpus-check-java:
 * - flow-bind-java:standard-library-only: Write the body with the JDK's own library alone. Use nothing that has to be added as a dependency.
 */
public final class CheckCorpusBody {
    private CheckCorpusBody() {}

    public static Optional<CheckCorpusOutput> checkCorpus(CheckCorpusInput input) {
        throw new UnsupportedOperationException("check-corpus of corpus-check has no body yet");
    }
}
