// A body for check-claim of check-item, written by hand to try the judge with. It passes every example in
// examples/examples/check-claim.json. The rule is made up: a claim's number, divided by three, decides its verdict.
package flows.corpuscheck.bodies.checkitem;

import flows.corpuscheck.CheckClaimOutput;
import flows.corpuscheck.ClaimValue;
import flows.corpuscheck.Failed;
import flows.corpuscheck.Failed2;
import flows.corpuscheck.Failed2Value;
import flows.corpuscheck.Judged;
import flows.corpuscheck.JudgedValue;
import flows.corpuscheck.Passed;
import flows.corpuscheck.Unsure;
import java.math.BigInteger;
import java.util.Optional;

public final class CheckClaimBody {
    private CheckClaimBody() {}

    public static Optional<CheckClaimOutput> checkClaim(ClaimValue input) {
        String id = input.id();
        if (id.isEmpty()) {
            return Optional.of(new Failed2(new Failed2Value("no claim id")));
        }
        if (!id.startsWith("claim-")) {
            return Optional.of(new Failed2(new Failed2Value("not a claim: " + id)));
        }
        String number = id.substring("claim-".length());
        if (number.isEmpty() || !number.chars().allMatch(c -> c >= '0' && c <= '9')) {
            return Optional.empty();
        }
        // A claim's number may be longer than a long holds.
        int rest = new BigInteger(number).mod(BigInteger.valueOf(3)).intValue();
        if (rest == 1) {
            return Optional.of(new Judged(new JudgedValue(new Passed())));
        }
        if (rest == 2) {
            return Optional.of(new Judged(new JudgedValue(new Failed())));
        }
        return Optional.of(new Judged(new JudgedValue(new Unsure())));
    }
}
