// A body for check-claim of check-item, written by hand to try the judge with. It passes every example in
// examples/examples/check-claim.json. The rule is made up: a claim's number, divided by three, decides its verdict.
import * as T from "../../types.js";

/**
 * @param {T.ClaimValue} input
 * @returns {T.CheckClaimOutput | null}
 */
export function checkClaim(input) {
  if (input.id === "") return new T.Failed2(new T.Failed2Value({ reason: "no claim id" }));
  if (!input.id.startsWith("claim-")) return new T.Failed2(new T.Failed2Value({ reason: "not a claim: " + input.id }));
  const number = input.id.slice("claim-".length);
  if (!/^[0-9]+$/.test(number)) return null;
  const rest = BigInt(number) % 3n;
  if (rest === 1n) return new T.Judged(new T.JudgedValue({ verdict: new T.Passed() }));
  if (rest === 2n) return new T.Judged(new T.JudgedValue({ verdict: new T.Failed() }));
  return new T.Judged(new T.JudgedValue({ verdict: new T.Unsure() }));
}
