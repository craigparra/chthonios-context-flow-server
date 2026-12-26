// Made once by flow emit, and never written again. This file is yours: write the body of check-claim here.
import * as $ from "../../runtime.js";
import * as T from "../../types.js";

/**
 * The effect node check-claim of check-item. Give one of new T.Judged(value), new T.Failed2(value),
 * or null when there is no answer. The function may be async. Until it is written it throws $.NoBody, so that
 * a body nobody has written is never taken for a body with no answer.
 *
 * Directions, from the binding corpus-check-javascript:
 * - flow-bind-js:web-standards-only: Write the body with what web standards give alone. Use no module of Node's own and nothing that has to be installed.
 * - flow-bind-js:no-network: The body opens no network connection of any kind and looks up no host name. Whatever it needs from outside arrives in its input.
 *
 * @param {T.ClaimValue} input
 * @returns {T.CheckClaimOutput | null | Promise<T.CheckClaimOutput | null>}
 */
export function checkClaim(input) {
  throw new $.NoBody("check-claim", "check-item");
}
