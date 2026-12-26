// Made once by flow emit, and never written again. This file is yours: write the body of summarise-check here.
import * as $ from "../../runtime.js";
import * as T from "../../types.js";

/**
 * The effect node summarise-check of corpus-check. Give one of new T.Summary(value), new T.Failed2(value),
 * or null when there is no answer. The function may be async. Until it is written it throws $.NoBody, so that
 * a body nobody has written is never taken for a body with no answer.
 *
 * Directions, from the binding corpus-check-javascript:
 * - flow-bind-js:web-standards-only: Write the body with what web standards give alone. Use no module of Node's own and nothing that has to be installed.
 * - flow-bind-js:idempotent: Running the body twice with one input leaves the world as running it once does, and gives the same output both times.
 *
 * @param {T.SummariseValue} input
 * @returns {T.SummariseCheckOutput | null | Promise<T.SummariseCheckOutput | null>}
 */
export function summariseCheck(input) {
  throw new $.NoBody("summarise-check", "corpus-check");
}
