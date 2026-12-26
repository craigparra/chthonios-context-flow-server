// Made once by flow emit, and never written again. This file is yours: write the body of check-corpus here.
import * as $ from "../../runtime.js";
import * as T from "../../types.js";

/**
 * The effect node check-corpus of corpus-check. Give one of new T.Listed(value), new T.Failed2(value),
 * or null when there is no answer. The function may be async. Until it is written it throws $.NoBody, so that
 * a body nobody has written is never taken for a body with no answer.
 *
 * Directions, from the binding corpus-check-javascript:
 * - flow-bind-js:web-standards-only: Write the body with what web standards give alone. Use no module of Node's own and nothing that has to be installed.
 *
 * @param {T.CheckCorpusInput} input
 * @returns {T.CheckCorpusOutput | null | Promise<T.CheckCorpusOutput | null>}
 */
export function checkCorpus(input) {
  throw new $.NoBody("check-corpus", "corpus-check");
}
