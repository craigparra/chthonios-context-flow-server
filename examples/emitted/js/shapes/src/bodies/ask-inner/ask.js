// Made once by flow emit, and never written again. This file is yours: write the body of ask here.
import * as $ from "../../runtime.js";
import * as T from "../../types.js";

/**
 * The effect node ask of ask-inner. Give one of new T.Yes(), new T.No(),
 * or null when there is no answer. The function may be async. Until it is written it throws $.NoBody, so that
 * a body nobody has written is never taken for a body with no answer.
 *
 * @param {T.AskInput} input
 * @returns {T.AskOutput | null | Promise<T.AskOutput | null>}
 */
export function ask(input) {
  throw new $.NoBody("ask", "ask-inner");
}
