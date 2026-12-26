// Made once by flow emit, and never written again. This file is yours: write the body of ask-inner here.
import * as $ from "../../runtime.js";
import * as T from "../../types.js";

/**
 * The relation node ask-inner of ask-top. Give one of new T.Go(value),
 * or null when there is no answer. The function may be async. Until it is written it throws $.NoBody, so that
 * a body nobody has written is never taken for a body with no answer.
 *
 * @param {T.AskInput} input
 * @returns {T.AskInnerOutput | null | Promise<T.AskInnerOutput | null>}
 */
export function askInner(input) {
  throw new $.NoBody("ask-inner", "ask-top");
}
