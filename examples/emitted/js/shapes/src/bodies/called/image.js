// Made once by flow emit, and never written again. This file is yours: write the body of image here.
import * as $ from "../../runtime.js";
import * as T from "../../types.js";

/**
 * The relation node image of called. Give one of new T.Named(value),
 * or null when there is no answer. The function may be async. Until it is written it throws $.NoBody, so that
 * a body nobody has written is never taken for a body with no answer.
 *
 * @param {T.ImageInput} input
 * @returns {T.ImageOutput | null | Promise<T.ImageOutput | null>}
 */
export function image(input) {
  throw new $.NoBody("image", "called");
}
