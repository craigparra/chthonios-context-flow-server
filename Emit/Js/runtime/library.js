
// The provided interfaces the runtime answers, each with what every JavaScript has. Nothing is proved of an answer:
// the package's tests hold each to its interface's type and contract.

/** The regular expression a text writes, as JavaScript reads one, in Unicode mode. One it can't read has no answer. */
function expression(name, given, flags) {
  try {
    return new RegExp(given[0], flags);
  } catch (fault) {
    if (fault instanceof SyntaxError) throw new NoAnswer(name, given);
    throw fault;
  }
}

/** regex.matches: whether the pattern is found anywhere in the text. */
export function regexMatches(pattern, text) {
  return expression("regex.matches", [pattern, text], "u").test(text);
}

/** regex.replace: the text with each match become the replacement, in which `$1` and `$&` mean what JavaScript's
 * `replace` says. */
export function regexReplace(pattern, text, replacement) {
  return text.replace(expression("regex.replace", [pattern, text, replacement], "gu"), replacement).toWellFormed();
}
