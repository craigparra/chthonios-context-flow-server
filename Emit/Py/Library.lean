import Emit.Py.Text
/-!
The provided interfaces in Python: the name of each one's method, and the default the binding gives for each of
the standard set that Python's library can answer.

Lean doesn't know what an interface answers, so no fixture tests a default. `tests/test_provided.py` holds each to
its interface's type and contract, and `hash.sha256` to digests Lean computes. A default is here only once some
checked-in package calls its interface.
-/
namespace Emit.Py

/-- The method of `Provided` for an interface: `hash.sha256` is `hash_sha256`. -/
def providedFn (name : String) : String :=
  let s := name.replace "." "_"
  if pyKeywords.contains s then s ++ "_" else s

/-- A default for a provided interface: the lines of its method's body, which names the parameters as the
interface does, what the module must import, the names of `_runtime.py` it uses, and the part of Python's library
it is made from. `RESULT` in a line stands for the class of the interface's result. -/
structure Default where
  source : List String
  imports : List String := []
  needs : List String := []
  uses : String

/-- A regular expression Python's `re` can't read has no answer. -/
def regexDefault (name call : String) (arguments : String) : Default :=
  { imports := ["import re"], needs := ["NoAnswer"], uses := "re",
    source := ["try:", s!"    return {call}", "except (re.error, RecursionError, OverflowError):",
      s!"    raise NoAnswer({pyString name}, {arguments}) from None"] }

def floatDefault (source : List String) (imports : List String := []) (needs : List String := []) : Default :=
  { source, imports, needs := ["Float64"] ++ needs, uses := "float" }

/-- The moment `at`, which is nanoseconds from 1970, as Python's `datetime` in UTC. -/
def momentOf (nanos : String) : String :=
  s!"datetime.datetime(1970, 1, 1, tzinfo=datetime.timezone.utc) + datetime.timedelta(seconds={nanos} // 1_000_000_000)"

/-- `zone.to_instant`. Where a zone's clocks go back, a local time comes twice: Python's `fold` says which of the two
is meant, and the direction says which the package gives. -/
def zoneInstantDefault (later : Bool) : Default :=
  { imports := ["import datetime", "import zoneinfo"], needs := ["Instant"], uses := "zoneinfo",
    source := [
      s!"# Where a zone's clocks go back, a local time comes twice, and this gives the {if later then "later" else "earlier"}. Where they go forward,",
      "# a local time is skipped, and this gives None, as it does for a zone the system's data doesn't have.",
      "try:",
      "    zone_ = zoneinfo.ZoneInfo(zone)",
      "    wall = datetime.datetime(1970, 1, 1) + datetime.timedelta(days=date.days, seconds=time.nanos // 1_000_000_000)",
      s!"    offset = wall.replace(tzinfo=zone_{if later then ", fold=1" else ""}).utcoffset()",
      "    seconds = offset // datetime.timedelta(seconds=1)",
      "    found = Instant((date.days * 86_400 - seconds) * 1_000_000_000 + time.nanos)",
      s!"    moment = {momentOf "found.nanos"}",
      "    if moment.astimezone(zone_).utcoffset() != offset:",
      "        return None",
      "    return found",
      "except (KeyError, ValueError, OverflowError, OSError):",
      "    return None"] }

/-- The default for a standard interface, or none: `locale.*` needs data Python's library doesn't hold. -/
def standardDefault (name : String) : Option Default :=
  match name with
  | "regex.matches" => some (regexDefault name "re.search(pattern, text) is not None" "pattern, text")
  | "regex.replace" => some (regexDefault name "re.sub(pattern, replacement, text)" "pattern, text, replacement")
  | "float.add" => some (floatDefault ["return Float64.of_float(a.value + b.value)"])
  | "float.sub" => some (floatDefault ["return Float64.of_float(a.value - b.value)"])
  | "float.mul" => some (floatDefault ["return Float64.of_float(a.value * b.value)"])
  | "float.div" => some (floatDefault [
      "if b.value != 0:",
      "    return Float64.of_float(a.value / b.value)",
      "# Python raises where IEEE 754 gives an infinity, or NaN for 0 / 0 and NaN / 0.",
      "if a.value == 0 or a.value != a.value:",
      "    return Float64.of_float(math.nan)",
      "return Float64.of_float(math.copysign(math.inf, a.value) * math.copysign(1.0, b.value))"] ["import math"])
  | "float.sqrt" => some (floatDefault [
      "# Python raises where IEEE 754 gives NaN. The root of -0.0 is -0.0.",
      "return Float64.of_float(math.sqrt(x.value) if x.value >= 0 else math.nan)"] ["import math"])
  | "float.of_decimal" => some (floatDefault [
      "exact = Fraction(d.unscaled, 10**d.scale)",
      "if exact == 0:",
      "    return Float64(0)",
      "# The nearest float, ties to even. One past the greatest is an infinity.",
      "return Float64(Float64._nearest(abs(exact)) + (Float64._sign() if exact < 0 else 0))"]
      ["from fractions import Fraction"] ["Decimal"])
  | "float.to_decimal" => some (floatDefault [
      "if not math.isfinite(x.value):",
      "    return None",
      "exact = Fraction(x.value)",
      "places = max(scale, 0)",
      "return Decimal(_round_div(exact.numerator * 10**places, exact.denominator, mode), places)"]
      ["import math", "from fractions import Fraction"] ["Decimal", "_round_div"])
  | "hash.sha256" => some {
      imports := ["import hashlib"], uses := "hashlib",
      source := ["return hashlib.sha256(data).digest()"] }
  | "zone.to_local" => some {
      imports := ["import datetime", "import zoneinfo"], needs := ["Date", "Time"], uses := "zoneinfo",
      source := [
        "# A zone the system's time zone data doesn't have, and a local day outside years 1 to 9999, give None.",
        "try:",
        s!"    moment = {momentOf "at.nanos"}",
        "    offset = moment.astimezone(zoneinfo.ZoneInfo(zone)).utcoffset()",
        "    days, nanos = divmod(at.nanos + (offset // datetime.timedelta(seconds=1)) * 1_000_000_000, 86_400_000_000_000)",
        "    return RESULT(date=Date(days), time=Time(nanos))",
        "except (KeyError, ValueError, OverflowError, OSError):",
        "    return None"] }
  | "zone.to_instant" => some (zoneInstantDefault false)
  | "compress.deflate" => some {
      imports := ["import zlib"], uses := "zlib",
      source := ["# Raw DEFLATE, RFC 1951, with no header.", "squeezer = zlib.compressobj(9, zlib.DEFLATED, -15)",
        "return squeezer.compress(data) + squeezer.flush()"] }
  | "compress.inflate" => some {
      imports := ["import zlib"], uses := "zlib",
      source := ["# Raw DEFLATE, RFC 1951. None for bytes that aren't one whole stream of it.",
        "puffer = zlib.decompressobj(-15)", "try:", "    found = puffer.decompress(data) + puffer.flush()",
        "except zlib.error:", "    return None", "return found if puffer.eof and not puffer.unused_data else None"] }
  | _ => none

end Emit.Py
