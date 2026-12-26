import Emit.Java.Text
/-!
The provided interfaces in Java: the name of each one's method, and the default the binding gives for each of the
standard set that the JDK's own library can answer.

Lean doesn't know what an interface answers, so no fixture tests a default. `ProvidedTest` holds each to its
interface's type and contract, and `hash.sha256` to digests Lean computes.
-/
namespace Emit.Java

/-- The method of `Provided` for an interface: `hash.sha256` is `hashSha256`. -/
def providedFn (name : String) : String := safe (memberCase name)

/-- A default for a provided interface: the lines of its method's body, which names the parameters as the interface
does, the classes the file must import, and the part of the JDK it is made from. `RESULT` in a line stands for the
class of the interface's result. -/
structure Default where
  source : List String
  imports : List String := []
  uses : String

/-- A regular expression `java.util.regex` can't read, or can't finish, has no answer. -/
def regexDefault (name call arguments : String) : Default :=
  { imports := ["java.util.regex.Pattern"], uses := "java.util.regex",
    source := ["try {", s!"    return {call};", "} catch (RuntimeException | StackOverflowError unread) {",
      s!"    throw new NoAnswer({javaString name}, {arguments});", "}"] }

/-- `zone.to_instant`. Where a zone's clocks go back, a local time comes twice, and the direction says which of the
two instants the package gives. -/
def zoneInstantDefault (later : Bool) : Default :=
  { imports := ["java.time.DateTimeException", "java.time.LocalDateTime", "java.time.ZoneId", "java.time.ZoneOffset"], uses := "java.time",
    source := [
      s!"// Where a zone's clocks go back, a local time comes twice, and this gives the {if later then "later" else "earlier"}. Where they go forward,",
      "// a local time is skipped, and this gives nothing, as it does for a zone the JDK's data doesn't have.",
      "try {",
      "    LocalDateTime wall = LocalDateTime.of(date, time);",
      "    List<ZoneOffset> offsets = ZoneId.of(zone).getRules().getValidOffsets(wall);",
      "    if (offsets.isEmpty()) {",
      "        return Optional.empty();",
      "    }",
      s!"    Instant found = wall.toInstant(offsets.get({if later then "offsets.size() - 1" else "0"}));",
      "    return Scalars.holdsInstant(found) ? Optional.of(found) : Optional.empty();",
      "} catch (DateTimeException unknown) {",
      "    return Optional.empty();",
      "}"] }

/-- The default for a standard interface, or none: `locale.*` needs data the JDK's own library doesn't hold in the
form the interface asks. -/
def standardDefault (name : String) : Option Default :=
  match name with
  | "regex.matches" => some (regexDefault name "Pattern.compile(pattern).matcher(text).find()" "pattern, text")
  | "regex.replace" =>
    some (regexDefault name "Pattern.compile(pattern).matcher(text).replaceAll(replacement)" "pattern, text, replacement")
  | "float.add" => some { source := ["return a + b;"], uses := "double" }
  | "float.sub" => some { source := ["return a - b;"], uses := "double" }
  | "float.mul" => some { source := ["return a * b;"], uses := "double" }
  | "float.div" => some { source := ["// IEEE 754: an infinity for a division by zero, and NaN for 0 / 0.", "return a / b;"], uses := "double" }
  | "float.sqrt" => some { source := ["// IEEE 754: NaN for a negative number. The root of -0.0 is -0.0.", "return Math.sqrt(x);"], uses := "Math" }
  | "float.of_decimal" => some { source := ["// The nearest float, ties to even. One past the greatest is an infinity.", "return d.doubleValue();"], uses := "BigDecimal" }
  | "float.to_decimal" => some { source := ["if (!Double.isFinite(x)) {", "    return Optional.empty();", "}",
        "// A double is a whole number of halvings, so BigDecimal holds it exactly.",
        "// Nothing, too, at a scale past a BigDecimal's reach.",
        "return Ops.rounded(new BigDecimal(x), scale, mode.tag());"], uses := "BigDecimal" }
  | "hash.sha256" => some {
      imports := ["java.security.MessageDigest", "java.security.NoSuchAlgorithmException"], uses := "java.security.MessageDigest",
      source := ["try {", "    return Bytes.of(MessageDigest.getInstance(\"SHA-256\").digest(data.toArray()));",
        "} catch (NoSuchAlgorithmException absent) {", "    // Every JDK has SHA-256.", "    throw new NoAnswer(\"hash.sha256\", data);", "}"] }
  | "zone.to_local" => some {
      imports := ["java.time.DateTimeException", "java.time.LocalDateTime", "java.time.ZoneId"], uses := "java.time",
      source := [
        "// A zone the JDK's time zone data doesn't have, and a local day outside years 1 to 9999, give nothing.",
        "try {",
        "    LocalDateTime wall = LocalDateTime.ofInstant(at, ZoneId.of(zone));",
        "    if (!Scalars.holdsDate(wall.toLocalDate())) {",
        "        return Optional.empty();",
        "    }",
        "    return Optional.of(new RESULT(wall.toLocalDate(), wall.toLocalTime()));",
        "} catch (DateTimeException unknown) {",
        "    return Optional.empty();",
        "}"] }
  | "zone.to_instant" => some (zoneInstantDefault false)
  | "compress.deflate" => some {
      imports := ["java.io.ByteArrayOutputStream", "java.util.zip.Deflater"], uses := "java.util.zip",
      source := ["// Raw DEFLATE, RFC 1951, with no header.",
        "Deflater squeezer = new Deflater(Deflater.BEST_COMPRESSION, true);",
        "try {",
        "    squeezer.setInput(data.toArray());",
        "    squeezer.finish();",
        "    ByteArrayOutputStream found = new ByteArrayOutputStream();",
        "    byte[] part = new byte[8192];",
        "    while (!squeezer.finished()) {",
        "        found.write(part, 0, squeezer.deflate(part));",
        "    }",
        "    return Bytes.of(found.toByteArray());",
        "} finally {",
        "    squeezer.end();",
        "}"] }
  | "compress.inflate" => some {
      imports := ["java.io.ByteArrayOutputStream", "java.util.zip.DataFormatException", "java.util.zip.Inflater"], uses := "java.util.zip",
      source := ["// Raw DEFLATE, RFC 1951. Nothing for bytes that aren't one whole stream of it.",
        "Inflater puffer = new Inflater(true);",
        "try {",
        "    puffer.setInput(data.toArray());",
        "    ByteArrayOutputStream found = new ByteArrayOutputStream();",
        "    byte[] part = new byte[8192];",
        "    while (!puffer.finished()) {",
        "        int count = puffer.inflate(part);",
        "        // A stream that holds no bytes is finished after a read of none.",
        "        if (count == 0 && !puffer.finished() && (puffer.needsInput() || puffer.needsDictionary())) {",
        "            return Optional.empty();",
        "        }",
        "        found.write(part, 0, count);",
        "    }",
        "    return puffer.getRemaining() == 0 ? Optional.of(Bytes.of(found.toByteArray())) : Optional.empty();",
        "} catch (DataFormatException unread) {",
        "    return Optional.empty();",
        "} finally {",
        "    puffer.end();",
        "}"] }
  | _ => none

end Emit.Java
