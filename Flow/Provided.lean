import Flow.Parse
/-!
The standard set of provided interfaces: what every flow may call without declaring it.

Each is a function the flow language can't reproduce bit for bit in every target language by its own operations, or
one that needs a library. One marked `exact` still gives the same bytes everywhere: its standard fixes the answer.
A language binding maps each to its ecosystem's own implementation.
-/
namespace Flow

def standardText : String :=
"provided regex.matches(pattern: Text, text: Text): Bool
provided regex.replace(pattern: Text, text: Text, replacement: Text): Text
provided exact float.add(a: Float64, b: Float64): Float64
provided exact float.sub(a: Float64, b: Float64): Float64
provided exact float.mul(a: Float64, b: Float64): Float64
provided exact float.div(a: Float64, b: Float64): Float64
provided exact float.sqrt(x: Float64): Float64
provided exact float.of_decimal(d: Decimal): Float64
provided exact float.to_decimal(x: Float64, scale: Int, mode: Rounding): Decimal?
provided exact hash.sha256(data: Bytes): Bytes
  ensures size(out) == 32
provided zone.to_local(at: Instant, zone: Text): { date: Date, time: Time }?
provided zone.to_instant(date: Date, time: Time, zone: Text): Instant?
provided locale.upper(text: Text, locale: Text): Text
provided locale.lower(text: Text, locale: Text): Text
provided locale.compare(a: Text, b: Text, locale: Text): Int
provided compress.deflate(data: Bytes): Bytes
provided exact compress.inflate(data: Bytes): Bytes?"

/-- The standard set, read from its declarations. A test checks that all of it reads. -/
def standardProvided : List Provided :=
  match parseDecls standardText with
  | .ok (_, ps) => ps
  | .error _ => []

end Flow
