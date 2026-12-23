import Flow.Text
/-!
The calendar: dates, times of day, instants and durations, as whole numbers.

- A date is a number of days from 1970-01-01, in the proleptic Gregorian calendar, for years 1 to 9999.
- A time is a number of nanoseconds from midnight.
- An instant is a number of nanoseconds from 1970-01-01T00:00:00Z. There are no leap seconds: every day is
  86,400 seconds.
- A duration is a number of nanoseconds, of either sign.

All of it is arithmetic on whole numbers, with `/` and `%` rounding toward negative infinity for a positive
divisor, so every language gives the same answers.
-/
namespace Flow.Calendar

def nanosPerSecond : Int := 1000000000
def nanosPerDay : Int := 86400000000000

def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysIn (y m : Int) : Int :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- Whether the year, month and day name a date the language holds. -/
def valid (y m d : Int) : Bool :=
  decide (1 ≤ y) && decide (y ≤ 9999) && decide (1 ≤ m) && decide (m ≤ 12) && decide (1 ≤ d) && decide (d ≤ daysIn y m)

/-- The day number of a year, month and day. The year is counted from March, so that the leap day comes last. -/
def daysOf (y m d : Int) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let mp := if 2 < m then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- The year, month and day of a day number. -/
def civil (z : Int) : Int × Int × Int :=
  let z := z + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (if m ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400, m, d)

def year (z : Int) : Int := (civil z).1
def month (z : Int) : Int := (civil z).2.1
def day (z : Int) : Int := (civil z).2.2
/-- 1 for Monday to 7 for Sunday. Day 0 was a Thursday. -/
def weekday (z : Int) : Int := (z + 3) % 7 + 1

def hour (t : Int) : Int := t / 3600000000000
def minute (t : Int) : Int := t / 60000000000 % 60
def second (t : Int) : Int := t / nanosPerSecond % 60
def nanosecond (t : Int) : Int := t % nanosPerSecond

def dateOf (i : Int) : Int := i / nanosPerDay
def timeOf (i : Int) : Int := i % nanosPerDay
def instantOf (date time : Int) : Int := date * nanosPerDay + time

/-! ## Text -/

/-- The digits of `n`, with zeros in front up to `width`. -/
def pad (width : Nat) (n : Int) : List Char :=
  let ds := (toString n.natAbs).toList
  List.replicate (width - ds.length) '0' ++ ds

def dropZeros (cs : List Char) : List Char := (cs.reverse.dropWhile (· == '0')).reverse

/-- A point and the nanoseconds without zeros at the end, or nothing when there are none. -/
def fraction (nanos : Int) : List Char :=
  if nanos == 0 then [] else '.' :: dropZeros (pad 9 nanos)

def dateL (z : Int) : List Char :=
  let (y, m, d) := civil z
  pad 4 y ++ ['-'] ++ pad 2 m ++ ['-'] ++ pad 2 d

def timeL (t : Int) : List Char :=
  pad 2 (hour t) ++ [':'] ++ pad 2 (minute t) ++ [':'] ++ pad 2 (second t) ++ fraction (nanosecond t)

def instantL (i : Int) : List Char := dateL (dateOf i) ++ ['T'] ++ timeL (timeOf i) ++ ['Z']

/-- Seconds only: `PT90S`, `PT0.5S`, `-PT1S`. A day or a month isn't a fixed length. -/
def durationL (n : Int) : List Char :=
  let a : Int := n.natAbs
  (if n < 0 then ['-'] else []) ++ ['P', 'T'] ++ (toString (a / nanosPerSecond)).toList ++ fraction (a % nanosPerSecond) ++ ['S']

def dateText (z : Int) : String := String.ofList (dateL z)
def timeText (t : Int) : String := String.ofList (timeL t)
def instantText (i : Int) : String := String.ofList (instantL i)
def durationText (n : Int) : String := String.ofList (durationL n)

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- The number the digits write. Nothing for no characters or for one that isn't a digit. -/
def num (cs : List Char) : Option Int :=
  if cs.isEmpty then none else (Text.digits 0 cs).map (fun n => (n : Int))

/-- `YYYY-MM-DD`, of a date the language holds. -/
def parseDateL : List Char → Option Int
  | [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2] =>
    match num [y1, y2, y3, y4], num [m1, m2], num [d1, d2] with
    | some y, some m, some d => if valid y m d then some (daysOf y m d) else none
    | _, _, _ => none
  | _ => none

/-- Nothing, or a point and one to nine digits, as nanoseconds. -/
def parseFraction : List Char → Option Int
  | [] => some 0
  | '.' :: f =>
    if f.isEmpty || 9 < f.length then none
    else (Text.digits 0 f).map (fun n => ((n * 10 ^ (9 - f.length) : Nat) : Int))
  | _ => none

/-- `HH:MM:SS` with an optional fraction. No leap second, and no `24:00:00`. -/
def parseTimeL : List Char → Option Int
  | h1 :: h2 :: ':' :: m1 :: m2 :: ':' :: s1 :: s2 :: rest =>
    match num [h1, h2], num [m1, m2], num [s1, s2], parseFraction rest with
    | some h, some m, some s, some f =>
      if h < 24 && m < 60 && s < 60 then some (((h * 60 + m) * 60 + s) * nanosPerSecond + f) else none
    | _, _, _, _ => none
  | _ => none

/-- `+HH:MM` or `-HH:MM`, in minutes. -/
def parseOffsetL : List Char → Option Int
  | [sg, h1, h2, ':', m1, m2] =>
    match num [h1, h2], num [m1, m2] with
    | some h, some m =>
      if (sg == '+' || sg == '-') && h < 24 && m < 60 then some (if sg == '-' then -(h * 60 + m) else h * 60 + m)
      else none
    | _, _ => none
  | _ => none

/-- A date, `T`, a time, and `Z` or an offset, brought to UTC. -/
def parseInstantL (cs : List Char) : Option Int :=
  match parseDateL (cs.take 10), cs.drop 10 with
  | some d, 'T' :: rest =>
    let zoned : Option (List Char × Int) :=
      if rest.getLast? == some 'Z' then some (rest.dropLast, 0)
      else (parseOffsetL (rest.drop (rest.length - 6))).map (fun off => (rest.take (rest.length - 6), off))
    match zoned with
    | some (timeCs, off) =>
      (parseTimeL timeCs).map (fun t => instantOf d t - off * 60 * nanosPerSecond)
    | none => none
  | _, _ => none

/-- Whole digits and then `unit`, if they are next. -/
def parseUnit (unit : Char) (cs : List Char) : Option Int × List Char :=
  let ds := cs.takeWhile isDigit
  if !ds.isEmpty && (cs.drop ds.length).head? == some unit then (num ds, cs.drop (ds.length + 1)) else (none, cs)

/-- Seconds with an optional fraction and `S`, as nanoseconds, or nothing more. -/
def parseSeconds (cs : List Char) : Option (Option Int) :=
  if cs.isEmpty then some none
  else
    let ds := cs.takeWhile isDigit
    let rest := cs.drop ds.length
    match num ds, rest.getLast? with
    | some s, some 'S' => (parseFraction rest.dropLast).map (fun f => some (s * nanosPerSecond + f))
    | _, _ => none

/-- `PT`, then hours, minutes and seconds, each optional but at least one, in that order. A `-` in front makes it
negative. Days and longer aren't read. -/
def parseDurationL (cs : List Char) : Option Int :=
  let neg := cs.head? == some '-'
  match (if neg then cs.drop 1 else cs) with
  | 'P' :: 'T' :: rest =>
    let (h, rest) := parseUnit 'H' rest
    let (m, rest) := parseUnit 'M' rest
    match parseSeconds rest with
    | some s =>
      if h.isNone && m.isNone && s.isNone then none
      else
        let n := ((h.getD 0 * 60 + m.getD 0) * 60) * nanosPerSecond + s.getD 0
        some (if neg then -n else n)
    | none => none
  | _ => none

def parseDate (t : String) : Option Int := parseDateL t.toList
def parseTime (t : String) : Option Int := parseTimeL t.toList
def parseInstant (t : String) : Option Int := parseInstantL t.toList
def parseDuration (t : String) : Option Int := parseDurationL t.toList

end Flow.Calendar
