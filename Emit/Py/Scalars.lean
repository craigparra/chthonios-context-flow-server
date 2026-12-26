import Flow.Scalar
import Emit.Py.Text
/-!
The Python for each scalar type.

Lean compares values by their structure: `Decimal "1.0"` isn't `Decimal "1.00"`, a NaN equals itself, `-0.0` isn't
`0.0`, and a time counts nanoseconds. Python's `decimal.Decimal`, `float` and `datetime` each break one of those. So
a decimal, a float, a date, a time, an instant and a duration are small frozen classes over what Lean holds, each
ported from `Flow/Decimal.lean`, `Flow/Float.lean`, `Flow/Calendar.lean` and `Flow/Json.lean`. A sized integer is an
`int`, and an identifier a `str`, under an alias that carries the check `is_a` makes.

Lean doesn't prove this text. The fixtures test it.
-/
namespace Emit.Py
open Flow

/-- A piece of `_runtime.py` that is there only when something needs it. -/
structure Block where
  name : String
  /-- The blocks this one uses. -/
  deps : List String := []
  /-- The `import` lines it needs. -/
  imports : List String := []
  source : String

/-- The lines of a block's source, without the empty lines around it. -/
def Block.lines (b : Block) : List String :=
  let ls := b.source.splitOn "\n"
  ((ls.dropWhile (·.isEmpty)).reverse.dropWhile (·.isEmpty)).reverse

/-- A source text without the empty lines around it. -/
def trimmed (source : String) : String := "\n".intercalate ({ name := "", source : Block }).lines

/-- The Python name of a scalar type. -/
def scalarName (s : Scalar) : String := if s == .bytes then "bytes" else s.name

/-- Every name a scalar may take at the top of a module. -/
def scalarNames : List String := Scalar.all.map scalarName

def decimalBlock : Block := { name := "Decimal", imports := ["import re"], source := r#"
@dataclass(frozen=True)
class Decimal:
    """An exact decimal: `unscaled / 10 ** scale`. `1.0` and `1.00` are two values, as they are two texts."""

    unscaled: int
    scale: int

    def __post_init__(self) -> None:
        if not (_whole(self.unscaled) and _whole(self.scale) and self.scale >= 0):
            raise ValueError(f"not a Decimal: {self.unscaled!r} at scale {self.scale!r}")

    @staticmethod
    def parse(text: str) -> Decimal | None:
        """The decimal a text writes, or None: digits, with a point and more digits if there are any after it."""
        found = re.fullmatch(r"(-?)(0|[1-9][0-9]*)(?:\.([0-9]+))?", text)
        if found is None:
            return None
        fraction = found[3] or ""
        number = int(found[2] + fraction)
        if found[1] and number == 0:
            return None
        return Decimal(-number if found[1] else number, len(fraction))

    @staticmethod
    def of(text: str) -> Decimal:
        found = Decimal.parse(text)
        if found is None:
            raise ValueError(f'expected a Decimal, as digits with a point, like "12.50", got {text!r}')
        return found

    @staticmethod
    def from_json(j: Any) -> Decimal:
        if not isinstance(j, str):
            raise ValueError(f'expected a Decimal as text, like "12.50", got {j!r}')
        return Decimal.of(j)

    def to_json(self) -> str:
        return str(self)

    def __str__(self) -> str:
        digits = str(abs(self.unscaled)).rjust(self.scale + 1, "0")
        whole, fraction = digits[: len(digits) - self.scale], digits[len(digits) - self.scale :]
        return ("-" if self.unscaled < 0 else "") + whole + ("." + fraction if self.scale else "")

    def _beside(self, other: Decimal) -> tuple[int, int, int]:
        """Both numbers at the larger scale."""
        scale = max(self.scale, other.scale)
        return self.unscaled * 10 ** (scale - self.scale), other.unscaled * 10 ** (scale - other.scale), scale

    def __add__(self, other: Decimal) -> Decimal:
        a, b, scale = self._beside(other)
        return Decimal(a + b, scale)

    def __sub__(self, other: Decimal) -> Decimal:
        a, b, scale = self._beside(other)
        return Decimal(a - b, scale)

    def __mul__(self, other: Decimal) -> Decimal:
        return Decimal(self.unscaled * other.unscaled, self.scale + other.scale)

    def __lt__(self, other: Decimal) -> bool:
        a, b, _ = self._beside(other)
        return a < b

    def __le__(self, other: Decimal) -> bool:
        a, b, _ = self._beside(other)
        return a <= b
"# }

def floatBlock : Block := { name := "_Float", imports := ["import math", "import re", "import struct"], source := r#"
@dataclass(frozen=True)
class _Float:
    """A float held as its bits, so that a NaN equals itself and -0.0 isn't 0.0, as in the flow language."""

    bits: int

    _exponent_bits = 11
    _fraction_bits = 52
    _format = ">d"
    _digits = 17

    def __post_init__(self) -> None:
        if not (_whole(self.bits) and 0 <= self.bits < 2 * self._sign()):
            raise ValueError(f"not the bits of a {type(self).__name__}: {self.bits!r}")

    @classmethod
    def _sign(cls) -> int:
        return 1 << (cls._exponent_bits + cls._fraction_bits)

    @classmethod
    def _infinity(cls) -> int:
        return ((1 << cls._exponent_bits) - 1) << cls._fraction_bits

    @classmethod
    def _nan(cls) -> int:
        return cls._infinity() | (1 << (cls._fraction_bits - 1))

    @classmethod
    def _nearest(cls, number: Fraction) -> int:
        return _nearest_bits(number, cls._exponent_bits, cls._fraction_bits)

    @property
    def value(self) -> float:
        """Python's float for these bits. A Float32 widens exactly."""
        return struct.unpack(self._format, self.bits.to_bytes(struct.calcsize(self._format), "big"))[0]

    @classmethod
    def of_float(cls, value: float) -> Self:
        """The float nearest a Python float, ties to even. Any NaN becomes the one NaN that "NaN" reads as."""
        if value != value:
            return cls(cls._nan())
        sign = cls._sign() if math.copysign(1.0, value) < 0 else 0
        if value in (math.inf, -math.inf):
            return cls(sign + cls._infinity())
        return cls(sign + (0 if value == 0 else cls._nearest(Fraction(abs(value)))))

    @classmethod
    def of_number(cls, number: int | float | decimal.Decimal) -> Self:
        """The float nearest a number as JSON writes it, ties to even. One past the greatest float is refused."""
        if isinstance(number, bool) or not isinstance(number, (int, float, decimal.Decimal)):
            raise ValueError(f"expected {cls.__name__}: a number, got {number!r}")
        if not (math.isfinite(number) if isinstance(number, float) else _whole(number) or number.is_finite()):
            raise ValueError(f"expected {cls.__name__}: a number, got {number!r}")
        exact = Fraction(number)
        if exact == 0:
            return cls(0)
        bits = cls._nearest(abs(exact))
        if bits == cls._infinity():
            raise ValueError(f"the number {number} is too large for {cls.__name__}")
        return cls(bits + (cls._sign() if exact < 0 else 0))

    @classmethod
    def from_json(cls, j: Any) -> Self:
        """A number, or "NaN", "Infinity", "-Infinity" or "-0.0": a JSON number has no negative zero."""
        named = {"NaN": cls._nan(), "Infinity": cls._infinity(), "-Infinity": cls._sign() + cls._infinity(), "-0.0": cls._sign()}
        if isinstance(j, str):
            if j in named:
                return cls(named[j])
            raise ValueError(f'expected {cls.__name__}: a number, "NaN", "Infinity", "-Infinity" or "-0.0", got {j!r}')
        return cls.of_number(j)

    @classmethod
    def parse(cls, text: str) -> Self | None:
        """The float a literal's text names: a number as JSON writes one, or NaN, Infinity, -Infinity or -0.0."""
        try:
            if text in ("NaN", "Infinity", "-Infinity", "-0.0"):
                return cls.from_json(text)
            if re.fullmatch(r"-?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?", text) is None:
                return None
            return cls.of_number(decimal.Decimal(text))
        except (ValueError, ArithmeticError):
            return None

    @classmethod
    def of(cls, text: str) -> Self:
        found = cls.parse(text)
        if found is None:
            raise ValueError(f"expected {cls.__name__} as a number, got {text!r}")
        return found

    def to_json(self) -> Any:
        """A number with the fewest digits that read back to these bits, or the text of what no number is."""
        sign = self._sign()
        negative, magnitude = self.bits >= sign, self.bits % sign
        if magnitude > self._infinity():
            return "NaN"
        if magnitude == self._infinity():
            return "-Infinity" if negative else "Infinity"
        if magnitude == 0:
            return "-0.0" if negative else 0
        d, k = _shortest(type(self)(magnitude).value, self._digits, lambda d, k: self._nearest(Fraction(d) * Fraction(10) ** k) == magnitude)
        return float(f"{'-' if negative else ''}{d}e{k}")

    def __str__(self) -> str:
        j = self.to_json()
        return j if isinstance(j, str) else dumps(j)

    def _key(self) -> int:
        """The float's place in the total order of IEEE 754: -NaN, -Infinity, …, -0, +0, …, Infinity, NaN."""
        sign = self._sign()
        return self.bits if self.bits < sign else -(self.bits - sign) - 1

    def __lt__(self, other: Self) -> bool:
        return self._key() < other._key()

    def __le__(self, other: Self) -> bool:
        return self._key() <= other._key()
"# }

def float64Block : Block := { name := "Float64", deps := ["_Float"], source := r#"
@dataclass(frozen=True)
class Float64(_Float):
    """A 64-bit float, held as its bits. `value` is Python's float, and `of_float` takes one."""
"# }

def float32Block : Block := { name := "Float32", deps := ["_Float"], source := r#"
@dataclass(frozen=True)
class Float32(_Float):
    """A 32-bit float, held as its bits. `value` is Python's float, and `of_float` rounds one to 32 bits."""

    _exponent_bits = 8
    _fraction_bits = 23
    _format = ">f"
    _digits = 9
"# }

def calendarBlock : Block := { name := "_calendar", imports := ["import re"], source := r#"
_NANOS_PER_SECOND = 1_000_000_000
_NANOS_PER_DAY = 86_400 * _NANOS_PER_SECOND


def _days_in(year: int, month: int) -> int:
    if month == 2:
        return 29 if (year % 4 == 0 and year % 100 != 0) or year % 400 == 0 else 28
    return 30 if month in (4, 6, 9, 11) else 31


def _days_of(year: int, month: int, day: int) -> int:
    """The day number of a date, from 1970-01-01. The year is counted from March, so the leap day comes last."""
    year = year - 1 if month <= 2 else year
    era = year // 400
    year_of_era = year - era * 400
    month_from_march = month - 3 if month > 2 else month + 9
    day_of_year = (153 * month_from_march + 2) // 5 + day - 1
    day_of_era = year_of_era * 365 + year_of_era // 4 - year_of_era // 100 + day_of_year
    return era * 146097 + day_of_era - 719468


def _civil(days: int) -> tuple[int, int, int]:
    """The year, month and day of a day number."""
    days += 719468
    era = days // 146097
    day_of_era = days - era * 146097
    year_of_era = (day_of_era - day_of_era // 1460 + day_of_era // 36524 - day_of_era // 146096) // 365
    day_of_year = day_of_era - (365 * year_of_era + year_of_era // 4 - year_of_era // 100)
    month_from_march = (5 * day_of_year + 2) // 153
    day = day_of_year - (153 * month_from_march + 2) // 5 + 1
    month = month_from_march + 3 if month_from_march < 10 else month_from_march - 9
    return year_of_era + era * 400 + (1 if month <= 2 else 0), month, day


def _fraction_text(nanos: int) -> str:
    """A point and the nanoseconds without zeros at the end, or nothing when there are none."""
    return "" if nanos == 0 else "." + f"{nanos:09d}".rstrip("0")


def _date_text(days: int) -> str:
    year, month, day = _civil(days)
    return f"{year:04d}-{month:02d}-{day:02d}"


def _time_text(nanos: int) -> str:
    seconds = nanos // _NANOS_PER_SECOND
    return f"{seconds // 3600:02d}:{seconds // 60 % 60:02d}:{seconds % 60:02d}" + _fraction_text(nanos % _NANOS_PER_SECOND)


def _instant_text(nanos: int) -> str:
    return _date_text(nanos // _NANOS_PER_DAY) + "T" + _time_text(nanos % _NANOS_PER_DAY) + "Z"


def _duration_text(nanos: int) -> str:
    """Seconds only: PT90S, PT0.5S, -PT1S. A day or a month isn't a fixed length."""
    size = abs(nanos)
    return ("-" if nanos < 0 else "") + f"PT{size // _NANOS_PER_SECOND}" + _fraction_text(size % _NANOS_PER_SECOND) + "S"


def _parse_date(text: str) -> int | None:
    found = re.fullmatch(r"([0-9]{4})-([0-9]{2})-([0-9]{2})", text)
    if found is None:
        return None
    year, month, day = int(found[1]), int(found[2]), int(found[3])
    if not (1 <= year <= 9999 and 1 <= month <= 12 and 1 <= day <= _days_in(year, month)):
        return None
    return _days_of(year, month, day)


def _parse_time(text: str) -> int | None:
    """HH:MM:SS, with up to nine digits of a second after a point. No leap second, and no 24:00:00."""
    found = re.fullmatch(r"([0-9]{2}):([0-9]{2}):([0-9]{2})(?:\.([0-9]{1,9}))?", text)
    if found is None:
        return None
    hour, minute, second = int(found[1]), int(found[2]), int(found[3])
    if hour >= 24 or minute >= 60 or second >= 60:
        return None
    return ((hour * 60 + minute) * 60 + second) * _NANOS_PER_SECOND + int((found[4] or "").ljust(9, "0"))


def _parse_instant(text: str) -> int | None:
    """A date, T, a time, and Z or an offset like +01:00, brought to UTC."""
    days = _parse_date(text[:10])
    if days is None or text[10:11] != "T":
        return None
    rest = text[11:]
    if rest.endswith("Z"):
        clock, offset = rest[:-1], 0
    else:
        found = re.fullmatch(r"([+-])([0-9]{2}):([0-9]{2})", rest[-6:])
        if found is None or int(found[2]) >= 24 or int(found[3]) >= 60:
            return None
        clock = rest[:-6]
        offset = (int(found[2]) * 60 + int(found[3])) * (-1 if found[1] == "-" else 1)
    nanos = _parse_time(clock)
    if nanos is None:
        return None
    return days * _NANOS_PER_DAY + nanos - offset * 60 * _NANOS_PER_SECOND


def _parse_duration(text: str) -> int | None:
    """PT, then hours, minutes and seconds, each optional but at least one, in that order. Days aren't read."""
    found = re.fullmatch(r"(-?)PT(?:([0-9]+)H)?(?:([0-9]+)M)?(?:([0-9]+)(?:\.([0-9]{1,9}))?S)?", text)
    if found is None or (found[2] is None and found[3] is None and found[4] is None):
        return None
    nanos = (int(found[2] or 0) * 60 + int(found[3] or 0)) * 60 * _NANOS_PER_SECOND
    if found[4] is not None:
        nanos += int(found[4]) * _NANOS_PER_SECOND + int((found[5] or "").ljust(9, "0"))
    return -nanos if found[1] else nanos


class _Whole:
    """What a date, a time, an instant and a duration share: each is one whole number, with one text for it."""

    _least = None
    _greatest = None
    _expected = ""
    _read = staticmethod(lambda text: None)
    _write = staticmethod(str)

    def _number(self) -> int:
        raise NotImplementedError

    @classmethod
    def _holds(cls, number: Any) -> bool:
        return _whole(number) and (cls._least is None or cls._least <= number <= cls._greatest)

    def __post_init__(self) -> None:
        if not self._holds(self._number()):
            raise ValueError(f"not a {type(self).__name__}: {self._number()!r}")

    @classmethod
    def parse(cls, text: str) -> Self | None:
        """The value a text writes, or None."""
        number = cls._read(text)
        return cls(number) if number is not None and cls._holds(number) else None

    @classmethod
    def of(cls, text: str) -> Self:
        found = cls.parse(text)
        if found is None:
            raise ValueError(f"expected {cls._expected}, got {text!r}")
        return found

    @classmethod
    def from_json(cls, j: Any) -> Self:
        if not isinstance(j, str):
            raise ValueError(f"expected {cls._expected}, got {j!r}")
        return cls.of(j)

    def to_json(self) -> str:
        return str(self)

    def __str__(self) -> str:
        return self._write(self._number())

    def __lt__(self, other: Self) -> bool:
        return self._number() < other._number()

    def __le__(self, other: Self) -> bool:
        return self._number() <= other._number()
"# }

def dateBlock : Block := { name := "Date", deps := ["_calendar"], source := r#"
@dataclass(frozen=True)
class Date(_Whole):
    """A day of the calendar: days from 1970-01-01, in years 1 to 9999."""

    days: int

    _least, _greatest = -719162, 2932896
    _expected = 'a Date, as "2026-12-23"'
    _read = staticmethod(_parse_date)
    _write = staticmethod(_date_text)

    def _number(self) -> int:
        return self.days
"# }

def timeBlock : Block := { name := "Time", deps := ["_calendar"], source := r#"
@dataclass(frozen=True)
class Time(_Whole):
    """A time of day: nanoseconds from midnight."""

    nanos: int

    _least, _greatest = 0, _NANOS_PER_DAY - 1
    _expected = 'a Time, as "13:05:00" or "13:05:00.5"'
    _read = staticmethod(_parse_time)
    _write = staticmethod(_time_text)

    def _number(self) -> int:
        return self.nanos
"# }

def durationBlock : Block := { name := "Duration", deps := ["_calendar"], source := r#"
@dataclass(frozen=True)
class Duration(_Whole):
    """A length of time: nanoseconds, of either sign."""

    nanos: int

    _expected = 'a Duration, as "PT90S" or "-PT0.5S"'
    _read = staticmethod(_parse_duration)
    _write = staticmethod(_duration_text)

    def _number(self) -> int:
        return self.nanos

    def __add__(self, other: Duration) -> Duration:
        return Duration(self.nanos + other.nanos)

    def __sub__(self, other: Duration) -> Duration:
        return Duration(self.nanos - other.nanos)

    def __mul__(self, times: int) -> Duration:
        return Duration(self.nanos * times)
"# }

def instantBlock : Block := { name := "Instant", deps := ["_calendar", "Duration"], source := r#"
@dataclass(frozen=True)
class Instant(_Whole):
    """A moment: nanoseconds from 1970-01-01T00:00:00Z, on a day in years 1 to 9999. Every day is 86,400 seconds."""

    nanos: int

    _least, _greatest = -719162 * _NANOS_PER_DAY, 2932897 * _NANOS_PER_DAY - 1
    _expected = 'an Instant, as "2026-12-23T13:05:00Z", in years 1 to 9999'
    _read = staticmethod(_parse_instant)
    _write = staticmethod(_instant_text)

    def _number(self) -> int:
        return self.nanos

    def __sub__(self, other: Instant) -> Duration:
        return Duration(self.nanos - other.nanos)
"# }

def heldBlock : Block := { name := "Held", source := r#"
@dataclass(frozen=True)
class Held:
    """What a value of an alias must pass, beside being of the alias's Python type. `is_a` asks it."""

    holds: Callable[[Any], bool]
"# }

/-- A sized integer: an `int` in its range. -/
def sizedBlock (s : Scalar) : Block :=
  let (lo, hi) := s.range?.getD (0, 0)
  { name := s.name, deps := ["Held"],
    source := s!"# A whole number from {lo} to {hi}.\n{s.name} = typing.Annotated[int, Held(lambda number: {lo} <= number <= {hi})]" }

def uuidBlock : Block := { name := "Uuid", deps := ["Held"], imports := ["import re"], source := r#"
def is_uuid(text: str) -> bool:
    """Whether a text is a UUID as the flow language holds one: 8-4-4-4-12 hex digits, in lower case."""
    return re.fullmatch(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}", text) is not None


Uuid = typing.Annotated[str, Held(is_uuid)]
"# }

def uriBlock : Block := { name := "Uri", deps := ["Held"], imports := ["import re"], source := r#"
def is_uri(text: str) -> bool:
    """Whether a text is a URI as the flow language holds one: a scheme, a colon, and no space or control character."""
    return re.match(r"[A-Za-z][A-Za-z0-9+.-]*:", text) is not None and all(c > " " and c != "\x7f" for c in text)


Uri = typing.Annotated[str, Held(is_uri)]
"# }

def someBlock : Block := { name := "Some", source := r#"
T = typing.TypeVar("T")


@dataclass(frozen=True)
class Some(typing.Generic[T]):
    """A value that is there, where the value may itself be None: the some of an optional of an optional."""

    value: T
"# }

def jsonBlock : Block := { name := "Json", source := r#"
@dataclass(frozen=True)
class Json:
    """Any JSON, held as its compact text, an object's names in order. Two are equal when their texts are."""

    text: str

    def __post_init__(self) -> None:
        if not isinstance(self.text, str) or Json.of(self.text).text != self.text:
            raise ValueError(f"not compact JSON, which Json.of makes: {self.text!r}")

    @staticmethod
    def _made(text: str) -> Json:
        made = object.__new__(Json)
        object.__setattr__(made, "text", text)
        return made

    @staticmethod
    def of(text: str) -> Json:
        """The JSON a text holds, made compact. Text that isn't JSON is refused."""
        return Json._made(dumps(loads(text)))

    @staticmethod
    def parse(text: str) -> Json | None:
        try:
            return Json.of(text)
        except ValueError:
            return None

    @staticmethod
    def from_json(j: Any) -> Json:
        return Json._made(dumps(j))

    def to_json(self) -> Any:
        return loads(self.text)

    def __str__(self) -> str:
        return self.text
"# }

/-- The blocks for the scalar types and for `Json`, each after what it uses. -/
def scalarBlocks : List Block :=
  [decimalBlock, floatBlock, float32Block, float64Block, calendarBlock, dateBlock, timeBlock, durationBlock, instantBlock,
   heldBlock] ++ (Scalar.all.filter (·.sized)).map sizedBlock ++ [uuidBlock, uriBlock, jsonBlock, someBlock]

/-- The names with every block they use, to any depth. -/
partial def withDeps (blocks : List Block) (names : List String) : List String :=
  let more := (blocks.filter (fun b => names.contains b.name)).flatMap (·.deps)
  let all := (names ++ more).eraseDups
  if all.length == names.length then names else withDeps blocks all

end Emit.Py
