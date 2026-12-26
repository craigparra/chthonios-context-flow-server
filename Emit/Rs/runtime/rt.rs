//! The values of the flow language that Rust has no type for, and how each is read from JSON and written to it.
//!
//! Two values are equal when the flow language says so: `1.0` and `1.00` are two decimals, a NaN equals itself, and
//! `-0.0` isn't `0.0`. `Ordered` is the order of `<`, `<=` and `sort`.

use crate::json::{self, pow10, Number, Value};
pub use num_bigint::BigInt;
use num_bigint::Sign;
use std::cmp::Ordering;
pub use std::collections::{BTreeMap, BTreeSet};

// Whole numbers

pub fn int(i: i64) -> BigInt {
    BigInt::from(i)
}

/// The whole number its digits write. The generator writes only digits.
pub fn big(digits: &str) -> BigInt {
    BigInt::parse_bytes(digits.as_bytes(), 10).unwrap_or_default()
}

pub fn zero() -> BigInt {
    BigInt::from(0u8)
}

fn negative(i: &BigInt) -> bool {
    i.sign() == Sign::Minus
}

/// `a / b` rounded toward negative infinity. `b` isn't zero.
pub fn floor_div(a: &BigInt, b: &BigInt) -> BigInt {
    let q = a / b;
    let r = a % b;
    if r != zero() && (negative(&r) != negative(b)) {
        q - 1u8
    } else {
        q
    }
}

/// What `floor_div` leaves: it has the sign of `b`. `b` isn't zero.
pub fn floor_mod(a: &BigInt, b: &BigInt) -> BigInt {
    let r = a % b;
    if r != zero() && (negative(&r) != negative(b)) {
        r + b
    } else {
        r
    }
}

fn abs(i: &BigInt) -> BigInt {
    if negative(i) {
        -i
    } else {
        i.clone()
    }
}

/// The whole number a text writes: digits, with `-` before them or not.
pub fn parse_whole(text: &str) -> Option<BigInt> {
    let digits = text.strip_prefix('-').unwrap_or(text);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    BigInt::parse_bytes(text.as_bytes(), 10)
}

// The empty record

/// The record with no fields.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Unit;

/// An entry of a map: the record `{ key, value }`.
#[derive(Clone, Debug, PartialEq)]
pub struct Entry<K, V> {
    pub key: K,
    pub value: V,
}

/// An element of what `zip` gives: the record `{ first, second }`.
#[derive(Clone, Debug, PartialEq)]
pub struct Pair<A, B> {
    pub first: A,
    pub second: B,
}

// Decimals

/// How `round` and `divide` choose between the two nearest numbers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rounding {
    HalfEven,
    HalfUp,
    Down,
    Up,
    Floor,
    Ceiling,
}

/// An exact decimal: `unscaled / 10 ^ scale`. `1.0` and `1.00` are two values, as they are two texts.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Decimal {
    unscaled: BigInt,
    scale: u32,
}

impl Decimal {
    pub fn new(unscaled: BigInt, scale: u32) -> Decimal {
        Decimal { unscaled, scale }
    }

    pub fn unscaled(&self) -> &BigInt {
        &self.unscaled
    }

    pub fn scale(&self) -> u32 {
        self.scale
    }

    /// The decimal a text writes, or nothing: digits, with a point and more digits after it or not. No `+`, no
    /// exponent, no zero in front but a lone `0`, and no negative zero.
    pub fn parse(text: &str) -> Option<Decimal> {
        let (neg, body) = match text.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, text),
        };
        let (whole, fraction) = match body.split_once('.') {
            Some((w, f)) => {
                if f.is_empty() {
                    return None;
                }
                (w, f)
            }
            None => (body, ""),
        };
        if whole.is_empty() || (whole.len() > 1 && whole.starts_with('0')) {
            return None;
        }
        if !whole.bytes().all(|b| b.is_ascii_digit()) || !fraction.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let digits = format!("{}{}", whole, fraction);
        let number = BigInt::parse_bytes(digits.as_bytes(), 10)?;
        if neg && number == zero() {
            return None;
        }
        let scale = u32::try_from(fraction.len()).ok()?;
        Some(Decimal { unscaled: if neg { -number } else { number }, scale })
    }

    /// `-`, the digits, and when the scale isn't zero a point and exactly `scale` digits.
    pub fn text(&self) -> String {
        let digits = self.unscaled.magnitude().to_string();
        let scale = self.scale as usize;
        let digits = if digits.len() < scale + 1 { format!("{}{}", "0".repeat(scale + 1 - digits.len()), digits) } else { digits };
        let (whole, fraction) = digits.split_at(digits.len() - scale);
        let sign = if negative(&self.unscaled) { "-" } else { "" };
        if scale == 0 {
            format!("{}{}", sign, whole)
        } else {
            format!("{}{}.{}", sign, whole, fraction)
        }
    }

    /// Both numbers at the larger scale.
    fn beside(&self, other: &Decimal) -> (BigInt, BigInt, u32) {
        let scale = std::cmp::max(self.scale, other.scale);
        (&self.unscaled * pow10(scale - self.scale), &other.unscaled * pow10(scale - other.scale), scale)
    }

    pub fn add(&self, other: &Decimal) -> Decimal {
        let (a, b, scale) = self.beside(other);
        Decimal { unscaled: a + b, scale }
    }

    pub fn sub(&self, other: &Decimal) -> Decimal {
        let (a, b, scale) = self.beside(other);
        Decimal { unscaled: a - b, scale }
    }

    pub fn mul(&self, other: &Decimal) -> Decimal {
        Decimal { unscaled: &self.unscaled * &other.unscaled, scale: self.scale.saturating_add(other.scale) }
    }

    /// The number at `scale` places. A negative `scale` is 0. A larger scale adds zeros.
    pub fn round(&self, scale: &BigInt, how: Rounding) -> Decimal {
        let s = places(scale);
        if self.scale <= s {
            Decimal { unscaled: &self.unscaled * pow10(s - self.scale), scale: s }
        } else {
            Decimal { unscaled: round_div(&self.unscaled, &pow10(self.scale - s), how), scale: s }
        }
    }

    /// `self / other` at `scale` places, or nothing when `other` is zero.
    pub fn divide(&self, other: &Decimal, scale: &BigInt, how: Rounding) -> Option<Decimal> {
        if other.unscaled == zero() {
            return None;
        }
        let s = places(scale);
        let num = &self.unscaled * pow10(other.scale.saturating_add(s));
        let den = &other.unscaled * pow10(self.scale);
        Some(Decimal { unscaled: round_div(&num, &den, how), scale: s })
    }
}

/// A count of places from a whole number: a negative one is 0.
fn places(scale: &BigInt) -> u32 {
    if negative(scale) {
        0
    } else {
        u32::try_from(scale).unwrap_or(u32::MAX)
    }
}

/// `num / den` as a whole number, rounded as `how` says. `den` isn't zero. `Down` is toward zero and `Up` away from
/// it. `HalfUp` sends a tie away from zero, and `HalfEven` to the even one.
fn round_div(num: &BigInt, den: &BigInt, how: Rounding) -> BigInt {
    let (n, d) = if negative(den) { (-num, -den) } else { (num.clone(), den.clone()) };
    let q = floor_div(&n, &d);
    let r = floor_mod(&n, &d);
    if r == zero() {
        return q;
    }
    let twice: BigInt = &r * 2u8;
    let up: BigInt = &q + 1u8;
    match how {
        Rounding::Floor => q,
        Rounding::Ceiling => up,
        Rounding::Down => {
            if negative(&n) {
                up
            } else {
                q
            }
        }
        Rounding::Up => {
            if negative(&n) {
                q
            } else {
                up
            }
        }
        Rounding::HalfUp => match twice.cmp(&d) {
            Ordering::Less => q,
            Ordering::Greater => up,
            Ordering::Equal => {
                if negative(&n) {
                    q
                } else {
                    up
                }
            }
        },
        Rounding::HalfEven => match twice.cmp(&d) {
            Ordering::Less => q,
            Ordering::Greater => up,
            Ordering::Equal => {
                if floor_mod(&q, &BigInt::from(2u8)) == zero() {
                    q
                } else {
                    up
                }
            }
        },
    }
}

// Floats

/// The widths of a float's exponent and fraction.
fn widths(double: bool) -> (u32, u32) {
    if double {
        (11, 52)
    } else {
        (8, 23)
    }
}

fn sign_bit(double: bool) -> u64 {
    if double {
        1 << 63
    } else {
        1 << 31
    }
}

fn infinity_bits(double: bool) -> u64 {
    if double {
        0x7ff0_0000_0000_0000
    } else {
        0x7f80_0000
    }
}

/// The quiet NaN that `"NaN"` reads as.
fn nan_bits(double: bool) -> u64 {
    if double {
        0x7ff8_0000_0000_0000
    } else {
        0x7fc0_0000
    }
}

/// The bits of the float nearest `mantissa × 10 ^ exponent`, ties to even. Past the greatest float, infinity's.
fn nearest(double: bool, mantissa: &BigInt, exponent: i64) -> u64 {
    let text = format!("{}e{}", mantissa, exponent);
    if double {
        text.parse::<f64>().map(|f| f.to_bits()).unwrap_or(0)
    } else {
        text.parse::<f32>().map(|f| f.to_bits() as u64).unwrap_or(0)
    }
}

fn round_half_even(p: &BigInt, q: &BigInt) -> BigInt {
    let d = p / q;
    let r = p % q;
    let twice: BigInt = &r * 2u8;
    match twice.cmp(q) {
        Ordering::Less => d,
        Ordering::Greater => d + 1u8,
        Ordering::Equal => {
            if &d % 2u8 == zero() {
                d
            } else {
                d + 1u8
            }
        }
    }
}

/// `num / den` divided by `10 ^ k`, to the nearest whole number.
fn scaled(num: &BigInt, den: &BigInt, k: i64) -> BigInt {
    if k < 0 {
        round_half_even(&(num * pow10((-k) as u32)), den)
    } else {
        round_half_even(num, &(den * pow10(k as u32)))
    }
}

/// `d` and `k` with `num / den` nearest `d × 10 ^ k`, where `d` has `n` digits.
fn digits_at(num: &BigInt, den: &BigInt, n: u32) -> (BigInt, i64) {
    let lg = num.bits() as i64 - den.bits() as i64;
    let mut k = (lg * 30103).div_euclid(100000) + 1 - n as i64;
    let mut d = scaled(num, den, k);
    for _ in 0..6 {
        if pow10(n) <= d {
            k += 1;
            d = scaled(num, den, k);
        } else if d < pow10(n - 1) {
            k -= 1;
            d = scaled(num, den, k);
        }
    }
    (d, k)
}

/// A float's JSON: a number with the fewest digits that read back to these bits, or the text of what no number is.
fn float_to_json(double: bool, bits: u64) -> Value {
    let sign = sign_bit(double);
    let neg = bits >= sign;
    let mag = if neg { bits - sign } else { bits };
    let infinity = infinity_bits(double);
    if mag > infinity {
        return Value::str("NaN");
    }
    if mag == infinity {
        return Value::str(if neg { "-Infinity" } else { "Infinity" });
    }
    if mag == 0 {
        return if neg { Value::str("-0.0") } else { Value::Num(Number::whole(zero())) };
    }
    let (eb, fb) = widths(double);
    let e = (mag >> fb) & ((1 << eb) - 1);
    let f = mag & ((1 << fb) - 1);
    let bias = (1i64 << (eb - 1)) - 1;
    let (m, exponent) = if e == 0 { (f, -(bias - 1 + fb as i64)) } else { (f + (1 << fb), e as i64 - (bias + fb as i64)) };
    let two = BigInt::from(2u8);
    let (num, den) = if exponent < 0 { (BigInt::from(m), two.pow((-exponent) as u32)) } else { (BigInt::from(m) * two.pow(exponent as u32), BigInt::from(1u8)) };
    let most = if double { 17 } else { 9 };
    let mut found = None;
    for n in 1..most {
        let (d, k) = digits_at(&num, &den, n);
        if nearest(double, &d, k) == mag {
            found = Some((d, k));
            break;
        }
    }
    let (d, k) = match found {
        Some(dk) => dk,
        None => digits_at(&num, &den, most),
    };
    let d = if neg { -d } else { d };
    if k < 0 {
        Value::Num(Number { mantissa: d, scale: (-k) as u32 })
    } else {
        Value::Num(Number::whole(d * pow10(k as u32)))
    }
}

/// A float from JSON: a number, which is rounded to the nearest float, or `"NaN"`, `"Infinity"`, `"-Infinity"` or
/// `"-0.0"`. A JSON number has no negative zero, so that one is text.
fn float_from_json(double: bool, what: &str, j: &Value) -> Result<u64, String> {
    let sign = sign_bit(double);
    match j {
        Value::Num(n) => {
            let bits = nearest(double, &abs(&n.mantissa), -(n.scale as i64));
            if bits == infinity_bits(double) {
                Err(format!("the number {} is too large for {}", j.describe(), what))
            } else if negative(&n.mantissa) {
                Ok(bits + sign)
            } else {
                Ok(bits)
            }
        }
        Value::Str(s) if s == "NaN" => Ok(nan_bits(double)),
        Value::Str(s) if s == "Infinity" => Ok(infinity_bits(double)),
        Value::Str(s) if s == "-Infinity" => Ok(infinity_bits(double) + sign),
        Value::Str(s) if s == "-0.0" => Ok(sign),
        _ => Err(format!("expected {}: a number, \"NaN\", \"Infinity\", \"-Infinity\" or \"-0.0\", got {}", what, j.describe())),
    }
}

/// A float's place in the total order of IEEE 754: negative NaN, negative infinity, the negative numbers, -0, +0,
/// the positive numbers, infinity, NaN.
fn float_key(double: bool, bits: u64) -> i128 {
    let sign = sign_bit(double);
    if bits < sign {
        bits as i128
    } else {
        -((bits - sign) as i128) - 1
    }
}

/// A 64-bit float. Two are equal when their bits are.
#[derive(Clone, Copy, Debug)]
pub struct Float64(f64);

impl Float64 {
    /// The float for an `f64`. Any NaN becomes the one NaN that `"NaN"` reads as.
    pub fn of(value: f64) -> Float64 {
        if value.is_nan() {
            Float64(f64::from_bits(nan_bits(true)))
        } else {
            Float64(value)
        }
    }

    pub fn from_bits(bits: u64) -> Float64 {
        Float64(f64::from_bits(bits))
    }

    pub fn value(&self) -> f64 {
        self.0
    }

    pub fn bits(&self) -> u64 {
        self.0.to_bits()
    }

    /// The float nearest a decimal, ties to even. Past the greatest float, an infinity.
    pub fn of_decimal(d: &Decimal) -> Float64 {
        let size = nearest(true, &abs(&d.unscaled), -(d.scale as i64));
        if negative(&d.unscaled) {
            Float64::from_bits(size | 0x8000_0000_0000_0000)
        } else {
            Float64::from_bits(size)
        }
    }

    /// The float's exact value at `scale` places, rounded as `how` says. Nothing for NaN and the infinities.
    pub fn to_decimal(&self, scale: &BigInt, how: Rounding) -> Option<Decimal> {
        if !self.0.is_finite() {
            return None;
        }
        let bits = self.0.to_bits();
        let exponent = ((bits >> 52) & 0x7ff) as u32;
        let fraction = bits & 0x000f_ffff_ffff_ffff;
        // The value is `whole × 2 ^ (power - 1075)`.
        let (whole, power) = if exponent == 0 { (fraction, 1u32) } else { (fraction | (1u64 << 52), exponent) };
        let two = BigInt::from(2u8);
        let mut num = BigInt::from(whole);
        if bits >> 63 == 1 {
            num = -num;
        }
        let mut den = BigInt::from(1u8);
        if power >= 1075 {
            num = num * two.pow(power - 1075);
        } else {
            den = two.pow(1075 - power);
        }
        let s = places(scale);
        Some(Decimal { unscaled: round_div(&(num * pow10(s)), &den, how), scale: s })
    }
}

impl PartialEq for Float64 {
    fn eq(&self, other: &Float64) -> bool {
        self.bits() == other.bits()
    }
}

impl Eq for Float64 {}

/// A 32-bit float. Two are equal when their bits are.
#[derive(Clone, Copy, Debug)]
pub struct Float32(f32);

impl Float32 {
    /// The float for an `f32`. Any NaN becomes the one NaN that `"NaN"` reads as.
    pub fn of(value: f32) -> Float32 {
        if value.is_nan() {
            Float32(f32::from_bits(nan_bits(false) as u32))
        } else {
            Float32(value)
        }
    }

    pub fn from_bits(bits: u32) -> Float32 {
        Float32(f32::from_bits(bits))
    }

    pub fn value(&self) -> f32 {
        self.0
    }

    pub fn bits(&self) -> u32 {
        self.0.to_bits()
    }
}

impl PartialEq for Float32 {
    fn eq(&self, other: &Float32) -> bool {
        self.bits() == other.bits()
    }
}

impl Eq for Float32 {}

// Bytes

/// A run of bytes.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Bytes(pub Vec<u8>);

const B64: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

fn b64_value(c: u8) -> Option<u8> {
    match c {
        b'A'..=b'Z' => Some(c - b'A'),
        b'a'..=b'z' => Some(c - b'a' + 26),
        b'0'..=b'9' => Some(c - b'0' + 52),
        b'+' => Some(62),
        b'/' => Some(63),
        _ => None,
    }
}

impl Bytes {
    pub fn hex(&self) -> String {
        self.0.iter().map(|b| format!("{:02x}", b)).collect()
    }

    /// The bytes that hex digits of either case write, two to a byte.
    pub fn from_hex(text: &str) -> Option<Bytes> {
        let digits: Vec<char> = text.chars().collect();
        if digits.len() % 2 != 0 {
            return None;
        }
        let mut out = Vec::with_capacity(digits.len() / 2);
        for pair in digits.chunks(2) {
            let (a, b) = (hex_value(pair[0])?, hex_value(pair[1])?);
            out.push(a * 16 + b);
        }
        Some(Bytes(out))
    }

    /// Base64 in the standard alphabet, with padding.
    pub fn base64(&self) -> String {
        let mut out = String::new();
        for chunk in self.0.chunks(3) {
            let a = chunk[0];
            out.push(B64[(a / 4) as usize] as char);
            match chunk.len() {
                1 => {
                    out.push(B64[(a % 4 * 16) as usize] as char);
                    out.push_str("==");
                }
                2 => {
                    let b = chunk[1];
                    out.push(B64[(a % 4 * 16 + b / 16) as usize] as char);
                    out.push(B64[(b % 16 * 4) as usize] as char);
                    out.push('=');
                }
                _ => {
                    let (b, c) = (chunk[1], chunk[2]);
                    out.push(B64[(a % 4 * 16 + b / 16) as usize] as char);
                    out.push(B64[(b % 16 * 4 + c / 64) as usize] as char);
                    out.push(B64[(c % 64) as usize] as char);
                }
            }
        }
        out
    }

    /// The bytes a Base64 text writes. Only the one text for each run of bytes is read: a wrong length, padding in
    /// the middle, or bits left over in the last character are refused.
    pub fn from_base64(text: &str) -> Option<Bytes> {
        let cs = text.as_bytes();
        if cs.len() % 4 != 0 {
            return None;
        }
        let mut out = Vec::with_capacity(cs.len() / 4 * 3);
        let groups = cs.len() / 4;
        for (i, group) in cs.chunks(4).enumerate() {
            let last = i + 1 == groups;
            let x = b64_value(group[0])?;
            let y = b64_value(group[1])?;
            if last && group[2] == b'=' && group[3] == b'=' {
                if y % 16 != 0 {
                    return None;
                }
                out.push(x * 4 + y / 16);
            } else if last && group[3] == b'=' {
                let z = b64_value(group[2])?;
                if z % 4 != 0 {
                    return None;
                }
                out.push(x * 4 + y / 16);
                out.push(y % 16 * 16 + z / 4);
            } else {
                let z = b64_value(group[2])?;
                let w = b64_value(group[3])?;
                out.push(x * 4 + y / 16);
                out.push(y % 16 * 16 + z / 4);
                out.push(z % 4 * 64 + w);
            }
        }
        Some(Bytes(out))
    }
}

fn hex_value(c: char) -> Option<u8> {
    c.to_digit(16).filter(|_| c.is_ascii()).map(|d| d as u8)
}

// The calendar

const NANOS_PER_SECOND: i64 = 1_000_000_000;
const NANOS_PER_DAY: i64 = 86_400 * NANOS_PER_SECOND;
const FIRST_DAY: i64 = -719_162;
const LAST_DAY: i64 = 2_932_896;

fn days_in(year: i64, month: i64) -> i64 {
    if month == 2 {
        if (year % 4 == 0 && year % 100 != 0) || year % 400 == 0 {
            29
        } else {
            28
        }
    } else if month == 4 || month == 6 || month == 9 || month == 11 {
        30
    } else {
        31
    }
}

/// The day number of a date, from 1970-01-01. The year is counted from March, so that the leap day comes last.
fn days_of(year: i64, month: i64, day: i64) -> i64 {
    let y = if month <= 2 { year - 1 } else { year };
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let mp = if month > 2 { month - 3 } else { month + 9 };
    let doy = (153 * mp + 2) / 5 + day - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe - 719_468
}

/// The year, month and day of a day number.
fn civil(days: i64) -> (i64, i64, i64) {
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    (if m <= 2 { yoe + era * 400 + 1 } else { yoe + era * 400 }, m, d)
}

/// A point and the nanoseconds without zeros at the end, or nothing when there are none.
fn fraction_text(nanos: i64) -> String {
    if nanos == 0 {
        String::new()
    } else {
        format!(".{}", format!("{:09}", nanos).trim_end_matches('0'))
    }
}

fn date_text(days: i64) -> String {
    let (y, m, d) = civil(days);
    format!("{:04}-{:02}-{:02}", y, m, d)
}

fn time_text(nanos: i64) -> String {
    let seconds = nanos / NANOS_PER_SECOND;
    format!("{:02}:{:02}:{:02}{}", seconds / 3600, seconds / 60 % 60, seconds % 60, fraction_text(nanos % NANOS_PER_SECOND))
}

/// The number that digits write, and nothing for no characters or one that isn't a digit.
fn number_of(cs: &[char]) -> Option<i64> {
    if cs.is_empty() || cs.len() > 18 {
        return None;
    }
    let mut n: i64 = 0;
    for c in cs {
        n = n * 10 + c.to_digit(10).filter(|_| c.is_ascii())? as i64;
    }
    Some(n)
}

fn parse_date(cs: &[char]) -> Option<i64> {
    if cs.len() != 10 || cs[4] != '-' || cs[7] != '-' {
        return None;
    }
    let (y, m, d) = (number_of(&cs[0..4])?, number_of(&cs[5..7])?, number_of(&cs[8..10])?);
    if (1..=9999).contains(&y) && (1..=12).contains(&m) && 1 <= d && d <= days_in(y, m) {
        Some(days_of(y, m, d))
    } else {
        None
    }
}

/// Nothing, or a point and one to nine digits, as nanoseconds.
fn parse_fraction(cs: &[char]) -> Option<i64> {
    if cs.is_empty() {
        return Some(0);
    }
    if cs[0] != '.' || cs.len() == 1 || cs.len() > 10 {
        return None;
    }
    let digits = &cs[1..];
    Some(number_of(digits)? * 10i64.pow(9 - digits.len() as u32))
}

/// `HH:MM:SS`, with up to nine digits of a second after a point. No leap second, and no `24:00:00`.
fn parse_time(cs: &[char]) -> Option<i64> {
    if cs.len() < 8 || cs[2] != ':' || cs[5] != ':' {
        return None;
    }
    let (h, m, s) = (number_of(&cs[0..2])?, number_of(&cs[3..5])?, number_of(&cs[6..8])?);
    let f = parse_fraction(&cs[8..])?;
    if h < 24 && m < 60 && s < 60 {
        Some(((h * 60 + m) * 60 + s) * NANOS_PER_SECOND + f)
    } else {
        None
    }
}

/// `+HH:MM` or `-HH:MM`, in minutes.
fn parse_offset(cs: &[char]) -> Option<i64> {
    if cs.len() != 6 || cs[3] != ':' || (cs[0] != '+' && cs[0] != '-') {
        return None;
    }
    let (h, m) = (number_of(&cs[1..3])?, number_of(&cs[4..6])?);
    if h < 24 && m < 60 {
        Some(if cs[0] == '-' { -(h * 60 + m) } else { h * 60 + m })
    } else {
        None
    }
}

/// A date, `T`, a time, and `Z` or an offset, brought to UTC.
fn parse_instant(cs: &[char]) -> Option<i128> {
    if cs.len() < 11 || cs[10] != 'T' {
        return None;
    }
    let days = parse_date(&cs[0..10])?;
    let rest = &cs[11..];
    let (clock, offset) = if rest.last() == Some(&'Z') {
        (&rest[..rest.len() - 1], 0)
    } else if rest.len() >= 6 {
        (&rest[..rest.len() - 6], parse_offset(&rest[rest.len() - 6..])?)
    } else {
        return None;
    };
    let nanos = parse_time(clock)?;
    Some(days as i128 * NANOS_PER_DAY as i128 + nanos as i128 - offset as i128 * 60 * NANOS_PER_SECOND as i128)
}

fn digits_of(cs: &[char]) -> usize {
    cs.iter().take_while(|c| c.is_ascii_digit()).count()
}

fn whole_of(cs: &[char]) -> Option<BigInt> {
    let text: String = cs.iter().collect();
    if text.is_empty() {
        None
    } else {
        BigInt::parse_bytes(text.as_bytes(), 10)
    }
}

/// `PT`, then hours, minutes and seconds, each optional but at least one, in that order. A `-` in front makes it
/// negative. Days and longer aren't read.
fn parse_duration(cs: &[char]) -> Option<BigInt> {
    let neg = cs.first() == Some(&'-');
    let body = if neg { &cs[1..] } else { cs };
    if body.len() < 2 || body[0] != 'P' || body[1] != 'T' {
        return None;
    }
    let mut rest = &body[2..];
    let unit = |mark: char, rest: &mut &[char]| -> Option<BigInt> {
        let n = digits_of(rest);
        if n > 0 && rest.get(n) == Some(&mark) {
            let found = whole_of(&rest[..n]);
            *rest = &rest[n + 1..];
            found
        } else {
            None
        }
    };
    let hours = unit('H', &mut rest);
    let minutes = unit('M', &mut rest);
    let seconds = if rest.is_empty() {
        None
    } else {
        let n = digits_of(rest);
        if n == 0 || rest.last() != Some(&'S') {
            return None;
        }
        let whole = whole_of(&rest[..n])?;
        let fraction = parse_fraction(&rest[n..rest.len() - 1])?;
        Some(whole * NANOS_PER_SECOND + fraction)
    };
    if hours.is_none() && minutes.is_none() && seconds.is_none() {
        return None;
    }
    let nanos: BigInt = (hours.unwrap_or_default() * 60i64 + minutes.unwrap_or_default()) * 60i64 * NANOS_PER_SECOND + seconds.unwrap_or_default();
    Some(if neg { -nanos } else { nanos })
}

fn chars_of(text: &str) -> Vec<char> {
    text.chars().collect()
}

/// A day of the calendar: days from 1970-01-01, in years 1 to 9999.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Date {
    days: i64,
}

impl Date {
    pub fn of_days(days: i64) -> Option<Date> {
        if (FIRST_DAY..=LAST_DAY).contains(&days) {
            Some(Date { days })
        } else {
            None
        }
    }

    /// The date of a day number the generator wrote, which is always one.
    pub fn held(days: i64) -> Date {
        Date { days: days.clamp(FIRST_DAY, LAST_DAY) }
    }

    pub fn of_ymd(year: i64, month: i64, day: i64) -> Option<Date> {
        if (1..=9999).contains(&year) && (1..=12).contains(&month) && 1 <= day && day <= days_in(year, month) {
            Some(Date { days: days_of(year, month, day) })
        } else {
            None
        }
    }

    pub fn days(&self) -> i64 {
        self.days
    }

    pub fn ymd(&self) -> (i64, i64, i64) {
        civil(self.days)
    }

    /// `YYYY-MM-DD`.
    pub fn parse(text: &str) -> Option<Date> {
        parse_date(&chars_of(text)).map(|days| Date { days })
    }

    pub fn text(&self) -> String {
        date_text(self.days)
    }
}

/// A time of day: nanoseconds from midnight.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Time {
    nanos: i64,
}

impl Time {
    pub fn of_nanos(nanos: i64) -> Option<Time> {
        if (0..NANOS_PER_DAY).contains(&nanos) {
            Some(Time { nanos })
        } else {
            None
        }
    }

    /// The time of a count the generator wrote, which is always one.
    pub fn held(nanos: i64) -> Time {
        Time { nanos: nanos.clamp(0, NANOS_PER_DAY - 1) }
    }

    pub fn nanos(&self) -> i64 {
        self.nanos
    }

    pub fn parse(text: &str) -> Option<Time> {
        parse_time(&chars_of(text)).map(|nanos| Time { nanos })
    }

    pub fn text(&self) -> String {
        time_text(self.nanos)
    }
}

/// A moment: nanoseconds from 1970-01-01T00:00:00Z, on a day in years 1 to 9999. Every day is 86,400 seconds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Instant {
    nanos: i128,
}

impl Instant {
    const FIRST: i128 = FIRST_DAY as i128 * NANOS_PER_DAY as i128;
    const LAST: i128 = (LAST_DAY as i128 + 1) * NANOS_PER_DAY as i128 - 1;

    pub fn of_nanos(nanos: i128) -> Option<Instant> {
        if (Instant::FIRST..=Instant::LAST).contains(&nanos) {
            Some(Instant { nanos })
        } else {
            None
        }
    }

    /// The instant of a count the generator wrote, which is always one.
    pub fn held(nanos: i128) -> Instant {
        Instant { nanos: nanos.clamp(Instant::FIRST, Instant::LAST) }
    }

    pub fn of(date: Date, time: Time) -> Instant {
        Instant { nanos: date.days as i128 * NANOS_PER_DAY as i128 + time.nanos as i128 }
    }

    pub fn nanos(&self) -> i128 {
        self.nanos
    }

    pub fn date(&self) -> Date {
        Date { days: self.nanos.div_euclid(NANOS_PER_DAY as i128) as i64 }
    }

    pub fn time(&self) -> Time {
        Time { nanos: self.nanos.rem_euclid(NANOS_PER_DAY as i128) as i64 }
    }

    pub fn parse(text: &str) -> Option<Instant> {
        parse_instant(&chars_of(text)).and_then(Instant::of_nanos)
    }

    pub fn text(&self) -> String {
        format!("{}T{}Z", self.date().text(), self.time().text())
    }
}

/// A length of time: nanoseconds, of either sign.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Duration {
    nanos: BigInt,
}

impl Duration {
    pub fn of_nanos(nanos: BigInt) -> Duration {
        Duration { nanos }
    }

    pub fn nanos(&self) -> &BigInt {
        &self.nanos
    }

    pub fn parse(text: &str) -> Option<Duration> {
        parse_duration(&chars_of(text)).map(|nanos| Duration { nanos })
    }

    /// Seconds only: `PT90S`, `PT0.5S`, `-PT1S`. A day or a month isn't a fixed length.
    pub fn text(&self) -> String {
        let size = abs(&self.nanos);
        let unit = BigInt::from(NANOS_PER_SECOND);
        let fraction = i64::try_from(&size % &unit).unwrap_or(0);
        format!("{}PT{}{}S", if negative(&self.nanos) { "-" } else { "" }, &size / &unit, fraction_text(fraction))
    }
}

// Identifiers

/// A UUID: 8-4-4-4-12 hex digits, in lower case.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Uuid {
    text: String,
}

impl Uuid {
    /// The UUID a text writes, in either case.
    pub fn parse(text: &str) -> Option<Uuid> {
        let lower = text.to_ascii_lowercase();
        let cs: Vec<char> = lower.chars().collect();
        if cs.len() != 36 {
            return None;
        }
        for (i, c) in cs.iter().enumerate() {
            let dash = i == 8 || i == 13 || i == 18 || i == 23;
            if dash != (*c == '-') || (!dash && !(c.is_ascii_digit() || ('a'..='f').contains(c))) {
                return None;
            }
        }
        Some(Uuid { text: lower })
    }

    /// The UUID of a text the generator wrote, which is always one.
    pub fn held(text: &str) -> Uuid {
        Uuid { text: text.to_ascii_lowercase() }
    }

    pub fn text(&self) -> &str {
        &self.text
    }
}

/// A URI: a scheme, a colon, and no space or control character anywhere.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Uri {
    text: String,
}

impl Uri {
    pub fn parse(text: &str) -> Option<Uri> {
        let scheme: String = text.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '+' || *c == '-' || *c == '.').collect();
        let starts = scheme.chars().next().map(|c| c.is_ascii_alphabetic()).unwrap_or(false);
        let colon = text[scheme.len()..].starts_with(':');
        if starts && colon && text.chars().all(|c| c > ' ' && c != '\u{7f}') {
            Some(Uri { text: text.to_string() })
        } else {
            None
        }
    }

    /// The URI of a text the generator wrote, which is always one.
    pub fn held(text: &str) -> Uri {
        Uri { text: text.to_string() }
    }

    pub fn text(&self) -> &str {
        &self.text
    }
}

// Any JSON

/// Any JSON, held as its compact text, an object's names in order. Two are equal when their texts are.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Json {
    text: String,
}

impl Json {
    pub fn of(value: &Value) -> Json {
        Json { text: value.text() }
    }

    /// The JSON a text holds, made compact, or nothing when the text isn't JSON.
    pub fn parse(text: &str) -> Option<Json> {
        json::parse(text).ok().map(|value| Json::of(&value))
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn value(&self) -> Value {
        json::parse(&self.text).unwrap_or(Value::Null)
    }
}

// The order of `<`, `<=` and `sort`

/// The order of the flow language: whole numbers as numbers, text by code point, a decimal by its number, a float in
/// the total order of its bits.
pub trait Ordered {
    fn order(&self, other: &Self) -> Ordering;
}

macro_rules! ordered_as_ord {
    ($($t:ty),*) => { $(impl Ordered for $t { fn order(&self, other: &Self) -> Ordering { self.cmp(other) } })* };
}

ordered_as_ord!(BigInt, String, i8, i16, i32, i64, u8, u16, u32, u64, Date, Time, Instant, Duration, Uuid, Uri);

impl Ordered for Decimal {
    fn order(&self, other: &Decimal) -> Ordering {
        let (a, b, _) = self.beside(other);
        a.cmp(&b)
    }
}

impl Ordered for Float64 {
    fn order(&self, other: &Float64) -> Ordering {
        float_key(true, self.bits()).cmp(&float_key(true, other.bits()))
    }
}

impl Ordered for Float32 {
    fn order(&self, other: &Float32) -> Ordering {
        float_key(false, self.bits() as u64).cmp(&float_key(false, other.bits() as u64))
    }
}

// JSON

/// A type whose values are read from JSON and written to it, as the flow language does.
pub trait Wire: Sized {
    fn to_json(&self) -> Value;
    fn from_json(j: &Value) -> Result<Self, String>;
    /// What a record's field is when the object leaves it out. Only an optional has one.
    fn absent() -> Option<Self> {
        None
    }
}

/// A type whose values can be a map's keys and a set's elements.
pub trait Key: Wire + Ord + Clone {
    /// Whether a map with this key is a JSON object: the key's values are text.
    const TEXT: bool = false;
}

/// The greatest whole number every language's JSON number holds exactly: 2^53.
fn exact() -> BigInt {
    BigInt::from(9_007_199_254_740_992u64)
}

fn int_to_json(i: &BigInt) -> Value {
    if abs(i) <= exact() {
        Value::Num(Number::whole(i.clone()))
    } else {
        Value::Str(i.to_string())
    }
}

/// A whole number from JSON: a number with no fraction, or, beyond 2^53 either way, the text of one.
fn int_from_json(what: &str, j: &Value) -> Result<BigInt, String> {
    match j {
        Value::Num(n) => n.as_whole().ok_or_else(|| format!("expected {}, got {}", what, j.describe())),
        Value::Str(t) => match parse_whole(t) {
            Some(i) if &i.to_string() == t => {
                if abs(&i) <= exact() {
                    Err(format!("expected {} as a number, got the text {}", what, j.describe()))
                } else {
                    Ok(i)
                }
            }
            _ => Err(format!("expected {}, got {}", what, j.describe())),
        },
        _ => Err(format!("expected {}, got {}", what, j.describe())),
    }
}

impl Wire for bool {
    fn to_json(&self) -> Value {
        Value::Bool(*self)
    }
    fn from_json(j: &Value) -> Result<bool, String> {
        j.as_bool().ok_or_else(|| format!("expected a Bool, got {}", j.describe()))
    }
}

impl Wire for BigInt {
    fn to_json(&self) -> Value {
        int_to_json(self)
    }
    fn from_json(j: &Value) -> Result<BigInt, String> {
        int_from_json("an Int", j)
    }
}

impl Key for BigInt {}

impl Wire for String {
    fn to_json(&self) -> Value {
        Value::Str(self.clone())
    }
    fn from_json(j: &Value) -> Result<String, String> {
        j.as_str().map(|s| s.to_string()).ok_or_else(|| format!("expected Text, got {}", j.describe()))
    }
}

impl Key for String {
    const TEXT: bool = true;
}

macro_rules! sized {
    ($($t:ty: $name:expr),*) => { $(
        impl Wire for $t {
            fn to_json(&self) -> Value {
                int_to_json(&BigInt::from(*self))
            }
            fn from_json(j: &Value) -> Result<$t, String> {
                let what = format!("{}, from {} to {}", $name, <$t>::MIN, <$t>::MAX);
                let i = int_from_json(&what, j)?;
                <$t>::try_from(&i).map_err(|_| format!("expected {}, got {}, which is outside it", what, j.describe()))
            }
        }
        impl Key for $t {}
    )* };
}

sized!(i8: "Int8", i16: "Int16", i32: "Int32", i64: "Int64", u8: "UInt8", u16: "UInt16", u32: "UInt32", u64: "UInt64");

/// A type whose JSON is its text.
macro_rules! textual {
    ($($t:ty: $what:expr),*) => { $(
        impl Wire for $t {
            fn to_json(&self) -> Value {
                Value::Str(self.text().to_string())
            }
            fn from_json(j: &Value) -> Result<$t, String> {
                j.as_str().and_then(<$t>::parse).ok_or_else(|| format!("expected {}, got {}", $what, j.describe()))
            }
        }
    )* };
}

textual!(
    Decimal: "Decimal, as digits with a point, like \"12.50\"",
    Date: "Date, as \"2026-12-23\"",
    Time: "Time, as \"13:05:00\" or \"13:05:00.5\"",
    Instant: "Instant, as \"2026-12-23T13:05:00Z\", in years 1 to 9999",
    Duration: "Duration, as \"PT90S\" or \"-PT0.5S\"",
    Uuid: "Uuid, as \"123e4567-e89b-12d3-a456-426614174000\"",
    Uri: "Uri: a scheme, a colon, and no space or control character"
);

impl Key for Date {}
impl Key for Time {}
impl Key for Instant {}
impl Key for Duration {}
impl Key for Uuid {
    const TEXT: bool = true;
}
impl Key for Uri {
    const TEXT: bool = true;
}

impl Wire for Bytes {
    fn to_json(&self) -> Value {
        Value::Str(self.base64())
    }
    fn from_json(j: &Value) -> Result<Bytes, String> {
        j.as_str().and_then(Bytes::from_base64).ok_or_else(|| format!("expected Bytes, as Base64 with its padding, got {}", j.describe()))
    }
}

impl Wire for Float64 {
    fn to_json(&self) -> Value {
        float_to_json(true, self.bits())
    }
    fn from_json(j: &Value) -> Result<Float64, String> {
        float_from_json(true, "Float64", j).map(Float64::from_bits)
    }
}

impl Wire for Float32 {
    fn to_json(&self) -> Value {
        float_to_json(false, self.bits() as u64)
    }
    fn from_json(j: &Value) -> Result<Float32, String> {
        float_from_json(false, "Float32", j).map(|bits| Float32::from_bits(bits as u32))
    }
}

impl Wire for Json {
    fn to_json(&self) -> Value {
        self.value()
    }
    fn from_json(j: &Value) -> Result<Json, String> {
        Ok(Json::of(j))
    }
}

impl Wire for Unit {
    fn to_json(&self) -> Value {
        Value::Obj(BTreeMap::new())
    }
    fn from_json(j: &Value) -> Result<Unit, String> {
        match j {
            Value::Obj(_) => Ok(Unit),
            _ => Err(format!("expected an object, got {}", j.describe())),
        }
    }
}

impl Wire for Rounding {
    fn to_json(&self) -> Value {
        let name = match self {
            Rounding::HalfEven => "HalfEven",
            Rounding::HalfUp => "HalfUp",
            Rounding::Down => "Down",
            Rounding::Up => "Up",
            Rounding::Floor => "Floor",
            Rounding::Ceiling => "Ceiling",
        };
        json::object(vec![("tag", Value::str(name))])
    }
    fn from_json(j: &Value) -> Result<Rounding, String> {
        match tag_of(j, "HalfEven, HalfUp, Down, Up, Floor, Ceiling")? {
            "HalfEven" => Ok(Rounding::HalfEven),
            "HalfUp" => Ok(Rounding::HalfUp),
            "Down" => Ok(Rounding::Down),
            "Up" => Ok(Rounding::Up),
            "Floor" => Ok(Rounding::Floor),
            "Ceiling" => Ok(Rounding::Ceiling),
            other => Err(format!("unknown case {}: expected one of HalfEven, HalfUp, Down, Up, Floor, Ceiling", other)),
        }
    }
}

/// The case a union's JSON names.
pub fn tag_of<'a>(j: &'a Value, cases: &str) -> Result<&'a str, String> {
    j.get("tag").and_then(|t| t.as_str()).ok_or_else(|| format!("expected an object with a tag, one of {}, got {}", cases, j.describe()))
}

/// What a case carries, read from a union's JSON.
pub fn payload_of<T: Wire>(j: &Value, case: &str) -> Result<T, String> {
    match j.get("value") {
        Some(value) => T::from_json(value).map_err(|e| format!("case {}: {}", case, e)),
        None => Err(format!("the case {} needs a value", case)),
    }
}

/// A record's field, read from its object. An optional field may be left out.
pub fn field_of<T: Wire>(j: &Value, name: &str) -> Result<T, String> {
    match j.get(name) {
        Some(value) => T::from_json(value).map_err(|e| format!("field {}: {}", name, e)),
        None => T::absent().ok_or_else(|| format!("the field {} is missing", name)),
    }
}

/// A record's JSON, checked to be an object.
pub fn object_of(j: &Value) -> Result<(), String> {
    match j {
        Value::Obj(_) => Ok(()),
        _ => Err(format!("expected an object, got {}", j.describe())),
    }
}

impl<T: Wire> Wire for Option<T> {
    fn to_json(&self) -> Value {
        match self {
            None => Value::Null,
            Some(v) => v.to_json(),
        }
    }
    fn from_json(j: &Value) -> Result<Option<T>, String> {
        match j {
            Value::Null => Ok(None),
            _ => T::from_json(j).map(Some),
        }
    }
    fn absent() -> Option<Option<T>> {
        Some(None)
    }
}

impl<T: Wire> Wire for Vec<T> {
    fn to_json(&self) -> Value {
        Value::Arr(self.iter().map(|v| v.to_json()).collect())
    }
    fn from_json(j: &Value) -> Result<Vec<T>, String> {
        let items = j.as_array().ok_or_else(|| format!("expected a list, got {}", j.describe()))?;
        let mut out = Vec::with_capacity(items.len());
        for (i, item) in items.iter().enumerate() {
            out.push(T::from_json(item).map_err(|e| format!("item {}: {}", i, e))?);
        }
        Ok(out)
    }
}

impl<T: Key> Wire for BTreeSet<T> {
    fn to_json(&self) -> Value {
        Value::Arr(self.iter().map(|v| v.to_json()).collect())
    }
    fn from_json(j: &Value) -> Result<BTreeSet<T>, String> {
        let items = j.as_array().ok_or_else(|| format!("expected a set as an array, got {}", j.describe()))?;
        let mut out = BTreeSet::new();
        for (i, item) in items.iter().enumerate() {
            let v = T::from_json(item).map_err(|e| format!("item {}: {}", i, e))?;
            if out.contains(&v) {
                return Err(format!("the element {} appears twice", item.describe()));
            }
            out.insert(v);
        }
        Ok(out)
    }
}

impl<K: Key, V: Wire> Wire for BTreeMap<K, V> {
    fn to_json(&self) -> Value {
        if K::TEXT {
            Value::Obj(
                self.iter()
                    .map(|(k, v)| {
                        let name = match k.to_json() {
                            Value::Str(s) => s,
                            other => other.text(),
                        };
                        (name, v.to_json())
                    })
                    .collect(),
            )
        } else {
            Value::Arr(self.iter().map(|(k, v)| json::object(vec![("key", k.to_json()), ("value", v.to_json())])).collect())
        }
    }
    fn from_json(j: &Value) -> Result<BTreeMap<K, V>, String> {
        let mut out = BTreeMap::new();
        if K::TEXT {
            let fields = match j {
                Value::Obj(fields) => fields,
                _ => return Err(format!("expected a map as an object, got {}", j.describe())),
            };
            for (name, value) in fields {
                let k = K::from_json(&Value::Str(name.clone())).map_err(|e| format!("key {}: {}", name, e))?;
                let v = V::from_json(value).map_err(|e| format!("key {}: {}", name, e))?;
                if out.contains_key(&k) {
                    return Err(format!("the key {} appears twice", k.to_json().text()));
                }
                out.insert(k, v);
            }
        } else {
            let items = j.as_array().ok_or_else(|| format!("expected a map as an array of keys and values, got {}", j.describe()))?;
            for (i, item) in items.iter().enumerate() {
                let kj = item.get("key").ok_or_else(|| format!("item {}: expected an object with a key and a value, got {}", i, item.describe()))?;
                let vj = item.get("value").ok_or_else(|| format!("item {}: the value is missing", i))?;
                let k = K::from_json(kj).map_err(|e| format!("item {}: key: {}", i, e))?;
                let v = V::from_json(vj).map_err(|e| format!("item {}: value: {}", i, e))?;
                if out.contains_key(&k) {
                    return Err(format!("the key {} appears twice", kj.describe()));
                }
                out.insert(k, v);
            }
        }
        Ok(out)
    }
}

impl<K: Wire, V: Wire> Wire for Entry<K, V> {
    fn to_json(&self) -> Value {
        json::object(vec![("key", self.key.to_json()), ("value", self.value.to_json())])
    }
    fn from_json(j: &Value) -> Result<Entry<K, V>, String> {
        object_of(j)?;
        Ok(Entry { key: field_of(j, "key")?, value: field_of(j, "value")? })
    }
}

impl<A: Wire, B: Wire> Wire for Pair<A, B> {
    fn to_json(&self) -> Value {
        json::object(vec![("first", self.first.to_json()), ("second", self.second.to_json())])
    }
    fn from_json(j: &Value) -> Result<Pair<A, B>, String> {
        object_of(j)?;
        Ok(Pair { first: field_of(j, "first")?, second: field_of(j, "second")? })
    }
}
