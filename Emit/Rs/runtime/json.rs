//! JSON as the flow language reads and writes it. A number keeps every digit it was written with, an object's names
//! come once each and are written in order, and text is compact.

use num_bigint::BigInt;
use std::collections::BTreeMap;

/// A JSON number: `mantissa / 10 ^ scale`, exactly.
#[derive(Clone, Debug, PartialEq)]
pub struct Number {
    pub mantissa: BigInt,
    pub scale: u32,
}

/// Any JSON.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Null,
    Bool(bool),
    Num(Number),
    Str(String),
    Arr(Vec<Value>),
    Obj(BTreeMap<String, Value>),
}

/// The deepest nesting that is read. Deeper text is refused, so that no text can exhaust the stack.
const DEPTH: usize = 512;
/// The greatest exponent that is read. One below zero is read whatever its size, where the number can be held.
const EXPONENT: i64 = 100_000;

pub fn pow10(n: u32) -> BigInt {
    BigInt::from(10u8).pow(n)
}

impl Number {
    pub fn whole(i: BigInt) -> Number {
        Number { mantissa: i, scale: 0 }
    }

    /// The whole number this is, however it is written: `1.0` and `1e2` are whole.
    pub fn as_whole(&self) -> Option<BigInt> {
        let zero = BigInt::from(0u8);
        if self.mantissa == zero {
            return Some(zero);
        }
        // A number with no more digits than places is less than one, and no power of ten is computed to say so.
        if self.scale != 0 && self.mantissa.magnitude().to_string().len() as u64 <= self.scale as u64 {
            return None;
        }
        let unit = pow10(self.scale);
        if &self.mantissa % &unit == zero {
            Some(&self.mantissa / &unit)
        } else {
            None
        }
    }

    /// The number as the flow language writes it.
    pub fn text(&self) -> String {
        let zero = BigInt::from(0u8);
        if self.mantissa == zero {
            return "0".to_string();
        }
        if self.scale == 0 {
            return self.mantissa.to_string();
        }
        let sign = if self.mantissa < zero { "-" } else { "" };
        let size = self.mantissa.magnitude().to_string();
        let digits = size.len() as i64;
        let exponent = self.scale as i64;
        let shift = std::cmp::min(9 + digits - exponent, 0);
        let unit_digits = (exponent + shift) as usize;
        // The digits left of the point, and exactly `unit_digits` to its right.
        let (left, low) = if size.len() > unit_digits {
            (size[..size.len() - unit_digits].to_string(), size[size.len() - unit_digits..].to_string())
        } else {
            ("0".to_string(), format!("{}{}", "0".repeat(unit_digits - size.len()), size))
        };
        let low_is_zero = low.bytes().all(|b| b == b'0');
        if low_is_zero && shift == 0 {
            return format!("{}{}", sign, left);
        }
        let fraction = low.trim_end_matches('0');
        if shift != 0 {
            format!("{}{}.{}e{}", sign, left, fraction, shift)
        } else {
            format!("{}{}.{}", sign, left, fraction)
        }
    }
}

impl Value {
    pub fn str(s: &str) -> Value {
        Value::Str(s.to_string())
    }

    pub fn get(&self, name: &str) -> Option<&Value> {
        match self {
            Value::Obj(fields) => fields.get(name),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Value::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&Vec<Value>> {
        match self {
            Value::Arr(items) => Some(items),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
    }

    /// The JSON as compact text: an object's names in order, and each number in one form.
    pub fn text(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }

    fn write(&self, out: &mut String) {
        match self {
            Value::Null => out.push_str("null"),
            Value::Bool(true) => out.push_str("true"),
            Value::Bool(false) => out.push_str("false"),
            Value::Num(n) => out.push_str(&n.text()),
            Value::Str(s) => write_text(s, out),
            Value::Arr(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write(out);
                }
                out.push(']');
            }
            Value::Obj(fields) => {
                out.push('{');
                for (i, (name, value)) in fields.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_text(name, out);
                    out.push(':');
                    value.write(out);
                }
                out.push('}');
            }
        }
    }

    /// The text cut short, for a message.
    pub fn describe(&self) -> String {
        let text = self.text();
        if text.chars().count() > 60 {
            let cut: String = text.chars().take(60).collect();
            format!("{}…", cut)
        } else {
            text
        }
    }
}

fn write_text(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// An object from its fields.
pub fn object(fields: Vec<(&str, Value)>) -> Value {
    Value::Obj(fields.into_iter().map(|(name, value)| (name.to_string(), value)).collect())
}

/// JSON from text, or why it isn't JSON.
pub fn parse(text: &str) -> Result<Value, String> {
    let mut reader = Reader { chars: text.chars().collect(), at: 0 };
    reader.space();
    let value = reader.value(0)?;
    reader.space();
    if reader.at < reader.chars.len() {
        return Err(format!("not JSON: something follows the value at character {}", reader.at));
    }
    Ok(value)
}

struct Reader {
    chars: Vec<char>,
    at: usize,
}

impl Reader {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.at).copied()
    }

    fn space(&mut self) {
        while let Some(c) = self.peek() {
            if c == ' ' || c == '\t' || c == '\n' || c == '\r' {
                self.at += 1;
            } else {
                break;
            }
        }
    }

    fn fail<T>(&self, what: &str) -> Result<T, String> {
        Err(format!("not JSON: {} at character {}", what, self.at))
    }

    fn word(&mut self, word: &str, value: Value) -> Result<Value, String> {
        for expected in word.chars() {
            if self.peek() != Some(expected) {
                return self.fail("an unknown word");
            }
            self.at += 1;
        }
        Ok(value)
    }

    fn value(&mut self, depth: usize) -> Result<Value, String> {
        if depth > DEPTH {
            return self.fail("nesting too deep");
        }
        match self.peek() {
            None => self.fail("the text ends early"),
            Some('n') => self.word("null", Value::Null),
            Some('t') => self.word("true", Value::Bool(true)),
            Some('f') => self.word("false", Value::Bool(false)),
            Some('"') => Ok(Value::Str(self.text()?)),
            Some('[') => {
                self.at += 1;
                let mut items = Vec::new();
                self.space();
                if self.peek() == Some(']') {
                    self.at += 1;
                    return Ok(Value::Arr(items));
                }
                loop {
                    self.space();
                    items.push(self.value(depth + 1)?);
                    self.space();
                    match self.peek() {
                        Some(',') => self.at += 1,
                        Some(']') => {
                            self.at += 1;
                            return Ok(Value::Arr(items));
                        }
                        _ => return self.fail("expected , or ]"),
                    }
                }
            }
            Some('{') => {
                self.at += 1;
                let mut fields = BTreeMap::new();
                self.space();
                if self.peek() == Some('}') {
                    self.at += 1;
                    return Ok(Value::Obj(fields));
                }
                loop {
                    self.space();
                    if self.peek() != Some('"') {
                        return self.fail("expected a name");
                    }
                    let name = self.text()?;
                    self.space();
                    if self.peek() != Some(':') {
                        return self.fail("expected :");
                    }
                    self.at += 1;
                    self.space();
                    let value = self.value(depth + 1)?;
                    if fields.contains_key(&name) {
                        return Err(format!("not JSON as a flow reads it: the name {:?} comes twice in an object", name));
                    }
                    fields.insert(name, value);
                    self.space();
                    match self.peek() {
                        Some(',') => self.at += 1,
                        Some('}') => {
                            self.at += 1;
                            return Ok(Value::Obj(fields));
                        }
                        _ => return self.fail("expected , or }"),
                    }
                }
            }
            Some(c) if c == '-' || c.is_ascii_digit() => self.number(),
            Some(_) => self.fail("an unexpected character"),
        }
    }

    fn hex4(&mut self) -> Result<u32, String> {
        let mut n: u32 = 0;
        for _ in 0..4 {
            match self.peek().and_then(|c| c.to_digit(16)) {
                Some(d) => {
                    n = n * 16 + d;
                    self.at += 1;
                }
                None => return self.fail("expected four hex digits"),
            }
        }
        Ok(n)
    }

    fn text(&mut self) -> Result<String, String> {
        self.at += 1;
        let mut out = String::new();
        loop {
            match self.peek() {
                None => return self.fail("the text ends inside a string"),
                Some('"') => {
                    self.at += 1;
                    return Ok(out);
                }
                Some('\\') => {
                    self.at += 1;
                    let c = match self.peek() {
                        Some(c) => c,
                        None => return self.fail("the text ends inside a string"),
                    };
                    self.at += 1;
                    match c {
                        '"' => out.push('"'),
                        '\\' => out.push('\\'),
                        '/' => out.push('/'),
                        'b' => out.push('\u{8}'),
                        'f' => out.push('\u{c}'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        'u' => {
                            let first = self.hex4()?;
                            if (0xd800..0xdc00).contains(&first) {
                                // The first half of a pair: the second must follow, or this half stands alone.
                                let mark = self.at;
                                let mut paired = None;
                                if self.peek() == Some('\\') && self.chars.get(self.at + 1) == Some(&'u') {
                                    self.at += 2;
                                    let second = self.hex4()?;
                                    if (0xdc00..0xe000).contains(&second) {
                                        paired = char::from_u32(0x10000 + ((first - 0xd800) << 10) + (second - 0xdc00));
                                    }
                                }
                                match paired {
                                    Some(c) => out.push(c),
                                    None => {
                                        self.at = mark;
                                        out.push('\u{fffd}');
                                    }
                                }
                            } else {
                                // Half a pair without its other half is written as U+FFFD.
                                out.push(char::from_u32(first).unwrap_or('\u{fffd}'));
                            }
                        }
                        _ => return self.fail("an unknown escape"),
                    }
                }
                Some(c) if (c as u32) < 0x20 => return self.fail("a control character inside a string"),
                Some(c) => {
                    out.push(c);
                    self.at += 1;
                }
            }
        }
    }

    fn digits(&mut self) -> String {
        let mut out = String::new();
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() {
                out.push(c);
                self.at += 1;
            } else {
                break;
            }
        }
        out
    }

    fn number(&mut self) -> Result<Value, String> {
        let negative = self.peek() == Some('-');
        if negative {
            self.at += 1;
        }
        let whole = self.digits();
        if whole.is_empty() || (whole.len() > 1 && whole.starts_with('0')) {
            return self.fail("not a number");
        }
        let mut fraction = String::new();
        if self.peek() == Some('.') {
            self.at += 1;
            fraction = self.digits();
            if fraction.is_empty() {
                return self.fail("a point with no digit after it");
            }
        }
        // The exponent, or none where it is below zero and too long to hold: only zero is read with one.
        let mut exponent: Option<i64> = Some(0);
        if self.peek() == Some('e') || self.peek() == Some('E') {
            self.at += 1;
            let mut sign = 1;
            if self.peek() == Some('+') {
                self.at += 1;
            } else if self.peek() == Some('-') {
                self.at += 1;
                sign = -1;
            }
            let digits = self.digits();
            if digits.is_empty() {
                return self.fail("an exponent with no digit");
            }
            exponent = match digits.parse::<i64>() {
                Ok(e) if sign > 0 && e > EXPONENT => return self.fail("an exponent too large to read"),
                Ok(e) => Some(sign * e),
                Err(_) if sign < 0 => None,
                Err(_) => return self.fail("an exponent too large to read"),
            };
        }
        let all = format!("{}{}", whole, fraction);
        let mut mantissa = match BigInt::parse_bytes(all.as_bytes(), 10) {
            Some(m) => m,
            None => return self.fail("not a number"),
        };
        if negative {
            mantissa = -mantissa;
        }
        if mantissa == BigInt::from(0u8) {
            return Ok(Value::Num(Number { mantissa, scale: 0 }));
        }
        let scale = match exponent.and_then(|e| (fraction.len() as i64).checked_sub(e)) {
            Some(places) if places <= u32::MAX as i64 => places,
            _ => return self.fail("an exponent too far below zero to hold"),
        };
        if scale < 0 {
            Ok(Value::Num(Number { mantissa: mantissa * pow10((-scale) as u32), scale: 0 }))
        } else {
            Ok(Value::Num(Number { mantissa, scale: scale as u32 }))
        }
    }
}
