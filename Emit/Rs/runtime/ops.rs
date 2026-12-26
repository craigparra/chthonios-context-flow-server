//! The operations of the flow language. Each is total: where the flow language gives nothing, so does the function.
//! Text is counted and cut in code points, and `upper` and `lower` change only `a` to `z`.

use crate::json::Value;
use crate::rt::{floor_div, floor_mod, zero, Bytes, Date, Decimal, Duration, Entry, Float32, Float64, Instant, Json, Ordered, Pair, Rounding, Time, Uri, Uuid};
use num_bigint::BigInt;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

/// A count as a whole number.
fn count(n: usize) -> BigInt {
    BigInt::from(n)
}

/// An index brought into `0 … n`.
fn clamp(i: &BigInt, n: usize) -> usize {
    if *i < zero() {
        0
    } else {
        usize::try_from(i).map(|i| i.min(n)).unwrap_or(n)
    }
}

/// An index of a list, when it is one.
fn index(i: &BigInt, n: usize) -> Option<usize> {
    usize::try_from(i).ok().filter(|i| *i < n)
}

// Comparison and arithmetic

pub fn lt<T: Ordered>(a: &T, b: &T) -> bool {
    a.order(b) == Ordering::Less
}

pub fn le<T: Ordered>(a: &T, b: &T) -> bool {
    a.order(b) != Ordering::Greater
}

pub fn decimal_add(a: &Decimal, b: &Decimal) -> Decimal {
    a.add(b)
}

pub fn decimal_sub(a: &Decimal, b: &Decimal) -> Decimal {
    a.sub(b)
}

pub fn decimal_mul(a: &Decimal, b: &Decimal) -> Decimal {
    a.mul(b)
}

pub fn duration_add(a: &Duration, b: &Duration) -> Duration {
    Duration::of_nanos(a.nanos() + b.nanos())
}

pub fn duration_sub(a: &Duration, b: &Duration) -> Duration {
    Duration::of_nanos(a.nanos() - b.nanos())
}

pub fn duration_mul(a: &Duration, times: &BigInt) -> Duration {
    Duration::of_nanos(a.nanos() * times)
}

pub fn instant_sub(a: &Instant, b: &Instant) -> Duration {
    Duration::of_nanos(BigInt::from(a.nanos() - b.nanos()))
}

pub fn text_concat(a: &str, b: &str) -> String {
    format!("{}{}", a, b)
}

pub fn list_concat<T: Clone>(a: &[T], b: &[T]) -> Vec<T> {
    let mut out = a.to_vec();
    out.extend_from_slice(b);
    out
}

pub fn bytes_concat(a: &Bytes, b: &Bytes) -> Bytes {
    Bytes(list_concat(&a.0, &b.0))
}

pub fn length<T>(xs: &[T]) -> BigInt {
    count(xs.len())
}

/// The values in the order of their keys, which are as many. Equal keys keep their order.
pub fn sort_by_keys<T: Clone, K: Ordered>(xs: &[T], keys: &[K]) -> Vec<T> {
    let mut order: Vec<usize> = (0..xs.len().min(keys.len())).collect();
    order.sort_by(|a, b| keys[*a].order(&keys[*b]));
    order.into_iter().map(|i| xs[i].clone()).collect()
}

// Optionals

pub fn default<T: Clone>(x: &Option<T>, d: &T) -> T {
    match x {
        Some(v) => v.clone(),
        None => d.clone(),
    }
}

// Text

pub fn text_size(s: &str) -> BigInt {
    count(s.chars().count())
}

/// The pieces between each `d`, empty ones too. An empty `d` gives the text whole.
pub fn split(s: &str, d: &str) -> Vec<String> {
    if d.is_empty() {
        vec![s.to_string()]
    } else {
        s.split(d).map(|p| p.to_string()).collect()
    }
}

pub fn join(parts: &[String], d: &str) -> String {
    parts.join(d)
}

pub fn trim(s: &str) -> String {
    s.trim_matches(|c| c == ' ' || c == '\t' || c == '\r' || c == '\n').to_string()
}

pub fn text_contains(s: &str, part: &str) -> bool {
    s.contains(part)
}

pub fn starts_with(s: &str, part: &str) -> bool {
    s.starts_with(part)
}

pub fn ends_with(s: &str, part: &str) -> bool {
    s.ends_with(part)
}

/// Every `from`, left to right and without overlap, becomes `to`. An empty `from` changes nothing.
pub fn replace(s: &str, from: &str, to: &str) -> String {
    if from.is_empty() {
        s.to_string()
    } else {
        s.replace(from, to)
    }
}

/// Code points `from` up to and not including `to`, each brought into the text.
pub fn text_slice(s: &str, from: &BigInt, to: &BigInt) -> String {
    let n = s.chars().count();
    let (a, b) = (clamp(from, n), clamp(to, n));
    if a >= b {
        String::new()
    } else {
        s.chars().skip(a).take(b - a).collect()
    }
}

/// Where `part` first starts in the text, counting code points.
pub fn text_index_of(s: &str, part: &str) -> Option<BigInt> {
    s.find(part).map(|at| count(s[..at].chars().count()))
}

pub fn chars(s: &str) -> Vec<String> {
    s.chars().map(|c| c.to_string()).collect()
}

pub fn upper(s: &str) -> String {
    s.to_ascii_uppercase()
}

pub fn lower(s: &str) -> String {
    s.to_ascii_lowercase()
}

pub fn parse_int(s: &str) -> Option<BigInt> {
    crate::rt::parse_whole(s)
}

/// A value as the text `to_text` gives.
pub trait ToText {
    fn to_text(&self) -> String;
}

macro_rules! to_text_as_string {
    ($($t:ty),*) => { $(impl ToText for $t { fn to_text(&self) -> String { self.to_string() } })* };
}

to_text_as_string!(BigInt, bool, i8, i16, i32, i64, u8, u16, u32, u64);

impl ToText for Decimal {
    fn to_text(&self) -> String {
        self.text()
    }
}

impl ToText for Uuid {
    fn to_text(&self) -> String {
        self.text().to_string()
    }
}

impl ToText for Uri {
    fn to_text(&self) -> String {
        self.text().to_string()
    }
}

impl ToText for Json {
    fn to_text(&self) -> String {
        self.text().to_string()
    }
}

pub fn to_text<T: ToText>(x: &T) -> String {
    x.to_text()
}

// Lists

pub fn list_get<T: Clone>(xs: &[T], i: &BigInt) -> Option<T> {
    index(i, xs.len()).map(|i| xs[i].clone())
}

pub fn first<T: Clone>(xs: &[T]) -> Option<T> {
    xs.first().cloned()
}

pub fn last<T: Clone>(xs: &[T]) -> Option<T> {
    xs.last().cloned()
}

pub fn take<T: Clone>(xs: &[T], n: &BigInt) -> Vec<T> {
    xs[..clamp(n, xs.len())].to_vec()
}

pub fn drop<T: Clone>(xs: &[T], n: &BigInt) -> Vec<T> {
    xs[clamp(n, xs.len())..].to_vec()
}

pub fn reverse<T: Clone>(xs: &[T]) -> Vec<T> {
    xs.iter().rev().cloned().collect()
}

/// A stable sort.
pub fn sort<T: Clone + Ordered>(xs: &[T]) -> Vec<T> {
    let mut out = xs.to_vec();
    out.sort_by(|a, b| a.order(b));
    out
}

/// The whole numbers from `a` up to and not including `b`.
pub fn range(a: &BigInt, b: &BigInt) -> Vec<BigInt> {
    let mut out = Vec::new();
    let mut i = a.clone();
    while i < *b {
        out.push(i.clone());
        i += 1u8;
    }
    out
}

pub fn sum(xs: &[BigInt]) -> BigInt {
    xs.iter().fold(zero(), |acc, x| acc + x)
}

pub fn flatten<T: Clone>(xss: &[Vec<T>]) -> Vec<T> {
    xss.iter().flat_map(|xs| xs.iter().cloned()).collect()
}

/// Without later copies of an element: the first of each is kept.
pub fn distinct<T: Clone + PartialEq>(xs: &[T]) -> Vec<T> {
    let mut out: Vec<T> = Vec::new();
    for x in xs {
        if !out.contains(x) {
            out.push(x.clone());
        }
    }
    out
}

pub fn list_contains<T: PartialEq>(xs: &[T], x: &T) -> bool {
    xs.contains(x)
}

pub fn list_index_of<T: PartialEq>(xs: &[T], x: &T) -> Option<BigInt> {
    xs.iter().position(|v| v == x).map(count)
}

pub fn zip<A: Clone, B: Clone>(a: &[A], b: &[B]) -> Vec<Pair<A, B>> {
    a.iter().zip(b.iter()).map(|(first, second)| Pair { first: first.clone(), second: second.clone() }).collect()
}

// Whole numbers

pub fn div(a: &BigInt, b: &BigInt) -> Option<BigInt> {
    if *b == zero() {
        None
    } else {
        Some(floor_div(a, b))
    }
}

pub fn modulo(a: &BigInt, b: &BigInt) -> Option<BigInt> {
    if *b == zero() {
        None
    } else {
        Some(floor_mod(a, b))
    }
}

pub fn abs(a: &BigInt) -> BigInt {
    if *a < zero() {
        -a
    } else {
        a.clone()
    }
}

pub fn min(a: &BigInt, b: &BigInt) -> BigInt {
    if a <= b {
        a.clone()
    } else {
        b.clone()
    }
}

pub fn max(a: &BigInt, b: &BigInt) -> BigInt {
    if a <= b {
        b.clone()
    } else {
        a.clone()
    }
}

pub fn to_int<T: Copy + Into<BigInt>>(x: &T) -> BigInt {
    (*x).into()
}

macro_rules! narrow {
    ($($name:ident: $t:ty),*) => { $(pub fn $name(i: &BigInt) -> Option<$t> { <$t>::try_from(i).ok() })* };
}

narrow!(to_int8: i8, to_int16: i16, to_int32: i32, to_int64: i64, to_uint8: u8, to_uint16: u16, to_uint32: u32, to_uint64: u64);

// Dates, times, instants and durations

const NANOS_PER_SECOND: i64 = 1_000_000_000;

pub fn add_days(d: &Date, n: &BigInt) -> Option<Date> {
    i64::try_from(BigInt::from(d.days()) + n).ok().and_then(Date::of_days)
}

pub fn days_between(a: &Date, b: &Date) -> BigInt {
    BigInt::from(b.days() - a.days())
}

pub fn year(d: &Date) -> BigInt {
    BigInt::from(d.ymd().0)
}

pub fn month(d: &Date) -> BigInt {
    BigInt::from(d.ymd().1)
}

pub fn day(d: &Date) -> BigInt {
    BigInt::from(d.ymd().2)
}

/// 1 for Monday to 7 for Sunday.
pub fn weekday(d: &Date) -> BigInt {
    BigInt::from((d.days() + 3).rem_euclid(7) + 1)
}

pub fn hour(t: &Time) -> BigInt {
    BigInt::from(t.nanos() / (3600 * NANOS_PER_SECOND))
}

pub fn minute(t: &Time) -> BigInt {
    BigInt::from(t.nanos() / (60 * NANOS_PER_SECOND) % 60)
}

pub fn second(t: &Time) -> BigInt {
    BigInt::from(t.nanos() / NANOS_PER_SECOND % 60)
}

pub fn nanosecond(t: &Time) -> BigInt {
    BigInt::from(t.nanos() % NANOS_PER_SECOND)
}

pub fn date_of(i: &Instant) -> Date {
    i.date()
}

pub fn time_of(i: &Instant) -> Time {
    i.time()
}

pub fn instant(d: &Date, t: &Time) -> Instant {
    Instant::of(*d, *t)
}

pub fn add_duration(i: &Instant, d: &Duration) -> Option<Instant> {
    i128::try_from(BigInt::from(i.nanos()) + d.nanos()).ok().and_then(Instant::of_nanos)
}

pub fn seconds(n: &BigInt) -> Duration {
    Duration::of_nanos(n * NANOS_PER_SECOND)
}

pub fn nanoseconds(n: &BigInt) -> Duration {
    Duration::of_nanos(n.clone())
}

pub fn to_seconds(d: &Duration) -> BigInt {
    floor_div(d.nanos(), &BigInt::from(NANOS_PER_SECOND))
}

pub fn to_nanoseconds(d: &Duration) -> BigInt {
    d.nanos().clone()
}

pub fn parse_date(s: &str) -> Option<Date> {
    Date::parse(s)
}

pub fn parse_time(s: &str) -> Option<Time> {
    Time::parse(s)
}

pub fn parse_instant(s: &str) -> Option<Instant> {
    Instant::parse(s)
}

pub fn parse_duration(s: &str) -> Option<Duration> {
    Duration::parse(s)
}

pub fn date_to_text(d: &Date) -> String {
    d.text()
}

pub fn time_to_text(t: &Time) -> String {
    t.text()
}

pub fn instant_to_text(i: &Instant) -> String {
    i.text()
}

pub fn duration_to_text(d: &Duration) -> String {
    d.text()
}

// Identifiers

pub fn parse_uuid(s: &str) -> Option<Uuid> {
    Uuid::parse(s)
}

pub fn parse_uri(s: &str) -> Option<Uri> {
    Uri::parse(s)
}

// Maps

pub fn map_size<K, V>(m: &BTreeMap<K, V>) -> BigInt {
    count(m.len())
}

pub fn lookup<K: Ord, V: Clone>(m: &BTreeMap<K, V>, k: &K) -> Option<V> {
    m.get(k).cloned()
}

pub fn has_key<K: Ord, V>(m: &BTreeMap<K, V>, k: &K) -> bool {
    m.contains_key(k)
}

pub fn put<K: Ord + Clone, V: Clone>(m: &BTreeMap<K, V>, k: &K, v: &V) -> BTreeMap<K, V> {
    let mut out = m.clone();
    out.insert(k.clone(), v.clone());
    out
}

pub fn map_remove<K: Ord + Clone, V: Clone>(m: &BTreeMap<K, V>, k: &K) -> BTreeMap<K, V> {
    let mut out = m.clone();
    out.remove(k);
    out
}

pub fn keys<K: Clone, V>(m: &BTreeMap<K, V>) -> Vec<K> {
    m.keys().cloned().collect()
}

pub fn values<K, V: Clone>(m: &BTreeMap<K, V>) -> Vec<V> {
    m.values().cloned().collect()
}

pub fn entries<K: Clone, V: Clone>(m: &BTreeMap<K, V>) -> Vec<Entry<K, V>> {
    m.iter().map(|(key, value)| Entry { key: key.clone(), value: value.clone() }).collect()
}

/// A map of the entries. Of two with one key, the later is kept.
pub fn to_map<K: Ord + Clone, V: Clone>(es: &[Entry<K, V>]) -> BTreeMap<K, V> {
    es.iter().map(|e| (e.key.clone(), e.value.clone())).collect()
}

// Sets

pub fn set_size<T>(s: &BTreeSet<T>) -> BigInt {
    count(s.len())
}

pub fn has<T: Ord>(s: &BTreeSet<T>, x: &T) -> bool {
    s.contains(x)
}

pub fn add<T: Ord + Clone>(s: &BTreeSet<T>, x: &T) -> BTreeSet<T> {
    let mut out = s.clone();
    out.insert(x.clone());
    out
}

pub fn set_remove<T: Ord + Clone>(s: &BTreeSet<T>, x: &T) -> BTreeSet<T> {
    let mut out = s.clone();
    out.remove(x);
    out
}

pub fn union<T: Ord + Clone>(a: &BTreeSet<T>, b: &BTreeSet<T>) -> BTreeSet<T> {
    a.union(b).cloned().collect()
}

pub fn intersect<T: Ord + Clone>(a: &BTreeSet<T>, b: &BTreeSet<T>) -> BTreeSet<T> {
    a.intersection(b).cloned().collect()
}

pub fn to_list<T: Clone>(s: &BTreeSet<T>) -> Vec<T> {
    s.iter().cloned().collect()
}

pub fn to_set<T: Ord + Clone>(xs: &[T]) -> BTreeSet<T> {
    xs.iter().cloned().collect()
}

// JSON

/// The value of an object's name.
pub fn json_get(j: &Json, name: &str) -> Option<Json> {
    match j.value() {
        Value::Obj(fields) => fields.get(name).map(Json::of),
        _ => None,
    }
}

/// The element of an array at an index, counted from 0.
pub fn json_at(j: &Json, i: &BigInt) -> Option<Json> {
    match j.value() {
        Value::Arr(items) => index(i, items.len()).map(|i| Json::of(&items[i])),
        _ => None,
    }
}

pub fn as_text(j: &Json) -> Option<String> {
    match j.value() {
        Value::Str(s) => Some(s),
        _ => None,
    }
}

/// A number that is whole, however it is written: `1.0` and `1e2` are.
pub fn as_int(j: &Json) -> Option<BigInt> {
    match j.value() {
        Value::Num(n) => n.as_whole(),
        _ => None,
    }
}

pub fn as_bool(j: &Json) -> Option<bool> {
    match j.value() {
        Value::Bool(b) => Some(b),
        _ => None,
    }
}

pub fn as_list(j: &Json) -> Option<Vec<Json>> {
    match j.value() {
        Value::Arr(items) => Some(items.iter().map(Json::of).collect()),
        _ => None,
    }
}

/// The JSON a text holds.
pub fn to_json(s: &str) -> Option<Json> {
    Json::parse(s)
}

// Bytes

pub fn bytes_size(b: &Bytes) -> BigInt {
    count(b.0.len())
}

pub fn bytes_slice(b: &Bytes, from: &BigInt, to: &BigInt) -> Bytes {
    let n = b.0.len();
    let (a, z) = (clamp(from, n), clamp(to, n));
    if a >= z {
        Bytes(Vec::new())
    } else {
        Bytes(b.0[a..z].to_vec())
    }
}

pub fn to_hex(b: &Bytes) -> String {
    b.hex()
}

pub fn from_hex(s: &str) -> Option<Bytes> {
    Bytes::from_hex(s)
}

pub fn to_base64(b: &Bytes) -> String {
    b.base64()
}

pub fn from_base64(s: &str) -> Option<Bytes> {
    Bytes::from_base64(s)
}

// Decimals

pub fn round(d: &Decimal, scale: &BigInt, how: &Rounding) -> Decimal {
    d.round(scale, *how)
}

pub fn divide(a: &Decimal, b: &Decimal, scale: &BigInt, how: &Rounding) -> Option<Decimal> {
    a.divide(b, scale, *how)
}

pub fn to_decimal(i: &BigInt) -> Decimal {
    Decimal::new(i.clone(), 0)
}

pub fn parse_decimal(s: &str) -> Option<Decimal> {
    Decimal::parse(s)
}

pub fn scale(d: &Decimal) -> BigInt {
    BigInt::from(d.scale())
}

// Floats, for a package's own answers to `float.*`

pub fn float64(value: f64) -> Float64 {
    Float64::of(value)
}

pub fn float32(value: f32) -> Float32 {
    Float32::of(value)
}
