//! Values, types, exact decimals, calendar arithmetic and casts.
use std::cmp::Ordering;
use std::fmt;
use std::rc::Rc;

/// An error with its SQLSTATE. Kept behind a pointer so that results stay small.
#[derive(Clone, PartialEq)]
pub struct Error(Box<Fault>);
#[derive(Clone, Debug, PartialEq)]
pub struct Fault { pub code: &'static str, pub message: String, pub pos: Option<usize> }
impl std::ops::Deref for Error { type Target = Fault; fn deref(&self) -> &Fault { &self.0 } }
impl fmt::Debug for Error { fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { self.0.fmt(f) } }
impl fmt::Display for Error { fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "{} ({})", self.message, self.code) } }
impl std::error::Error for Error {}
pub type Res<T> = Result<T, Error>;

#[cold]
pub fn err<T>(code: &'static str, m: impl Into<String>) -> Res<T> { Err(Error::new(code, m, None)) }
pub fn unsupported<T>(what: impl fmt::Display) -> Res<T> { err("0A000", format!("{what} is not supported by the engine yet")) }
impl Error {
    pub fn new(code: &'static str, m: impl Into<String>, pos: Option<usize>) -> Self { Error(Box::new(Fault { code, message: m.into(), pos })) }
    /// The same place, told differently.
    pub fn saying(mut self, m: String) -> Self { self.0.message = m; self }
    pub fn at(mut self, p: usize) -> Self { self.0.pos = self.pos.or(Some(p)); self }
    pub fn is_unsupported(&self) -> bool { self.code == "0A000" }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    /// an untyped literal: takes its type from context
    Unknown,
    Bool, SmallInt, Int, BigInt,
    /// precision and scale
    Numeric(Option<(u32, u32)>),
    Real, Double,
    Text, Varchar(u32), Char(u32),
    Date, Time, Timestamp, Interval,
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        use Type::*;
        match self {
            Numeric(Some((p, s))) => write!(f, "NUMERIC({p},{s})"),
            Varchar(n) => write!(f, "VARCHAR({n})"),
            Char(n) => write!(f, "CHAR({n})"),
            t => f.write_str(match t {
                Unknown => "unknown", Bool => "BOOLEAN", SmallInt => "SMALLINT", Int => "INTEGER", BigInt => "BIGINT",
                Numeric(_) => "NUMERIC", Real => "REAL", Double => "DOUBLE PRECISION", Text => "TEXT",
                Date => "DATE", Time => "TIME", Timestamp => "TIMESTAMP", _ => "INTERVAL",
            }),
        }
    }
}

impl Type {
    pub fn is_whole(self) -> bool { matches!(self, Type::SmallInt | Type::Int | Type::BigInt) }
    pub fn is_text(self) -> bool { matches!(self, Type::Text | Type::Varchar(_) | Type::Char(_)) }
    pub fn is_num(self) -> bool { self.rank() > 0 }
    pub fn is_int(self) -> bool { matches!(self, Type::SmallInt | Type::Int | Type::BigInt) }
    pub fn is_float(self) -> bool { matches!(self, Type::Real | Type::Double) }
    pub fn rank(self) -> u8 {
        match self { Type::SmallInt => 1, Type::Int => 2, Type::BigInt => 3, Type::Numeric(_) => 4, Type::Real => 5, Type::Double => 6, _ => 0 }
    }
    /// The type both sides convert to when compared or combined.
    pub fn common(self, o: Type) -> Option<Type> {
        use Type::*;
        Some(match (self, o) {
            (a, b) if a == b => a,
            (Unknown, t) | (t, Unknown) => t,
            (Numeric(_), Numeric(_)) => Numeric(None),
            (a, b) if a.is_num() && b.is_num() => match if a.rank() > b.rank() { a } else { b } { Numeric(_) => Numeric(None), Real if !(a.is_float() && b.is_float()) => Double, t => t },
            (a, b) if a.is_text() && b.is_text() => Text,
            (Date, Timestamp) | (Timestamp, Date) => Timestamp,
            _ => return None,
        })
    }
}

/// Exact decimal: `m / 10^s`, up to 38 digits.
#[derive(Clone, Copy, Debug)]
pub struct Dec { pub m: i128, pub s: u32 }

fn pow10(n: u32) -> Option<i128> { 10i128.checked_pow(n) }
fn too_big<T>() -> Res<T> { err("22003", "numeric value out of range (the engine keeps 38 digits)") }

impl Dec {
    pub fn int(m: i64) -> Dec { Dec { m: m as i128, s: 0 } }
    pub fn parse(t: &str) -> Option<Dec> {
        let t = t.trim().replace('_', "");
        let (neg, t) = match t.strip_prefix('-') { Some(r) => (true, r), None => (false, t.strip_prefix('+').unwrap_or(&t)) };
        let (t, e) = match t.find(['e', 'E']) { Some(i) => (&t[..i], t[i + 1..].parse::<i32>().ok()?), None => (t, 0) };
        let (a, b) = t.split_once('.').unwrap_or((t, ""));
        if a.len() + b.len() == 0 || !a.bytes().chain(b.bytes()).all(|c| c.is_ascii_digit()) { return None }
        let mut m: i128 = 0;
        for c in a.bytes().chain(b.bytes()) { m = m.checked_mul(10)?.checked_add((c - b'0') as i128)? }
        let mut s = b.len() as i32 - e;
        if s < 0 { m = m.checked_mul(pow10(-s as u32)?)?; s = 0 }
        Some(Dec { m: if neg { -m } else { m }, s: s as u32 })
    }
    fn align(self, o: Dec) -> Option<(i128, i128, u32)> {
        let s = self.s.max(o.s);
        Some((self.m.checked_mul(pow10(s - self.s)?)?, o.m.checked_mul(pow10(s - o.s)?)?, s))
    }
    pub fn add(self, o: Dec) -> Res<Dec> { self.align(o).and_then(|(a, b, s)| Some(Dec { m: a.checked_add(b)?, s })).map_or_else(too_big, Ok) }
    pub fn sub(self, o: Dec) -> Res<Dec> { self.add(Dec { m: -o.m, s: o.s }) }
    pub fn mul(self, o: Dec) -> Res<Dec> { self.m.checked_mul(o.m).map_or_else(too_big, |m| Ok(Dec { m, s: self.s + o.s })) }
    pub fn rem(self, o: Dec) -> Res<Dec> {
        if o.m == 0 { return div0() }
        self.align(o).map_or_else(too_big, |(a, b, s)| Ok(Dec { m: a % b, s }))
    }
    /// Position and value of the leading base-10000 digit, as PostgreSQL stores numerics.
    fn lead(self) -> (i32, i128) {
        if self.m == 0 { return (0, 0) }
        let digits = self.m.unsigned_abs().to_string().len() as i32;
        let w = (digits - 1 - self.s as i32).div_euclid(4);
        // value / 10000^w, truncated
        let sh = self.s as i32 + 4 * w;
        let m = self.m.unsigned_abs() as i128;
        (w, if sh >= 0 { pow10(sh as u32).map_or(0, |p| m / p) } else { m * pow10(-sh as u32).unwrap_or(1) })
    }
    /// Division with the result scale PostgreSQL would choose.
    pub fn div(self, o: Dec) -> Res<Dec> {
        if o.m == 0 { return div0() }
        let ((w1, d1), (w2, d2)) = (self.lead(), o.lead());
        let q = w1 - w2 - (d1 <= d2) as i32;
        let s = (16 - q * 4).max(self.s as i32).max(o.s as i32).clamp(0, 1000) as u32;
        self.div_scale(o, s)
    }
    pub fn div_scale(self, o: Dec, s: u32) -> Res<Dec> {
        // m1/10^s1 / (m2/10^s2) at scale s = m1 * 10^(s + s2 - s1) / m2, by long division
        let up = s as i32 + o.s as i32 - self.s as i32;
        let (n, d) = (self.m.unsigned_abs(), o.m.unsigned_abs());
        let (mut q, mut r);
        if up >= 0 {
            q = (n / d) as i128;
            r = n % d;
            for _ in 0..up {
                let Some(r10) = r.checked_mul(10) else { return too_big() };
                let Some(q10) = q.checked_mul(10).and_then(|q| q.checked_add((r10 / d) as i128)) else { return too_big() };
                q = q10;
                r = r10 % d;
            }
            if r >= d - r { q += 1 }
        } else {
            let Some(d) = pow10(-up as u32).and_then(|p| d.checked_mul(p as u128)) else { return Ok(Dec { m: 0, s }) };
            q = (n / d) as i128;
            r = n % d;
            if r >= d - r { q += 1 }
        }
        Ok(Dec { m: if (self.m < 0) != (o.m < 0) { -q } else { q }, s })
    }
    /// Rounds half away from zero; `n` may be negative.
    pub fn round(self, n: i32) -> Res<Dec> { self.cut(n, true) }
    pub fn trunc(self, n: i32) -> Res<Dec> { self.cut(n, false) }
    fn cut(self, n: i32, round: bool) -> Res<Dec> {
        if n >= self.s as i32 { return pow10(n as u32 - self.s).and_then(|p| self.m.checked_mul(p)).map_or_else(too_big, |m| Ok(Dec { m, s: n as u32 })) }
        let Some(p) = pow10((self.s as i32 - n) as u32) else { return Ok(Dec { m: 0, s: n.max(0) as u32 }) };
        let mut q = self.m / p;
        if round && (self.m % p).abs() >= p - (self.m % p).abs() { q += self.m.signum() }
        if n < 0 { return pow10(-n as u32).and_then(|p| q.checked_mul(p)).map_or_else(too_big, |m| Ok(Dec { m, s: 0 })) }
        Ok(Dec { m: q, s: n as u32 })
    }
    pub fn floor(self) -> Dec { let p = pow10(self.s).unwrap(); Dec { m: self.m.div_euclid(p), s: 0 } }
    pub fn ceil(self) -> Dec { let p = pow10(self.s).unwrap(); Dec { m: -(-self.m).div_euclid(p), s: 0 } }
    pub fn f64(self) -> f64 { self.to_string().parse().unwrap() }
    pub fn from_f64(f: f64, digits: usize) -> Option<Dec> { if f.is_finite() { Dec::parse(&format!("{:.*e}", digits - 1, f)).map(Dec::normal) } else { None } }
    pub fn normal(mut self) -> Dec { while self.s > 0 && self.m % 10 == 0 { self.m /= 10; self.s -= 1 } self }
    pub fn cmp(self, o: Dec) -> Ordering {
        if let Some((a, b, _)) = self.align(o) { return a.cmp(&b) }
        // too long to bring to one scale: whole parts first, then fractions
        let split = |d: Dec| pow10(d.s).map_or((0, d.m), |p| (d.m / p, d.m % p));
        let ((a, x), (b, y)) = (split(self), split(o));
        a.cmp(&b).then_with(|| Dec { m: x, s: self.s }.align(Dec { m: y, s: o.s }).map_or_else(|| self.f64().total_cmp(&o.f64()), |(x, y, _)| x.cmp(&y)))
    }
}
impl fmt::Display for Dec {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let d = format!("{:0>1$}", self.m.unsigned_abs(), self.s as usize + 1);
        let (a, b) = d.split_at(d.len() - self.s as usize);
        write!(f, "{}{a}{}{b}", if self.m < 0 { "-" } else { "" }, if b.is_empty() { "" } else { "." })
    }
}
pub fn div0<T>() -> Res<T> { err("22012", "division by zero") }

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Interval { pub months: i32, pub days: i32, pub us: i64 }
impl Interval {
    pub fn neg(self) -> Self { Interval { months: -self.months, days: -self.days, us: -self.us } }
    pub fn add(self, o: Self) -> Self { Interval { months: self.months + o.months, days: self.days + o.days, us: self.us + o.us } }
    /// 30-day months, 24-hour days: how intervals compare.
    pub fn span(self) -> i128 { (self.months as i128 * 30 + self.days as i128) * DAY as i128 + self.us as i128 }
    pub fn scale(self, k: f64) -> Self {
        let m = self.months as f64 * k;
        let d = self.days as f64 * k + (m.fract() * 30.0 * 1e6).round() / 1e6;
        Interval { months: m.trunc() as i32, days: d.trunc() as i32, us: (self.us as f64 * k + (d.fract() * 86400.0 * 1e6).round()).round() as i64 }
    }
}

#[derive(Debug)]
pub enum Value {
    Null, Bool(bool), Int(i64), Dbl(f64),
    /// a decimal: digits and scale; `Big` if the digits need more than 64 bits. See `num`, `as_num`
    Num(i64, u8), Big(Rc<Dec>),
    /// text, inside the value if it is short. See `str`, `as_str`
    Short(Short), Long(Rc<String>),
    /// days since 1970-01-01
    Date(i32),
    /// microseconds since midnight
    Time(i64),
    /// microseconds since 1970-01-01 00:00:00
    Ts(i64),
    Iv(Rc<Interval>),
}
use Value::*;
impl Clone for Value {
    #[inline]
    fn clone(&self) -> Value {
        match self {
            Big(d) => Big(d.clone()),
            Long(s) => Long(s.clone()),
            Iv(i) => Iv(i.clone()),
            // SAFETY: the other kinds own nothing, so their bytes are all there is to copy
            _ => unsafe { std::ptr::read(self) },
        }
    }
}

/// Up to 14 bytes of text.
#[derive(Clone, Copy)]
pub struct Short { len: u8, buf: [u8; 14] }
impl Short {
    fn bytes(&self) -> &[u8] { &self.buf[..self.len as usize] }
    fn as_str(&self) -> &str {
        // SAFETY: the fields are private and only `Value::str` and `Value::concat` fill them, from whole `str`s
        unsafe { std::str::from_utf8_unchecked(self.bytes()) }
    }
}
impl fmt::Debug for Short { fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { self.as_str().fmt(f) } }

// rows are arrays of these, and results return in registers
const _: () = assert!(std::mem::size_of::<Value>() == 16 && std::mem::size_of::<Res<Value>>() == 16);

pub const DAY: i64 = 86_400_000_000;

pub fn days(y: i64, m: i64, d: i64) -> i64 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + d - 1;
    era * 146097 + yoe * 365 + yoe / 4 - yoe / 100 + doy - 719468
}
pub fn civil(z: i64) -> (i64, i64, i64) {
    let z = z + 719468;
    let era = z.div_euclid(146097);
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let (d, m) = (doy - (153 * mp + 2) / 5 + 1, if mp < 10 { mp + 3 } else { mp - 9 });
    (yoe + era * 400 + (m <= 2) as i64, m, d)
}
pub fn month_days(y: i64, m: i64) -> i64 { days(if m == 12 { y + 1 } else { y }, m % 12 + 1, 1) - days(y, m, 1) }

pub fn add_interval(ts: i64, i: Interval) -> i64 {
    let (d, t) = (ts.div_euclid(DAY), ts.rem_euclid(DAY));
    let mut d = d;
    if i.months != 0 {
        let (y, m, dd) = civil(d);
        let mm = y * 12 + m - 1 + i.months as i64;
        let (y, m) = (mm.div_euclid(12), mm.rem_euclid(12) + 1);
        d = days(y, m, dd.min(month_days(y, m)));
    }
    (d + i.days as i64) * DAY + t + i.us
}

fn parse_date(s: &str) -> Option<i64> {
    let mut p = s.splitn(3, '-');
    let (y, m, d) = (p.next()?, p.next()?, p.next()?);
    if y.len() < 4 || [y, m, d].iter().any(|x| x.is_empty() || !x.bytes().all(|c| c.is_ascii_digit())) { return None }
    let (y, m, d) = (y.parse().ok()?, m.parse().ok()?, d.parse().ok()?);
    ((1..=9999).contains(&y) && (1..=12).contains(&m) && d >= 1 && d <= month_days(y, m)).then(|| days(y, m, d))
}
fn parse_time(s: &str) -> Option<i64> {
    let mut p = s.split(':');
    let (h, m, sec) = (p.next()?, p.next()?, p.next().unwrap_or("0"));
    if p.next().is_some() || [h, m, sec].iter().any(|x| x.is_empty() || !x.starts_with(|c: char| c.is_ascii_digit())) { return None }
    let (h, m): (i64, i64) = (h.parse().ok()?, m.parse().ok()?);
    let us = Dec::parse(sec)?.round(6).ok()?.m as i64;
    (h <= 24 && m <= 59 && us < 61_000_000).then_some(((h * 60 + m) * 60) * 1_000_000 + us).filter(|t| *t <= DAY)
}
fn parse_ts(s: &str) -> Option<i64> {
    let (d, t) = s.split_once([' ', 'T']).unwrap_or((s, "00:00:00"));
    Some(parse_date(d)? * DAY + parse_time(t.trim())?)
}
/// Free-form (`1 day 02:03`), as PostgreSQL reads it.
pub fn parse_interval(s: &str) -> Option<Interval> {
    let mut iv = Interval { months: 0, days: 0, us: 0 };
    let w: Vec<&str> = s.split_whitespace().collect();
    let mut i = 0;
    if w.is_empty() { return None }
    let ago = w.last() == Some(&"ago");
    let w = if ago { &w[..w.len() - 1] } else { &w[..] };
    while i < w.len() {
        let x = w[i];
        if x.contains(':') {
            let (n, y) = match x.strip_prefix('-') { Some(y) => (-1, y), None => (1, x.trim_start_matches('+')) };
            iv.us += n * parse_time(y)?;
            i += 1;
            continue;
        }
        let split = x.find(|c: char| c.is_ascii_alphabetic());
        let (n, u) = match split { Some(k) => (&x[..k], &x[k..]), None => { i += 1; (x, *w.get(i).unwrap_or(&"s")) } };
        i += 1;
        let n: f64 = n.parse().ok()?;
        let one = match u.to_ascii_lowercase().trim_end_matches('s') {
            "year" | "y" | "yr" => Interval { months: 12, days: 0, us: 0 }, "mon" | "month" => Interval { months: 1, days: 0, us: 0 },
            "week" | "w" => Interval { months: 0, days: 7, us: 0 }, "day" | "d" => Interval { months: 0, days: 1, us: 0 },
            "hour" | "h" | "hr" => Interval { months: 0, days: 0, us: 3_600_000_000 }, "minute" | "min" | "m" => Interval { months: 0, days: 0, us: 60_000_000 },
            "" | "second" | "sec" => Interval { months: 0, days: 0, us: 1_000_000 },
            _ => return None,
        };
        iv = iv.add(one.scale(n));
    }
    Some(if ago { iv.neg() } else { iv })
}

fn time_text(t: i64) -> String {
    let (s, us) = (t / 1_000_000, t % 1_000_000);
    let mut o = format!("{:02}:{:02}:{:02}", s / 3600, s / 60 % 60, s % 60);
    if us != 0 { o += format!(".{us:06}").trim_end_matches('0') }
    o
}
fn date_text(d: i64) -> String { let (y, m, d) = civil(d); format!("{y:04}-{m:02}-{d:02}") }

pub fn float_text(f: f64, single: bool) -> String {
    if f.is_nan() { return "NaN".into() }
    if f.is_infinite() { return if f > 0.0 { "Infinity" } else { "-Infinity" }.into() }
    if f == 0.0 { return if f.is_sign_negative() { "-0" } else { "0" }.into() }
    let e = if single { format!("{:e}", f as f32) } else { format!("{f:e}") };
    let x: i32 = e[e.find('e').unwrap() + 1..].parse().unwrap();
    if (-4..if single { 6 } else { 15 }).contains(&x) { return if single { format!("{}", f as f32) } else { format!("{f}") } }
    format!("{}e{}{:02}", &e[..e.find('e').unwrap()], if x < 0 { '-' } else { '+' }, x.abs())
}

impl Value {
    pub fn str(s: impl AsRef<str>) -> Value {
        let s = s.as_ref();
        if s.len() > 14 { return Long(Rc::new(s.to_string())) }
        let mut buf = [0; 14];
        buf[..s.len()].copy_from_slice(s.as_bytes());
        Short(self::Short { len: s.len() as u8, buf })
    }
    /// Two texts joined, without building the whole elsewhere first.
    pub fn concat(a: &str, b: &str) -> Value {
        let n = a.len() + b.len();
        if n > 14 { let mut s = String::with_capacity(n); s.push_str(a); s.push_str(b); return Long(Rc::new(s)) }
        let mut buf = [0; 14];
        buf[..a.len()].copy_from_slice(a.as_bytes());
        buf[a.len()..n].copy_from_slice(b.as_bytes());
        Short(self::Short { len: n as u8, buf })
    }
    pub fn as_str(&self) -> Option<&str> { match self { Short(s) => Some(s.as_str()), Long(s) => Some(s), _ => None } }
    fn bytes(&self) -> &[u8] { match self { Short(s) => s.bytes(), Long(s) => s.as_bytes(), _ => &[] } }
    pub fn num(d: Dec) -> Value { match i64::try_from(d.m) { Ok(m) if d.s < 256 => Num(m, d.s as u8), _ => Big(Rc::new(d)) } }
    pub fn as_num(&self) -> Option<Dec> { match self { Num(m, s) => Some(Dec { m: *m as i128, s: *s as u32 }), Big(d) => Some(**d), _ => None } }
    pub fn iv(i: Interval) -> Value { Iv(Rc::new(i)) }
    pub fn is_text(&self) -> bool { matches!(self, Short(_) | Long(_)) }
    pub fn is_null(&self) -> bool { matches!(self, Null) }
    pub fn text(&self) -> &str { self.as_str().unwrap_or("") }
    pub fn int(&self) -> i64 { match self { Int(i) => *i, _ => 0 } }
    /// Three-valued: `None` is unknown.
    pub fn truth(&self) -> Option<bool> { match self { Bool(b) => Some(*b), _ => None } }
    pub fn f64(&self) -> f64 { match self { Int(i) => *i as f64, Dbl(f) => *f, v => v.as_num().map_or(f64::NAN, Dec::f64) } }
    pub fn dec(&self) -> Dec { match self { Int(i) => Dec::int(*i), v => v.as_num().unwrap_or(Dec::int(0)) } }

    /// Order between non-null values of the same type.
    #[inline]
    pub fn cmp(&self, o: &Value) -> Ordering { if let (Int(a), Int(b)) = (self, o) { a.cmp(b) } else { self.compare(o) } }
    fn compare(&self, o: &Value) -> Ordering {
        match (self, o) {
            (Bool(a), Bool(b)) => a.cmp(b),
            (Int(a), Int(b)) | (Time(a), Time(b)) | (Ts(a), Ts(b)) => a.cmp(b),
            (Date(a), Date(b)) => a.cmp(b),
            (Short(_) | Long(_), Short(_) | Long(_)) => self.bytes().cmp(o.bytes()),
            (Num(a, s), Num(b, t)) if s == t => a.cmp(b),
            (Iv(a), Iv(b)) => a.span().cmp(&b.span()),
            // NaN equals itself and sorts last
            (Dbl(a), Dbl(b)) => a.partial_cmp(b).unwrap_or_else(|| a.is_nan().cmp(&b.is_nan())),
            _ => self.dec().cmp(o.dec()),
        }
    }
    pub fn show(&self, t: Type) -> String {
        match self {
            Null => String::new(),
            Bool(b) => if *b { "t" } else { "f" }.into(),
            Int(i) => i.to_string(),
            Num(..) | Big(_) => self.dec().to_string(),
            Dbl(f) => float_text(*f, t == Type::Real),
            Short(_) | Long(_) => self.text().to_string(),
            Date(d) => date_text(*d as i64),
            Time(t) => time_text(*t),
            Ts(t) => format!("{} {}", date_text(t.div_euclid(DAY)), time_text(t.rem_euclid(DAY))),
            Iv(i) => {
                let mut p = vec![];
                for (n, w) in [(i.months / 12, "year"), (i.months % 12, "mon"), (i.days, "day")] {
                    // PostgreSQL signs a positive part that follows a negative one
                    if n != 0 { p.push(format!("{}{n} {w}{}", if n > 0 && p.last().is_some_and(|x: &String| x.starts_with('-')) { "+" } else { "" }, if n == 1 { "" } else { "s" })) }
                }
                if i.us != 0 || p.is_empty() {
                    let neg_before = p.last().is_some_and(|x| x.starts_with('-'));
                    p.push(format!("{}{}", if i.us < 0 { "-" } else if neg_before { "+" } else { "" }, time_text(i.us.abs())));
                }
                p.join(" ")
            }
        }
    }
}

/// Hashable form for grouping, DISTINCT, joins and unique constraints; NULLs are equal here.
#[derive(Clone, Debug)]
pub struct Key(pub Vec<Value>);
impl PartialEq for Key {
    fn eq(&self, o: &Key) -> bool {
        self.0.iter().zip(&o.0).all(|(a, b)| match (a, b) { (Null, Null) => true, (Null, _) | (_, Null) => false, _ => a.cmp(b).is_eq() })
    }
}
impl Eq for Key {}
impl std::hash::Hash for Key {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        for v in &self.0 {
            match v {
                Null => h.write_u8(0),
                Bool(b) => h.write_u8(1 + *b as u8),
                Int(i) | Time(i) | Ts(i) => { h.write_i128(*i as i128); h.write_u32(0) }
                Num(..) | Big(_) => { let d = v.dec().normal(); h.write_i128(d.m); h.write_u32(d.s) }
                Dbl(f) => h.write_u64(if *f == 0.0 { 0 } else if f.is_nan() { 1 } else { f.to_bits() }),
                Short(_) | Long(_) => h.write(v.bytes()),
                Date(d) => h.write_i32(*d),
                Iv(i) => h.write_i128(i.span()),
            }
        }
    }
}

fn bad<T>(t: Type, s: &str) -> Res<T> { err("22P02", format!("invalid {t} value: '{s}'")) }
#[inline]
fn fit(i: i64, t: Type) -> Res<Value> {
    let ok = match t { Type::SmallInt => i16::try_from(i).is_ok(), Type::Int => i32::try_from(i).is_ok(), _ => true };
    if ok { Ok(Int(i)) } else { err("22003", format!("{t} out of range")) }
}
pub fn check_int(i: Option<i64>, t: Type) -> Res<Value> { i.map_or_else(|| err("22003", format!("{t} out of range")), |i| fit(i, t)) }

/// How strict a conversion is.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Cast { Implicit, Assignment, Explicit }

pub fn can_cast(from: Type, to: Type, how: Cast) -> bool {
    use Type::*;
    if from == Unknown || from == to || (from.is_text() && to.is_text()) { return true }
    if from.is_num() && to.is_num() { return how != Cast::Implicit || from.rank() <= to.rank() }
    if to.is_text() { return how != Cast::Implicit }
    if from.is_text() { return how == Cast::Explicit }
    match (from, to) {
        (Date, Timestamp) => true,
        (Timestamp, Date | Time) | (Time, Interval) => how != Cast::Implicit,
        (Bool, Int) | (Int, Bool) | (Interval, Time) => how == Cast::Explicit,
        _ => false,
    }
}

pub fn cast(v: Value, from: Type, to: Type, how: Cast) -> Res<Value> {
    use Type as T;
    if v.is_null() || (from == to && !matches!(to, T::Unknown)) { return Ok(v) }
    if to.is_text() {
        // text that only changes its limit, and already fits, stays as it is
        if let (Some(s), T::Text | T::Varchar(_)) = (v.as_str(), to) { if !matches!(from, T::Char(_)) && if let T::Varchar(n) = to { s.len() <= n as usize } else { true } { return Ok(v) } }
        let mut s = match &v { Short(_) | Long(_) => v.text().to_string(), Bool(b) => b.to_string(), v => v.show(from) };
        if matches!(from, T::Char(_)) { s.truncate(s.trim_end_matches(' ').len()) }
        if let T::Varchar(n) | T::Char(n) = to {
            let len = s.chars().count();
            if len > n as usize {
                let cut: String = s.chars().take(n as usize).collect();
                // comparing with something longer is not an error, it just differs
                if how == Cast::Implicit { return Ok(Value::str(s)) }
                if how != Cast::Explicit && !s[cut.len()..].trim_end_matches(' ').is_empty() { return err("22001", format!("value too long for {to}")) }
                s = cut;
            } else if matches!(to, T::Char(_)) { s.extend(std::iter::repeat(' ').take(n as usize - len)) }
        }
        return Ok(Value::str(s));
    }
    Ok(match (&v, to) {
        (_, T::Unknown) => v,
        (Short(_) | Long(_), _) => {
            let s = v.text();
            let t = s.trim();
            match to {
                T::Bool => match t.to_ascii_lowercase().as_str() {
                    "t" | "tr" | "tru" | "true" | "y" | "ye" | "yes" | "on" | "1" => Bool(true),
                    "f" | "fa" | "fal" | "fals" | "false" | "n" | "no" | "of" | "off" | "0" => Bool(false),
                    _ => return bad(to, s),
                },
                T::SmallInt | T::Int | T::BigInt => match t.parse::<i64>() { Ok(i) => fit(i, to)?, Err(_) => return bad(to, s) },
                T::Numeric(_) => match Dec::parse(t) { Some(d) => cast(Value::num(d), T::Numeric(None), to, how)?, None => return bad(to, s) },
                T::Real | T::Double => match t.parse::<f64>() { Ok(f) => cast(Dbl(f), T::Double, to, how)?, Err(_) => return bad(to, s) },
                T::Date => parse_ts(t).map_or_else(|| err("22007", format!("invalid DATE value: '{s}'")), |t| Ok(Date(t.div_euclid(DAY) as i32)))?,
                T::Time => parse_time(t).map_or_else(|| err("22007", format!("invalid TIME value: '{s}'")), |t| Ok(Time(t)))?,
                T::Timestamp => parse_ts(t).map_or_else(|| err("22007", format!("invalid TIMESTAMP value: '{s}'")), |t| Ok(Ts(t)))?,
                T::Interval => parse_interval(t).map_or_else(|| err("22007", format!("invalid INTERVAL value: '{s}'")), |t| Ok(Value::iv(t)))?,
                _ => return bad(to, s),
            }
        }
        (Int(i), T::SmallInt | T::Int | T::BigInt) => fit(*i, to)?,
        (Num(..) | Big(_), T::SmallInt | T::Int | T::BigInt) => check_int(i64::try_from(v.dec().round(0)?.m).ok(), to)?,
        (Dbl(f), T::SmallInt | T::Int | T::BigInt) => {
            let r = f.round_ties_even();
            if !(-9.3e18..9.3e18).contains(&r) { return err("22003", format!("{to} out of range")) }
            fit(r as i64, to)?
        }
        (Num(..) | Big(_), T::Numeric(None)) => v,
        (Int(_), T::Numeric(None)) => Value::num(v.dec()),
        (Int(_) | Num(..) | Big(_), T::Numeric(Some((p, s)))) => {
            let d = v.dec().round(s as i32)?;
            if d.m.unsigned_abs().to_string().len() as u32 > p && d.m != 0 { return err("22003", format!("numeric field overflow: {} does not fit {to}", v.show(from))) }
            Value::num(d)
        }
        (Dbl(f), T::Numeric(_)) => match Dec::from_f64(*f, if from == T::Real { 6 } else { 15 }) { Some(d) => cast(Value::num(d), T::Numeric(None), to, how)?, None => return too_big() },
        (Int(_) | Num(..) | Big(_) | Dbl(_), T::Double) => Dbl(v.f64()),
        (Int(_) | Num(..) | Big(_) | Dbl(_), T::Real) => Dbl(v.f64() as f32 as f64),
        (Bool(b), T::Int) => Int(*b as i64),
        (Int(i), T::Bool) => Bool(*i != 0),
        (Date(d), T::Timestamp) => Ts(*d as i64 * DAY),
        (Ts(t), T::Date) => Date(t.div_euclid(DAY) as i32),
        (Ts(t), T::Time) => Time(t.rem_euclid(DAY)),
        (Time(t), T::Interval) => Value::iv(Interval { months: 0, days: 0, us: *t }),
        (Iv(i), T::Time) => Time(i.us.rem_euclid(DAY)),
        _ => return err("42846", format!("cannot cast {from} to {to}")),
    })
}

impl From<i64> for Value { fn from(i: i64) -> Value { Value::Int(i) } }
impl From<i32> for Value { fn from(i: i32) -> Value { Value::Int(i as i64) } }
impl From<f64> for Value { fn from(f: f64) -> Value { Value::Dbl(f) } }
impl From<bool> for Value { fn from(b: bool) -> Value { Value::Bool(b) } }
impl From<&str> for Value { fn from(s: &str) -> Value { Value::str(s) } }
impl From<String> for Value { fn from(s: String) -> Value { Value::str(s) } }
impl<T: Into<Value>> From<Option<T>> for Value { fn from(v: Option<T>) -> Value { v.map_or(Value::Null, Into::into) } }
