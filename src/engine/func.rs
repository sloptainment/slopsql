//! Built-in scalar functions and aggregates.
use super::value::*;
use std::collections::HashSet;

pub fn is_agg(n: &str) -> bool {
    matches!(n, "COUNT" | "SUM" | "AVG" | "MIN" | "MAX" | "EVERY" | "ANY" | "SOME" | "BOOL_AND" | "BOOL_OR" | "ANY_VALUE" | "STRING_AGG" | "STDDEV" | "STDDEV_POP" | "STDDEV_SAMP"
        | "VARIANCE" | "VAR_POP" | "VAR_SAMP" | "COVAR_POP" | "COVAR_SAMP" | "CORR" | "REGR_SLOPE" | "REGR_INTERCEPT" | "REGR_COUNT" | "REGR_R2" | "REGR_AVGX" | "REGR_AVGY" | "REGR_SXX" | "REGR_SYY" | "REGR_SXY")
}

/// Name, parameter types and result type of a scalar function, or `None` if there is no such one.
pub fn resolve(name: &str, a: &[Type]) -> Option<(&'static str, Vec<Type>, Type)> {
    use Type::*;
    let n = a.len();
    let all = |t: Type| vec![t; n];
    let t0 = a.first().copied().unwrap_or(Unknown);
    let exact = if t0.is_float() { Double } else { Numeric(None) };
    let num0 = t0.is_num() || t0 == Unknown;
    Some(match (name, n) {
        ("UPPER", 1) => ("UPPER", all(Text), Text),
        ("LOWER", 1) => ("LOWER", all(Text), Text),
        ("INITCAP", 1) => ("INITCAP", all(Text), Text),
        ("REVERSE", 1) => ("REVERSE", all(Text), Text),
        ("LENGTH" | "CHAR_LENGTH" | "CHARACTER_LENGTH", 1) => ("LENGTH", all(Text), Int),
        ("OCTET_LENGTH", 1) => ("OCTET_LENGTH", all(Text), Int),
        ("ASCII", 1) => ("ASCII", all(Text), Int),
        ("CHR", 1) => ("CHR", all(Int), Text),
        ("SUBSTRING" | "SUBSTR", 2 | 3) => ("SUBSTRING", [vec![Text], vec![Int; n - 1]].concat(), Text),
        ("TRIM" | "BTRIM", 1 | 2) => ("BTRIM", all(Text), Text),
        ("LTRIM", 1 | 2) => ("LTRIM", all(Text), Text),
        ("RTRIM", 1 | 2) => ("RTRIM", all(Text), Text),
        ("LPAD", 2 | 3) => ("LPAD", [vec![Text, Int], vec![Text; n - 2]].concat(), Text),
        ("RPAD", 2 | 3) => ("RPAD", [vec![Text, Int], vec![Text; n - 2]].concat(), Text),
        ("POSITION", 2) => ("POSITION", all(Text), Int),
        ("STRPOS", 2) => ("STRPOS", all(Text), Int),
        ("OVERLAY", 3 | 4) => ("OVERLAY", [vec![Text, Text], vec![Int; n - 2]].concat(), Text),
        ("REPLACE", 3) => ("REPLACE", all(Text), Text),
        ("SPLIT_PART", 3) => ("SPLIT_PART", vec![Text, Text, Int], Text),
        ("REPEAT", 2) => ("REPEAT", vec![Text, Int], Text),
        ("LEFT", 2) => ("LEFT", vec![Text, Int], Text),
        ("RIGHT", 2) => ("RIGHT", vec![Text, Int], Text),
        ("STARTS_WITH", 2) => ("STARTS_WITH", all(Text), Bool),
        ("CONCAT", 1..) => ("CONCAT", all(Text), Text),
        ("CONCAT_WS", 2..) => ("CONCAT_WS", all(Text), Text),
        ("LIKE", 2 | 3) => ("LIKE", all(Text), Bool),
        ("ILIKE", 2 | 3) => ("ILIKE", all(Text), Bool),
        ("ABS", 1) if num0 => ("ABS", vec![if t0 == Unknown { Double } else { t0 }], if t0 == Unknown { Double } else { t0 }),
        ("SIGN", 1) if num0 => ("SIGN", vec![exact], exact),
        ("CEIL" | "CEILING", 1) if num0 => ("CEIL", vec![exact], exact),
        ("FLOOR", 1) if num0 => ("FLOOR", vec![exact], exact),
        ("ROUND", 1) if num0 => ("ROUND", vec![exact], exact),
        ("TRUNC", 1) if num0 => ("TRUNC", vec![exact], exact),
        ("ROUND", 2) if num0 => ("ROUND", vec![Numeric(None), Int], Numeric(None)),
        ("TRUNC", 2) if num0 => ("TRUNC", vec![Numeric(None), Int], Numeric(None)),
        ("SQRT", 1) => ("SQRT", all(Double), Double),
        ("EXP", 1) => ("EXP", all(Double), Double),
        ("LN", 1) => ("LN", all(Double), Double),
        ("LOG10" | "LOG", 1) => ("LOG10", all(Double), Double),
        ("LOG", 2) => ("LOG", all(Double), Double),
        ("POWER" | "POW", 2) => ("POWER", all(Double), Double),
        ("SIN", 1) => ("SIN", all(Double), Double),
        ("COS", 1) => ("COS", all(Double), Double),
        ("TAN", 1) => ("TAN", all(Double), Double),
        ("ASIN", 1) => ("ASIN", all(Double), Double),
        ("ACOS", 1) => ("ACOS", all(Double), Double),
        ("ATAN", 1) => ("ATAN", all(Double), Double),
        ("ATAN2", 2) => ("ATAN2", all(Double), Double),
        ("PI", 0) => ("PI", vec![], Double),
        ("WIDTH_BUCKET", 4) => ("WIDTH_BUCKET", vec![Double, Double, Double, Int], Int),
        ("EXTRACT" | "DATE_PART", 2) => ("EXTRACT", vec![Text, if a[1] == Unknown || a[1].is_text() { Timestamp } else { a[1] }], Numeric(None)),
        ("DATE_TRUNC", 2) => ("DATE_TRUNC", vec![Text, Timestamp], Timestamp),
        ("CURRENT_DATE", 0) => ("CURRENT_DATE", vec![], Date),
        ("CURRENT_TIMESTAMP" | "LOCALTIMESTAMP" | "NOW", 0) => ("NOW", vec![], Timestamp),
        ("LOCALTIME" | "CURRENT_TIME", 0) => ("LOCALTIME", vec![], Time),
        ("CURRENT_USER" | "SESSION_USER" | "USER", 0) => ("USER", vec![], Text),
        ("CURRENT_CATALOG" | "CURRENT_SCHEMA", 0) => ("CATALOG", vec![], Text),
        _ => return None,
    })
}

fn chars(s: &str) -> Vec<char> { s.chars().collect() }
fn from(c: &[char]) -> Value { Value::str(c.iter().collect::<String>()) }

/// `str::find` for short texts, where setting up its searcher costs more than the search.
fn find(s: &str, t: &str) -> Option<usize> {
    if s.len() > 200 { return s.find(t) }
    let (s, t) = (s.as_bytes(), t.as_bytes());
    let Some(first) = t.first() else { return Some(0) };
    (0..(s.len() + 1).saturating_sub(t.len())).find(|i| s[*i] == *first && s[*i..].iter().zip(t).all(|(a, b)| a == b))
}

/// A LIKE pattern, cut at its `%`s. `_` is `None`; a piece without one is also kept as text.
pub struct Pattern(Vec<(Vec<Option<char>>, Option<String>)>);
impl Pattern {
    pub fn new(p: &str, esc: Option<char>) -> Res<Pattern> {
        let mut pieces = vec![vec![]];
        let mut it = p.chars();
        while let Some(c) = it.next() {
            let t = match c {
                c if Some(c) == esc => match it.next() { Some(c) if c == '%' || c == '_' || Some(c) == esc => Some(c), _ => return err("22025", "invalid escape sequence in LIKE pattern") },
                '%' => { pieces.push(vec![]); continue }
                '_' => None,
                c => Some(c),
            };
            pieces.last_mut().unwrap().push(t);
        }
        Ok(Pattern(pieces.into_iter().map(|p| { let text = p.iter().copied().collect(); (p, text) }).collect()))
    }
    /// Where piece `i` ends if it matches at the start of `s`.
    fn here(&self, i: usize, s: &str) -> Option<usize> {
        let (p, text) = &self.0[i];
        if let Some(t) = text { return (t.is_empty() || s.starts_with(&t[..])).then_some(t.len()) }
        let mut it = s.chars();
        for c in p { let d = it.next()?; if c.is_some_and(|c| c != d) { return None } }
        Some(s.len() - it.as_str().len())
    }
    pub fn matches(&self, s: &str) -> bool {
        let last = self.0.len() - 1;
        let Some(mut at) = self.here(0, s) else { return false };
        if last == 0 { return at == s.len() }
        // the earliest place for each middle piece leaves the most room for the rest
        for i in 1..last {
            let rest = &s[at..];
            at += match &self.0[i].1 {
                Some(t) => match find(rest, t) { Some(j) => j + t.len(), None => return false },
                None => match rest.char_indices().find_map(|(j, _)| Some(j + self.here(i, &rest[j..])?)) { Some(j) => j, None => return false },
            };
        }
        let rest = &s[at..];
        match &self.0[last] {
            (_, Some(t)) => t.is_empty() || rest.ends_with(&t[..]),
            (p, None) => rest.char_indices().rev().nth(p.len() - 1).is_some_and(|(j, _)| self.here(last, &rest[j..]).is_some()),
        }
    }
}

fn float(f: f64) -> Res<Value> { if f.is_infinite() { err("22003", "value out of range: overflow") } else { Ok(Value::Dbl(f)) } }

/// Arguments have already been converted to the types `resolve` named.
pub fn call(name: &str, a: &[Value], ts: impl Fn(usize) -> Type, now: &dyn Fn() -> i64) -> Res<Value> {
    use Value::*;
    let s = |i: usize| a[i].text();
    match name {
        "CONCAT" => return Ok(Value::str(a.iter().map(Value::text).collect::<String>())),
        "CONCAT_WS" => return Ok(if a[0].is_null() { Null } else { Value::str(a[1..].iter().filter(|v| !v.is_null()).map(Value::text).collect::<Vec<_>>().join(s(0))) }),
        _ => {}
    }
    if a.iter().any(Value::is_null) { return Ok(Null) }
    let f = |i: usize| a[i].f64();
    Ok(match name {
        "UPPER" => Value::str(s(0).to_uppercase()),
        "LOWER" => Value::str(s(0).to_lowercase()),
        "INITCAP" => { let mut p = false; Value::str(s(0).chars().map(|c| { let r = if p { c.to_ascii_lowercase() } else { c.to_ascii_uppercase() }; p = c.is_alphanumeric(); r }).collect::<String>()) }
        "REVERSE" => Value::str(s(0).chars().rev().collect::<String>()),
        "LENGTH" => Int(s(0).chars().count() as i64),
        "OCTET_LENGTH" => Int(s(0).len() as i64),
        "ASCII" => Int(s(0).chars().next().map_or(0, |c| c as i64)),
        "CHR" => match u32::try_from(a[0].int()).ok().filter(|c| *c > 0).and_then(char::from_u32) { Some(c) => Value::str(c.to_string()), None => return err("22023", "invalid character code") },
        "SUBSTRING" => {
            let c = chars(s(0));
            let from_ = a[1].int();
            let to = if a.len() > 2 { if a[2].int() < 0 { return err("22011", "negative substring length not allowed") } from_ + a[2].int() } else { i64::MAX };
            let lo = (from_ - 1).clamp(0, c.len() as i64) as usize;
            let hi = (to.saturating_sub(1)).clamp(lo as i64, c.len() as i64) as usize;
            from(&c[lo..hi])
        }
        "BTRIM" | "LTRIM" | "RTRIM" => {
            let set = if a.len() > 1 { chars(s(1)) } else { vec![' '] };
            let mut t = s(0);
            if name != "RTRIM" { t = t.trim_start_matches(&set[..]) }
            if name != "LTRIM" { t = t.trim_end_matches(&set[..]) }
            Value::str(t)
        }
        "LPAD" | "RPAD" => {
            let (c, n, fill) = (chars(s(0)), a[1].int().max(0) as usize, if a.len() > 2 { chars(s(2)) } else { vec![' '] });
            if n > 100_000_000 { return err("54000", "requested length too large") }
            if c.len() >= n || fill.is_empty() { return Ok(from(&c[..n.min(c.len())])) }
            let pad: Vec<char> = fill.iter().copied().cycle().take(n - c.len()).collect();
            from(&if name == "LPAD" { [pad, c].concat() } else { [c, pad].concat() })
        }
        "POSITION" | "STRPOS" => { let (needle, hay) = if name == "POSITION" { (s(0), s(1)) } else { (s(1), s(0)) }; Int(hay.find(needle).map_or(0, |b| hay[..b].chars().count() as i64 + 1)) }
        "OVERLAY" => {
            let (c, r) = (chars(s(0)), chars(s(1)));
            let at = a[2].int();
            let n = if a.len() > 3 { a[3].int() } else { r.len() as i64 };
            if at < 1 { return err("22011", "negative substring length not allowed") }
            let lo = (at as usize - 1).min(c.len());
            let hi = (at - 1 + n).clamp(0, c.len() as i64) as usize;
            from(&[&c[..lo], &r, &c[hi..]].concat())
        }
        "REPLACE" => if s(1).is_empty() { a[0].clone() } else { Value::str(s(0).replace(s(1), s(2))) },
        "SPLIT_PART" => {
            let n = a[2].int();
            if n == 0 { return err("22023", "field position must not be zero") }
            let p: Vec<&str> = if s(1).is_empty() { vec![s(0)] } else { s(0).split(s(1)).collect() };
            let i = if n > 0 { n - 1 } else { p.len() as i64 + n };
            Value::str(usize::try_from(i).ok().and_then(|i| p.get(i)).unwrap_or(&""))
        }
        "REPEAT" => { let n = a[1].int().max(0) as usize; if n * s(0).len() > 100_000_000 { return err("54000", "requested length too large") } Value::str(s(0).repeat(n)) }
        "LEFT" | "RIGHT" => {
            let (c, n) = (chars(s(0)), a[1].int());
            let l = c.len() as i64;
            let k = if n < 0 { (l + n).max(0) } else { n.min(l) } as usize;
            from(if name == "LEFT" { &c[..k] } else { &c[c.len() - k..] })
        }
        "STARTS_WITH" => Bool(s(0).starts_with(s(1))),
        "LIKE" | "ILIKE" => {
            let esc = if a.len() > 2 { let e = chars(s(2)); if e.len() > 1 { return err("22019", "invalid escape character") } e.first().copied() } else { None };
            let low = |i: usize| if name == "ILIKE" { s(i).to_lowercase().into() } else { std::borrow::Cow::Borrowed(s(i)) };
            Bool(Pattern::new(&low(1), esc)?.matches(&low(0)))
        }
        "ABS" => match &a[0] { Int(i) => check_int(i.checked_abs(), ts(0))?, v => match v.as_num() { Some(d) => Value::num(Dec { m: d.m.abs(), s: d.s }), None => Dbl(v.f64().abs()) } },
        "SIGN" => { let v = &a[0]; match v.as_num() { Some(d) => Value::num(Dec::int(d.m.signum() as i64)), None => Dbl(if v.f64() == 0.0 { 0.0 } else { v.f64().signum() }) } }
        "CEIL" => { let v = &a[0]; match v.as_num() { Some(d) => Value::num(d.ceil()), None => Dbl(v.f64().ceil()) } }
        "FLOOR" => { let v = &a[0]; match v.as_num() { Some(d) => Value::num(d.floor()), None => Dbl(v.f64().floor()) } }
        "ROUND" => { let v = &a[0]; match v.as_num() { Some(d) => Value::num(d.round(if a.len() > 1 { a[1].int() as i32 } else { 0 })?), None => Dbl(v.f64().round_ties_even()) } }
        "TRUNC" => { let v = &a[0]; match v.as_num() { Some(d) => Value::num(d.trunc(if a.len() > 1 { a[1].int() as i32 } else { 0 })?), None => Dbl(v.f64().trunc()) } }
        "SQRT" => if f(0) < 0.0 { return err("2201F", "cannot take square root of a negative number") } else { Dbl(f(0).sqrt()) },
        "EXP" => float(f(0).exp())?,
        "LN" | "LOG10" => if f(0) <= 0.0 { return err("2201E", "cannot take logarithm of zero or a negative number") } else { Dbl(if name == "LN" { f(0).ln() } else { f(0).log10() }) },
        "LOG" => if f(1) <= 0.0 { return err("2201Z", "cannot take logarithm of zero or a negative number") } else if f(0) <= 0.0 || f(0) == 1.0 { return err("2201Z", "logarithm base must be positive and not 1") } else { Dbl(f(1).ln() / f(0).ln()) },
        "POWER" => power(f(0), f(1))?,
        "SIN" => Dbl(f(0).sin()), "COS" => Dbl(f(0).cos()), "TAN" => Dbl(f(0).tan()), "ATAN" => Dbl(f(0).atan()), "ATAN2" => Dbl(f(0).atan2(f(1))),
        "ASIN" | "ACOS" => if f(0).abs() > 1.0 { return err("2202M", format!("{name} needs a value from -1 to 1")) } else { Dbl(if name == "ASIN" { f(0).asin() } else { f(0).acos() }) },
        "PI" => Dbl(std::f64::consts::PI),
        "WIDTH_BUCKET" => {
            let (x, lo, hi, n) = (f(0), f(1), f(2), a[3].int());
            if n <= 0 || lo == hi { return err("2201G", "invalid WIDTH_BUCKET bounds or count") }
            let r = (x - lo) / (hi - lo);
            Int(if r < 0.0 { 0 } else if r >= 1.0 { n + 1 } else { (r * n as f64).floor() as i64 + 1 })
        }
        "EXTRACT" => extract(&s(0).to_uppercase(), &a[1], ts(1))?,
        "DATE_TRUNC" => {
            let Ts(t) = a[1] else { return Ok(Null) };
            let (d, us) = (t.div_euclid(DAY), t.rem_euclid(DAY));
            let (y, m, _) = civil(d);
            Ts(match s(0).to_lowercase().as_str() {
                "year" => days(y, 1, 1) * DAY, "quarter" => days(y, (m - 1) / 3 * 3 + 1, 1) * DAY, "month" => days(y, m, 1) * DAY,
                "week" => (d - (d + 3).rem_euclid(7)) * DAY, "day" => d * DAY,
                "hour" => t - us % 3_600_000_000, "minute" => t - us % 60_000_000, "second" => t - us % 1_000_000,
                u => return err("22023", format!("unknown unit '{u}'")),
            })
        }
        "CURRENT_DATE" => Date(now().div_euclid(DAY) as i32),
        "NOW" => Ts(now()),
        "LOCALTIME" => Time(now().rem_euclid(DAY)),
        "USER" => Value::str("slopsql"),
        "CATALOG" => Value::str("slopsql"),
        _ => return unsupported(name),
    })
}

pub fn power(a: f64, b: f64) -> Res<Value> {
    if a == 0.0 && b < 0.0 { return err("2201F", "zero raised to a negative power is undefined") }
    if a < 0.0 && b.fract() != 0.0 { return err("2201F", "a negative number raised to a non-integer power yields a complex result") }
    float(a.powf(b))
}

fn extract(field: &str, v: &Value, t: Type) -> Res<Value> {
    let (date, us, iv) = match v {
        Value::Date(d) => (Some(*d as i64), None, None),
        Value::Ts(t) => (Some(t.div_euclid(DAY)), Some(t.rem_euclid(DAY)), None),
        Value::Time(t) => (None, Some(*t), None),
        Value::Iv(i) => (None, Some(i.us), Some(**i)),
        _ => return err("42883", format!("cannot extract from {t}")),
    };
    let sec = |us: i64| Dec { m: (us % 60_000_000) as i128, s: 6 };
    let n = |i: i64| Ok(Value::num(Dec::int(i)));
    if let Some(i) = iv {
        return match field {
            "YEAR" => n(i.months as i64 / 12), "MONTH" => n(i.months as i64 % 12), "DAY" => n(i.days as i64),
            "HOUR" => n(i.us / 3_600_000_000), "MINUTE" => n(i.us / 60_000_000 % 60), "SECOND" => Ok(Value::num(sec(i.us))),
            _ => err("22023", format!("cannot extract {field} from INTERVAL")),
        };
    }
    match (field, date, us) {
        ("HOUR", _, Some(u)) => n(u / 3_600_000_000),
        ("MINUTE", _, Some(u)) => n(u / 60_000_000 % 60),
        ("SECOND", _, Some(u)) => Ok(Value::num(sec(u))),
        ("EPOCH", d, u) => Ok(Value::num(if u.is_some() { Dec { m: d.unwrap_or(0) as i128 * DAY as i128 + u.unwrap() as i128, s: 6 } } else { Dec::int(d.unwrap_or(0) * 86400) })),
        (_, Some(d), _) => {
            let (y, m, dd) = civil(d);
            let dow = (d + 4).rem_euclid(7);
            n(match field {
                "YEAR" => y, "MONTH" => m, "DAY" => dd, "QUARTER" => (m - 1) / 3 + 1, "DOW" => dow, "ISODOW" => (dow + 6) % 7 + 1, "DOY" => d - days(y, 1, 1) + 1,
                "WEEK" => { let th = d - (d + 3).rem_euclid(7) + 3; (th - days(civil(th).0, 1, 1)) / 7 + 1 }
                "ISOYEAR" => civil(d - (d + 3).rem_euclid(7) + 3).0,
                "CENTURY" => (y + 99) / 100, "DECADE" => y / 10,
                _ => return err("22023", format!("cannot extract {field} from {t}")),
            })
        }
        _ => err("22023", format!("cannot extract {field} from {t}")),
    }
}

// ---- aggregates ----

pub fn agg_type(name: &str, a: &[Type]) -> Option<(Vec<Type>, Type)> {
    use Type::*;
    let t = a.first().copied().unwrap_or(Unknown);
    Some(match (name, a.len()) {
        ("COUNT", 0 | 1) => (a.to_vec(), BigInt),
        ("SUM", 1) => (vec![t], match t { SmallInt | Int => BigInt, BigInt | Numeric(_) => Numeric(None), Real | Double | Interval => t, _ => return None }),
        ("AVG", 1) => (vec![t], match t { SmallInt | Int | BigInt | Numeric(_) => Numeric(None), Real | Double => Double, Interval => t, _ => return None }),
        ("MIN" | "MAX" | "ANY_VALUE", 1) => { let t = if t == Unknown { Text } else { t }; if t == Bool && name != "ANY_VALUE" { return None } (vec![t], t) }
        ("EVERY" | "BOOL_AND" | "ANY" | "SOME" | "BOOL_OR", 1) if matches!(t, Bool | Unknown) => (vec![Bool], Bool),
        ("STRING_AGG", 2) if a.iter().all(|t| t.is_text() || *t == Unknown) => (vec![Text; 2], Text),
        ("STDDEV" | "STDDEV_POP" | "STDDEV_SAMP" | "VARIANCE" | "VAR_POP" | "VAR_SAMP", 1) if t.is_num() => (vec![Double], Double),
        ("REGR_COUNT", 2) => (vec![Double; 2], BigInt),
        (n, 2) if is_agg(n) && n != "STRING_AGG" && a.iter().all(|t| t.is_num()) => (vec![Double; 2], Double),
        _ => return None,
    })
}

#[derive(Clone, Copy, PartialEq)]
enum Kind { Count, Sum, Avg, Min, Max, First, All, Some, Text, /** of one or two columns of numbers */ Stat }
/// What only a few aggregates need.
#[derive(Clone, Default)]
struct More { seen: Option<HashSet<Key>>, text: Option<String>, m: [f64; 6] }
/// An aggregate being computed.
#[derive(Clone)]
pub struct Acc { kind: Kind, big: bool, n: i64, v: Value, name: &'static str, more: Option<Box<More>> }

impl Acc {
    pub fn new(name: &'static str, distinct: bool, ty: Type) -> Acc {
        let kind = match name { "COUNT" => Kind::Count, "SUM" => Kind::Sum, "AVG" => Kind::Avg, "MIN" => Kind::Min, "MAX" => Kind::Max, "ANY_VALUE" => Kind::First, "EVERY" | "BOOL_AND" => Kind::All, "ANY" | "SOME" | "BOOL_OR" => Kind::Some, "STRING_AGG" => Kind::Text, _ => Kind::Stat };
        let more = (distinct || matches!(kind, Kind::Text | Kind::Stat)).then(|| Box::new(More { seen: distinct.then(HashSet::new), ..More::default() }));
        Acc { kind, big: ty == Type::BigInt, n: 0, v: Value::Null, name, more }
    }
    /// Adds one value; for aggregates of one argument.
    #[inline]
    pub fn one(&mut self, x: &Value) -> Res<()> {
        if x.is_null() { return Ok(()) }
        if self.more.is_some() { return self.add(std::slice::from_ref(x)) }
        self.n += 1;
        match (self.kind, &self.v, x) {
            (Kind::Count, ..) => {}
            (Kind::Sum, Value::Int(a), Value::Int(b)) => self.v = Value::Int(a.checked_add(*b).map_or_else(|| check_int(None, Type::BigInt).map(|v| v.int()), Ok)?),
            (Kind::Min, Value::Int(a), Value::Int(b)) => if b < a { self.v = Value::Int(*b) },
            (Kind::Max, Value::Int(a), Value::Int(b)) => if b > a { self.v = Value::Int(*b) },
            _ => self.fold(x)?,
        }
        Ok(())
    }
    pub fn add(&mut self, a: &[Value]) -> Res<()> {
        let skip = if self.kind == Kind::Text { a[0].is_null() } else { a.iter().any(Value::is_null) };
        if skip { return Ok(()) }
        if let Some(s) = self.more.as_mut().and_then(|m| m.seen.as_mut()) { if !s.insert(Key(a.to_vec())) { return Ok(()) } }
        self.n += 1;
        match self.kind {
            Kind::Count => {}
            Kind::Text => match &mut self.more.as_mut().unwrap().text { Some(t) => { t.push_str(a[1].text()); t.push_str(a[0].text()) } t => *t = Some(a[0].text().into()) },
            Kind::Stat => {
                // Welford: count, means and co-moments of (y, x)
                let (y, x) = (a[0].f64(), a.last().unwrap().f64());
                let n = self.n as f64;
                let m = &mut self.more.as_mut().unwrap().m;
                let (dy, dx) = (y - m[0], x - m[1]);
                m[0] += dy / n;
                m[1] += dx / n;
                m[2] += dy * (y - m[0]);
                m[3] += dx * (x - m[1]);
                m[4] += dx * (y - m[0]);
            }
            _ => self.fold(&a[0])?,
        }
        Ok(())
    }
    fn fold(&mut self, x: &Value) -> Res<()> {
        use Value::*;
        match self.kind {
            Kind::Sum | Kind::Avg => self.v = match (&self.v, x) {
                (Null, Int(_)) if !self.big => Value::num(x.dec()),
                (Null, x) => x.clone(),
                (Int(a), Int(b)) => check_int(a.checked_add(*b), Type::BigInt)?,
                (Dbl(a), Dbl(b)) => Dbl(a + b),
                (Iv(a), Iv(b)) => Value::iv(a.add(**b)),
                (a, b) => Value::num(a.dec().add(b.dec())?),
            },
            Kind::Min => if self.v.is_null() || x.cmp(&self.v).is_lt() { self.v = x.clone() },
            Kind::Max => if self.v.is_null() || x.cmp(&self.v).is_gt() { self.v = x.clone() },
            Kind::First => if self.v.is_null() { self.v = x.clone() },
            Kind::All => self.v = Bool(x.truth() == Some(true) && self.v.truth() != Some(false)),
            Kind::Some => self.v = Bool(x.truth() == Some(true) || self.v.truth() == Some(true)),
            Kind::Count | Kind::Text | Kind::Stat => {}
        }
        Ok(())
    }
    pub fn finish(&self) -> Res<Value> {
        use Value::*;
        let n = self.n as f64;
        let m = self.more.as_ref().map_or([0.0; 6], |m| m.m);
        let some = |ok: bool, f: f64| if ok { Dbl(f) } else { Null };
        Ok(match self.name {
            "COUNT" | "REGR_COUNT" => Int(self.n),
            "AVG" => match &self.v { Null => Null, Dbl(f) => Dbl(f / n), Iv(i) => Value::iv(i.scale(1.0 / n)), v => Value::num(v.dec().div(Dec::int(self.n))?) },
            "STRING_AGG" => self.more.as_ref().and_then(|m| m.text.as_ref()).map_or(Null, Value::str),
            "VAR_POP" => some(self.n > 0, m[2] / n),
            "STDDEV_POP" => some(self.n > 0, (m[2] / n).sqrt()),
            "VARIANCE" | "VAR_SAMP" => some(self.n > 1, m[2] / (n - 1.0)),
            "STDDEV" | "STDDEV_SAMP" => some(self.n > 1, (m[2] / (n - 1.0)).sqrt()),
            "COVAR_POP" => some(self.n > 0, m[4] / n),
            "COVAR_SAMP" => some(self.n > 1, m[4] / (n - 1.0)),
            "CORR" => some(m[2] != 0.0 && m[3] != 0.0, m[4] / (m[2] * m[3]).sqrt()),
            "REGR_SLOPE" => some(m[3] != 0.0, m[4] / m[3]),
            "REGR_INTERCEPT" => some(m[3] != 0.0, m[0] - m[1] * m[4] / m[3]),
            "REGR_R2" => if m[3] == 0.0 || self.n == 0 { Null } else if m[2] == 0.0 { Dbl(1.0) } else { Dbl(m[4] * m[4] / (m[2] * m[3])) },
            "REGR_AVGX" => some(self.n > 0, m[1]), "REGR_AVGY" => some(self.n > 0, m[0]),
            "REGR_SXX" => some(self.n > 0, m[3]), "REGR_SYY" => some(self.n > 0, m[2]), "REGR_SXY" => some(self.n > 0, m[4]),
            _ => self.v.clone(),
        })
    }
}
