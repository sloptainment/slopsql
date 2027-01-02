//! SQLite's date and time functions.
use super::value::*;
use crate::sqlite::Cell;
use crate::engine::value::{civil, days};

const DAY: i64 = 86_400_000;
/// Milliseconds from the start of the Julian calendar to 1970.
const EPOCH: i64 = 210_866_760_000_000;
/// A moment in milliseconds since the start of the Julian calendar.
#[derive(Clone, Copy)]
struct When { ms: i64, sub: bool, /** days by which a month that is too short was overrun */ over: i64, /** just read, when a day past the end of its month still counts as that */ new: bool, /** a bare number, until a modifier says what it counts */ raw: Option<f64> }

fn digits(s: &str, n: usize) -> Option<(i64, &str)> { let d = s.get(..n)?; if d.bytes().all(|c| c.is_ascii_digit()) { Some((d.parse().ok()?, &s[n..])) } else { None } }
fn clock(s: &str) -> Option<(i64, i64)> {
    let (h, s) = digits(s, 2)?;
    let (m, s) = digits(s.strip_prefix(':')?, 2)?;
    let mut ms = (h * 60 + m) * 60_000;
    let mut s = s;
    if let Some(r) = s.strip_prefix(':') {
        let (x, r) = digits(r, 2)?;
        if x > 59 { return None }
        ms += x * 1000;
        s = r;
        if let Some(r) = s.strip_prefix('.') { let n = r.bytes().take_while(u8::is_ascii_digit).count(); if n == 0 { return None } ms += (format!("0.{}", &r[..n]).parse::<f64>().ok()? * 1000.0 + 0.5).floor().min(999.0) as i64; s = &r[n..] }
    }
    if h > 24 || m > 59 { return None }
    let s = s.trim_start();
    let zone = if s.is_empty() || s.eq_ignore_ascii_case("z") { 0 } else { let neg = s.starts_with('-'); let (h, r) = digits(s.strip_prefix(['+', '-'])?, 2)?; let (m, r) = digits(r.strip_prefix(':')?, 2)?; if !r.trim().is_empty() || h > 14 || m > 59 { return None } (h * 60 + m) * if neg { -1 } else { 1 } };
    Some((ms, zone * 60_000))
}
fn from_days(d: i64, ms: i64) -> i64 { d * DAY + EPOCH + ms }
fn read(c: &Cell, now: i64) -> Option<When> {
    let n = |f: f64| When { over: 0, new: false, ms: (f * DAY as f64 + 0.5) as i64, sub: false, raw: Some(f) };
    let t = match c { Null => return None, Int(i) => return Some(n(*i as f64)), Real(f) => return Some(n(*f)), c => string(c) };
    let s = t.trim_end();
    let at = |ms| Some(When { over: 0, new: false, ms, sub: false, raw: None });
    if s.eq_ignore_ascii_case("now") { return at(now) }
    if let Some((ms, z)) = clock(s) { return at(from_days(days(2000, 1, 1), ms - z)) }
    let (neg, b) = match s.strip_prefix('-') { Some(b) => (-1, b), None => (1, s) };
    if let Some((y, m, d, r)) = (|| { let (y, r) = digits(b, 4)?; let (m, r) = digits(r.strip_prefix('-')?, 2)?; let (d, r) = digits(r.strip_prefix('-')?, 2)?; Some((y * neg, m, d, r)) })() {
        if !(1..=12).contains(&m) || !(1..=31).contains(&d) { return None }
        let r = r.trim_start_matches([' ', 'T', 't']);
        let (ms, z) = if r.is_empty() { (0, 0) } else { clock(r)? };
        let long = days(y + m / 12, m % 12 + 1, 1) - days(y, m, 1);
        return at(from_days(days(y, m, 1) + d - 1, ms - z)).map(|w| When { over: (d - long).max(0), new: true, ..w });
    }
    match read_number(s.as_bytes()) { (f, true) => Some(n(to_real(&f))), _ => None }
}
fn shift(w: &mut When, m: &str, first: bool) -> Option<()> {
    let m = m.trim().to_ascii_lowercase();
    let split = |ms: i64| { let d = (ms - EPOCH).div_euclid(DAY); (d, (ms - EPOCH).rem_euclid(DAY)) };
    if w.raw.is_some() {
        let f = w.raw.expect("checked");
        match &m[..] {
            "unixepoch" if first => { if !(-210866760000.0..253402300800.0).contains(&f) { return None } w.ms = (f * 1000.0).round() as i64 + EPOCH; w.raw = None; return Some(()) }
            "auto" if first => { if !(-210866760000.0..253402300800.0).contains(&f) { return None } if !(0.0..5373484.5).contains(&f) { w.ms = (f * 1000.0).round() as i64 + EPOCH } w.raw = None; return Some(()) }
            _ if !(0.0..5373484.5).contains(&f) => return None,
            "julianday" if first => { w.raw = None; return Some(()) }
            _ => w.raw = None,
        }
    }
    match &m[..] {
        "subsec" | "subsecond" => { w.sub = true; return Some(()) }
        "localtime" => { w.ms += offset(w.ms)?; return Some(()) }
        // the moment whose local time this is
        "utc" => { let t = w.ms; let (mut g, mut e, mut n) = (t, 0, 0); loop { g -= e; e = g + offset(g)? - t; n += 1; if e == 0 || n > 3 { break } } w.ms = g; return Some(()) }
        "start of day" => { w.ms = from_days(split(w.ms).0, 0); return Some(()) }
        "start of month" => { let (y, mo, _) = civil(split(w.ms).0); w.ms = from_days(days(y, mo, 1), 0); return Some(()) }
        "start of year" => { let (y, ..) = civil(split(w.ms).0); w.ms = from_days(days(y, 1, 1), 0); return Some(()) }
        "ceiling" => { w.over = 0; return Some(()) }
        "floor" => { w.ms -= w.over * DAY; w.over = 0; return Some(()) }
        "unixepoch" | "auto" | "julianday" => return None,
        _ => {}
    }
    if let Some(n) = m.strip_prefix("weekday ") {
        let n: f64 = n.trim().parse().ok()?;
        if !(0.0..7.0).contains(&n) || n.fract() != 0.0 { return None }
        let (d, ms) = split(w.ms);
        w.ms = from_days(d + (n as i64 - (d + 4)).rem_euclid(7), ms);
        return Some(());
    }
    let neg = m.starts_with('-');
    let b = m.strip_prefix(['+', '-']).unwrap_or(&m);
    // +YYYY-MM-DD HH:MM:SS
    if b.len() < m.len() && b.len() >= 10 && b.as_bytes()[4] == b'-' {
        let (y, r) = digits(b, 4)?;
        let (mo, r) = digits(r.strip_prefix('-')?, 2)?;
        let (d, r) = digits(r.strip_prefix('-')?, 2)?;
        if mo > 11 || d > 30 { return None }
        let t = if r.trim().is_empty() { 0 } else { clock(r.trim())?.0 };
        let k = if neg { -1 } else { 1 };
        add_months(w, k * (y * 12 + mo));
        w.ms += k * (d * DAY + t);
        return Some(());
    }
    if let Some((ms, _)) = clock(b) { w.ms += if neg { -ms } else { ms }; return Some(()) }
    let (x, u) = m.split_once(' ')?;
    let (f, ok) = read_number(x.as_bytes());
    if !ok { return None }
    let f = to_real(&f);
    let u = u.trim();
    let u = u.strip_suffix('s').unwrap_or(u);
    // more than all the time there is
    let most = match u { "day" => 5373485.0, "hour" => 1.2897e8, "minute" => 7.7379e9, "second" => 4.6427e11, "month" => 176546.0, "year" => 14713.0, _ => return None };
    if f.abs() >= most { return None }
    let ms = match u { "day" => DAY as f64, "hour" => 3_600_000.0, "minute" => 60_000.0, "second" => 1000.0,
        "month" => { add_months(w, f as i64); f.fract() * 30.0 * DAY as f64 / f.abs().max(1e-300) * 0.0 + f.fract() * 30.0 * DAY as f64 }
        "year" => { add_months(w, f as i64 * 12); f.fract() * 365.0 * DAY as f64 } _ => return None };
    let d = if matches!(u, "month" | "year") { ms } else { f * ms };
    if d.abs() > 1e18 { return None }
    w.ms += (d + if d < 0.0 { -0.5 } else { 0.5 }) as i64;
    Some(())
}
/// How far local time is ahead of UTC at a moment, in milliseconds.
#[cfg(unix)]
fn offset(ms: i64) -> Option<i64> {
    #[repr(C)]
    struct Tm { part: [std::ffi::c_int; 9], off: std::ffi::c_long, zone: *const std::ffi::c_char }
    extern "C" { fn localtime_r(t: *const i64, tm: *mut Tm) -> *mut Tm; fn tzset(); }
    let t = (ms - EPOCH).div_euclid(1000);
    let mut tm = Tm { part: [0; 9], off: 0, zone: std::ptr::null() };
    // SAFETY: both pointers are to live values of the types that localtime_r has on 64-bit Unix.
    unsafe { tzset(); if localtime_r(&t, &mut tm).is_null() { return None } }
    Some(tm.off * 1000)
}
#[cfg(not(unix))]
fn offset(_: i64) -> Option<i64> { Some(0) }
fn add_months(w: &mut When, n: i64) {
    let d = (w.ms - EPOCH).div_euclid(DAY);
    let (y, m, dd) = if w.new { let (y, m, dd) = civil(d - w.over); (y, m, dd + w.over) } else { civil(d) };
    w.new = false;
    let t = y * 12 + m - 1 + n;
    // the 31st of a short month runs over into the next
    w.over = (dd - (days(t.div_euclid(12), t.rem_euclid(12) + 1, 1) - days((t + 1).div_euclid(12), (t + 1).rem_euclid(12) + 1, 1)).abs()).max(0);
    w.ms = from_days(days(t.div_euclid(12), t.rem_euclid(12) + 1, 1) + dd - 1, (w.ms - EPOCH).rem_euclid(DAY));
}
fn moment(a: &[Cell], now: i64) -> Option<When> {
    let Some(c) = a.first() else { return Some(When { over: 0, new: false, ms: now, sub: false, raw: None }) };
    let mut w = read(c, now)?;
    let mut first = true;
    for m in &a[1..] { if matches!(m, Null) { return None } let s = string(m); shift(&mut w, &s, first)?; w.new = false; if !matches!(s.trim().to_ascii_lowercase().as_str(), "subsec" | "subsecond") { first = false } }
    // years 0 to 9999, as SQLite has them
    (0..=464_269_060_799_999).contains(&w.ms).then_some(w)
}
fn show(w: &When, f: &str) -> Option<String> {
    let (d, ms) = ((w.ms - EPOCH).div_euclid(DAY), (w.ms - EPOCH).rem_euclid(DAY));
    let (y, m, dd) = civil(d);
    let (h, mi, s) = (ms / 3_600_000, ms / 60_000 % 60, ms / 1000 % 60);
    let doy = d - days(y, 1, 1);
    let dow = (d + 4).rem_euclid(7);
    let iso = { let th = d - (d + 3).rem_euclid(7) + 3; let y = civil(th).0; (y, (th - days(y, 1, 1)) / 7 + 1) };
    let year = |y: i64| if y < 0 { format!("-{:04}", -y) } else { format!("{y:04}") };
    let h12 = if h % 12 == 0 { 12 } else { h % 12 };
    let (mut o, mut c) = (String::new(), f.chars());
    while let Some(x) = c.next() {
        if x != '%' { o.push(x); continue }
        o += &match c.next()? {
            'd' => format!("{dd:02}"), 'e' => format!("{dd:2}"), 'f' => format!("{s:02}.{:03}", ms % 1000), 'F' => format!("{}-{m:02}-{dd:02}", year(y)),
            'G' => year(iso.0), 'g' => format!("{:02}", iso.0.rem_euclid(100)), 'V' => format!("{:02}", iso.1),
            'H' => format!("{h:02}"), 'k' => format!("{h:2}"), 'I' => format!("{h12:02}"), 'l' => format!("{h12:2}"),
            'j' => format!("{:03}", doy + 1), 'J' => printf("%.16g", &[Real(w.ms as f64 / DAY as f64)]),
            'm' => format!("{m:02}"), 'M' => format!("{mi:02}"), 'p' => if h < 12 { "AM" } else { "PM" }.into(), 'P' => if h < 12 { "am" } else { "pm" }.into(),
            'R' => format!("{h:02}:{mi:02}"), 's' => if w.sub { format!("{:.3}", (w.ms - EPOCH) as f64 / 1000.0) } else { (w.ms - EPOCH).div_euclid(1000).to_string() }, 'S' => format!("{s:02}"), 'T' => format!("{h:02}:{mi:02}:{s:02}"),
            'U' => format!("{:02}", (doy + 7 - dow) / 7), 'W' => format!("{:02}", (doy + 7 - (dow + 6) % 7) / 7), 'u' => if dow == 0 { 7 } else { dow }.to_string(), 'w' => dow.to_string(), 'Y' => year(y), '%' => "%".into(),
            _ => return None,
        };
    }
    Some(o)
}
pub fn call(name: &str, a: &[Cell], now: i64) -> Option<Cell> {
    let now = now + EPOCH;
    let form = |f: &str, sub: &str| { let w = moment(a, now)?; show(&w, if w.sub { sub } else { f }).map(text) };
    Some(match name {
        "date" | "current_date" => form("%F", "%F"),
        "time" | "current_time" => form("%T", "%H:%M:%f"),
        "datetime" | "current_timestamp" => form("%F %T", "%F %H:%M:%f"),
        "julianday" => moment(a, now).map(|w| Real(w.ms as f64 / DAY as f64)),
        "unixepoch" => moment(a, now).map(|w| if w.sub { Real((w.ms - EPOCH) as f64 / 1000.0) } else { Int((w.ms - EPOCH).div_euclid(1000)) }),
        "strftime" => match a.first() { None | Some(Null) => None, Some(f) => moment(&a[1..], now).and_then(|w| show(&w, &string(f))).map(text) },
        "timediff" => (|| {
            let (x, y) = (moment(&a[..1], now)?.ms, moment(&a[1..2], now)?.ms);
            let (sign, hi, lo) = if x >= y { ('+', x, y) } else { ('-', y, x) };
            // whole months first, counting from the earlier moment forwards or the later one back
            let part = |t: i64| civil((t - EPOCH).div_euclid(DAY));
            let (a, b) = (part(hi), part(lo));
            let mut n = (a.0 - b.0) * 12 + a.1 - b.1;
            let step = |n: i64| { let mut w = When { over: 0, new: false, ms: if sign == '+' { lo } else { hi }, sub: false, raw: None }; add_months(&mut w, if sign == '+' { n } else { -n }); w.ms };
            while n > 0 && if sign == '+' { step(n) > hi } else { step(n) < lo } { n -= 1 }
            let r = (if sign == '+' { hi - step(n) } else { step(n) - lo }).max(0);
            Some(text(format!("{sign}{:04}-{:02}-{:02} {:02}:{:02}:{:02}.{:03}", n / 12, n % 12, r / DAY, r / 3_600_000 % 24, r / 60_000 % 60, r / 1000 % 60, r % 1000)))
        })(),
        _ => return None,
    }.unwrap_or(Null))
}
