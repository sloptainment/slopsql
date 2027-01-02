//! Mutation testing: how many mistakes in slopsql's storage and SQLite engine do its checks notice?
//!
//!   cargo run --release -- [mutants] [seed] [dir]
//!
//! Works on a copy of the repository in `dir`. One build holds all mutants: each place reads a
//! number from the environment and takes the wrong path if it is its own. Then the checks run
//! once per mutant, picked at random among those that the checks reach, and a mutant is noticed if anything they
//! print changes, or they crash or hang.
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use syn::spanned::Spanned;
use syn::visit::{self, Visit};

struct Mutant { file: String, line: usize, a: usize, b: usize, new: String, what: String }
struct Finder<'s> { file: String, src: &'s str, lines: Vec<usize>, out: Vec<Mutant>, fixed: usize }
impl Finder<'_> {
    fn at(&self, p: proc_macro2::LineColumn) -> usize { let l = self.lines[p.line - 1]; l + self.src[l..].char_indices().nth(p.column).map_or(self.src.len() - l, |c| c.0) }
    fn range(&self, s: proc_macro2::Span) -> (usize, usize) { (self.at(s.start()), self.at(s.end())) }
    fn text(&self, s: proc_macro2::Span) -> &str { let (a, b) = self.range(s); &self.src[a..b] }
    fn add(&mut self, s: proc_macro2::Span, new: String, what: String) { if self.fixed > 0 { return } let (a, b) = self.range(s); if a < b { self.out.push(Mutant { file: self.file.clone(), line: s.start().line, a, b, new, what }) } }
}
fn skipped(a: &[syn::Attribute]) -> bool { a.iter().any(|a| a.path().is_ident("test") || a.path().is_ident("cfg") && quote::quote!(#a).to_string().contains("test")) }
impl<'a> Visit<'a> for Finder<'_> {
    fn visit_item_const(&mut self, _: &'a syn::ItemConst) {}
    fn visit_item_static(&mut self, _: &'a syn::ItemStatic) {}
    fn visit_impl_item_const(&mut self, _: &'a syn::ImplItemConst) {}
    fn visit_item_enum(&mut self, _: &'a syn::ItemEnum) {}
    fn visit_item_macro(&mut self, _: &'a syn::ItemMacro) {}
    fn visit_pat(&mut self, _: &'a syn::Pat) {}
    fn visit_type(&mut self, _: &'a syn::Type) {}
    fn visit_generic_argument(&mut self, _: &'a syn::GenericArgument) {}
    fn visit_expr_repeat(&mut self, e: &'a syn::ExprRepeat) { self.visit_expr(&e.expr) }
    fn visit_expr_const(&mut self, _: &'a syn::ExprConst) {}
    fn visit_item_mod(&mut self, m: &'a syn::ItemMod) { if !skipped(&m.attrs) { visit::visit_item_mod(self, m) } }
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) { if f.sig.constness.is_none() && !skipped(&f.attrs) { visit::visit_item_fn(self, f) } }
    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) { if f.sig.constness.is_none() { visit::visit_impl_item_fn(self, f) } }
    fn visit_expr(&mut self, e: &'a syn::Expr) {
        match e {
            syn::Expr::Binary(b) => {
                use syn::BinOp::*;
                let to = match b.op { Eq(_) => "!=", Ne(_) => "==", Lt(_) => "<=", Le(_) => "<", Gt(_) => ">=", Ge(_) => ">", And(_) => "||", Or(_) => "&&", Add(_) => "-", Sub(_) => "+", Mul(_) => "+", Div(_) => "*", Rem(_) => "/", BitAnd(_) => "|", BitOr(_) => "&", Shl(_) => ">>", Shr(_) => "<<", AddAssign(_) => "-=", SubAssign(_) => "+=", _ => "" };
                // `let` in a condition has to stay where it is
                let has_let = { struct L(bool); impl<'b> Visit<'b> for L { fn visit_expr_let(&mut self, _: &'b syn::ExprLet) { self.0 = true } } let mut l = L(false); l.visit_expr(e); l.0 };
                if !to.is_empty() && !has_let {
                    let (l, r) = (self.text(b.left.span()).to_string(), self.text(b.right.span()).to_string());
                    let op = self.text(b.op.span()).to_string();
                    self.add(e.span(), format!("{l} {to} {r}"), format!("{op} to {to}"));
                }
            }
            syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Not(_)) => { let t = self.text(u.expr.span()).to_string(); self.add(e.span(), t, "! dropped".into()) }
            syn::Expr::Lit(l) => match &l.lit {
                syn::Lit::Int(i) => { if let Ok(n) = i.base10_parse::<u64>() { if n < 1 << 31 { let s = i.suffix(); self.add(e.span(), format!("{}{s}", n + 1), format!("{n} to {}", n + 1)) } } }
                syn::Lit::Bool(b) => self.add(e.span(), (!b.value).to_string(), format!("{} to {}", b.value, !b.value)),
                _ => {}
            },
            // ranges and indexes are about as likely to be off by one
            syn::Expr::Range(_) => {}
            syn::Expr::Macro(_) => return,
            _ => {}
        }
        visit::visit_expr(self, e)
    }
    fn visit_stmt(&mut self, s: &'a syn::Stmt) {
        if let syn::Stmt::Expr(e, Some(_)) = s {
            let call = match e { syn::Expr::MethodCall(_) | syn::Expr::Assign(_) => true, syn::Expr::Try(t) => matches!(&*t.expr, syn::Expr::MethodCall(_) | syn::Expr::Call(_)), syn::Expr::Binary(b) => matches!(b.op, syn::BinOp::AddAssign(_) | syn::BinOp::SubAssign(_) | syn::BinOp::BitOrAssign(_)), _ => false };
            if call { self.add(e.span(), "()".into(), "left out".into()) }
        }
        visit::visit_stmt(self, s)
    }
}
/// The source with all mutants in it, those inside others too.
fn weave(src: &str, m: &[(usize, &Mutant)], a: usize, b: usize) -> String {
    let (mut o, mut at, mut i) = (String::new(), a, 0);
    while i < m.len() {
        let (id, x) = m[i];
        let mut j = i + 1;
        while j < m.len() && m[j].1.a < x.b { j += 1 }
        o += &src[at..x.a];
        let inner = weave(src, &m[i + 1..j], x.a, x.b);
        o += &if x.what == "left out" { format!("if crate::mutant::on({id}) {{ }} else {{ {inner}; }}") } else { format!("(if crate::mutant::on({id}) {{ {} }} else {{ {inner} }})", x.new) };
        at = x.b;
        i = j;
    }
    o + &src[at..b]
}
const SWITCH: &str = "//! Which mutant is on, and which have been reached.
use std::sync::atomic::{AtomicU32, AtomicU8, Ordering::Relaxed};
static ON: AtomicU32 = AtomicU32::new(u32::MAX);
static SEEN: [AtomicU8; COUNT] = [const { AtomicU8::new(0) }; COUNT];
extern \"C\" { fn atexit(f: extern \"C\" fn()) -> i32; }
extern \"C\" fn tell() { if let Ok(p) = std::env::var(\"MUTANTS_SEEN\") { let b: Vec<u8> = SEEN.iter().map(|x| x.load(Relaxed)).collect(); let old = std::fs::read(&p).unwrap_or_default(); let b: Vec<u8> = b.iter().enumerate().map(|(i, x)| x | old.get(i).unwrap_or(&0)).collect(); let _ = std::fs::write(p, b); } }
#[cold]
fn first() -> u32 { let n = std::env::var(\"MUTANT\").ok().and_then(|x| x.parse().ok()).unwrap_or(u32::MAX - 1); ON.store(n, Relaxed); unsafe { atexit(tell); } n }
#[inline]
pub fn on(id: u32) -> bool { let mut n = ON.load(Relaxed); if n == u32::MAX { n = first() } if n == u32::MAX - 1 { SEEN[id as usize].store(1, Relaxed); return false } n == id }
";
fn sh(dir: &Path, cmd: &str) -> (bool, String) { let o = Command::new("sh").arg("-c").arg(cmd).current_dir(dir).output().unwrap(); (o.status.success(), String::from_utf8_lossy(&o.stdout).to_string() + &String::from_utf8_lossy(&o.stderr)) }

/// What the checks print with a mutant on, as far as it is the same every time.
fn check(dir: &Path, n: usize, id: Option<usize>, seen: Option<&Path>, scratch: &Path, limit: Duration) -> Result<String, String> {
    let base = dir.join("tools/interop/target/release");
    let cmds = [
        "same -q $S/*.sql", "interop 12 1", "shapes 40 3", "duel 25 1 file", "interop damage 60 1", "torture journals 40 1", "torture files 12 1", "torture faults 6 1", "duel 60 5", "shapes 120 9", "interop 50 7", "torture power 3 1", "interop share 20", "fuzz 120 2", "duel 150 11 file",
    ];
    let sql = dir.join("tools/interop/sql");
    let c = cmds[n].replace("$S", sql.to_str().unwrap());
    let _ = std::fs::remove_dir_all(scratch);
    std::fs::create_dir_all(scratch).unwrap();
    let out = scratch.join("out");
    let mut p = Command::new("sh");
    p.arg("-c").arg(format!("ulimit -v 4000000; exec {}/{c} > {} 2>&1", base.display(), out.display())).env("TMPDIR", scratch).env("TZ", "Europe/Berlin").env("DUEL_NOW", scratch.join("now")).env("MUTANT", id.map_or(String::new(), |i| i.to_string())).stdin(Stdio::null());
    if let Some(s) = seen { p.env("MUTANTS_SEEN", s); }
    let (mut k, t) = (p.spawn().unwrap(), Instant::now());
    let code = loop { if let Some(s) = k.try_wait().unwrap() { break s.code() } if t.elapsed() > limit { let _ = k.kill(); let _ = k.wait(); return Err("hangs".into()) } std::thread::sleep(Duration::from_millis(20)) };
    let text = String::from_utf8_lossy(&std::fs::read(&out).unwrap_or_default()).lines().filter(|l| !l.contains(" ms") && !l.starts_with("-- slow") && !l.contains(" slow")).collect::<Vec<_>>().join("\n");
    if !matches!(code, Some(0 | 1)) { return Err("crashes".into()) }
    Ok(format!("{code:?}\n{text}"))
}
const CHECKS: usize = 15;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let want: usize = a.get(1).and_then(|x| x.parse().ok()).unwrap_or(300);
    let seed: u64 = a.get(2).and_then(|x| x.parse().ok()).unwrap_or(1);
    let dir = PathBuf::from(a.get(3).cloned().unwrap_or("/tmp/mutants".into()));
    let root = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    std::fs::create_dir_all(dir.join("tools")).unwrap();
    let (ok, m) = sh(&root, &format!("rm -rf {0}/src {0}/tools/interop/src {0}/tools/interop/sql {0}/tools/interop/shim; mkdir -p {0}/tools/interop; cp -r src Cargo.toml {0}/; for x in build build.rs dialect pg iso iso.sha256 tests Cargo.lock; do cp -r $x {0}/ 2>/dev/null; done; cd tools/interop; cp -r src sql shim Cargo.toml Cargo.lock {0}/tools/interop/", dir.display()));
    if !ok { eprintln!("{m}") }
    // ---- find the places ----
    let mut all: Vec<Mutant> = vec![];
    let mut files: Vec<(String, String)> = vec![];
    for d in ["src/sqlite", "src/lite"] { for f in std::fs::read_dir(root.join(d)).unwrap() { let f = f.unwrap().path(); if f.extension().is_some_and(|e| e == "rs") { files.push((f.strip_prefix(&root).unwrap().to_str().unwrap().into(), std::fs::read_to_string(&f).unwrap())) } } }
    files.sort();
    for (name, src) in &files {
        let ast = syn::parse_file(src).unwrap();
        let lines = std::iter::once(0).chain(src.match_indices('\n').map(|m| m.0 + 1)).collect();
        let mut f = Finder { file: name.clone(), src, lines, out: vec![], fixed: 0 };
        f.visit_file(&ast);
        f.out.sort_by_key(|m| (m.a, std::cmp::Reverse(m.b)));
        all.extend(f.out);
    }
    println!("{} places", all.len());
    // ---- leave out what does not compile ----
    let mut out: HashSet<usize> = HashSet::new();
    let lib = std::fs::read_to_string(dir.join("src/lib.rs")).unwrap();
    std::fs::write(dir.join("src/lib.rs"), lib.clone() + "\npub mod mutant;\n").unwrap();
    std::fs::write(dir.join("src/mutant.rs"), SWITCH.replace("COUNT", &all.len().to_string())).unwrap();
    for turn in 0.. {
        for (name, src) in &files {
            let m: Vec<(usize, &Mutant)> = all.iter().enumerate().filter(|(i, m)| m.file == *name && !out.contains(i)).collect();
            // each on a line of its own, to find it again in the compiler's messages
            std::fs::write(dir.join(name), weave(src, &m, 0, src.len()).replace("(if crate::mutant::on(", "(\nif crate::mutant::on(").replace("if crate::mutant::on(", "\nif crate::mutant::on(")).unwrap();
        }
        let (ok, m) = sh(&dir.join("tools/interop"), "cargo build --release --message-format=json 2>/dev/null");
        if ok { println!("{} of them compile, after {turn} turns", all.len() - out.len()); break }
        let before = out.len();
        let mut text: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for l in m.lines().filter(|l| l.contains("\"level\":\"error\"")) {
            for part in l.split("\"file_name\":\"").skip(1) {
                let Some(name) = part.split('"').next() else { continue };
                let name = name.rsplit("/src/").next().map(|x| format!("src/{x}")).unwrap_or(name.into());
                let num = |k: &str| part.split(&format!("\"{k}\":")).nth(1).and_then(|x| x.split(|c: char| !c.is_ascii_digit()).next()).and_then(|x| x.parse::<usize>().ok());
                let (Some(s), Some(e)) = (num("line_start"), num("line_end")) else { continue };
                let Ok(src) = std::fs::read_to_string(dir.join(&name)) else { continue };
                let t = text.entry(name).or_insert_with(|| src.lines().map(String::from).collect());
                // the nearest switch at or above, and those inside
                let id = |l: &str| l.split("mutant::on(").nth(1).and_then(|x| x.split(')').next()).and_then(|x| x.parse::<usize>().ok());
                let mut hit = false;
                for k in (s - 1)..e.min(t.len()) { if let Some(i) = id(&t[k]) { hit |= out.insert(i) } }
                if !hit { for k in (0..s).rev() { if let Some(i) = id(&t[k]) { if out.insert(i) { break } } } }
            }
        }
        println!("turn {turn}: {} left out", out.len() - before);
        if out.len() == before || turn > 60 { let errs: Vec<&str> = m.lines().filter(|l| l.contains("\"level\":\"error\"")).take(2).collect(); eprintln!("cannot get it to compile: {}", errs.join("\n").chars().take(3000).collect::<String>()); std::process::exit(1) }
    }
    // ---- run the checks without any, twice ----
    let tmp = std::env::temp_dir().join(format!("mutate{}", std::process::id()));
    let seen = dir.join("seen");
    let _ = std::fs::remove_file(&seen);
    let mut base = vec![];
    let mut times = vec![];
    for n in 0..CHECKS {
        let t = Instant::now();
        let x = check(&dir, n, None, Some(&seen), &tmp.join("base"), Duration::from_secs(300)).expect("fine without mutants");
        times.push(t.elapsed());
        let y = check(&dir, n, None, None, &tmp.join("base"), Duration::from_secs(300)).expect("fine without mutants");
        let y = if x == y { Some(x) } else { println!("check {n} does not print the same twice, and is left out"); None };
        base.push(y);
    }
    println!("the checks take {:.1?}", times);
    let reached = std::fs::read(&seen).unwrap();
    let live: Vec<usize> = (0..all.len()).filter(|i| !out.contains(i)).collect();
    let (hit, never): (Vec<usize>, Vec<usize>) = live.iter().partition(|i| reached[**i] == 1);
    println!("{} of {} places are reached", hit.len(), live.len());
    std::fs::write(dir.join("never.txt"), never.iter().map(|i| { let m = &all[*i]; format!("{}:{} {}\n", m.file, m.line, m.what) }).collect::<String>()).unwrap();
    // ---- and with one at a time ----
    let mut rng = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    let mut pick = hit.clone();
    for i in (1..pick.len()).rev() { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; pick.swap(i, (rng >> 9) as usize % (i + 1)) }
    pick.truncate(want);
    // first some runs with no mutant on, side by side like the others: if any is noticed, the count means nothing
    let control = all.len()..all.len() + 24;
    let mut pick: Vec<usize> = control.clone().chain(pick).collect();
    pick.shrink_to_fit();
    let (pick, all, base, times, dir, tmp) = (Arc::new(Mutex::new(pick.into_iter())), Arc::new(all), Arc::new(base), Arc::new(times), Arc::new(dir), Arc::new(tmp));
    let found: Arc<Mutex<(usize, Vec<usize>, BTreeMap<String, usize>)>> = Arc::default();
    let jobs = std::thread::available_parallelism().map_or(2, |n| n.get());
    let work: Vec<_> = (0..jobs).map(|j| {
        let (pick, all, base, times, dir, tmp, found) = (pick.clone(), all.clone(), base.clone(), times.clone(), dir.clone(), tmp.clone(), found.clone());
        std::thread::spawn(move || loop {
            let Some(i) = pick.lock().unwrap().next() else { return };
            let mut by = None;
            for n in 0..CHECKS {
                let Some(b) = &base[n] else { continue };
                match check(&dir, n, Some(i), None, &tmp.join(format!("j{j}")), times[n] * 6 + Duration::from_secs(4)) { Ok(x) if x == *b => {} Ok(_) => { by = Some(format!("check {n}")); break } Err(e) => { by = Some(format!("check {n} {e}")); break } }
            }
            if i >= all.len() { if let Some(b) = by { println!("nothing was wrong, but {b} says so: the checks get in each other's way"); std::process::exit(1) } continue }
            let mut f = found.lock().unwrap();
            f.0 += 1;
            match by { Some(b) => *f.2.entry(b).or_default() += 1, None => { f.1.push(i); let m = &all[i]; println!("survives: {}:{} {} [{i}]", m.file, m.line, m.what) } }
            if f.0 % 50 == 0 { println!("{} done, {} noticed", f.0, f.0 - f.1.len()) }
        })
    }).collect();
    for w in work { let _ = w.join(); }
    let f = found.lock().unwrap();
    println!("{} mutants, {} noticed ({:.1}%), {} survive\n{:?}", f.0, f.0 - f.1.len(), 100.0 * (f.0 - f.1.len()) as f64 / f.0.max(1) as f64, f.1.len(), f.2);
    let by: BTreeSet<&str> = f.1.iter().map(|i| &all[*i].file[..]).collect();
    println!("in {by:?}");
    let _ = std::fs::remove_dir_all(&*tmp);
}
