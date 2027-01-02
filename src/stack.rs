//! Room for statements that go deep. They are found before anything recurses into them, and then
//! run on a thread of their own with a large stack, while the one that asked waits.
use std::cell::Cell;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};

thread_local! { static BIG: Cell<bool> = const { Cell::new(false) } }
/// Is this such a thread?
pub(crate) fn is_big() -> bool { BIG.get() }

struct Lent<T>(T);
// SAFETY: see `big`
unsafe impl<T> Send for Lent<T> {}
impl<T> Lent<T> { fn take(self) -> T { self.0 } }

/// Runs `f` with a stack of 256 MB, of which only what is used takes memory.
pub(crate) fn big<R>(f: impl FnOnce() -> R) -> R {
    if is_big() { return f() }
    let mut f = Some(f);
    for mb in [256, 64] {
        let mut out = None;
        // SAFETY: This thread does nothing until the other one has ended, and hands it all it
        // works on by borrowing. So nothing is used by two threads at once, whether it is `Send`
        // or not, and nothing that belongs to a thread is among it.
        let lent = Lent((&mut f, &mut out));
        let done = std::thread::scope(|s| {
            std::thread::Builder::new().stack_size(mb << 20).spawn_scoped(s, move || {
                let (f, out) = lent.take();
                BIG.set(true);
                let f = f.take().expect("once");
                *out = Some(catch_unwind(AssertUnwindSafe(f)));
            }).map(|t| t.join())
        });
        if done.is_ok() { return out.expect("it ran").unwrap_or_else(|e| resume_unwind(e)) }
    }
    f.take().expect("no thread could start")()
}

/// Could reading the statement at `p` go deep? Looks at brackets, and for long runs without a comma.
pub(crate) fn deep(s: &str, p: usize) -> bool { past(s, p, 24, 200) }
/// Are there more brackets in each other than `most`, or longer runs than `long`?
pub(crate) fn past(s: &str, p: usize, most: u32, long: u32) -> bool {
    let b = s.as_bytes();
    let (mut i, mut nest, mut run, mut of) = (p, 0u32, 0u32, 0u32);
    while let Some(&c) = b.get(i) {
        i += 1;
        match c {
            b'\'' | b'"' | b'`' => { while let Some(&d) = b.get(i) { i += 1; if d == c { break } } run += 1 }
            b'(' | b'[' => { nest += 1; run += 1 }
            b')' | b']' => nest = nest.saturating_sub(1),
            b',' => { run = 0; of += (of > 0) as u32 }
            b';' => return false,
            b' ' | b'\t' | b'\n' | b'\r' => {}
            b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_' | 128.. => {
                let a = i - 1;
                while b.get(i).is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_' || *c > 127) { i += 1 }
                run += 1;
                if i - a == 4 && b[a..i].eq_ignore_ascii_case(b"case") { nest += 1 }
                // or many tables in one FROM
                if i - a == 4 && b[a..i].eq_ignore_ascii_case(b"from") { of = 1 } else if of > 0 && i - a == 4 && b[a..i].eq_ignore_ascii_case(b"join") { of += 1 }
                if i - a == 3 && b[a..i].eq_ignore_ascii_case(b"end") { nest = nest.saturating_sub(1) }
            }
            _ => run += 1,
        }
        if nest > most || run > long || of > 64 && long < 1000 { return true }
    }
    false
}
/// The same for JSON: does it go deep?
pub(crate) fn deep_json(b: &[u8]) -> bool {
    let (mut nest, mut quote) = (0u32, false);
    for c in b { match c { b'"' => quote = !quote, b'[' | b'{' if !quote => { nest += 1; if nest > 50 { return true } } b']' | b'}' if !quote => nest = nest.saturating_sub(1), _ => {} } }
    false
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn hands_over_and_back() {
        let r = std::rc::Rc::new(5);
        fn down(n: usize) -> usize { let x = [n; 64]; if n == 0 { 0 } else { 1 + down(n - 1) + std::hint::black_box(x)[3] * 0 } }
        assert_eq!(big(|| { assert!(is_big()); big(|| *r) + down(100_000) }), 100_005);
        assert!(!is_big());
        assert!(catch_unwind(|| big(|| panic!("x"))).is_err());
    }
    #[test]
    fn finds_deep_ones() {
        assert!(!deep("SELECT a, b FROM t WHERE ((a = 1) AND b IN (1, 2, 3))", 0));
        assert!(deep(&format!("SELECT {}1{}", "(".repeat(30), ")".repeat(30)), 0));
        assert!(deep(&format!("SELECT 1{}", "+1".repeat(150)), 0));
        assert!(!deep(&format!("SELECT '{}'", "((".repeat(150)), 0));
        assert!(!deep(&format!("INSERT INTO t VALUES (1){}", ", (1)".repeat(5000)), 0));
    }
}
