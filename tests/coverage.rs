//! Walks ISO's grammar itself: for every alternative of every production, derive a shortest
//! sentence and require the parser to accept it as that nonterminal.
use slopsql::{earley::{self, Ctx, Stop}, grammar::{self, Sym, Term}, lex::{Class, Host, JavaPiece}};

fn sample(c: &Class) -> Option<&'static str> {
    use Class::*;
    Some(match c {
        Word | Ident | SqlLanguageIdent => "zz", Delimited => "\"q\"", UnicodeDelimited => "U&\"q\"",
        Str => "'s'", NStr => "N's'", UStr => "U&'s'", BinStr => "X'AB'",
        Number | ExactNumber | Integer | DecimalInteger => "7", LobLength => "7K",
        Chars("date string") => "'2024-02-29'", Chars("time string") => "'10:20:30'",
        Chars("timestamp string") => "'2024-02-29 10:20:30'", Chars("interval string") => "'1'",
        Chars("CLI routine name") => "SQLFetch",
        Chars("SQLSTATE class code") => "42", Chars("SQLSTATE subclass code") => "000",
        Chars(_) => return None,
        JsonLiteral => "true", JsonString => "\"s\"", JsonNumber => "1", JsonVariable => "$v", JsonKey => "kk",
        HostIdent(_) | HostLabel | PliLabelVar => "hh", CharRepr => "c",
        Java(JavaPiece::Modifiers) => "public", Java(_) => "jj",
        MedPrefix => "MED", Space => " ", Hexit => "A", Never(_) => return None,
    })
}

#[test]
fn every_alternative_of_every_production() {
    let g = grammar::token();
    let nt0 = g.nt0();
    // shortest sentence per nonterminal, to a fixed point
    let mut best: Vec<Option<Vec<String>>> = vec![None; g.names.len()];
    let of = |best: &Vec<Option<Vec<String>>>, s: Sym| -> Option<Vec<String>> {
        if s >= nt0 { return best[(s - nt0) as usize].clone() }
        match &g.terms[s as usize] { Term::Lit { text, .. } => Some(vec![text.clone()]), Term::Class(c) => sample(c).map(|x| vec![x.into()]) }
    };
    loop {
        let mut ch = false;
        for r in &g.rules {
            let Some(v) = r.rhs.iter().map(|s| of(&best, *s)).collect::<Option<Vec<_>>>() else { continue };
            let v = v.concat();
            let b = &mut best[(r.lhs - nt0) as usize];
            if b.as_ref().map_or(true, |b| v.len() < b.len()) { *b = Some(v); ch = true }
        }
        if !ch { break }
    }
    let (mut ok, mut underivable, mut bad) = (0, vec![], vec![]);
    for r in &g.rules {
        let name = g.name(r.lhs).to_string();
        let Some(parts) = r.rhs.iter().map(|s| of(&best, *s)).collect::<Option<Vec<_>>>() else {
            underivable.push(name);
            continue;
        };
        let text = parts.concat().join(" ").replace("MED ", "MED");
        // JSON path pieces use the path language's lexical rules
        let accept = |json: bool| earley::parse(g, r.lhs, &text, 0, &Ctx { host: Some(Host::Any), json, ..Ctx::default() }, Stop::Full).is_ok();
        if text.is_empty() || accept(false) || accept(true) { ok += 1 } else { bad.push(format!("<{name}> {text}")) }
    }
    underivable.sort();
    underivable.dedup();
    println!("cyclic: {}", g.cyclic.iter().filter(|c| **c).count());
    println!("{ok} alternatives accepted; underivable: {underivable:?}");
    assert!(bad.is_empty(), "{} rejected:\n{}", bad.len(), bad.join("\n"));
}

#[test]
fn everything_is_reachable_or_known() {
    // no nonterminal may lack rules
    let g = grammar::token();
    let missing: Vec<_> = (0..g.names.len()).filter(|i| g.by_lhs[*i].is_empty() && !g.unscanned.contains(&(*i as u32 + g.nt0()))).map(|i| g.names[i].clone()).collect();
    assert!(missing.is_empty(), "{missing:?}");
    // prose-only productions without a scanner must not be used by any statement
    let mut seen = std::collections::HashSet::new();
    let mut todo: Vec<Sym> = ["direct SQL statement", "preparable statement", "SQL-client module definition", "embedded SQL statement",
        "embedded SQL declare section", "CLI routine", "foreign-data wrapper interface routine", "JSON path expression"].iter().map(|n| g.ids[*n]).collect();
    while let Some(n) = todo.pop() {
        if n < g.nt0() || !seen.insert(n) { continue }
        assert!(!g.unscanned.contains(&n), "<{}> is prose-only and has no scanner", g.name(n));
        for r in &g.by_lhs[(n - g.nt0()) as usize] { todo.extend(&g.rules[*r as usize].rhs) }
    }
}
