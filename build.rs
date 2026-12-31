//! Embeds the unmodified ISO grammar artifacts placed in iso/ by fetch-iso.sh, and compiles
//! PostgreSQL's gram.y into parser tables.
#[path = "build/lalr.rs"]
mod lalr;
use std::{env, fs, path::Path};
fn main() {
    println!("cargo:rerun-if-changed=iso");
    let root = env::var("CARGO_MANIFEST_DIR").unwrap();
    let parts = [
        (2, "Foundation"), (3, "CLI"), (4, "PSM"), (9, "MED"), (10, "OLB"),
        (13, "JRT"), (14, "XML"), (15, "MDA"), (16, "PGQ"),
    ];
    let mut out = String::from("pub static PARTS: &[(u32, &str)] = &[\n");
    for (n, name) in parts {
        let p = Path::new(&root).join(format!("iso/ISO_IEC_9075-{n}(E)_{name}.bnf.xml"));
        if !p.exists() {
            panic!("\n\nmissing {}\nrun ./fetch-iso.sh first (downloads ISO's grammar files)\n", p.display());
        }
        out += &format!("    ({n}, include_str!({:?})),\n", p.display().to_string());
    }
    out += "];\n";
    let dir = env::var("OUT_DIR").unwrap();
    fs::write(Path::new(&dir).join("parts.rs"), out).unwrap();

    println!("cargo:rerun-if-changed=pg");
    println!("cargo:rerun-if-changed=dialect");
    println!("cargo:rerun-if-changed=build");
    let g = lalr::read(&fs::read_to_string(Path::new(&root).join("pg/gram.y")).unwrap(), "toplevel_stmt");
    let t = lalr::build(&g);
    let mut o = format!("pub const TERMS: u16 = {};\npub const ERR: u16 = {};\n", g.nterm, lalr::ERR);
    o += &format!("pub static SYMS: &[&str] = &{:?};\n", g.syms);
    o += &format!("pub static RULES: &[(u16, u8)] = &{:?};\n", g.rules.iter().map(|r| (r.0, r.1.len() as u8)).collect::<Vec<_>>());
    o += &format!("pub static DEFAULT: &[u16] = &{:?};\n", t.default);
    for (n, v) in [("ACTIONS", &t.actions), ("GOTOS", &t.gotos)] {
        let mut at = vec![0u32];
        for r in v { at.push(at.last().unwrap() + r.len() as u32) }
        o += &format!("pub static {n}_AT: &[u32] = &{at:?};\npub static {n}: &[(u16, u16)] = &{:?};\n", v.concat());
    }
    let mut kw = vec![];
    for l in fs::read_to_string(Path::new(&root).join("pg/kwlist.h")).unwrap().lines() {
        if let Some(r) = l.strip_prefix("PG_KEYWORD(") {
            let f: Vec<&str> = r.split(',').map(str::trim).collect();
            let sym = g.syms.iter().position(|s| s == f[1]).unwrap();
            kw.push((f[0].trim_matches('"').to_string(), sym as u16, matches!(f[2], "RESERVED_KEYWORD"), matches!(f[2], "RESERVED_KEYWORD" | "TYPE_FUNC_NAME_KEYWORD")));
        }
    }
    kw.sort();
    o += &format!("pub static KEYWORDS: &[(&str, u16, bool, bool)] = &{kw:?};\n");
    fs::write(Path::new(&dir).join("pg.rs"), o).unwrap();
}
