//! The program shapes whose counts the study reports: those of #1714's
//! model, of the two-way references of O5890 and of the reslices of O6091.

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// `n` Bools combined by `bxor` in both associations, whose equality a
/// requirement asks: a goal of `n` cases.
pub(super) fn exclusive_ors(n: usize) -> String {
    let flags = (1..=n).map(|index| format!("f{index}: Bool")).collect::<Vec<_>>().join(", ");
    // One `bxor` per binding, since a call takes no call as an operand.
    let mut body = "  let a1 = f1;\n".to_owned();
    for index in 2..=n {
        body.push_str(&format!("  let a{index} = bxor(a{}, f{index});\n", index - 1));
    }
    body.push_str(&format!("  let b{n} = f{n};\n"));
    for index in (1..n).rev() {
        body.push_str(&format!("  let b{index} = bxor(f{index}, b{});\n", index + 1));
    }
    format!(
        "fn need(value: Bool) -> result: unit pure contract {{\n  requires value;\n}} {{\n  return unit;\n}}\n\n\
         fn probe({flags}) -> result: unit pure {{\n{body}  if a{n} {{\n    need(value: b1);\n  }}\n  return unit;\n}}\n{MAIN}"
    )
}

/// `n` integers below `n - 1`, pairwise distinct, and an operation that only
/// a contradictory state admits.
pub(super) fn pigeonhole(n: usize) -> String {
    let names = (1..=n).map(|index| format!("x{index}: u64")).collect::<Vec<_>>().join(", ");
    let mut requires = (1..=n).map(|index| format!("  requires x{index} < {}_u64;\n", n - 1)).collect::<String>();
    for first in 1..=n {
        for second in first + 1..=n {
            requires.push_str(&format!("  requires x{first} != x{second};\n"));
        }
    }
    format!(
        "fn probe({names}) -> result: u64 pure contract {{\n{requires}}} {{\n  let y = 0_u64 - 1_u64;\n  return y;\n}}\n{MAIN}"
    )
}

/// Structs `S0` to `S{depth}`, each with two fields of the one below and `S0`
/// with two of `leaf`.
fn structs(depth: usize, leaf: &str) -> String {
    let mut out = format!("struct S0 {{\n  a: {leaf};\n  b: {leaf};\n}}\n\n");
    for level in 1..=depth {
        let below = level - 1;
        out.push_str(&format!("struct S{level} {{\n  a: S{below};\n  b: S{below};\n}}\n\n"));
    }
    out
}

/// References `{name}1` to `{name}{depth}`, each a field of the one before,
/// `.a` or `.b` by a condition of its own.
fn descent(name: &str, depth: usize, condition: usize) -> String {
    let mut out = String::new();
    for level in 1..=depth {
        let from = if level == 1 { "s".to_owned() } else { format!("{name}{}", level - 1) };
        let above = condition + level;
        out.push_str(&format!(
            "  let {name}{level} = &{from}^.a;\n  if n > {above}_u64 {{\n    set {name}{level} = &{from}^.b;\n  }}\n"
        ));
    }
    out
}

/// A write through one two-way reference of `depth` choices and a read
/// through another over the same root.
pub(super) fn write_and_read(depth: usize) -> String {
    format!(
        "{}fn probe(s: &S{depth}, n: u64) -> result: u64 writes(s) {{\n{}{}  set p{depth}^.a = 1_u64;\n  let v = q{depth}^.a;\n  let w = v + 1_u64;\n  return w;\n}}\n{MAIN}",
        structs(depth, "u64"),
        descent("p", depth, 0),
        descent("q", depth, depth),
    )
}

/// A read through a two-way reference of `depth` choices.
pub(super) fn plain_read(depth: usize) -> String {
    format!(
        "{}fn probe(s: &S{depth}, n: u64) -> result: u64 reads(s) {{\n{}  let v = p{depth}^.a;\n  let w = v + 1_u64;\n  return w;\n}}\n{MAIN}",
        structs(depth, "u64"),
        descent("p", depth, 0),
    )
}

/// A reference that names one of `2^depth` arrays, rebound in a loop to an
/// array outside them, so that its description at the header becomes one
/// cover.
pub(super) fn loop_rebind(depth: usize) -> String {
    let below = depth - 1;
    let from = if below == 0 { "s".to_owned() } else { format!("p{below}") };
    format!(
        "{}struct W {{\n  tree: S{below};\n  other: Array<u64, 4>;\n}}\n\nfn probe(w: &W, n: u64) -> result: u64 reads(w) {{\n  let s = &w^.tree;\n{}  let r = &{from}^.a[0_u64..4_u64];\n  if n > {depth}_u64 {{\n    set r = &{from}^.b[0_u64..4_u64];\n  }}\n  for (i in 0_u64..n) {{\n    set r = &w^.other[0_u64..4_u64];\n  }}\n  return r^.len;\n}}\n{MAIN}",
        structs(below, "Array<u64, 4>"),
        descent("p", below, 0),
    )
}

/// A reference whose two entering paths differ only in their subscripts,
/// resliced in a loop.
pub(super) fn loop_subscripts() -> String {
    format!(
        "fn probe(items: &[u64], n: u64) -> result: u64 reads(items) {{\n  let r = &items^[0_u64..1_u64];\n  if n > 1_u64 {{\n    set r = &items^[1_u64..2_u64];\n  }}\n  for (i in 0_u64..n) {{\n    set r = &r^[0_u64..r^.len];\n  }}\n  return r^.len;\n}}\n{MAIN}"
    )
}

/// O6091: `n` reslices, each under a condition of its own.
pub(super) fn reslices(n: usize) -> String {
    let body = (1..=n)
        .map(|index| format!("  if n > {index}_u64 {{\n    set r = &r^[0_u64..r^.len];\n  }}\n"))
        .collect::<String>();
    format!(
        "fn probe(items: &[u64], n: u64) -> result: u64 reads(items) {{\n  let r = &items^[0_u64..items^.len];\n{body}  return r^.len;\n}}\n{MAIN}"
    )
}

/// `n` additions of one, each under a flag, and a subtraction that is safe
/// only up to five of them: past five it stays open with every join near.
pub(super) fn join_chain(n: usize) -> String {
    let flags = (1..=n).map(|index| format!("g{index}: Bool")).collect::<Vec<_>>().join(", ");
    let body = (1..=n)
        .map(|index| format!("  if g{index} {{\n    set x = x + 1_u64;\n  }}\n"))
        .collect::<String>();
    format!(
        "fn probe({flags}) -> result: u64 pure {{\n  let x = 0_u64;\n{body}  let y = 5_u64 - x;\n  return y;\n}}\n{MAIN}"
    )
}

/// `n` values, each 0 or 1 by a flag of its own, and a subtraction of their
/// sum from half their number: open, with no join decided by probing.
pub(super) fn joins_apart(n: usize) -> String {
    let flags = (1..=n).map(|index| format!("g{index}: Bool")).collect::<Vec<_>>().join(", ");
    let mut body = String::new();
    for index in 1..=n {
        body.push_str(&format!("  let x{index} = 0_u64;\n  if g{index} {{\n    set x{index} = 1_u64;\n  }}\n"));
    }
    body.push_str("  let s1 = x1;\n");
    for index in 2..=n {
        body.push_str(&format!("  let s{index} = s{} + x{index};\n", index - 1));
    }
    let half = n / 2;
    format!("fn probe({flags}) -> result: u64 pure {{\n{body}  let y = {half}_u64 - s{n};\n  return y;\n}}\n{MAIN}")
}

/// Every shape the study counts, by name.
pub(super) fn all() -> Vec<(String, String)> {
    let mut out = Vec::new();
    for n in [3, 6, 9, 12] {
        out.push((format!("bxor-{n}.wf"), exclusive_ors(n)));
    }
    for n in 4..=7 {
        out.push((format!("pigeonhole-{n}.wf"), pigeonhole(n)));
    }
    for n in 3..=5 {
        out.push((format!("write-read-{n}.wf"), write_and_read(n)));
    }
    for n in 8..=10 {
        out.push((format!("plain-read-{n}.wf"), plain_read(n)));
    }
    for n in [4, 8, 16, 32] {
        out.push((format!("join-chain-{n}.wf"), join_chain(n)));
    }
    for n in [4, 8, 16, 32] {
        out.push((format!("joins-apart-{n}.wf"), joins_apart(n)));
    }
    for n in 3..=8 {
        out.push((format!("reslices-{n}.wf"), reslices(n)));
    }
    out
}
