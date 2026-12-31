//! [DER-1, STATE-4] the probes of the derivation study (#450) and of the
//! join rule's revision (#787), each written again here at its size, with
//! every call's requirement over its arguments stated as a local invariant
//! just before the call, judged with the facts of the function's sources;
//! and chains of growing length, whose work in the derivation and the joins
//! grows at most five-fold when the length doubles. The probes are
//! judged with the shortcut on, so the whole problem's search judges each
//! answer it gives again; the chains are judged with it off, so that their
//! counts are the search's.

use std::fmt::Write as _;
use std::time::Instant;

use crate::semantic::kernel::derive::instances::Ceiling;
use crate::semantic::kernel::derive::join::AFFINE_COMPUTED;
use crate::semantic::kernel::derive::search::Work;
use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::relation::Site;
use crate::semantic::kernel::sources::payloads::{ENTRY_READS, entry_held};
use crate::semantic::kernel::state::Trial;

use super::invariants::{Walked, walk};
use super::{checked, formed, invariant_point, over_values, values_of};

const CALLEES: &str = "fn at_most(value: u64, limit: u64) -> result: unit pure contract {\n  requires value <= limit;\n} {\n  return unit;\n}\n\nfn at_least(value: u64, limit: u64) -> result: unit pure contract {\n  requires value >= limit;\n} {\n  return unit;\n}\n\nfn below(value: u64, limit: u64) -> result: unit pure contract {\n  requires value < limit;\n} {\n  return unit;\n}\n\nfn coin(seed: u64) -> result: Bool pure {\n  return True();\n}\n\n";

/// A probe's source: its signature, contract and body, each call to a
/// callee above preceded by the call's requirement as `invariant goalN`.
struct Probe {
    text: String,
    goals: usize,
}

impl Probe {
    fn new(parameters: &str, requirements: &[String]) -> Self {
        let mut text = format!("fn probe({parameters}) -> result: unit pure");
        if requirements.is_empty() {
            text.push_str(" {\n");
        } else {
            text.push_str(" contract {\n");
            for requirement in requirements {
                let _ = writeln!(text, "  requires {requirement};");
            }
            text.push_str("} {\n");
        }
        Self { text, goals: 0 }
    }

    fn line(&mut self, depth: usize, line: &str) {
        let _ = writeln!(self.text, "{}{line}", "  ".repeat(depth));
    }

    /// A call of `callee`, after its requirement as a local invariant.
    fn call(&mut self, depth: usize, callee: &str, value: &str, limit: &str) {
        let op = match callee {
            "at_most" => "<=",
            "at_least" => ">=",
            _ => "<",
        };
        self.goals += 1;
        let goal = format!("invariant goal{}: {value} {op} {limit};", self.goals);
        self.line(depth, &goal);
        self.line(depth, &format!("{callee}(value: {value}, limit: {limit});"));
    }

    /// A goal stated as a local invariant, with no call after it.
    fn goal(&mut self, depth: usize, relation: &str) {
        self.goals += 1;
        let goal = format!("invariant goal{}: {relation};", self.goals);
        self.line(depth, &goal);
    }

    fn flag(&mut self, name: &str, condition: &str) {
        self.line(1, &format!("let {name} = if {condition} {{"));
        self.line(2, "give 1_u64;");
        self.line(1, "} else {");
        self.line(2, "give 0_u64;");
        self.line(1, "}");
    }

    fn finish(mut self) -> (String, usize) {
        self.line(1, "return unit;");
        self.text.push_str("}\n");
        (format!("{CALLEES}{}", self.text), self.goals)
    }
}

fn swaps(k: usize, invariants: bool) -> (String, usize) {
    let mut probe = Probe::new("", &[]);
    for i in 1..=k {
        probe.line(1, &format!("let y{i} = 0_u64;"));
        probe.line(1, &format!("let z{i} = 0_u64;"));
        probe.line(1, &format!("if coin(seed: {i}_u64) {{"));
        probe.line(2, &format!("set y{i} = 0_u64;"));
        probe.line(2, &format!("set z{i} = 1_u64;"));
        probe.line(1, "} else {");
        probe.line(2, &format!("set y{i} = 1_u64;"));
        probe.line(2, &format!("set z{i} = 0_u64;"));
        probe.line(1, "}");
        if invariants {
            probe.line(1, &format!("invariant pair{i}: y{i} + z{i} <= 1_u64;"));
        }
    }
    match k {
        1 => probe.line(1, "let sum = y1 + z1;"),
        2 => {
            probe.line(1, "let p1 = y1 + z1;");
            probe.line(1, "let p2 = y2 + z2;");
            probe.line(1, "let sum = p1 + p2;");
        }
        _ => {
            for i in 1..=4 {
                probe.line(1, &format!("let p{i} = y{i} + z{i};"));
            }
            probe.line(1, "let half1 = p1 + p2;");
            probe.line(1, "let half2 = p3 + p4;");
            probe.line(1, "let sum = half1 + half2;");
        }
    }
    probe.call(1, "at_most", "sum", &format!("{k}_u64"));
    probe.finish()
}

fn samecond(k: usize) -> (String, usize) {
    let mut probe = Probe::new("c: Bool", &[]);
    probe.line(1, "let a = 0_u64;");
    probe.line(1, "let b = 0_u64;");
    for _ in 0..k {
        for name in ["a", "b"] {
            probe.line(1, "if c {");
            probe.line(2, &format!("set {name} = {name} + 1_u64;"));
            probe.line(1, "}");
        }
    }
    probe.call(1, "at_most", "a", "b");
    probe.finish()
}

fn chainsym(k: usize) -> (String, usize) {
    let mut probe = Probe::new(
        "x0: u64, n: u64",
        &["x0 <= n".to_owned(), "n <= 1000_u64".to_owned()],
    );
    probe.line(1, "let x = x0;");
    for i in 1..=k {
        probe.line(1, &format!("if coin(seed: {i}_u64) {{"));
        probe.line(2, "set x = x + 1_u64;");
        probe.line(1, "}");
    }
    probe.line(1, &format!("let bound = n + {k}_u64;"));
    probe.call(1, "at_most", "x", "bound");
    probe.finish()
}

fn flagchain(k: usize) -> (String, usize) {
    let mut probe = Probe::new("y: u64", &[]);
    probe.flag("ok1", "y >= 5_u64");
    for i in 2..=k {
        probe.flag(&format!("ok{i}"), &format!("ok{} >= 1_u64", i - 1));
    }
    probe.line(1, &format!("if ok{k} >= 1_u64 {{"));
    probe.call(2, "at_least", "y", "5_u64");
    probe.line(1, "}");
    probe.finish()
}

fn guarded(k: usize) -> (String, usize) {
    let mut probe = Probe::new("i0: u64, n: u64", &["i0 < n".to_owned()]);
    probe.line(1, "let i = i0;");
    for j in 1..=k {
        probe.line(1, &format!("let next{j} = i + 1_u64;"));
        probe.line(1, &format!("if next{j} < n {{"));
        probe.line(2, &format!("set i = next{j};"));
        probe.line(1, "}");
    }
    probe.call(1, "below", "i", "n");
    probe.finish()
}

/// q-guarded with its goal after each join.
fn guarded_goals(k: usize) -> (String, usize) {
    let mut probe = Probe::new("i0: u64, n: u64", &["i0 < n".to_owned()]);
    probe.line(1, "let i = i0;");
    for j in 1..=k {
        probe.line(1, &format!("let next{j} = i + 1_u64;"));
        probe.line(1, &format!("if next{j} < n {{"));
        probe.line(2, &format!("set i = next{j};"));
        probe.line(1, "}");
        probe.call(1, "below", "i", "n");
    }
    probe.finish()
}

/// q-chainsym with an inequality over the current value after each step.
fn steps(k: usize) -> (String, usize) {
    let mut probe = Probe::new(
        "x0: u64, n: u64",
        &["x0 <= n".to_owned(), "n <= 1000_u64".to_owned()],
    );
    probe.line(1, "let x = x0;");
    for i in 1..=k {
        probe.line(1, &format!("if coin(seed: {i}_u64) {{"));
        probe.line(2, "set x = x + 1_u64;");
        probe.line(1, "}");
        probe.goal(1, &format!("x <= n + {i}_u64"));
    }
    probe.finish()
}

/// The smallest program the carried forms are for (#783): a relation that
/// one join's moves keep, without bounding it, is bounded at the joins that
/// move it after.
fn carry(k: usize) -> (String, usize) {
    let mut probe = Probe::new(
        "lo0: u64, hi0: u64",
        &["lo0 <= hi0".to_owned(), "hi0 <= 1000_u64".to_owned()],
    );
    probe.line(1, "let lo = lo0;");
    probe.line(1, "let hi = hi0;");
    probe.line(1, "if coin(seed: 0_u64) {");
    probe.line(2, "set hi = hi + 1_u64;");
    probe.line(1, "}");
    for i in 1..k {
        probe.line(1, &format!("if coin(seed: {i}_u64) {{"));
        probe.line(2, "set lo = lo + 1_u64;");
        probe.line(2, "set hi = hi + 1_u64;");
        probe.line(1, "}");
    }
    probe.call(1, "at_most", "lo", "hi");
    probe.finish()
}

/// Conditional takes from the back of a sequence, its length an integer:
/// each take's requirement follows from the joins before it. The form
/// through a deque's length waits for the call facts of #471.
fn pop(k: usize) -> (String, usize) {
    let mut probe = Probe::new(
        "len0: u64",
        &[format!("len0 >= {k}_u64"), "len0 <= 1000_u64".to_owned()],
    );
    probe.line(1, "let len = len0;");
    for i in 1..=k {
        probe.line(1, &format!("if coin(seed: {i}_u64) {{"));
        probe.call(2, "at_least", "len", "1_u64");
        probe.line(2, "set len = len - 1_u64;");
        probe.line(1, "}");
    }
    probe.finish()
}

/// A bound one join gives at its fact's constant plus its margin, which two
/// later joins each read (#787, `equal-bound`): with one place moved, `x`
/// read by two joins; with two places moved in one arm, `hi - lo` read by
/// two joins. The goal needs both later joins' bounds.
fn reread(two: bool) -> (String, usize) {
    if two {
        let mut probe = Probe::new(
            "lo0: u64, hi0: u64",
            &[
                "lo0 + 3_u64 <= hi0".to_owned(),
                "hi0 <= 1000_u64".to_owned(),
            ],
        );
        probe.line(1, "let lo = lo0;");
        probe.line(1, "let hi = hi0;");
        probe.line(1, "if coin(seed: 1_u64) {");
        probe.line(2, "set lo = lo + 1_u64;");
        probe.line(2, "set hi = hi - 1_u64;");
        probe.line(1, "}");
        for (name, seed) in [("y", 2), ("z", 3)] {
            probe.line(1, &format!("let {name} = if coin(seed: {seed}_u64) {{"));
            probe.line(2, &format!("let d{seed} = hi - lo;"));
            probe.line(2, &format!("give d{seed};"));
            probe.line(1, "} else {");
            probe.line(2, "give 1_u64;");
            probe.line(1, "}");
        }
        probe.goal(1, "y + z >= 2_u64");
        return probe.finish();
    }
    let mut probe = Probe::new("x0: u64", &["x0 <= 10_u64".to_owned()]);
    probe.line(1, "let x = x0;");
    probe.line(1, "if coin(seed: 1_u64) {");
    probe.line(2, "set x = x + 1_u64;");
    probe.line(1, "}");
    for (name, seed) in [("y", 2), ("z", 3)] {
        probe.line(1, &format!("let {name} = if coin(seed: {seed}_u64) {{"));
        probe.line(2, "give x;");
        probe.line(1, "} else {");
        probe.line(2, "give 0_u64;");
        probe.line(1, "}");
    }
    probe.goal(1, "y + z <= 22_u64");
    probe.finish()
}

/// A kept form over a value no join joins, read after `keeping` joins that each take `x` down by
/// one or keep it (#787's plan review): `x0 + 3 <= w` gives `w - x >= 3` at every join, and each of
/// two later joins gives `w - x` or 3. The specification before #787 records the kept form at each
/// join and each later join reads the last one; the goal needs both later joins' bounds.
fn reread_far(keeping: usize) -> (String, usize) {
    let mut probe = Probe::new(
        "x0: u64, w: u64",
        &[
            "x0 >= 3_u64".to_owned(),
            "x0 + 3_u64 <= w".to_owned(),
            "w <= 1000_u64".to_owned(),
        ],
    );
    probe.line(1, "let x = x0;");
    for seed in 1..=keeping {
        probe.line(1, &format!("if coin(seed: {seed}_u64) {{"));
        probe.line(2, "set x = x - 1_u64;");
        probe.line(1, "}");
    }
    for (name, seed) in [("y", keeping + 1), ("z", keeping + 2)] {
        probe.line(1, &format!("let {name} = if coin(seed: {seed}_u64) {{"));
        probe.line(2, &format!("let d{seed} = w - x;"));
        probe.line(2, &format!("give d{seed};"));
        probe.line(1, "} else {");
        probe.line(2, "give 3_u64;");
        probe.line(1, "}");
    }
    probe.goal(1, "y + z >= 6_u64");
    probe.finish()
}

/// Two joins, each raising in one input every place of `moves` by its amount
/// where the raised value still stands in the given relation to a limit, the
/// places of `ahead` raised before them with no test.
fn two_moves(probe: &mut Probe, ahead: &[(&str, u64)], moves: &[(&str, u64, &str)]) {
    for seed in 1..=2 {
        probe.line(1, &format!("if coin(seed: {seed}_u64) {{"));
        for (name, by) in ahead {
            probe.line(2, &format!("set {name} = {name} + {by}_u64;"));
        }
        for (name, by, limit) in moves {
            probe.line(2, &format!("let next_{name} = {name} + {by}_u64;"));
            probe.line(2, &format!("if next_{name} {limit} {{"));
            probe.line(3, &format!("set {name} = next_{name};"));
            probe.line(2, "}");
        }
        probe.line(1, "}");
    }
}

/// Two bindings of one value below a limit, each raised by its own amount.
/// The first join records a form for each of them, or the second join has
/// nothing to bound the later binding with.
fn two_bindings() -> (String, usize) {
    let mut probe = Probe::new(
        "x: u64, n: u64",
        &["x < n".to_owned(), "n <= 1000_u64".to_owned()],
    );
    probe.line(1, "let a = x;");
    probe.line(1, "let b = x;");
    two_moves(&mut probe, &[], &[("a", 1, "< n"), ("b", 2, "< n")]);
    probe.goal(1, "a < n");
    probe.goal(1, "b < n");
    probe.finish()
}

/// A binding below a limit `n` that a second binding `m` holds and leaves.
/// The first join records the form that keeps `n` beside the one with `m`.
fn kept_limit() -> (String, usize) {
    let mut probe = Probe::new(
        "x: u64, n: u64",
        &["x < n".to_owned(), "n <= 1000_u64".to_owned()],
    );
    probe.line(1, "let a = x;");
    probe.line(1, "let m = n;");
    two_moves(&mut probe, &[("m", 1)], &[("a", 1, "< n")]);
    probe.goal(1, "a < n");
    probe.finish()
}

/// Two bindings of each side of a relation, the two later ones of the four
/// kept in it. The form with `b` takes the first binding of `hi`, so the
/// goal is proved where `f` is declared before `e` and not otherwise.
fn later_with_later(f_first: bool) -> (String, usize) {
    let mut probe = Probe::new(
        "lo: u64, hi: u64",
        &["lo <= hi".to_owned(), "hi <= 1000_u64".to_owned()],
    );
    probe.line(1, "let a = lo;");
    probe.line(1, "let b = lo;");
    for name in if f_first { ["f", "e"] } else { ["e", "f"] } {
        probe.line(1, &format!("let {name} = hi;"));
    }
    two_moves(
        &mut probe,
        &[("e", 1), ("f", 2)],
        &[("a", 3, "<= e"), ("b", 4, "<= f")],
    );
    probe.goal(1, "b <= f");
    probe.finish()
}

/// `e` is the first declared binding of `hi`, and a reference that names `f`
/// only after the joins is passed to a call before either is declared. The
/// form with `b` takes `e` all the same.
fn named_before_declared() -> (String, usize) {
    let mut probe = Probe::new(
        "lo: u64, hi: u64",
        &["lo <= hi".to_owned(), "hi <= 1000_u64".to_owned()],
    );
    probe.line(1, "let p = &lo;");
    probe.line(1, "let early = peek(v: p);");
    for (name, value) in [("a", "lo"), ("b", "lo"), ("e", "hi"), ("f", "hi")] {
        probe.line(1, &format!("let {name} = {value};"));
    }
    two_moves(
        &mut probe,
        &[("e", 1), ("f", 2)],
        &[("a", 3, "<= f"), ("b", 4, "<= e")],
    );
    probe.goal(1, "b <= e");
    probe.line(1, "set p = &f;");
    probe.line(1, "let late = peek(v: p);");
    let (source, goals) = probe.finish();
    let peek =
        "fn peek(v: &u64) -> result: u64 reads(v) {\n  let seen = v^;\n  return seen;\n}\n\n";
    (format!("{peek}{source}"), goals)
}

/// `k` pairs of bindings, each pair joined at its own join, where both
/// become `p` or both `q`: their values at the fork differ and their joined
/// value is one. The goal needs, of every pair, the bound of the joined value
/// against what the later binding held.
fn meeting_pairs(k: usize) -> (String, usize) {
    let mut requirements = vec!["p <= 1000_u64".to_owned(), "q <= 1000_u64".to_owned()];
    requirements.extend(["y <= p", "y <= q"].map(str::to_owned));
    let mut probe = Probe::new("x: u64, y: u64, p: u64, q: u64", &requirements);
    for i in 1..=k {
        probe.line(1, &format!("let a{i} = x;"));
        probe.line(1, &format!("let b{i} = y;"));
        probe.line(1, &format!("if coin(seed: {i}_u64) {{"));
        for (index, value) in ["p", "q"].into_iter().enumerate() {
            if index == 1 {
                probe.line(1, "} else {");
            }
            probe.line(2, &format!("set a{i} = {value};"));
            probe.line(2, &format!("set b{i} = {value};"));
        }
        probe.line(1, "}");
    }
    let sum = |name: &str| {
        (1..=k)
            .map(|i| {
                if name == "y" {
                    name.to_owned()
                } else {
                    format!("{name}{i}")
                }
            })
            .collect::<Vec<_>>()
            .join(" + ")
    };
    probe.goal(1, &format!("{} <= {}", sum("y"), sum("b")));
    probe.finish()
}

/// Two bindings that held different values and become one. The first held a
/// value further below the joined one than the relation between the two says,
/// so its own transition form is recorded beside the state form the relation
/// gives the second.
fn meeting_apart() -> (String, usize) {
    let requirements = [
        "x < y",
        "y <= p",
        "y <= q",
        "x + 10_u64 <= p",
        "x + 10_u64 <= q",
        "p <= 1000_u64",
        "q <= 1000_u64",
    ];
    let mut probe = Probe::new(
        "x: u64, y: u64, p: u64, q: u64",
        &requirements.map(str::to_owned),
    );
    for i in 1..=2 {
        probe.line(1, &format!("let a{i} = x;"));
        probe.line(1, &format!("let b{i} = y;"));
        probe.line(1, &format!("if coin(seed: {i}_u64) {{"));
        probe.line(2, &format!("set a{i} = p;"));
        probe.line(2, &format!("set b{i} = p;"));
        probe.line(1, "} else {");
        probe.line(2, &format!("set a{i} = q;"));
        probe.line(2, &format!("set b{i} = q;"));
        probe.line(1, "}");
    }
    probe.goal(1, "x + x + 20_u64 <= a1 + a2");
    probe.goal(1, "y + y <= b1 + b2");
    probe.finish()
}

/// `reread`'s programs with each arm moving its places so that the form keeps its constant, its
/// margin 0, where `reread` has the margin 1: with one place, `x` taken down by one; with two, `lo`
/// down and `hi` up. The specification before #787 records the first join's bound at the fact's
/// constant and each later join reads it, as it reads `reread`'s; the goal needs both later joins'
/// bounds.
fn reread_kept(two: bool) -> (String, usize) {
    if two {
        let mut probe = Probe::new(
            "lo0: u64, hi0: u64",
            &[
                "lo0 >= 1_u64".to_owned(),
                "lo0 + 3_u64 <= hi0".to_owned(),
                "hi0 <= 1000_u64".to_owned(),
            ],
        );
        probe.line(1, "let lo = lo0;");
        probe.line(1, "let hi = hi0;");
        probe.line(1, "if coin(seed: 1_u64) {");
        probe.line(2, "set lo = lo - 1_u64;");
        probe.line(2, "set hi = hi + 1_u64;");
        probe.line(1, "}");
        for (name, seed) in [("y", 2), ("z", 3)] {
            probe.line(1, &format!("let {name} = if coin(seed: {seed}_u64) {{"));
            probe.line(2, &format!("let d{seed} = hi - lo;"));
            probe.line(2, &format!("give d{seed};"));
            probe.line(1, "} else {");
            probe.line(2, "give 3_u64;");
            probe.line(1, "}");
        }
        probe.goal(1, "y + z >= 6_u64");
        return probe.finish();
    }
    let mut probe = Probe::new(
        "x0: u64",
        &["x0 >= 1_u64".to_owned(), "x0 <= 10_u64".to_owned()],
    );
    probe.line(1, "let x = x0;");
    probe.line(1, "if coin(seed: 1_u64) {");
    probe.line(2, "set x = x - 1_u64;");
    probe.line(1, "}");
    for (name, seed) in [("y", 2), ("z", 3)] {
        probe.line(1, &format!("let {name} = if coin(seed: {seed}_u64) {{"));
        probe.line(2, "give x;");
        probe.line(1, "} else {");
        probe.line(2, "give 0_u64;");
        probe.line(1, "}");
    }
    probe.goal(1, "y + z <= 20_u64");
    probe.finish()
}

/// A form a join inside an arm carries is read by no join its arm does not
/// reach (#787's design review): `t` is joined only where `a <= t <= b`, so
/// `a <= t` and `t <= b` hold only there, and the joins after the arm,
/// which every path reaches, carry nothing from them. The goal is false at
/// a = 100, b = 5.
fn across_paths() -> (String, usize) {
    let mut probe = Probe::new(
        "a: u64, b: u64, t0: u64",
        &[
            "a >= 1_u64".to_owned(),
            "b >= 1_u64".to_owned(),
            "a <= 1000_u64".to_owned(),
            "b <= 1000_u64".to_owned(),
        ],
    );
    probe.line(1, "let p = a;");
    probe.line(1, "let q = b;");
    probe.line(1, "let t = t0;");
    probe.line(1, "if a <= t {");
    probe.line(2, "if t <= b {");
    probe.line(3, "if coin(seed: 1_u64) {");
    probe.line(4, "set t = a;");
    probe.line(3, "} else {");
    probe.line(4, "set t = b;");
    probe.line(3, "}");
    probe.line(2, "}");
    probe.line(1, "}");
    probe.line(1, "if coin(seed: 2_u64) {");
    probe.line(2, "set p = p - 1_u64;");
    probe.line(1, "}");
    probe.line(1, "if coin(seed: 3_u64) {");
    probe.line(2, "set q = q + 1_u64;");
    probe.line(1, "}");
    probe.line(1, "if coin(seed: 4_u64) {");
    probe.line(2, "set p = p + 1_u64;");
    probe.line(2, "set q = q - 1_u64;");
    probe.line(1, "}");
    probe.goal(1, "p <= q + 2_u64");
    probe.finish()
}

fn order(k: usize, y_first: bool) -> (String, usize) {
    let parameters = (1..=k)
        .map(|i| format!("y{i}: u64"))
        .chain((1..=k).map(|i| format!("w{i}: u64")))
        .collect::<Vec<_>>()
        .join(", ");
    let requirements = (1..=k).map(|i| format!("y{i} == w{i}")).collect::<Vec<_>>();
    let mut probe = Probe::new(&parameters, &requirements);
    let groups = if y_first {
        [("okx", "y"), ("oky", "w")]
    } else {
        [("oky", "w"), ("okx", "y")]
    };
    for (flag, value) in groups {
        for i in 1..=k {
            probe.flag(&format!("{flag}{i}"), &format!("{value}{i} >= 5_u64"));
        }
    }
    for i in 1..=k {
        probe.line(i, &format!("if okx{i} >= 1_u64 {{"));
    }
    for i in 1..=k {
        probe.call(k + 1, "at_least", &format!("oky{i}"), "1_u64");
    }
    for i in (1..=k).rev() {
        probe.line(i, "}");
    }
    probe.finish()
}

fn armfact(k: usize) -> (String, usize) {
    let parameters = (1..=k)
        .map(|j| format!("i{j}: u64, len{j}: u64"))
        .collect::<Vec<_>>()
        .join(", ");
    let requirements = (1..=k)
        .map(|j| format!("i{j} <= 1000_u64"))
        .collect::<Vec<_>>();
    let mut probe = Probe::new(&parameters, &requirements);
    for j in 1..=k {
        probe.line(1, &format!("if coin(seed: {j}_u64) {{"));
        probe.line(2, &format!("if i{j} >= len{j} {{"));
        probe.line(3, "return unit;");
        probe.line(2, "}");
        probe.line(1, "} else {");
        probe.line(2, &format!("let far{j} = i{j} + 3_u64;"));
        probe.line(2, &format!("if far{j} >= len{j} {{"));
        probe.line(3, "return unit;");
        probe.line(2, "}");
        probe.line(1, "}");
    }
    for j in 1..=k {
        probe.call(1, "below", &format!("i{j}"), &format!("len{j}"));
    }
    probe.finish()
}

fn armcorr(k: usize) -> (String, usize) {
    let parameters = (1..=k)
        .map(|j| format!("y{j}: u64, z{j}: u64"))
        .collect::<Vec<_>>()
        .join(", ");
    let requirements = (1..=k)
        .flat_map(|j| [format!("y{j} <= 1000_u64"), format!("z{j} <= 1000_u64")])
        .collect::<Vec<_>>();
    let mut probe = Probe::new(&parameters, &requirements);
    for j in 1..=k {
        probe.line(1, &format!("if coin(seed: {j}_u64) {{"));
        probe.line(2, &format!("if y{j} < 5_u64 {{"));
        probe.line(3, "return unit;");
        probe.line(2, "}");
        probe.line(1, &format!("}} else if z{j} < 5_u64 {{"));
        probe.line(2, "return unit;");
        probe.line(1, "}");
    }
    if k == 1 {
        probe.line(1, "let sum = y1 + z1;");
    } else {
        probe.line(1, "let sum1 = y1 + z1;");
        probe.line(1, "let sum2 = y2 + z2;");
        probe.line(1, "let sum = sum1 + sum2;");
    }
    probe.call(1, "at_least", "sum", &format!("{}_u64", 5 * k));
    probe.finish()
}

fn tie(k: usize) -> (String, usize) {
    let mut probe = Probe::new(
        "lo0: u64, hi0: u64",
        &["lo0 <= hi0".to_owned(), "hi0 <= 1000_u64".to_owned()],
    );
    probe.line(1, "let lo = lo0;");
    probe.line(1, "let hi = hi0;");
    probe.line(1, "if coin(seed: 0_u64) {");
    probe.line(2, "set lo = hi;");
    probe.line(1, "}");
    for i in 1..=k {
        probe.line(1, &format!("if coin(seed: {i}_u64) {{"));
        probe.line(2, "set lo = lo + 1_u64;");
        probe.line(2, "set hi = hi + 1_u64;");
        probe.line(1, "}");
    }
    probe.call(1, "at_most", "lo", "hi");
    probe.finish()
}

fn matchshapes(m: usize) -> (String, usize) {
    let parameters = std::iter::once("t: u64".to_owned())
        .chain((0..m).map(|i| format!("a{i}: u64")))
        .collect::<Vec<_>>()
        .join(", ");
    let requirements = (0..m)
        .map(|i| format!("a{i} <= 100_u64"))
        .collect::<Vec<_>>();
    let mut probe = Probe::new(&parameters, &requirements);
    probe.line(1, "let x = 0_u64;");
    probe.line(1, "match t {");
    for i in 0..m - 1 {
        probe.line(2, &format!("{i}_u64 => {{"));
        probe.line(3, &format!("set x = a{i};"));
        probe.line(2, "}");
    }
    probe.line(2, "else => {");
    probe.line(3, &format!("set x = a{};", m - 1));
    probe.line(2, "}");
    probe.line(1, "}");
    probe.call(1, "at_most", "x", "100_u64");
    probe.finish()
}

fn minsel(k: usize, invariant: bool) -> (String, usize) {
    let parameters = std::iter::once("m0: u64".to_owned())
        .chain((1..=k).map(|i| format!("a{i}: u64")))
        .collect::<Vec<_>>()
        .join(", ");
    let mut probe = Probe::new(&parameters, &[]);
    probe.line(1, "let m = m0;");
    for i in 1..=k {
        probe.line(1, &format!("if a{i} < m {{"));
        probe.line(2, &format!("set m = a{i};"));
        probe.line(1, "}");
        if invariant && i == 4 {
            probe.line(1, "invariant least: m <= a4;");
        }
    }
    probe.call(1, "at_most", "m", if invariant { "a4" } else { "a1" });
    probe.finish()
}

fn flagscut() -> (String, usize) {
    let mut probe = Probe::new(
        "y1: u64, y2: u64, other: u64",
        &["other <= 10_u64".to_owned()],
    );
    probe.flag("ok1", "y1 >= 5_u64");
    probe.flag("ok2", "y2 >= 5_u64");
    probe.line(1, "invariant other_bound: other <= 10_u64;");
    probe.line(1, "if ok1 >= 1_u64 {");
    probe.line(2, "if ok2 >= 1_u64 {");
    probe.call(3, "at_least", "y1", "5_u64");
    probe.call(3, "at_least", "y2", "5_u64");
    probe.line(2, "}");
    probe.line(1, "}");
    probe.finish()
}

/// The fact sources' walk over the probe, with the shortcut as `shortcuts`
/// says.
fn judged(source: &str, shortcuts: Shortcuts) -> Walked {
    let (kept, _) = checked(source, "probe");
    let mut state = kept.state().expect("the state forms");
    walk(&kept, &mut state, shortcuts)
}

/// Whether every goal of the probe is proved, and the walk's outcomes, the
/// shortcut on.
fn goals_proved(source: &str, goals: usize) -> (bool, Vec<(String, Outcome)>) {
    let walked = judged(source, Shortcuts::On);
    let reached = walked
        .invariants
        .iter()
        .filter(|(name, _)| name.starts_with("goal"))
        .count();
    assert_eq!(
        reached, goals,
        "every goal is judged: {:?}\n{source}",
        walked.invariants
    );
    let proved = walked
        .invariants
        .iter()
        .filter(|(name, _)| name.starts_with("goal"))
        .all(|(_, outcome)| *outcome == Outcome::Proved);
    (proved, walked.invariants)
}

/// Asserts that every goal of a probe is proved, or that not every one is,
/// and that each of the probe's own invariants is proved.
fn verdict(source: &str, goals: usize, expected: bool) {
    let (proved, outcomes) = goals_proved(source, goals);
    let own = outcomes
        .iter()
        .filter(|(invariant, outcome)| {
            !invariant.starts_with("goal") && *outcome != Outcome::Proved
        })
        .collect::<Vec<_>>();
    assert!(
        proved == expected && own.is_empty(),
        "proved {proved}, expected {expected}: {outcomes:?}\n{source}"
    );
}

/// [DER-1, STATE-4] each probe of the derivation study gets the verdict
/// DER-1 gives it, which is the one the study records for the chosen rule
/// except where a probe says otherwise: proved where its cases are told
/// apart by a join's recorded bounds or by probing one join's choice at a
/// time, and unproved where they are told apart only by two joins' choices
/// together; a probe's own invariants are each proved.
macro_rules! probes {
    ($($name:ident: $probe:expr => $expected:expr;)*) => {
        $(
            #[test]
            fn $name() {
                let (source, goals) = $probe;
                verdict(&source, goals, $expected);
            }
        )*
    };
}

probes! {
    q_swaps_k1: swaps(1, false) => true;
    q_swaps_k2: swaps(2, false) => false;
    q_swaps_k4: swaps(4, false) => false;
    q_swaps_inv_k4: swaps(4, true) => true;
    q_samecond_k1: samecond(1) => true;
    q_samecond_k2: samecond(2) => false;
    q_flagscut_m2: flagscut() => true;
    q_chainsym_k8: chainsym(8) => true;
    q_flagchain_k8: flagchain(8) => true;
    q_order_xy_k4: order(4, true) => true;
    q_order_yx_k4: order(4, false) => true;
    q_guarded_k8: guarded(8) => true;
    q_armfact_k2: armfact(2) => true;
    q_armcorr_k1: armcorr(1) => true;
    q_armcorr_k2: armcorr(2) => false;
    q_tie_k4: tie(4) => true;
    q_matchshapes_m16: matchshapes(16) => true;
    q_minsel_k1: minsel(1, false) => true;
    // The study measured these unproved. Under DER-1 as written the first
    // join is near, since the goal names `a1` and its input's condition
    // `a1 < m0` names it too, and each later join records `m <= x0`, so
    // probing the first join's choice refutes both of its cases.
    q_minsel_k2: minsel(2, false) => true;
    q_minsel_k8: minsel(8, false) => true;
    q_minsel_inv_k8: minsel(8, true) => true;
    // #787: the carried forms and the bounds read by later joins.
    q_carry_k3: carry(3) => true;
    q_pop_k3: pop(3) => true;
    q_reread_k2: reread(false) => true;
    q_reread_two_k2: reread(true) => true;
    q_carry_across_paths: across_paths() => false;
    // The testing of #787: `reread`'s programs with the margin 0, which the specification before
    // #787 proves; #787 `equal-bound` option 1 chose to keep proved what the specification proves.
    q_reread_kept_k2: reread_kept(false) => true;
    q_reread_kept_two_k2: reread_kept(true) => true;
    // #787's plan review: a kept form over a value no join joins, which the specification before
    // #787 proves after two and after three keeping joins. A join records such a form under no rule
    // of #787, so after three the chain of movement bounds back to the fact at the first fork
    // breaks; #787 `far-kept-form` option 1 accepts that loss.
    q_reread_far_k2: reread_far(2) => true;
    q_reread_far_k3: reread_far(3) => false;
    // Places with one value at the fork: a form for each, the others' values
    // replaced by the first place that has them or kept.
    q_two_bindings_k2: two_bindings() => true;
    q_kept_limit_k2: kept_limit() => true;
    q_later_with_first_k2: later_with_later(true) => true;
    q_later_with_later_k2: later_with_later(false) => false;
    q_named_before_declared_k2: named_before_declared() => true;
    // Places with one joined value and different values at the fork.
    q_meeting_pairs_k2: meeting_pairs(2) => true;
    q_meeting_apart_k2: meeting_apart() => true;
}

/// [DER-1] the shortcut answers some of the probes' obligations: walked
/// with it on, three probes have judgments it proved, each judged again by
/// the whole problem's search with no internal failure, and with it off
/// none is counted, the verdicts the same.
#[test]
fn the_shortcut_proves_obligations_of_the_probes() {
    let mut proved = 0;
    for (source, _) in [flagscut(), matchshapes(16), swaps(4, true)] {
        let on = judged(&source, Shortcuts::On);
        let off = judged(&source, Shortcuts::Off);
        assert_eq!(on.invariants, off.invariants, "{source}");
        assert_eq!(off.work.shortcut, 0, "{source}");
        proved += on.work.shortcut;
    }
    assert!(
        proved > 0,
        "the shortcut proves none of the probes' obligations"
    );
}

/// Probes, theory-step calls and literals handed to the theory step, the
/// joins' included.
fn counts(work: &Work) -> [usize; 3] {
    [
        work.probes + work.trials,
        work.theory.calls,
        work.theory.literals,
    ]
}

/// A probe's source at a length, and how many goals it states.
type Generator = fn(usize) -> (String, usize);

/// The lengths a chain is judged at, three for two doublings.
const LENGTHS: [usize; 3] = [16, 32, 64];

/// [DER-1, STATE-4] with facts added in program order, the derivation's
/// probes, theory-step calls and the literals handed to the theory step on
/// a chain of joins, its joins' bounds and input checks included, the
/// shortcut off, grow at most five-fold each time the chain's length
/// doubles, and every goal of the chain is proved at every length. The
/// report gives each length's counts, in all and in the joins, and its wall
/// time.
fn grows_at_most_five_fold(name: &str, chain: Generator) {
    grows_at_most_five_fold_over(name, chain, LENGTHS);
}

/// [`grows_at_most_five_fold`] over the lengths given.
fn grows_at_most_five_fold_over(name: &str, chain: Generator, lengths: [usize; 3]) {
    let mut report = Vec::new();
    let mut over = Vec::new();
    let mut previous: Option<[usize; 3]> = None;
    for k in lengths {
        let (source, goals) = chain(k);
        let started = Instant::now();
        let walked = judged(&source, Shortcuts::Off);
        let elapsed = started.elapsed();
        let proved = walked
            .invariants
            .iter()
            .filter(|(invariant, _)| invariant.starts_with("goal"))
            .all(|(_, outcome)| *outcome == Outcome::Proved);
        let posed = walked
            .invariants
            .iter()
            .filter(|(invariant, _)| invariant.starts_with("goal"))
            .count();
        assert!(
            proved && goals >= 1 && posed == goals,
            "{name} at {k}: {:?}",
            walked.invariants
        );
        let now = counts(&walked.work);
        report.push(format!(
            "{k}\t{now:?}\tjoins {:?}\t{:.3} s",
            counts(&walked.joins),
            elapsed.as_secs_f64()
        ));
        if let Some(before) = previous
            && now
                .iter()
                .zip(before)
                .any(|(now, before)| *now > 5 * before.max(1))
        {
            over.push(format!("at {k}: {now:?} after {before:?}"));
        }
        previous = Some(now);
    }
    assert!(
        over.is_empty(),
        "{name}: {}\nlength, then probes, theory calls, literals, in all and in the joins, and wall time:\n{}",
        over.join("\n"),
        report.join("\n")
    );
}

#[test]
fn a_symmetric_chain_s_work_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold("q-chainsym", chainsym);
}

#[test]
fn a_flag_chain_s_work_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold("q-flagchain", flagchain);
}

#[test]
fn a_guarded_chain_s_work_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold("q-guarded", guarded);
}

#[test]
fn a_guarded_chain_with_a_goal_at_each_join_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold("q-guarded-goals", guarded_goals);
}

#[test]
fn a_chain_with_an_invariant_at_each_step_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold("q-steps", steps);
}

/// `k` joins that each move `x` by the part `s.low`, which a join before them
/// all chose: each state form reads a value the fork holds [STATE-4].
fn moved_by_a_joined_part(k: usize) -> (String, usize) {
    let mut probe = Probe::new(
        "x0: u64, low: u64, high: u64",
        &[
            "x0 <= 1000_u64".to_owned(),
            "low <= 10_u64".to_owned(),
            "high <= 10_u64".to_owned(),
        ],
    );
    probe.line(1, "let s = Pair(low: low, high: high);");
    probe.line(1, "if coin(seed: 0_u64) {");
    probe.line(2, "set s = Pair(low: high, high: low);");
    probe.line(1, "}");
    probe.line(1, "let x = x0;");
    for i in 1..=k {
        probe.line(1, &format!("let before{i} = x;"));
        probe.line(1, &format!("if coin(seed: {i}_u64) {{"));
        probe.line(2, "set x = x + s.low;");
        probe.line(1, "}");
        probe.goal(1, &format!("x <= before{i} + s.low"));
    }
    let (source, goals) = probe.finish();
    (
        format!("struct Pair {{\n  low: u64;\n  high: u64;\n}}\n\n{source}"),
        goals,
    )
}

#[test]
fn a_chain_of_joins_that_move_by_a_joined_part_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold("moved-by-a-joined-part", moved_by_a_joined_part);
}

/// `k` joins that each may take an element off one window, whose length is
/// read after each: every read gives length <= capacity [STATE-2].
fn joined_lengths(k: usize) -> (String, usize) {
    let mut probe = Probe::new("w: &Slots<u64, 8>", &[]);
    for i in 1..=k {
        probe.line(1, &format!("let count{i} = w^.len;"));
        probe.line(1, &format!("if 1_u64 <= count{i} {{"));
        probe.line(2, &format!("let gone{i} = take_back(window: w);"));
        probe.line(1, "}");
        probe.line(1, &format!("let now{i} = w^.len;"));
        probe.goal(1, &format!("now{i} <= 8_u64"));
    }
    let (source, goals) = probe.finish();
    (
        source.replace(
            "-> result: unit pure {\n  let count1",
            "-> result: unit writes(w) {\n  let count1",
        ),
        goals,
    )
}

#[test]
fn a_chain_of_lengths_joins_chose_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold("joined-lengths", joined_lengths);
}

const NEVER: &str = "fn stop(x: u64) -> r: u64 pure contract {\n  ensures r > x;\n  ensures r <= 7_u64;\n} {\n  if x < 7_u64 {\n    return 7_u64;\n  }\n  loop {\n    continue;\n  }\n}\n\nfn between(a: u64, b: u64) -> r: u64 pure contract {\n  ensures r > a;\n  ensures r <= b;\n} {\n  if a < b {\n    return b;\n  }\n  loop {\n    continue;\n  }\n}\n\n";

/// `k` joins that each leave an input out [STATE-4], each input found
/// contradictory only once the join before it kept `x`'s version: `between`
/// contradicts its arguments only where the two products before it are one
/// value.
fn left_out(k: usize) -> (String, usize) {
    let parameters = std::iter::once("x: u64".to_owned())
        .chain((1..=k).map(|i| format!("w{i}: u64")))
        .collect::<Vec<_>>()
        .join(", ");
    let mut probe = Probe::new(&parameters, &[]);
    for i in 1..=k {
        probe.line(1, &format!("let before{i} = x *wrap w{i};"));
        probe.line(1, &format!("let y{i} = x;"));
        if i == 1 {
            probe.line(1, "if x >= 7_u64 {");
            probe.line(2, "set y1 = stop(x: x);");
        } else {
            let last = i - 1;
            probe.line(1, &format!("if coin(seed: {i}_u64) {{"));
            probe.line(
                2,
                &format!("set y{i} = between(a: before{last}, b: after{last});"),
            );
        }
        probe.line(1, "}");
        probe.line(1, &format!("let after{i} = y{i} *wrap w{i};"));
        probe.goal(1, &format!("before{i} == after{i}"));
    }
    let (source, goals) = probe.finish();
    (format!("{NEVER}{source}"), goals)
}

/// [STATE-4, DER-3] a chain of joins that each leave an input out is judged
/// in one walk: a join finds its contradictory inputs before any value after
/// it is asked for, so none is left out late, and the work grows with the
/// chain as every other chain's does.
#[test]
fn a_chain_of_joins_that_leave_an_input_out_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold("left-out", left_out);
    let (source, _) = left_out(8);
    let (kept, _) = checked(&source, "probe");
    let mut state = kept.state().expect("the state forms");
    walk(&kept, &mut state, Shortcuts::Off);
    assert_eq!(state.left_out_late, 0, "{source}");
}

/// `k` sums, each of the two before it, the last passed by an arm: computed in
/// the arm, or before the fork, which then names each of them.
fn sums(k: usize, before: bool) -> (String, usize) {
    let mut probe = Probe::new(
        "a: u64, b: u64, c: Bool",
        &["a <= 8_u64".to_owned(), "b <= 8_u64".to_owned()],
    );
    probe.line(1, "let y = a;");
    let level = if before { 1 } else { 2 };
    if !before {
        probe.line(1, "if c {");
    }
    probe.line(level, "let x0 = y;");
    probe.line(level, "let x1 = y + b;");
    for i in 2..=k {
        probe.line(level, &format!("let x{i} = x{} + x{};", i - 1, i - 2));
    }
    if before {
        probe.line(1, "if c {");
    }
    probe.line(2, &format!("set y = x{k};"));
    probe.line(1, "}");
    probe.goal(1, "y <= 10000000_u64");
    probe.finish()
}

/// How many values' terms the joins of `source` compute.
fn terms_computed(source: &str) -> usize {
    let (kept, _) = checked(source, "probe");
    let mut state = kept.state().expect("the state forms");
    // Checking the program walks it too, on this thread or a worker's.
    AFFINE_COMPUTED.with(|computed| computed.set(0));
    let walked = walk(&kept, &mut state, Shortcuts::Off);
    assert!(
        walked
            .invariants
            .iter()
            .all(|(_, outcome)| *outcome == Outcome::Proved)
            && !walked.invariants.is_empty(),
        "{source}\n{:?}",
        walked.invariants
    );
    AFFINE_COMPUTED.with(std::cell::Cell::get)
}

/// [STATE-4] a join reads each value of an input's sum once, however many
/// later sums share it: four times the sums computes at most five times the
/// values, where reading every use again took 242,786 at 24.
#[test]
fn a_join_computes_the_terms_of_each_shared_sum_once() {
    let computed = [6, 24].map(|k| terms_computed(&sums(k, false).0));
    assert!(
        computed[0] > 0 && computed[1] <= 5 * computed[0],
        "terms computed at 6 and 24 sums: {computed:?}"
    );
}

/// [STATE-4] a join opens sums its fork names down to the value a place held,
/// each once: at least the six sums, and at most five times as many for four
/// times the sums.
#[test]
fn a_join_opens_each_shared_sum_its_fork_names_once() {
    let computed = [6, 24].map(|k| terms_computed(&sums(k, true).0));
    assert!(
        computed[0] >= 6 && computed[1] <= 5 * computed[0],
        "terms computed at 6 and 24 sums: {computed:?}"
    );
}

/// `k` sums, each of the one before it and an operand of its own, all named
/// before `k` branches one after the other, of which each may pass the next
/// sum to a place that held the first operand. A choice among three then
/// takes the place or the one before it: such a choice is probed and never
/// split, so its bound by the sum rests on the change each branch's join
/// records, whose sum it must open.
fn sums_passed_in_turn(k: usize) -> (String, usize) {
    let each = |text: &dyn Fn(usize) -> String| (1..=k).map(text).collect::<String>();
    let parameters = format!(
        "a: u64{}, pick: Pick",
        each(&|i| format!(", b{i}: u64, c{i}: Bool"))
    );
    let mut requirements = vec!["a <= 8_u64".to_owned()];
    requirements.extend((1..=k).map(|i| format!("b{i} <= 8_u64")));
    let mut probe = Probe::new(&parameters, &requirements);
    probe.line(1, "let x0 = a;");
    for i in 1..=k {
        probe.line(1, &format!("let x{i} = x{} + b{i};", i - 1));
    }
    probe.line(1, "let y0 = a;");
    for i in 1..=k {
        probe.line(1, &format!("let y{i} = a;"));
        probe.line(1, &format!("if c{i} {{"));
        probe.line(2, &format!("set y{i} = x{i};"));
        probe.line(1, "}");
        probe.line(1, &format!("let z{i} = y{i};"));
        probe.line(1, "match pick {");
        probe.line(2, "First() => {");
        probe.line(2, "}");
        probe.line(2, "Second() => {");
        probe.line(3, &format!("set z{i} = y{};", i - 1));
        probe.line(2, "}");
        probe.line(2, "Third() => {");
        probe.line(2, "}");
        probe.line(1, "}");
        probe.goal(1, &format!("z{i} <= x{i}"));
    }
    let (source, goals) = probe.finish();
    (
        format!("enum Pick {{\n  First();\n  Second();\n  Third();\n}}\n\n{source}"),
        goals,
    )
}

/// [STATE-4] branch after branch, each join opens the sum it passes down to
/// the value its place held: the forms this gives, which are as long as the
/// sums, and the values opened for them grow at most five-fold when the chain
/// doubles.
#[test]
fn sums_a_chain_of_branches_passes_in_turn_grow_the_work_at_most_five_fold_when_they_double() {
    let lengths = [4, 8, 16];
    grows_at_most_five_fold_over("sums-passed-in-turn", sums_passed_in_turn, lengths);
    let computed = lengths.map(|k| terms_computed(&sums_passed_in_turn(k).0));
    assert!(
        computed[0] > 0 && computed.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
        "terms computed at {lengths:?} sums: {computed:?}"
    );
}

/// Whether a value computed from entry values is spelled depends on its
/// depth alone: sixteen operations are and seventeen are not, and each reads
/// an operand its operation uses twice once.
#[test]
fn a_value_of_shared_operands_is_read_once_at_each_depth() {
    for (depth, held) in [(16, true), (17, false)] {
        let mut probe = Probe::new("x0: u64", &[]);
        for i in 1..=depth {
            probe.line(1, &format!("let x{i} = x{} +wrap x{};", i - 1, i - 1));
        }
        probe.goal(1, &format!("x{depth} >= 1_u64"));
        let (source, _) = probe.finish();
        let (kept, records) = checked(&source, "probe");
        let mut state = kept.state().expect("the state forms");
        let (point, node) = invariant_point(&kept, "goal1");
        let goal = over_values(
            &mut state,
            point,
            formed(&records, Site::LocalInvariant, &node),
        );
        let [value] = values_of(&goal)[..] else {
            panic!("the goal names one value: {goal:?}");
        };
        ENTRY_READS.with(|reads| reads.set(0));
        assert_eq!(entry_held(&state, value), held, "{depth} operations");
        assert_eq!(
            ENTRY_READS.with(std::cell::Cell::get),
            17,
            "{depth} operations"
        );
    }
}

/// `k` branches that each exchange two references, a write through one of
/// them, and a goal on a place either may name.
fn exchanged_references(k: usize) -> (String, usize) {
    let mut probe = Probe::new("n: u64", &[]);
    for line in [
        "let a = 1_u64;",
        "let b = 2_u64;",
        "let q = &a;",
        "let r = &b;",
    ] {
        probe.line(1, line);
    }
    for step in 0..k {
        probe.line(1, &format!("let t{step} = q;"));
        probe.line(1, &format!("if n > {step}_u64 {{"));
        probe.line(2, "set q = r;");
        probe.line(2, &format!("set r = t{step};"));
        probe.line(1, "}");
    }
    probe.line(1, "set q^ = 5_u64;");
    probe.call(1, "at_least", "a", "1_u64");
    probe.finish()
}

/// [DER-1, STATE-3] a write through a reference that repeated joins give one
/// of two places is proved with trials that grow with the joins, not with
/// the paths through them.
#[test]
fn a_write_through_repeatedly_joined_references_tries_cases_with_the_joins() {
    let trials = [4, 8].map(|k| {
        let (source, _) = exchanged_references(k);
        let walked = judged(&source, Shortcuts::Off);
        assert!(
            walked
                .invariants
                .iter()
                .all(|(_, outcome)| *outcome == Outcome::Proved)
                && !walked.invariants.is_empty(),
            "at {k}: {:?}",
            walked.invariants
        );
        walked.work.trials
    });
    assert!(
        trials[1] <= 4 * trials[0].max(1),
        "trials at 4 and 8 exchanges: {trials:?}"
    );
}

const SLOTS: &str = "enum Slot {\n  Found(index: u64);\n  Second(index: u64);\n  Absent();\n}\n\nfn seven(index: u64) -> result: Slot pure contract {\n  requires index <= 7_u64;\n  ensures when Found(index: at): at <= 7_u64;\n} {\n  return Slot::Found(index: index);\n}\n\n";

/// `k` joins that each pass the enum value before or a new one, its payload
/// bounded after each.
fn enum_goals(k: usize) -> (String, usize) {
    let mut probe = Probe::new("", &[]);
    probe.line(1, "let s0 = seven(index: 1_u64);");
    for i in 1..=k {
        probe.line(1, &format!("let s{i} = if coin(seed: {i}_u64) {{"));
        probe.line(2, &format!("give s{};", i - 1));
        probe.line(1, "} else {");
        probe.line(2, "give seven(index: 2_u64);");
        probe.line(1, "}");
        probe.line(1, &format!("match s{i} {{"));
        probe.line(2, "Found(index: at) => {");
        probe.goal(3, "at <= 7_u64");
        probe.line(2, "}");
        probe.line(2, "Second(index: at) => {");
        probe.line(2, "}");
        probe.line(2, "Absent() => {");
        probe.line(2, "}");
        probe.line(1, "}");
    }
    let (text, goals) = probe.finish();
    (format!("{SLOTS}{text}"), goals)
}

fn wide_name(v: usize) -> String {
    let letter = |n: usize| char::from(b'a' + u8::try_from(n % 26).expect("a letter"));
    format!("Case{}{}", letter(v / 26), letter(v))
}

/// `k` joins, each of the struct before or a new one, whose first field a
/// relation bounds by a parameter, then a goal over each.
fn struct_chain(k: usize) -> (String, usize) {
    let mut probe = Probe::new("n: u64", &["n >= 9_u64".to_owned()]);
    probe.line(1, "let s0 = pair(a: 1_u64, n: n);");
    for i in 1..=k {
        probe.line(1, &format!("let s{i} = if coin(seed: {i}_u64) {{"));
        probe.line(2, &format!("give s{};", i - 1));
        probe.line(1, "} else {");
        probe.line(2, "give pair(a: 2_u64, n: n);");
        probe.line(1, "}");
    }
    probe.goal(1, &format!("s{k}.right <= 7_u64"));
    let (text, goals) = probe.finish();
    (
        format!(
            "struct Pair {{\n  left: u64;\n  right: u64;\n}}\n\nfn pair(a: u64, n: u64) -> result: Pair pure contract {{\n  requires a <= 7_u64;\n  requires a < n;\n  ensures result.left < n;\n  ensures result.right <= 7_u64;\n}} {{\n  return Pair(left: a, right: a);\n}}\n\n{text}"
        ),
        goals,
    )
}

/// `k` joins that each pass the enum value before or a new one, whose payload
/// is below a parameter, then a goal over the last.
fn enum_relative(k: usize) -> (String, usize) {
    let mut probe = Probe::new("n: u64", &["n >= 9_u64".to_owned()]);
    probe.line(1, "let s0 = under(index: 1_u64, n: n);");
    for i in 1..=k {
        probe.line(1, &format!("let s{i} = if coin(seed: {i}_u64) {{"));
        probe.line(2, &format!("give s{};", i - 1));
        probe.line(1, "} else {");
        probe.line(2, "give under(index: 2_u64, n: n);");
        probe.line(1, "}");
    }
    probe.line(1, &format!("match s{k} {{"));
    probe.line(2, "Found(index: at) => {");
    probe.goal(3, "at < n");
    probe.line(2, "}");
    probe.line(2, "Absent() => {");
    probe.line(2, "}");
    probe.line(1, "}");
    let (text, goals) = probe.finish();
    (
        format!(
            "enum Slot {{\n  Found(index: u64);\n  Absent();\n}}\n\nfn under(index: u64, n: u64) -> result: Slot pure contract {{\n  requires index < n;\n  ensures when Found(index: at): at < n;\n}} {{\n  return Slot::Found(index: index);\n}}\n\n{text}"
        ),
        goals,
    )
}

/// `k` joins of a struct, each of the one before or of one whose field is at
/// least the one before's: each joined field is related to every older one.
fn ladder(k: usize) -> (String, usize) {
    let mut probe = Probe::new("", &[]);
    probe.line(1, "let s0 = after(from: 1_u64);");
    for i in 1..=k {
        probe.line(1, &format!("let s{i} = if coin(seed: {i}_u64) {{"));
        probe.line(2, &format!("give s{};", i - 1));
        probe.line(1, "} else {");
        probe.line(2, &format!("give after(from: s{}.left);", i - 1));
        probe.line(1, "}");
    }
    probe.goal(1, &format!("s{k}.left >= 1_u64"));
    let (text, goals) = probe.finish();
    (
        format!(
            "struct Pair {{\n  left: u64;\n  right: u64;\n}}\n\nfn after(from: u64) -> result: Pair pure contract {{\n  ensures result.left >= from;\n}} {{\n  return Pair(left: from, right: from);\n}}\n\n{text}"
        ),
        goals,
    )
}

/// One join of an enum of `k` variants of four integers each, every input a
/// call that bounds each field of its variant.
fn enum_wide(k: usize) -> (String, usize) {
    let mut text = String::from("enum Wide {\n");
    for v in 0..k {
        let _ = writeln!(text, "  {}(a: u64, b: u64, c: u64, d: u64);", wide_name(v));
    }
    text.push_str("}\n\nfn make(n: u64) -> result: Wide pure contract {\n  requires n <= 7_u64;\n");
    for v in 0..k {
        for (at, field) in ["a", "b", "c", "d"].iter().enumerate() {
            let _ = writeln!(
                text,
                "  ensures when {}({field}: x{v}f{at}): x{v}f{at} <= {}_u64;",
                wide_name(v),
                7 + at
            );
        }
    }
    text.push_str("} {\n  return Wide::Caseaa(a: n, b: n, c: n, d: n);\n}\n\n");
    let mut probe = Probe::new("", &[]);
    probe.line(1, "let s0 = make(n: 1_u64);");
    for i in 1..=2 {
        probe.line(1, &format!("let s{i} = if coin(seed: {i}_u64) {{"));
        probe.line(2, &format!("give s{};", i - 1));
        probe.line(1, "} else {");
        probe.line(2, "give make(n: 2_u64);");
        probe.line(1, "}");
    }
    probe.line(1, "match s2 {");
    for v in 0..k {
        probe.line(
            2,
            &format!(
                "{}(a: got{v}a, b: got{v}b, c: got{v}c, d: got{v}d) => {{",
                wide_name(v)
            ),
        );
        if v == 0 {
            probe.goal(3, "got0a <= 7_u64");
        }
        probe.line(2, "}");
    }
    probe.line(1, "}");
    let (body, goals) = probe.finish();
    (format!("{text}{body}"), goals)
}

/// Two joins of a struct of `k` fields, each at most the next.
fn pair_wide(k: usize) -> (String, usize) {
    let names = (0..k)
        .map(|n| wide_name(n).to_lowercase())
        .collect::<Vec<_>>();
    let mut text = String::from("struct Wide {\n");
    for name in &names {
        let _ = writeln!(text, "  {name}: u64;");
    }
    text.push_str("}\n\nfn make(n: u64) -> result: Wide pure contract {\n");
    for two in names.windows(2) {
        let _ = writeln!(text, "  ensures result.{} <= result.{};", two[0], two[1]);
    }
    let built = names
        .iter()
        .map(|name| format!("{name}: n"))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(text, "}} {{\n  return Wide({built});\n}}\n");
    let mut probe = Probe::new("", &[]);
    probe.line(1, "let s0 = make(n: 1_u64);");
    for i in 1..=2 {
        probe.line(1, &format!("let s{i} = if coin(seed: {i}_u64) {{"));
        probe.line(2, &format!("give s{};", i - 1));
        probe.line(1, "} else {");
        probe.line(2, "give make(n: 2_u64);");
        probe.line(1, "}");
    }
    probe.goal(1, &format!("s2.{} <= s2.{}", names[0], names[1]));
    let (body, goals) = probe.finish();
    (format!("{text}{body}"), goals)
}

const OWN: &str = "fn under(n: u64) -> result: Slots<u8, 64> pure contract {\n  ensures result.len <= n;\n} {\n  let built = slots_new::<u8, 64>();\n  return move built;\n}\n\nfn step(window: &Slots<u8, 64>) -> result: unit writes(window) contract {\n  ensures window^.len >= entry(window)^.len;\n  ensures window^.len <= entry(window)^.len + 1_u64;\n} {\n  let length = window^.len;\n  let capacity = window^.cap;\n  if length < capacity {\n    place_back(window: window, value: 1_u8);\n  }\n  return unit;\n}\n\n";

const BOXED: &str = "fn under(n: u64) -> result: Box<Slots<u8>> pure contract {\n  ensures result.inner.len <= n;\n} {\n  let built = box_slots_new::<u8>(capacity: 64_u64);\n  return move built;\n}\n\nfn step(window: &Box<Slots<u8>>) -> result: unit writes(window) contract {\n  ensures window^.inner.len >= entry(window)^.inner.len;\n  ensures window^.inner.len <= entry(window)^.inner.len + 1_u64;\n} {\n  let length = window^.inner.len;\n  let capacity = window^.inner.cap;\n  if length < capacity {\n    place_back(window: &window^.inner, value: 1_u8);\n  }\n  return unit;\n}\n\n";

/// `k` joins of a container, each of the one before or of a new one whose
/// length is at most the one before's.
fn own_ladder(k: usize) -> (String, usize) {
    let mut probe = Probe::new("n: u64", &[]);
    probe.line(1, "let s0 = under(n: n);");
    for i in 1..=k {
        let last = i - 1;
        probe.line(1, &format!("let s{i} = if coin(seed: {i}_u64) {{"));
        probe.line(2, &format!("give move s{last};"));
        probe.line(1, "} else {");
        probe.line(2, &format!("let from = s{last}.len;"));
        probe.line(
            2,
            &format!("release::<Slots<u8, 64>>(value: move s{last});"),
        );
        probe.line(2, "give under(n: from);");
        probe.line(1, "}");
    }
    probe.goal(1, &format!("s{k}.len <= n"));
    let (text, goals) = probe.finish();
    (format!("{OWN}{text}"), goals)
}

/// One container that `k` branches may each make one longer, its length
/// bounded after each.
fn measure_steps(prelude: &str, len: &str, k: usize) -> (String, usize) {
    let mut probe = Probe::new("n: u64", &["n <= 1000_u64".to_owned()]);
    probe.line(1, "let x = under(n: n);");
    for i in 1..=k {
        probe.line(1, &format!("if coin(seed: {i}_u64) {{"));
        probe.line(2, "step(window: &x);");
        probe.line(1, "}");
        probe.goal(1, &format!("x.{len} <= n + {i}_u64"));
    }
    let (text, goals) = probe.finish();
    (format!("{prelude}{text}"), goals)
}

fn own_steps(k: usize) -> (String, usize) {
    measure_steps(OWN, "len", k)
}

fn box_steps(k: usize) -> (String, usize) {
    measure_steps(BOXED, "inner.len", k)
}

/// [`box_steps`] with each length read by the program before its goal: the
/// program's read states the bound of a joined length [STATE-2], as a
/// relation's does.
fn box_reads(k: usize) -> (String, usize) {
    let (source, goals) = box_steps(k);
    let mut out = String::new();
    for line in source.lines() {
        if let Some((name, limit)) = line
            .trim_start()
            .strip_prefix("invariant ")
            .and_then(|stated| stated.split_once(": x.inner.len <= "))
        {
            out.push_str(&format!(
                "  let read_{name} = x.inner.len;\n  invariant {name}: read_{name} <= {limit}\n"
            ));
        } else {
            out.push_str(line);
            out.push('\n');
        }
    }
    (out, goals)
}

/// The lengths the chains over a value's parts are judged at. At these the
/// forms STATE-4 leaves out show their growth already: 13.4-fold where a
/// binding's own integer takes the relative forms, 6.04-fold where a form
/// names an older join's value.
const PART_LENGTHS: [usize; 3] = [8, 16, 32];

#[test]
fn a_boxed_length_s_steps_grows_at_most_five_fold_when_they_double() {
    grows_at_most_five_fold_over("q-box-steps", box_steps, PART_LENGTHS);
}

#[test]
fn a_boxed_length_a_program_reads_at_each_step_grows_at_most_five_fold_when_they_double() {
    assert_eq!(box_reads(2).0.matches("let read_goal").count(), 2);
    grows_at_most_five_fold_over("q-box-reads", box_reads, PART_LENGTHS);
}

#[test]
fn an_enum_chain_with_a_goal_at_each_join_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold_over("q-enum-goals", enum_goals, PART_LENGTHS);
}

#[test]
fn a_wide_enum_s_work_grows_at_most_five_fold_when_its_variants_double() {
    grows_at_most_five_fold_over("q-enum-wide", enum_wide, PART_LENGTHS);
}

#[test]
fn a_struct_chain_s_work_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold_over("q-struct", struct_chain, PART_LENGTHS);
}

#[test]
fn a_payload_chain_below_a_parameter_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold_over("q-enum-relative", enum_relative, PART_LENGTHS);
}

#[test]
fn a_ladder_of_struct_joins_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold_over("q-ladder", ladder, PART_LENGTHS);
}

#[test]
fn a_wide_struct_of_ordered_fields_grows_at_most_five_fold_when_its_fields_double() {
    grows_at_most_five_fold_over("q-pair-wide", pair_wide, PART_LENGTHS);
}

#[test]
fn a_container_s_own_length_s_steps_grows_at_most_five_fold_when_they_double() {
    grows_at_most_five_fold_over("q-own-steps", own_steps, PART_LENGTHS);
}

#[test]
fn a_ladder_of_container_lengths_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold_over("q-own-ladder", own_ladder, PART_LENGTHS);
}

/// `k` bindings of each side of a relation, each raised by its own amount in
/// one input of a join.
fn holders(k: usize) -> (String, usize) {
    let mut probe = Probe::new(
        "x: u64, n: u64",
        &["x < n".to_owned(), "n <= 1000_u64".to_owned()],
    );
    let names = |side: &'static str| (1..=k).map(move |i| format!("{side}{i}"));
    for (side, value) in [("a", "x"), ("b", "n")] {
        for name in names(side) {
            probe.line(1, &format!("let {name} = {value};"));
        }
    }
    probe.line(1, "if coin(seed: 1_u64) {");
    for (by, name) in names("a").chain(names("b")).enumerate() {
        probe.line(2, &format!("set {name} = {name} + {}_u64;", by + 1));
    }
    probe.line(1, "}");
    probe.goal(1, "a1 < b1");
    probe.finish()
}

/// A relation over `k` values, two bindings of each, those of one value
/// raised by different amounts in one input of a join.
fn held_terms(k: usize) -> (String, usize) {
    let parameters = (1..=k).map(|i| format!("x{i}: u64, ")).collect::<String>() + "n: u64";
    let sum = (1..=k)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(" + ");
    let mut requirements = vec![format!("{sum} <= n"), "n <= 1000_u64".to_owned()];
    requirements.extend((1..=k).map(|i| format!("x{i} >= 1_u64")));
    let mut probe = Probe::new(&parameters, &requirements);
    for name in ["a", "b"] {
        for i in 1..=k {
            probe.line(1, &format!("let {name}{i} = x{i};"));
        }
    }
    probe.line(1, "if coin(seed: 1_u64) {");
    for (by, name) in [(0, "a"), (k, "b")] {
        for i in 1..=k {
            probe.line(2, &format!("set {name}{i} = {name}{i} + {}_u64;", by + i));
        }
    }
    probe.line(1, "}");
    probe.goal(1, "x1 <= a1");
    probe.finish()
}

/// The state forms a relation gives grow with the places that hold its
/// values. Where any two of its values took any of their places together,
/// the literals would grow 5.80-fold from 16 to 32 places a value and
/// 6.17-fold from 8 to 16 values.
#[test]
fn the_places_that_hold_one_value_grow_the_work_at_most_five_fold_when_they_double() {
    grows_at_most_five_fold_over("q-holders", holders, PART_LENGTHS);
}

/// `k` bindings of different values below `p` and `q` that all become `p` or
/// all `q`: one joined value with `k` values at the fork.
fn meeting(k: usize) -> (String, usize) {
    let parameters = (1..=k).map(|i| format!("x{i}: u64, ")).collect::<String>() + "p: u64, q: u64";
    let mut requirements = vec!["p <= 1000_u64".to_owned(), "q <= 1000_u64".to_owned()];
    requirements.extend((1..=k).flat_map(|i| ["p", "q"].map(|limit| format!("x{i} <= {limit}"))));
    let mut probe = Probe::new(&parameters, &requirements);
    for i in 1..=k {
        probe.line(1, &format!("let a{i} = x{i};"));
    }
    for (value, line) in [("p", "if coin(seed: 1_u64) {"), ("q", "} else {")] {
        probe.line(1, line);
        for i in 1..=k {
            probe.line(2, &format!("set a{i} = {value};"));
        }
    }
    probe.line(1, "}");
    probe.goal(1, &format!("x{k} <= a{k}"));
    probe.finish()
}

#[test]
fn the_values_that_places_with_one_joined_value_held_grow_the_work_at_most_five_fold_when_they_double()
 {
    grows_at_most_five_fold_over("q-meeting", meeting, [4, 8, 16]);
}

#[test]
fn a_relation_over_held_values_grows_the_work_at_most_five_fold_when_they_double() {
    grows_at_most_five_fold_over("q-held-terms", held_terms, [4, 8, 16]);
}

/// A struct of `width` integers, each different in every input, chosen by
/// `joins` conditions one after another, and then a goal that has nothing to
/// do with it.
fn wide(width: usize, joins: usize) -> String {
    let mut text = String::from("struct Wide {\n");
    for field in 0..width {
        let _ = writeln!(text, "  part{field}: u64;");
    }
    text.push_str("}\n\n");
    let flags = (1..=joins)
        .map(|join| format!("flag{join}: Bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(
        text,
        "fn probe({flags}, x: u64) -> result: Wide pure contract {{\n  requires x <= 1000_u64;\n}} {{"
    );
    for input in 0..=joins {
        let fields = (0..width)
            .map(|field| format!("part{field}: {}_u64", field + input))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(text, "  let b{input} = Wide({fields});");
    }
    text.push_str("  let k0 = b0;\n");
    for join in 1..=joins {
        let _ = writeln!(
            text,
            "  let k{join} = if flag{join} {{\n    give b{join};\n  }} else {{\n    give k{};\n  }}",
            join - 1
        );
    }
    let _ = writeln!(
        text,
        "  invariant goal1: x <= 2000_u64;\n  return k{joins};\n}}"
    );
    text
}

/// [STATE-4, DER-2] each part a join bounds is an atom of every later problem
/// of the function, and so are the two values of its condition. With 4 of 8
/// parts bounded, 7 joins and the goal's own value make `(4 + 2) * 7 + 1`
/// atoms, as many as the ceiling here, and an eighth join takes the goal past
/// it.
#[test]
fn the_parts_a_join_bounds_leave_an_unrelated_goal_within_the_atoms_ceiling() {
    let outcomes = [7, 8].map(|joins| {
        let (kept, _) = checked(&wide(8, joins), "probe");
        let mut state = kept
            .state()
            .expect("the state forms")
            .tried(43, Trial::default())
            .bounding(4);
        let walked = walk(&kept, &mut state, Shortcuts::On);
        walked
            .invariants
            .into_iter()
            .map(|(_, outcome)| outcome)
            .collect::<Vec<_>>()
    });
    assert_eq!(
        outcomes,
        [
            vec![Outcome::Proved],
            vec![Outcome::OverCeiling(Ceiling::Atoms)]
        ]
    );
}

/// `k` conditions no fact decides, each reached where the one before holds.
fn guarded_conditions(k: usize) -> (String, usize) {
    let parameters = (0..=k)
        .map(|j| format!("x{j}: u64"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut probe = Probe::new(&parameters, &[]);
    for j in 1..=k {
        probe.line(1, &format!("if x{} >= x{j} {{", j - 1));
        probe.line(2, "return unit;");
        probe.line(1, "}");
    }
    probe.goal(1, &format!("x{} < x{k}", k - 1));
    probe.finish()
}

/// A condition of `k` nested truth rows, both operands of each the one row
/// below it.
fn shared_rows(k: usize) -> (String, usize) {
    let mut probe = Probe::new("x: u64, y: u64", &["x <= 7_u64".to_owned()]);
    probe.line(1, "let c0 = x < y;");
    for j in 1..=k {
        probe.line(1, &format!("let c{j} = band(c{0}, c{0});", j - 1));
    }
    probe.line(1, &format!("if c{k} {{"));
    probe.line(2, "return unit;");
    probe.line(1, "}");
    probe.goal(1, "x <= 7_u64");
    probe.finish()
}

/// A test of the equality of two enums of `k` variants with a payload each,
/// which fails in one way for each variant.
fn enum_equality(k: usize) -> (String, usize) {
    let mut text = String::from("enum Wide {\n");
    for v in 0..k {
        let _ = writeln!(text, "  {}(at: u64);", wide_name(v));
    }
    text.push_str("}\n\n");
    let mut probe = Probe::new("a: Wide, b: Wide, x: u64", &["x <= 7_u64".to_owned()]);
    probe.line(1, "if a == b {");
    probe.line(2, "return unit;");
    probe.line(1, "}");
    probe.goal(1, "x <= 7_u64");
    let (body, goals) = probe.finish();
    text.push_str(&body);
    (text, goals)
}

/// A condition of `k` flags known true and one that is not known.
fn known_parts(k: usize) -> (String, usize) {
    parts(k, k)
}

/// A condition of `k + 1` flags all known true, whose rejection names the
/// facts that decide it.
fn all_parts_known(k: usize) -> (String, usize) {
    parts(k, k + 1)
}

/// A condition of `k + 1` flags, the first `known` of them known true.
fn parts(k: usize, known: usize) -> (String, usize) {
    let parameters = (0..=k)
        .map(|j| format!("p{j}: Bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut probe = Probe::new(&format!("{parameters}, x: u64"), &["x <= 7_u64".to_owned()]);
    for j in 0..known {
        probe.line(1, &format!("if bnot(p{j}) {{"));
        probe.line(2, "return unit;");
        probe.line(1, "}");
    }
    probe.line(1, "let c1 = band(p0, p1);");
    for j in 2..=k {
        probe.line(1, &format!("let c{j} = band(c{}, p{j});", j - 1));
    }
    probe.goal(1, "x <= 7_u64");
    probe.line(1, &format!("if c{k} {{"));
    probe.line(2, "return unit;");
    probe.line(1, "}");
    probe.finish()
}

/// A condition of `k` nested rows, `band` and `bor` by turns, over flags of
/// which none is known.
fn alternating_rows(k: usize) -> (String, usize) {
    alternating(k, false)
}

/// The same rows, each flag of a `band` known true and each of a `bor`
/// unknown, so that every row is decided through the one below it.
fn decided_alternating_rows(k: usize) -> (String, usize) {
    alternating(k, true)
}

/// A condition of `k` nested rows, `band` and `bor` by turns, the first flag
/// and the flags of the `band`s known true where `known`.
fn alternating(k: usize, known: bool) -> (String, usize) {
    let parameters = (0..=k)
        .map(|j| format!("p{j}: Bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut probe = Probe::new(&format!("{parameters}, x: u64"), &["x <= 7_u64".to_owned()]);
    if known {
        for j in (0..=k).step_by(2) {
            probe.line(1, &format!("if bnot(p{j}) {{"));
            probe.line(2, "return unit;");
            probe.line(1, "}");
        }
    }
    probe.line(1, "let c1 = bor(p0, p1);");
    for j in 2..=k {
        let row = if j % 2 == 0 { "band" } else { "bor" };
        probe.line(1, &format!("let c{j} = {row}(c{}, p{j});", j - 1));
    }
    probe.line(1, &format!("if c{k} {{"));
    probe.line(2, "return unit;");
    probe.line(1, "}");
    probe.goal(1, "x <= 7_u64");
    probe.finish()
}

/// [DER-3] each known part of a combination is one question of the basis.
#[test]
fn a_condition_of_known_parts_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold("known-parts", known_parts);
}

/// [OP-5, DIAG-1] leaving a fact out asks again only the parts it decides, so
/// the facts named for a combination of known parts cost no more than its
/// judgment.
#[test]
fn a_decided_condition_of_known_parts_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold("all-parts-known", all_parts_known);
}

/// [DER-3] a combination nested in another is asked once, not once for each
/// way the rows above it hold.
#[test]
fn a_condition_of_alternating_rows_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold("alternating-rows", alternating_rows);
}

/// [OP-5, DIAG-1] leaving a fact out asks a disjunction above it nothing it
/// has already failed to give, so the facts named for nested rows cost no more
/// than their judgment.
#[test]
fn a_decided_condition_of_alternating_rows_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold("decided-alternating-rows", decided_alternating_rows);
}

/// [OP-5, DER-3] the judgment of each condition of a chain reads the facts
/// before it once.
#[test]
fn a_chain_of_guarded_conditions_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold("guarded-conditions", guarded_conditions);
}

/// [OP-5, STATE-2] a truth value two operands share is read once, so the
/// rows above it do not double the work.
#[test]
fn a_condition_of_shared_truth_rows_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold_over("shared-rows", shared_rows, [4, 8, 16]);
}

/// [OP-5, DER-3] the basis takes no case, so the ways an equality fails are
/// not multiplied.
#[test]
fn a_condition_over_an_enum_s_equality_grows_at_most_five_fold_when_it_doubles() {
    grows_at_most_five_fold("enum-equality", enum_equality);
}

/// `k` joins that each may set a struct's two fields to the length and the
/// capacity of a window the arm reads: the length's bound gives each join the
/// order of the two fields [STATE-2, STATE-4].
fn measured_pair(k: usize) -> (String, usize) {
    let parameters = (0..k)
        .map(|i| format!("a{i}: &Slots<u64>"))
        .collect::<Vec<_>>()
        .join(", ");
    let effects = (0..k)
        .map(|i| format!("reads(a{i}.cap), reads(a{i}.len)"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut probe = Probe::new(&parameters, &[]);
    probe.line(1, "let s0 = Both(n: 0_u64, most: 0_u64);");
    for i in 1..=k {
        let last = i - 1;
        probe.line(1, &format!("let s{i} = if coin(seed: {i}_u64) {{"));
        probe.line(2, &format!("let m{i} = a{last}^.len;"));
        probe.line(2, &format!("let k{i} = a{last}^.cap;"));
        probe.line(2, &format!("give Both(n: m{i}, most: k{i});"));
        probe.line(1, "} else {");
        probe.line(2, &format!("give s{last};"));
        probe.line(1, "}");
        probe.goal(1, &format!("s{i}.n <= s{i}.most"));
    }
    let (text, goals) = probe.finish();
    let pure = format!("fn probe({parameters}) -> result: unit pure");
    assert!(text.contains(&pure));
    let text = text.replacen(
        &pure,
        &format!("fn probe({parameters}) -> result: unit {effects}"),
        1,
    );
    (
        format!("struct Both {{\n  n: u64;\n  most: u64;\n}}\n\n{text}"),
        goals,
    )
}

#[test]
fn fields_set_to_a_length_and_its_capacity_grow_the_work_at_most_five_fold_when_the_joins_double() {
    grows_at_most_five_fold_over("measured-pair", measured_pair, PART_LENGTHS);
}

/// `k` joins that each may choose another window, with an invariant in the
/// arm that reads its length: no statement reads a length, so each bound is
/// one a relation's read states [STATE-2].
fn lengths_relations_read(k: usize) -> (String, usize) {
    let parameters = (0..=k)
        .map(|i| format!("a{i}: &Slots<u64>"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut probe = Probe::new(&parameters, &[]);
    probe.line(1, "let w = a0;");
    for i in 1..=k {
        probe.line(1, &format!("if coin(seed: {i}_u64) {{"));
        probe.line(2, &format!("set w = a{i};"));
        probe.line(2, &format!("invariant seen{i}: 0_u64 <= w^.len;"));
        probe.line(1, "}");
        probe.goal(1, "w^.len <= w^.cap");
    }
    probe.finish()
}

#[test]
fn lengths_only_relations_read_grow_the_work_at_most_five_fold_when_the_joins_double() {
    grows_at_most_five_fold_over(
        "lengths-relations-read",
        lengths_relations_read,
        PART_LENGTHS,
    );
}

const PERHAPS: &str = "fn perhaps(n: u64) -> result: Option<Ring<u64, 8>> pure contract {\n  ensures when Some(value: got): got.head <= 100_u64;\n} {\n  let made = ring_new::<u64, 8>();\n  return Some<Ring<u64, 8>>(value: move made);\n}\n\n";

/// `k` calls whose routed postcondition each reads the head of the ring it
/// returns, and after each a join that takes that result or the one before:
/// each such read states its bound where the result holds the ring [STATE-2].
fn routed_reads(k: usize) -> (String, usize) {
    let mut probe = Probe::new("", &[]);
    probe.line(1, "let s0 = perhaps(n: 0_u64);");
    for i in 1..=k {
        let last = i - 1;
        probe.line(1, &format!("let s{i} = if coin(seed: {i}_u64) {{"));
        probe.line(
            2,
            &format!("release::<Option<Ring<u64, 8>>>(value: move s{last});"),
        );
        probe.line(2, &format!("let r{i} = perhaps(n: {i}_u64);"));
        probe.line(2, &format!("give move r{i};"));
        probe.line(1, "} else {");
        probe.line(2, &format!("give move s{last};"));
        probe.line(1, "}");
    }
    probe.line(1, &format!("let view = &s{k};"));
    probe.line(1, "match view^ {");
    probe.line(2, "Some(value: x) => {");
    probe.goal(3, "x^.head <= 8_u64");
    probe.line(2, "}");
    probe.line(2, "None() => {");
    probe.line(2, "}");
    probe.line(1, "}");
    let (text, goals) = probe.finish();
    (format!("{PERHAPS}{text}"), goals)
}

#[test]
fn heads_routed_postconditions_read_grow_the_work_at_most_five_fold_when_the_joins_double() {
    grows_at_most_five_fold_over("routed-reads", routed_reads, PART_LENGTHS);
}

/// `k` calls of the function `callee` declares, each result matched apart.
fn separate_results(callee: &str, k: usize) -> String {
    let mut probe = Probe::new("", &[]);
    for i in 1..=k {
        probe.line(1, &format!("let r{i} = perhaps(n: {i}_u64);"));
        probe.line(1, &format!("let v{i} = &r{i};"));
        probe.line(1, &format!("match v{i}^ {{"));
        probe.line(2, "Some(value: x) => {");
        probe.goal(3, "x^.head <= 8_u64");
        probe.line(2, "}");
        probe.line(2, "None() => {");
        probe.line(2, "}");
        probe.line(1, "}");
    }
    format!("{callee}{}", probe.finish().0)
}

/// [STATE-2, CALL-6] what a routed postcondition's read of a head adds, its
/// bound included, is one amount for each call: the literals beyond those of
/// the same calls with no postcondition. The calls themselves grow the work
/// faster than that, with or without it.
#[test]
fn a_routed_postcondition_s_read_of_a_head_adds_at_most_two_and_a_half_fold_when_the_calls_double()
{
    let bare = PERHAPS.replace(
        " contract {\n  ensures when Some(value: got): got.head <= 100_u64;\n} {",
        " {",
    );
    assert_ne!(bare, PERHAPS);
    let literals = |callee: &str, k: usize| {
        let walked = judged(&separate_results(callee, k), Shortcuts::Off);
        let proved = walked
            .invariants
            .iter()
            .filter(|(_, outcome)| *outcome == Outcome::Proved)
            .count();
        assert_eq!(proved, k, "{:?}", walked.invariants);
        counts(&walked.work)[2]
    };
    let added = PART_LENGTHS.map(|k| literals(PERHAPS, k).saturating_sub(literals(&bare, k)));
    assert!(added[0] > 0, "the postcondition adds nothing: {added:?}");
    assert!(
        added.windows(2).all(|pair| 2 * pair[1] <= 5 * pair[0]),
        "the added literals: {added:?}"
    );
}
