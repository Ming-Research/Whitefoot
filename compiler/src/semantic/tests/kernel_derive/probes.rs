//! [DER-1, STATE-4] the probes of the derivation study (#450) and of the
//! join rule's revision (#787), each written again here at its size, with
//! every call's requirement over its arguments stated as a local invariant
//! just before the call, judged with the facts the test-only stand-in gives;
//! and six chains of growing length, whose work in the derivation and the
//! joins grows at most five-fold when the length doubles. The probes are
//! judged with the shortcut on, so the whole problem's search judges each
//! answer it gives again; the chains are judged with it off, so that their
//! counts are the search's.

use std::fmt::Write as _;
use std::time::Instant;

use crate::semantic::kernel::derive::join::AFFINE_COMPUTED;
use crate::semantic::kernel::derive::search::Work;
use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::relation::recording::Site;
use crate::semantic::kernel::sources::payloads::{ENTRY_READS, entry_held};

use super::{checked, formed, invariant_point, over_values, values_of};
use super::invariants::{Walked, walk};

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
    let mut probe = Probe::new("x0: u64, n: u64", &["x0 <= n".to_owned(), "n <= 1000_u64".to_owned()]);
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
    let mut probe = Probe::new("x0: u64, n: u64", &["x0 <= n".to_owned(), "n <= 1000_u64".to_owned()]);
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
    let mut probe = Probe::new("lo0: u64, hi0: u64", &["lo0 <= hi0".to_owned(), "hi0 <= 1000_u64".to_owned()]);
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
    let mut probe = Probe::new("len0: u64", &[format!("len0 >= {k}_u64"), "len0 <= 1000_u64".to_owned()]);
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
        let mut probe = Probe::new("lo0: u64, hi0: u64", &["lo0 + 3_u64 <= hi0".to_owned(), "hi0 <= 1000_u64".to_owned()]);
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

/// A kept form over a value no join joins, read after `keeping` joins that
/// each take `x` down by one or keep it (#787's plan review): `x0 + 3 <= w`
/// gives `w - x >= 3` at every join, and each of two later joins gives
/// `w - x` or 3. The draft before #787 records the kept form at each join
/// and each later join reads the last one; the goal needs both later joins'
/// bounds.
fn reread_far(keeping: usize) -> (String, usize) {
    let mut probe = Probe::new(
        "x0: u64, w: u64",
        &["x0 >= 3_u64".to_owned(), "x0 + 3_u64 <= w".to_owned(), "w <= 1000_u64".to_owned()],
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

/// `reread`'s programs with each arm moving its places so that the form
/// keeps its constant, its margin 0, where `reread` has the margin 1: with
/// one place, `x` taken down by one; with two, `lo` down and `hi` up. The
/// draft before #787 records the first join's bound at the fact's constant
/// and each later join reads it, as it reads `reread`'s; the goal needs both
/// later joins' bounds.
fn reread_kept(two: bool) -> (String, usize) {
    if two {
        let mut probe = Probe::new(
            "lo0: u64, hi0: u64",
            &["lo0 >= 1_u64".to_owned(), "lo0 + 3_u64 <= hi0".to_owned(), "hi0 <= 1000_u64".to_owned()],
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
    let mut probe = Probe::new("x0: u64", &["x0 >= 1_u64".to_owned(), "x0 <= 10_u64".to_owned()]);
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
    let groups = if y_first { [("okx", "y"), ("oky", "w")] } else { [("oky", "w"), ("okx", "y")] };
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
    let parameters = (1..=k).map(|j| format!("i{j}: u64, len{j}: u64")).collect::<Vec<_>>().join(", ");
    let requirements = (1..=k).map(|j| format!("i{j} <= 1000_u64")).collect::<Vec<_>>();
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
    let parameters = (1..=k).map(|j| format!("y{j}: u64, z{j}: u64")).collect::<Vec<_>>().join(", ");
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
    let mut probe = Probe::new("lo0: u64, hi0: u64", &["lo0 <= hi0".to_owned(), "hi0 <= 1000_u64".to_owned()]);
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
    let requirements = (0..m).map(|i| format!("a{i} <= 100_u64")).collect::<Vec<_>>();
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
    let mut probe = Probe::new("y1: u64, y2: u64, other: u64", &["other <= 10_u64".to_owned()]);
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
    assert_eq!(reached, goals, "every goal is judged: {:?}\n{source}", walked.invariants);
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
        .filter(|(invariant, outcome)| !invariant.starts_with("goal") && *outcome != Outcome::Proved)
        .collect::<Vec<_>>();
    assert!(proved == expected && own.is_empty(), "proved {proved}, expected {expected}: {outcomes:?}\n{source}");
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
    // The testing of #787: `reread`'s programs with the margin 0, which the
    // draft before #787 proves; #787 `equal-bound` option 1 chose to keep
    // proved what the draft proves.
    q_reread_kept_k2: reread_kept(false) => true;
    q_reread_kept_two_k2: reread_kept(true) => true;
    // #787's plan review: a kept form over a value no join joins, which
    // the draft before #787 proves after two and after three keeping joins.
    // A join records such a form under no rule of #787, so after three the
    // chain of movement bounds back to the fact at the first fork breaks;
    // #787 `far-kept-form` option 1 accepts that loss.
    q_reread_far_k2: reread_far(2) => true;
    q_reread_far_k3: reread_far(3) => false;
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
    assert!(proved > 0, "the shortcut proves none of the probes' obligations");
}

/// Probes, theory-step calls and literals handed to the theory step, the
/// joins' included.
fn counts(work: &Work) -> [usize; 3] {
    [
        work.probes_root + work.probes_below,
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
    let mut report = Vec::new();
    let mut over = Vec::new();
    let mut previous: Option<[usize; 3]> = None;
    for k in LENGTHS {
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
        assert!(proved && goals >= 1 && posed == goals, "{name} at {k}: {:?}", walked.invariants);
        let now = counts(&walked.work);
        report.push(format!(
            "{k}\t{now:?}\tjoins {:?}\t{:.3} s",
            counts(&walked.joins),
            elapsed.as_secs_f64()
        ));
        if let Some(before) = previous
            && now.iter().zip(before).any(|(now, before)| *now > 5 * before.max(1))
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
            probe.line(2, &format!("set y{i} = between(a: before{last}, b: after{last});"));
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

/// `k` sums inside an arm, each of the two before it.
fn sums(k: usize) -> (String, usize) {
    let mut probe = Probe::new("a: u64, b: u64, c: Bool", &["a <= 8_u64".to_owned(), "b <= 8_u64".to_owned()]);
    probe.line(1, "let y = a;");
    probe.line(1, "if c {");
    probe.line(2, "let x0 = y;");
    probe.line(2, "let x1 = y + b;");
    for i in 2..=k {
        probe.line(2, &format!("let x{i} = x{} + x{};", i - 1, i - 2));
    }
    probe.line(2, &format!("set y = x{k};"));
    probe.line(1, "}");
    probe.goal(1, "y <= 10000000_u64");
    probe.finish()
}

/// [STATE-4] a join reads each value of an input's sum once, however many
/// later sums share it: four times the sums computes at most five times the
/// values, where reading every use again took 242,786 at 24.
#[test]
fn a_join_computes_the_terms_of_each_shared_sum_once() {
    let computed = [6, 24].map(|k| {
        let (source, _) = sums(k);
        let (kept, _) = checked(&source, "probe");
        let mut state = kept.state().expect("the state forms");
        // Checking the program walks it too, on this thread or a worker's.
        AFFINE_COMPUTED.with(|computed| computed.set(0));
        let walked = walk(&kept, &mut state, Shortcuts::Off);
        assert!(
            walked.invariants.iter().all(|(_, outcome)| *outcome == Outcome::Proved) && !walked.invariants.is_empty(),
            "at {k}: {:?}",
            walked.invariants
        );
        AFFINE_COMPUTED.with(std::cell::Cell::get)
    });
    assert!(computed[0] > 0 && computed[1] <= 5 * computed[0], "terms computed at 6 and 24 sums: {computed:?}");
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
        let goal = over_values(&mut state, point, formed(&records, Site::LocalInvariant, &node));
        let [value] = values_of(&goal)[..] else {
            panic!("the goal names one value: {goal:?}");
        };
        ENTRY_READS.with(|reads| reads.set(0));
        assert_eq!(entry_held(&state, value), held, "{depth} operations");
        assert_eq!(ENTRY_READS.with(std::cell::Cell::get), 17, "{depth} operations");
    }
}

/// `k` branches that each exchange two references, a write through one of
/// them, and a goal on a place either may name.
fn exchanged_references(k: usize) -> (String, usize) {
    let mut probe = Probe::new("n: u64", &[]);
    for line in ["let a = 1_u64;", "let b = 2_u64;", "let q = &a;", "let r = &b;"] {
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
/// of two places is proved with splits that grow with the joins, not with
/// the paths through them.
#[test]
fn a_write_through_repeatedly_joined_references_splits_with_the_joins() {
    let splits = [4, 8].map(|k| {
        let (source, _) = exchanged_references(k);
        let walked = judged(&source, Shortcuts::Off);
        assert!(
            walked.invariants.iter().all(|(_, outcome)| *outcome == Outcome::Proved) && !walked.invariants.is_empty(),
            "at {k}: {:?}",
            walked.invariants
        );
        walked.work.splits
    });
    assert!(splits[1] <= 4 * splits[0].max(1), "splits at 4 and 8 exchanges: {splits:?}");
}
