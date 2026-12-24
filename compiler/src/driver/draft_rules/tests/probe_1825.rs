//! Probes of item 1825, removed before the work ends.
use super::judge;
use crate::RuleSet;

fn said(name: &str, source: &str, out: &mut String) {
    for rules in [RuleSet::Active, RuleSet::Draft] {
        let verdict = match judge(source, rules) {
            Ok(()) => "accepted".to_owned(),
            Err(failure) => format!("{failure}"),
        };
        out.push_str(&format!("## {name} {rules:?}: {verdict}\n"));
    }
}

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

fn mix(structure: &str, capacity: u32, bound: &str) -> String {
    format!(
        "{structure}
fn turn<{bound}>(part: &Slots<T, {capacity}>, left: u64, right: u64) -> result: unit writes(part) contract {{
  requires left < part^.len;
  requires right < part^.len;
}} {{
  swap(first: &part^[left], second: &part^[right]);
  return unit;
}}

fn use_it() -> result: unit pure {{
  let w = slots_new::<Sealed, {capacity}>();
  if 1_u64 < w.len {{
    turn::<Sealed>(part: &w, left: 0_u64, right: 1_u64);
  }}
  return unit;
}}
{MAIN}"
    )
}

#[test]
fn probe_1825_swap() {
    let held = "struct Sealed {\n  value: u64;\n  invariant small(it): it.value <= 30_u64;\n}\n";
    let plain = "struct Sealed {\n  value: u64;\n}\n";
    let mut out = String::new();
    said("invariant", &mix(held, 4, "T"), &mut out);
    said("plain", &mix(plain, 4, "T"), &mut out);
    said("plain-16", &mix(plain, 16, "T"), &mut out);
    said("invariant-drop", &mix(held, 4, "T: drop"), &mut out);
    said("invariant-nocopy", &mix(&format!("nocopy {held}"), 4, "T"), &mut out);
    said("plain-nocopy", &mix(&format!("nocopy {plain}"), 4, "T"), &mut out);
    panic!("{out}");
}

#[test]
fn probe_1825_frozen() {
    let held = "struct Sealed {\n  value: u64;\n  invariant small(it): it.value <= 30_u64;\n}\n\nfn look(it: &Sealed) -> result: unit pure {\n  return unit;\n}\n";
    let mut out = String::new();
    said("reference", &format!("{held}\nfn reader(f: &Frozen<Sealed>) -> result: unit pure {{\n  look(it: &f^.inner);\n  return unit;\n}}\n{MAIN}"), &mut out);
    said("owned", &format!("{held}\nfn reader(f: Frozen<Sealed>) -> result: unit pure {{\n  look(it: &f.inner);\n  return unit;\n}}\n{MAIN}"), &mut out);
    said("field", &format!("{held}\nfn reader(f: &Frozen<Sealed>, t: &Array<u8, 31>) -> result: u8 reads(f), reads(t) {{\n  let at = f^.inner.value;\n  let got = t^[at];\n  return got;\n}}\n{MAIN}"), &mut out);
    said("broken-at-creation", &format!("{held}\nfn make() -> result: unit pure {{\n  let s = Sealed(value: 3_u64);\n  set s.value = 31_u64;\n  let f = frozen_new::<Sealed>(value: s);\n  return unit;\n}}\n{MAIN}"), &mut out);
    said("share", &format!("{held}\nfn make(s: Sealed) -> result: unit pure {{\n  let f = frozen_new::<Sealed>(value: s);\n  let g = frozen_share(frozen: &f);\n  look(it: &g.inner);\n  return unit;\n}}\n{MAIN}"), &mut out);
    panic!("{out}");
}
