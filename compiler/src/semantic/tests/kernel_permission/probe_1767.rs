//! Temporary probes of #1767.
use super::*;
fn show(name: &str, source: &str) {
    let (outcome, groups) = judged(&format!("{source}{MAIN}"));
    println!("PROBE ==== {name}: active {}", &outcome[..outcome.len().min(400)]);
    for group in groups.iter().filter(|group| group.old.is_some()) {
        for record in &group.functions {
            println!("PROBE -- {}", record.function);
            match &record.permissions {
                Ok(permissions) => for counted in &permissions.loops { println!("PROBE    obl {}", counted.probe); } if true { for line in lines(permissions, |node| record.spell(node)) { println!("PROBE    new {line}"); } },
                Err(failure) => println!("PROBE    fails {failure:?}"),
            }
        }
        for old in group.old.iter().flatten().filter(|old| old.key.function != "main") {
            println!("PROBE    old {} {} {} {}", old.key.function, old.key.role, old.key.node, old.granted);
        }
    }
}
#[test]
fn probe_1767() {
    show("LOOP_REBIND_APART", r#"fn moved(v: &[u64], out: &[u64]) -> result: unit reads(v), writes(out) contract {
  requires v^.len == out^.len;
  requires 1_u64 <= v^.len;
} {
  let n = v^.len;
  let p = &v^[0_u64];
  for (
    i in 0_u64..n,
    apart(a, b) {
    }
  ) {
    let seen = p^;
    set out^[i] = seen;
    set p = &v^[i];
  }
  return unit;
}
"#);
    show("LOOP_INNER_REBIND", r#"fn own(v: &[u64], out: &[u64]) -> result: unit reads(v), writes(out) contract {
  requires v^.len == out^.len;
} {
  let n = v^.len;
  for (
    i in 0_u64..n,
    apart(a, b) {
    }
  ) {
    let p = &v^[i];
    set p = &v^[0_u64];
    let seen = p^;
    set out^[i] = seen;
  }
  return unit;
}
"#);
}
