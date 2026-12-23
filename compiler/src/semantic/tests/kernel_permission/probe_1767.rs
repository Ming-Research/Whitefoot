//! Temporary probes of #1767.
use super::*;
fn show(name: &str, source: &str) {
    let (outcome, groups) = judged(&format!("{source}{MAIN}"));
    println!("PROBE ==== {name}: active {}", &outcome[..outcome.len().min(900)]);
    for group in groups.iter() {
        for record in &group.functions {
            println!("PROBE -- {} (old {})", record.function, group.old.is_some());
            match &record.permissions {
                Ok(permissions) => { for counted in &permissions.loops { println!("PROBE    obl {}", counted.probe); } for line in lines(permissions, |node| record.spell(node)) { println!("PROBE    new {line}"); } },
                Err(failure) => println!("PROBE    fails {failure:?}"),
            }
        }
        for old in group.old.iter().flatten().filter(|old| old.key.function != "main") {
            println!("PROBE    old {} {} {} {}", old.key.function, old.key.role, old.key.node, old.granted);
        }
    }
}


/// `v` is bounded only by the header's `low`; what the form in FORM needs is
/// the only thing in the body that would bound it.
fn formed(goal: &str, form: &str, own: bool) -> String {
    let (requires, header) = if own {
        (String::new(), format!("    invariant forall low(x in 0_u64..k): seen^[x] {goal},\n"))
    } else {
        (format!("  requires forall low(x in 0_u64..count): seen^[x] {goal};\n"), String::new())
    };
    let not = if goal == "== 1_u64" { "!= 1_u64" } else { "> 9_u64" };
    format!("fn trail(count: u64, seen: &[u64], order: &[u64], out: &[u64]) -> result: u64 reads(seen), reads(order), writes(out) contract {{
  requires count <= seen^.len;
  requires count <= 1000_u64;
  requires 9_u64 <= order^.len;
{requires}}} {{
  for (
    k in 0_u64..count,
{header}    apart(i, j) {{
    }}
  ) {{
    if 0_u64 < k {{
      let before = k - 1_u64;
      let v = seen^[before];
{form}    }}
    let here = seen^[k];
    let some = order^[0_u64];
    if here {not} {{
      loop @spin {{
        let idle = 0_u64;
      }}
    }}
  }}
  return 0_u64;
}}
")
}

#[test]
fn probe_1767_domains() {
    let wide = "      let base = k * 256_u64;\n      let at = base +wrap v;\n      if at < out^.len {\n        set out^[at] = k;\n      }\n";
    let near = |form: &str| format!("      if v <= 1_u64 {{\n{form}        let at = k +wrap v;\n        if at < out^.len {{\n          set out^[at] = k;\n        }}\n      }}\n");
    let taken = near("        let own = slots_new::<u64, 4>();\n        for (\n          r in 0_u64..v,\n          invariant grown: own.len == r\n        ) {\n          place_back(window: &own, value: r);\n        }\n        let popped = take_back(window: &own);\n");
    for (name, goal, form) in [
        ("none", "<= 9_u64", wide.to_owned()),
        ("difference", "<= 9_u64", format!("      let rest = 9_u64 - v;\n{wide}")),
        ("cvt", "<= 9_u64", format!("      let narrow = cvt::<u64, u8>(v);\n{wide}")),
        ("range", "<= 9_u64", format!("      let part = &order^[v..9_u64];\n      let n = part^.len;\n{wide}")),
        ("product", "<= 9_u64", format!("      let big = v * 72057594037927936_u64;\n{wide}")),
        ("remainder", "== 1_u64", near("        let rest = 5_u64 % v;\n")),
        ("take_back", "== 1_u64", taken.clone()),
    ] {
        show(&format!("DOMAIN {name} header, WANT rejected"), &formed(goal, &form, true));
        show(&format!("DOMAIN {name} requires, WANT holds"), &formed(goal, &form, false));
    }
}
