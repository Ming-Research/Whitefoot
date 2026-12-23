//! Temporary probes of #1767.
use super::*;
fn show(name: &str, source: &str) {
    let text = format!("{source}{MAIN}");
    let Ok((outcome, groups)) = std::panic::catch_unwind(|| judged(&text)) else {
        println!("PROBE ==== {name}: panicked");
        return;
    };
    println!("PROBE ==== {name}: active {}", outcome.chars().take(700).collect::<String>());
    for group in groups.iter() {
        for record in &group.functions {
            match &record.permissions {
                Ok(permissions) => for counted in &permissions.loops { println!("PROBE    new loop {} apart {:?}", kind(&counted.verdict), counted.apart.as_ref().map(|apart| format!("{apart:?}").chars().take(300).collect::<String>())); },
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
    show("PLAIN", r#"fn once(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires 1_u64 <= out^.len;
} {
  for (
    k in 0_u64..count,
    apart(i, j) {
    }
  ) {
    invariant first: k <= 0_u64;
    set out^[0_u64] = k;
    loop @spin {
      let idle = 0_u64;
    }
  }
  return 0_u64;
}
"#);
    show("STEPS", r#"fn once(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires 1_u64 <= out^.len;
} {
  for (
    k in 0_u64..count,
    apart(i, j) {
      use first(i);
      use first(j);
    }
  ) {
    invariant first: k <= 0_u64;
    set out^[0_u64] = k;
    loop @spin {
      let idle = 0_u64;
    }
  }
  return 0_u64;
}
"#);
    show("NO_INVARIANT", r#"fn once(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires 1_u64 <= out^.len;
} {
  for (
    k in 0_u64..count,
    apart(i, j) {
    }
  ) {
    set out^[0_u64] = k;
    loop @spin {
      let idle = 0_u64;
    }
  }
  return 0_u64;
}
"#);
    show("OWN_INDEX", r#"fn once(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= out^.len;
} {
  for (
    k in 0_u64..count,
    apart(i, j) {
    }
  ) {
    set out^[k] = k;
    loop @spin {
      let idle = 0_u64;
    }
  }
  return 0_u64;
}
"#);
    show("NO_APART", r#"fn once(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires 1_u64 <= out^.len;
} {
  for (k in 0_u64..count) {
    invariant first: k <= 0_u64;
    set out^[0_u64] = k;
    loop @spin {
      let idle = 0_u64;
    }
  }
  return 0_u64;
}
"#);
    panic!("show the probe's output");
}
