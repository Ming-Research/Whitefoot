//! Temporary probes of #1767.
use super::*;
fn show(name: &str, source: &str) {
    let text = format!("{source}{MAIN}");
    let Ok((outcome, groups)) = std::panic::catch_unwind(|| judged(&text)) else {
        println!("PROBE ==== {name}: panicked");
        return;
    };
    println!("PROBE ==== {name}: active {}", &outcome[..outcome.len().min(900)]);
    for group in groups.iter() {
        for record in &group.functions {
            println!("PROBE -- {} (old {})", record.function, group.old.is_some());
            match &record.permissions {
                Ok(permissions) => { for line in lines(permissions, |node| record.spell(node)) { println!("PROBE    new {line}"); } for counted in &permissions.loops { println!("PROBE    obl {}", counted.probe); } },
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
    show("ONCE", r#"fn once(count: u64, data: &[u64]) -> result: u64 reads(data) contract {
  requires 1_u64 <= data^.len;
} {
  for (k in 0_u64..count) {
    let v = data^[k];
    loop @spin {
      let idle = 0_u64;
    }
  }
  return 0_u64;
}
"#);
    show("ONCE_KEPT", r#"fn once(count: u64, data: &[u64]) -> result: u64 reads(data) contract {
  requires count <= data^.len;
} {
  for (k in 0_u64..count) {
    let v = data^[k];
    loop @spin {
      let idle = 0_u64;
    }
  }
  return 0_u64;
}
"#);
    show("ONCE_NESTED", r#"fn once(count: u64, n: u64, seen: &[u64], data: &[u64]) -> result: u64 reads(seen), reads(data) contract {
  requires n <= seen^.len;
  requires forall first(x in 0_u64..1_u64): seen^[x] < data^.len;
} {
  for (k in 0_u64..count) {
    for (
      j in 0_u64..n,
      invariant forall low(x in 0_u64..j): seen^[x] < data^.len
    ) {
      if k < j {
        let at = seen^[k];
        let v = data^[at];
      }
      let near = seen^[j];
      if near >= data^.len {
        loop @halt {
          let idle = 0_u64;
        }
      }
    }
    loop @spin {
      let idle = 0_u64;
    }
  }
  return 0_u64;
}
"#);
    show("ALIAS", r#"fn both(a: &u64, b: &u64) -> result: unit writes(a), writes(b) {
  set a^ = 1_u64;
  set b^ = 2_u64;
  return unit;
}

fn trail(count: u64, seen: &[u64]) -> result: u64 reads(seen) contract {
  requires count <= seen^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] < 1_u64
  ) {
    let pair = box_array_filled::<u64>(count: 2_u64, value: 0_u64);
    if 0_u64 < k {
      let before = k - 1_u64;
      let at = seen^[before];
      if at < 2_u64 {
        both(a: &pair.inner[at], b: &pair.inner[1_u64]);
      }
    }
    let here = seen^[k];
    if here >= 1_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#);
    show("ALIAS_LOCAL", r#"fn both(a: &u64, b: &u64) -> result: unit writes(a), writes(b) {
  set a^ = 1_u64;
  set b^ = 2_u64;
  return unit;
}

fn trail(count: u64, seen: &[u64]) -> result: u64 reads(seen) contract {
  requires count <= seen^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] < 1_u64
  ) {
    let pair = box_array_filled::<u64>(count: 2_u64, value: 0_u64);
    if 0_u64 < k {
      let before = k - 1_u64;
      let at = seen^[before];
      if at < 2_u64 {
        invariant zero: at < 1_u64;
        both(a: &pair.inner[at], b: &pair.inner[1_u64]);
      }
    }
    let here = seen^[k];
    if here >= 1_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#);
    show("ALIAS_GUARD", r#"fn both(a: &u64, b: &u64) -> result: unit writes(a), writes(b) {
  set a^ = 1_u64;
  set b^ = 2_u64;
  return unit;
}

fn trail(count: u64, seen: &[u64]) -> result: u64 reads(seen) contract {
  requires count <= seen^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] < 1_u64
  ) {
    let pair = box_array_filled::<u64>(count: 2_u64, value: 0_u64);
    if 0_u64 < k {
      let before = k - 1_u64;
      let at = seen^[before];
      if at < 1_u64 {
        both(a: &pair.inner[at], b: &pair.inner[1_u64]);
      }
    }
    let here = seen^[k];
    if here >= 1_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#);
    show("ALIAS_REQUIRES", r#"fn both(a: &u64, b: &u64) -> result: unit writes(a), writes(b) {
  set a^ = 1_u64;
  set b^ = 2_u64;
  return unit;
}

fn trail(count: u64, seen: &[u64]) -> result: u64 reads(seen) contract {
  requires count <= seen^.len;
  requires forall small(x in 0_u64..count): seen^[x] < 1_u64;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] < 1_u64
  ) {
    let pair = box_array_filled::<u64>(count: 2_u64, value: 0_u64);
    if 0_u64 < k {
      let before = k - 1_u64;
      let at = seen^[before];
      if at < 2_u64 {
        both(a: &pair.inner[at], b: &pair.inner[1_u64]);
      }
    }
    let here = seen^[k];
    if here >= 1_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#);
}
