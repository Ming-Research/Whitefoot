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
            match &record.permissions {
                Ok(permissions) => { for line in lines(permissions, |node| record.spell(node)) { println!("PROBE    new {line}"); } },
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
    show("DECIDED", r#"fn once(count: u64, data: &[u64]) -> result: u64 reads(data) contract {
  requires 1_u64 <= data^.len;
} {
  for (k in 0_u64..count) {
    let v = data^[k];
    if k < count {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#);
    show("CONTINUE", r#"fn once(count: u64, data: &[u64]) -> result: u64 reads(data) contract {
  requires 1_u64 <= data^.len;
} {
  for (k in 0_u64..count) {
    let v = data^[k];
    if count <= k {
      continue;
    }
    loop @spin {
      let idle = 0_u64;
    }
  }
  return 0_u64;
}
"#);
    show("VALUE", r#"fn once(count: u64, data: &[u64]) -> result: u64 reads(data) contract {
  requires 1_u64 <= data^.len;
} {
  for (k in 0_u64..count) {
    let v = data^[k];
    let low = k < count;
    if low {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#);
    show("TWO_FACTS", r#"fn once(count: u64, data: &[u64]) -> result: u64 reads(data) contract {
  requires 1_u64 <= data^.len;
} {
  for (k in 0_u64..count) {
    let v = data^[k];
    if v < 5_u64 {
      if 7_u64 < v {
        continue;
      }
    }
    loop @spin {
      let idle = 0_u64;
    }
  }
  return 0_u64;
}
"#);
    show("NEST_ONCE", r#"fn once(count: u64, n: u64, seen: &[u64], data: &[u64]) -> result: u64 reads(seen), reads(data) contract {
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
    show("NEST_DECIDED", r#"fn once(count: u64, n: u64, seen: &[u64], data: &[u64]) -> result: u64 reads(seen), reads(data) contract {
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
    if k < count {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#);
    show("NEST_VALUE", r#"fn once(count: u64, n: u64, seen: &[u64], data: &[u64]) -> result: u64 reads(seen), reads(data) contract {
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
    let low = k < count;
    if low {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#);
    show("NEST_CONTINUE", r#"fn once(count: u64, n: u64, seen: &[u64], data: &[u64]) -> result: u64 reads(seen), reads(data) contract {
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
    if count <= k {
      continue;
    }
    loop @spin {
      let idle = 0_u64;
    }
  }
  return 0_u64;
}
"#);
    panic!("show the probe's output");
}
