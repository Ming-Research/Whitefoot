//! Temporary probes of #1767.
use super::*;
fn walk(name: &str, items: &str) {
    let shown = std::panic::catch_unwind(|| {
        with_sources_of(items, "once", &mut clauses::one(), |kept, state, sources| {
            let headers = (0..kept.form.blocks.len()).filter(|block| state.is_header(block_id(*block))).count();
            println!("WALK ==== {name}: headers {headers}");
            for (record, slot) in kept.function.obligations.iter().zip(&sources.answers) {
                println!("WALK    {:?} {} {}", super::super::obligations::kind(&kept.function, record), path_text(&record.site), match slot {
                    Slot::One(answer) => format!("{:?}", answer.outcome).chars().take(60).collect::<String>(),
                    Slot::Inputs(inputs) => inputs.iter().map(|(_, answer)| format!("{:?}", answer.outcome).chars().take(30).collect::<String>()).collect::<Vec<_>>().join(" / "),
                    _ => "other".to_owned(),
                });
            }
        });
    });
    if shown.is_err() { println!("WALK ==== {name}: panicked"); }
}
#[test]
fn walk_1767() {
    walk("ONCE", r#"fn once(count: u64, data: &[u64]) -> result: u64 reads(data) contract {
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
    walk("DECIDED", r#"fn once(count: u64, data: &[u64]) -> result: u64 reads(data) contract {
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
    walk("CONTINUE", r#"fn once(count: u64, data: &[u64]) -> result: u64 reads(data) contract {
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
    walk("VALUE", r#"fn once(count: u64, data: &[u64]) -> result: u64 reads(data) contract {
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
    walk("TWO_FACTS", r#"fn once(count: u64, data: &[u64]) -> result: u64 reads(data) contract {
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
    walk("NEST_ONCE", r#"fn once(count: u64, n: u64, seen: &[u64], data: &[u64]) -> result: u64 reads(seen), reads(data) contract {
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
    walk("NEST_DECIDED", r#"fn once(count: u64, n: u64, seen: &[u64], data: &[u64]) -> result: u64 reads(seen), reads(data) contract {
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
    walk("NEST_VALUE", r#"fn once(count: u64, n: u64, seen: &[u64], data: &[u64]) -> result: u64 reads(seen), reads(data) contract {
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
    walk("NEST_CONTINUE", r#"fn once(count: u64, n: u64, seen: &[u64], data: &[u64]) -> result: u64 reads(seen), reads(data) contract {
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
