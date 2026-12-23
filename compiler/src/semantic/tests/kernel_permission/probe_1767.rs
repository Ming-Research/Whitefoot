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
    show("TWO_LAYERS", r#"fn both(n: u64, seen: &[u64], data: &[u64]) -> result: u64 reads(seen), reads(data) contract {
  requires n <= seen^.len;
} {
  for (
    k in 0_u64..n,
    invariant forall outer(x in 0_u64..k): seen^[x] < data^.len
  ) {
    for (
      j in 0_u64..n,
      invariant forall inner(y in 0_u64..j): seen^[y] < data^.len
    ) {
      if 0_u64 < k {
        if 0_u64 < j {
          let at = seen^[0_u64];
          let v = data^[at];
        }
      }
      let near = seen^[j];
      if near >= data^.len {
        loop @spin {
          let idle = 0_u64;
        }
      }
    }
    let here = seen^[k];
    if here >= data^.len {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#);
    show("REVERSE", r#"fn spread(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= 1000_u64;
  requires 4_u64 <= seen^.len;
} {
  for (
    k in 0_u64..count,
    apart(a, b) {
    }
  ) {
    let base = k * 4_u64;
    if base < out^.len {
      set out^[base] = k;
    }
    for (
      j in 0_u64..4_u64,
      invariant forall low(x in 0_u64..j): seen^[x] < 4_u64
    ) {
      if 0_u64 < j {
        let before = j - 1_u64;
        let at = seen^[before];
        let p = base +wrap at;
        if p < out^.len {
          let v = out^[p];
        }
      }
      let near = seen^[j];
      if near >= 4_u64 {
        loop @spin {
          let idle = 0_u64;
        }
      }
    }
  }
  return 0_u64;
}
"#);
    show("REVERSE_GUARDED", r#"fn spread(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= 1000_u64;
  requires 4_u64 <= seen^.len;
} {
  for (
    k in 0_u64..count,
    apart(a, b) {
    }
  ) {
    let base = k * 4_u64;
    if base < out^.len {
      set out^[base] = k;
    }
    for (
      j in 0_u64..4_u64,
      invariant forall low(x in 0_u64..j): seen^[x] < 4_u64
    ) {
      if 0_u64 < j {
        let before = j - 1_u64;
        let at = seen^[before];
        let p = base +wrap at;
        if at < 4_u64 {
          if p < out^.len {
            let v = out^[p];
          }
        }
      }
      let near = seen^[j];
      if near >= 4_u64 {
        loop @spin {
          let idle = 0_u64;
        }
      }
    }
  }
  return 0_u64;
}
"#);
    show("REVERSE_NO_INVARIANT", r#"fn spread(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= 1000_u64;
  requires 4_u64 <= seen^.len;
} {
  for (
    k in 0_u64..count,
    apart(a, b) {
    }
  ) {
    let base = k * 4_u64;
    if base < out^.len {
      set out^[base] = k;
    }
    for (
      j in 0_u64..4_u64
    ) {
      if 0_u64 < j {
        let before = j - 1_u64;
        let at = seen^[before];
        let p = base +wrap at;
        if p < out^.len {
          let v = out^[p];
        }
      }
      let near = seen^[j];
      if near >= 4_u64 {
        loop @spin {
          let idle = 0_u64;
        }
      }
    }
  }
  return 0_u64;
}
"#);
    show("REVERSE_PAIR_INLINE", r#"fn settled(value: u64) -> result: u64 pure contract {
  ensures result == value;
  ensures result < 4_u64;
} {
  loop @spin {
    if value < 4_u64 {
      return value;
    }
  }
}

fn spread(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= 1000_u64;
  requires 4_u64 <= seen^.len;
} {
  for (
    k in 0_u64..count,
    apart(a, b) {
    }
  ) {
    let base = k * 4_u64;
    if base < out^.len {
      set out^[base] = k;
    }
    let at = seen^[0_u64];
    let one = settled(value: at);
    if 0_u64 < k {
      let p = base +wrap at;
      if p < out^.len {
        let v = out^[p];
      }
    }
  }
  return 0_u64;
}
"#);
    show("REVERSE_STATEMENTS", r#"fn settled(value: u64) -> result: u64 pure contract {
  ensures value < 4_u64;
} {
  loop @spin {
    if value < 4_u64 {
      return value;
    }
  }
}

fn spread(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= 1000_u64;
  requires 4_u64 <= seen^.len;
} {
  for (
    k in 0_u64..count,
    apart(a, b) {
    }
  ) {
    let base = k * 4_u64;
    if base < out^.len {
      set out^[base] = k;
    }
    let at = seen^[0_u64];
    let p = base +wrap at;
    let one = settled(value: at);
    if p < out^.len {
      let v = out^[p];
    }
  }
  return 0_u64;
}
"#);
    show("THREE", r#"fn deep(n: u64, order: &[u64]) -> result: u64 reads(order) contract {
  requires n <= order^.len;
} {
  for (
    p in 0_u64..n,
    invariant forall one(x in 0_u64..p, y in 0_u64..x): order^[x] != order^[y]
  ) {
    for (
      q in 0_u64..n,
      invariant forall two(x in 0_u64..q, y in 0_u64..x): order^[x] != order^[y]
    ) {
      let own = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
      if 2_u64 <= p {
        if 2_u64 <= q {
          for (
            k in 0_u64..2_u64,
            apart(i, j) {
            }
          ) {
            let at = order^[k];
            if at < 16_u64 {
              set own.inner[at] = k;
            }
          }
        }
      }
      let near = order^[q];
      for (
        z in 0_u64..q,
        invariant forall fresh(y in 0_u64..z): near != order^[y]
      ) {
        let other = order^[z];
        if near == other {
          loop @spin {
            let idle = 0_u64;
          }
        }
      }
    }
    let here = order^[p];
    for (
      z in 0_u64..p,
      invariant forall fresh(y in 0_u64..z): here != order^[y]
    ) {
      let other = order^[z];
      if here == other {
        loop @spin {
          let idle = 0_u64;
        }
      }
    }
  }
  return 0_u64;
}
"#);
}
