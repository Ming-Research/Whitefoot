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
    show("inner-invariant-separates", r#"fn spread(count: u64, steps: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= 1000000_u64;
  requires steps <= seen^.len;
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
    if k < 1_u64 {
      let total = 0_u64;
      for (
        j in 0_u64..steps,
        invariant forall low(x in 0_u64..j): seen^[x] < 4_u64
      ) {
        if 0_u64 < j {
          let before = j - 1_u64;
          let at = seen^[before];
          if at < 1000000_u64 {
            let p = base + at;
            if p < out^.len {
              let v = out^[p];
              set total = total +wrap v;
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
      if base < out^.len {
        set out^[base] = total;
      }
    }
  }
  return 0_u64;
}
"#);
    show("guard-separates", r#"fn spread(count: u64, steps: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= 1000000_u64;
  requires steps <= seen^.len;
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
    if k < 1_u64 {
      let total = 0_u64;
      for (
        j in 0_u64..steps,
        invariant forall low(x in 0_u64..j): seen^[x] < 4_u64
      ) {
        if 0_u64 < j {
          let before = j - 1_u64;
          let at = seen^[before];
          if at < 4_u64 {
            let p = base + at;
            if p < out^.len {
              let v = out^[p];
              set total = total +wrap v;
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
      if base < out^.len {
        set out^[base] = total;
      }
    }
  }
  return 0_u64;
}
"#);
    show("inner-local-invariant-separates", r#"fn spread(count: u64, steps: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= 1000000_u64;
  requires steps <= seen^.len;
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
    if k < 1_u64 {
      let total = 0_u64;
      for (
        j in 0_u64..steps,
        invariant forall low(x in 0_u64..j): seen^[x] < 4_u64
      ) {
        if 0_u64 < j {
          let before = j - 1_u64;
          let at = seen^[before];
          if at < 1000000_u64 {
            invariant small: at < 4_u64;
            let p = base + at;
            if p < out^.len {
              let v = out^[p];
              set total = total +wrap v;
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
      if base < out^.len {
        set out^[base] = total;
      }
    }
  }
  return 0_u64;
}
"#);
    show("earlier-call-separates", r#"fn settled(value: u64) -> result: u64 pure contract {
  ensures value < 4_u64;
} {
  let total = 0_u64;
  for (r in 0_u64..400000_u64) {
    let turned = total *wrap 31_u64;
    set total = turned +wrap r;
  }
  if value < 4_u64 {
    return total;
  }
  loop @spin {
    let idle = 0_u64;
  }
}

fn peek(cell: &u64) -> result: u64 reads(cell) {
  let total = 0_u64;
  for (r in 0_u64..400000_u64) {
    let turned = total *wrap 31_u64;
    set total = turned +wrap cell^;
  }
  return total;
}

fn spread(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= 1000000_u64;
  requires 2_u64 <= seen^.len;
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
    if k < 1_u64 {
      let at = seen^[1_u64];
      if at < 1000000_u64 {
        let p = base + at;
        if p < out^.len {
          let one = settled(value: at);
          let two = peek(cell: &out^[p]);
          let sum = one +wrap two;
          if base < out^.len {
            set out^[base] = sum;
          }
        }
      }
    }
  }
  return 0_u64;
}
"#);
    show("three-either", r#"fn spread(count: u64, steps: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= 1000000_u64;
  requires steps <= seen^.len;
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
    let total = 0_u64;
    for (
      i in 0_u64..steps,
      invariant forall mid(x in 0_u64..i): seen^[x] < 4_u64
    ) {
      for (
        j in 0_u64..steps,
        invariant forall low(x in 0_u64..j): seen^[x] < 4_u64
      ) {
        if 0_u64 < i {
          if 0_u64 < j {
            let at = seen^[0_u64];
            if at < 1000000_u64 {
              let p = base + at;
              if p < out^.len {
                let v = out^[p];
                set total = total +wrap v;
              }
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
      let here = seen^[i];
      if here >= 4_u64 {
        loop @halt {
          let idle = 0_u64;
        }
      }
    }
  }
  return 0_u64;
}
"#);
    show("three-inner", r#"fn spread(count: u64, steps: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= 1000000_u64;
  requires steps <= seen^.len;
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
    let total = 0_u64;
    for (i in 0_u64..steps) {
      for (
        j in 0_u64..steps,
        invariant forall low(x in 0_u64..j): seen^[x] < 4_u64
      ) {
        if 0_u64 < i {
          if 0_u64 < j {
            let at = seen^[0_u64];
            if at < 1000000_u64 {
              let p = base + at;
              if p < out^.len {
                let v = out^[p];
                set total = total +wrap v;
              }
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
      let here = seen^[i];
      if here >= 4_u64 {
        loop @halt {
          let idle = 0_u64;
        }
      }
    }
  }
  return 0_u64;
}
"#);
    show("three-middle", r#"fn spread(count: u64, steps: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= 1000000_u64;
  requires steps <= seen^.len;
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
    let total = 0_u64;
    for (
      i in 0_u64..steps,
      invariant forall mid(x in 0_u64..i): seen^[x] < 4_u64
    ) {
      for (j in 0_u64..steps) {
        if 0_u64 < i {
          if 0_u64 < j {
            let at = seen^[0_u64];
            if at < 1000000_u64 {
              let p = base + at;
              if p < out^.len {
                let v = out^[p];
                set total = total +wrap v;
              }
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
      let here = seen^[i];
      if here >= 4_u64 {
        loop @halt {
          let idle = 0_u64;
        }
      }
    }
  }
  return 0_u64;
}
"#);
}
