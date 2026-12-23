//! Temporary probes of #1767.
use super::*;
fn show(name: &str, source: &str) {
    let (outcome, groups) = judged(&format!("{source}{MAIN}"));
    println!("PROBE ==== {name}: active {}", &outcome[..outcome.len().min(400)]);
    for group in groups.iter().filter(|group| group.old.is_some()) {
        for record in &group.functions {
            println!("PROBE -- {}", record.function);
            match &record.permissions {
                Ok(permissions) => for line in lines(permissions, |node| record.spell(node)) { println!("PROBE    new {line}"); },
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
    show("OPERATION_INTERVAL", r#"fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= 1000_u64;
} {
  for (
    k in 0_u64..count,
    invariant small: k <= 1_u64,
    apart(i, j) {
    }
  ) {
    let scaled = k * 4_u64;
    let base = scaled + 4_u64;
    let square = k *wrap k;
    let r = base -wrap square;
    if r < out^.len {
      set out^[r] = k;
    }
    if k >= 1_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#);
    show("KEPT_INNER", r#"fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= 1000_u64;
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done <= k,
    apart(i, j) {
    }
  ) {
    let base = k * 4_u64;
    let y = 0_u64;
    for (
      r in 0_u64..4_u64,
      invariant small: y <= r
    ) {
      let at = base +wrap y;
      if at < out^.len {
        set out^[at] = k;
      }
      set y = y +wrap 1_u64;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#);
    show("RANGE_OBLIGATION", r#"fn looked(count: u64, seen: &[u64], data: &[u64], out: &[u64]) -> result: u64 reads(seen), reads(data), writes(out) contract {
  requires count <= seen^.len;
  requires count <= out^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] < data^.len
  ) {
    if 0_u64 < k {
      let before = k - 1_u64;
      let at = seen^[before];
      let v = data^[at];
      set out^[k] = v;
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
    show("NESTED_CERTIFICATE", r#"fn nested(count: u64, order: &[u64]) -> result: u64 reads(order) contract {
  requires count <= order^.len;
} {
  for (
    p in 0_u64..count,
    invariant forall distinct(x in 0_u64..p, y in 0_u64..x): order^[x] != order^[y]
  ) {
    let own = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
    for (
      k in 0_u64..p,
      apart(i, j) {
        use distinct(i, j);
        use distinct(j, i);
      }
    ) {
      let at = order^[k];
      if at < 16_u64 {
        set own.inner[at] = k;
      }
    }
    let here = order^[p];
    for (
      q in 0_u64..p,
      invariant forall fresh(y in 0_u64..q): here != order^[y]
    ) {
      let other = order^[q];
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
    show("NESTED_PAIR", r#"fn stamp(part: &[u64], value: u64) -> result: unit writes(part) {
  let n = part^.len;
  for (i in 0_u64..n) {
    set part^[i] = value;
  }
  return unit;
}

fn nested(count: u64, a: u64, b: u64) -> result: u64 pure contract {
  requires a <= 16_u64;
  requires b <= 15_u64;
  requires count <= 1000_u64;
  requires a <= b + 1_u64;
} {
  for (
    p in 0_u64..count,
    invariant near: p + a <= b + 1_u64
  ) {
    let own = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
    if p >= 1_u64 {
      stamp(part: &own.inner[0_u64..a], value: 1_u64);
      stamp(part: &own.inner[b..16_u64], value: 2_u64);
    }
    let reached = p + a;
    if reached > b {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#);
    show("INNER_AFFINE", r#"fn trail(count: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {
  requires count <= order^.len;
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let y = 0_u64;
    for (
      r in 0_u64..2_u64,
      invariant behind: y <= done
    ) {
      if 0_u64 < y {
        let at = order^[k];
        if at < out^.len {
          set out^[at] = k;
        }
      }
      set y = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#);
    show("LOCAL", r#"fn trail(count: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {
  requires count <= order^.len;
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    invariant near: k <= done;
    let at = order^[k];
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#);
    show("RANGE_KEPT", r#"fn kept(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= seen^.len;
  requires count <= out^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] < 9_u64
  ) {
    let here = seen^[k];
    if here >= 9_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
    set out^[k] = here;
  }
  return 0_u64;
}
"#);
    show("CALLED", r#"fn same(k: u64, done: u64) -> result: u64 pure contract {
  requires k <= done;
  ensures result == k;
  ensures result <= done;
} {
  return k;
}

fn trail(count: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {
  requires count <= order^.len;
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let low = same(k: k, done: done);
    invariant near: k <= done;
    let at = order^[k];
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#);
    show("CALLED_ALONE", r#"fn same(k: u64, done: u64) -> result: u64 pure contract {
  requires k <= done;
  ensures result == k;
  ensures result <= done;
} {
  return k;
}

fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let at = same(k: k, done: count);
    invariant here: at == k;
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#);
    show("REBIND", r#"fn written(a: &u64, b: &u64) -> result: unit writes(a), writes(b) {
  let p = &a^;
  set p^ = 3_u64;
  set p = &b^;
  set p^ = 1_u64;
  return unit;
}

fn aliased(a: &u64, b: &u64) -> result: unit writes(a), writes(b) {
  let p = &a^;
  set p^ = 3_u64;
  let q = p;
  set p = &b^;
  set q^ = 5_u64;
  set p^ = 1_u64;
  return unit;
}

fn put(slot: &u64) -> result: unit writes(slot) {
  set slot^ = 9_u64;
  return unit;
}

fn passed(a: &u64, b: &u64) -> result: unit writes(a), writes(b) {
  let p = &a^;
  put(slot: p);
  set p = &b^;
  put(slot: p);
  return unit;
}

fn ranged(v: &[u64]) -> result: u64 reads(v) contract {
  requires 4_u64 <= v^.len;
} {
  let r = &v^[0_u64..4_u64];
  set r = &v^[0_u64..2_u64];
  let n = r^.len;
  return n;
}
"#);
    show("LOOP_REBIND", r#"fn moved(v: &[u64], out: &[u64]) -> result: unit reads(v), writes(out) contract {
  requires v^.len == out^.len;
  requires 1_u64 <= v^.len;
} {
  let n = v^.len;
  let p = &v^[0_u64];
  for (i in 0_u64..n) {
    let seen = p^;
    set out^[i] = seen;
    set p = &v^[i];
  }
  return unit;
}
"#);
    show("LOOP_REBIND_APART", r#"fn moved(v: &[u64], out: &[u64]) -> result: unit reads(v), writes(out) contract {
  requires v^.len == out^.len;
  requires 1_u64 <= v^.len;
} {
  let n = v^.len;
  let p = &v^[0_u64];
  for (
    i in 0_u64..n,
    apart(i, j) {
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
