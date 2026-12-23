//! Temporary probes of #1767.
use super::*;
fn show(name: &str, source: &str) {
    let (outcome, groups) = judged(&format!("{source}{MAIN}"));
    println!("PROBE ==== {name}: active {}", &outcome[..outcome.len().min(400)]);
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

fn next(source: &str, want: &str) { show(want, source); }
fn not_apart(source: &str) { next(source, "WANT rejected"); }
struct Ran;
fn permissions(source: &str, _: &str) -> Ran { next(source, "WANT certificate holds"); Ran }
fn permitted(_: &Ran, position: usize) { println!("PROBE ^^^^ WANT loop {position} granted"); }
fn rests_on_another(_: &Ran, position: usize) { println!("PROBE ^^^^ WANT loop {position} refused"); }
const OPERATION_INTERVAL: &str = r#"fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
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
"#;

const CONSTRUCTED: &str = r#"struct Zeroes {
  cells: Array<u64, 1>;
  invariant(c): forall zero(k in 0_u64..c^.cells.len): c^.cells[k] == 0_u64;
}

fn built(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= seen^.len;
  requires count <= out^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] == 0_u64
  ) {
    if 0_u64 < k {
      let before = k - 1_u64;
      let v = seen^[before];
      let cells = array_filled::<u64, 1>(value: v);
      let zeroes = Zeroes(cells: cells);
      set out^[k] = zeroes.cells[0_u64];
    }
    let here = seen^[k];
    if here != 0_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#;

const CONSTRUCTED_ALONE: &str = r#"struct Zeroes {
  cells: Array<u64, 1>;
  invariant(c): forall zero(k in 0_u64..c^.cells.len): c^.cells[k] == 0_u64;
}

fn built(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= out^.len;
} {
  for (k in 0_u64..count) {
    let cells = array_filled::<u64, 1>(value: 0_u64);
    let zeroes = Zeroes(cells: cells);
    set out^[k] = zeroes.cells[0_u64];
  }
  return 0_u64;
}
"#;

const CONSTRUCTED_AFTER: &str = r#"struct Zeroes {
  cells: Array<u64, 1>;
  invariant(c): forall zero(k in 0_u64..c^.cells.len): c^.cells[k] == 0_u64;
}

fn settled(value: u64) -> result: u64 pure contract {
  ensures result == value;
  ensures result == 0_u64;
} {
  loop @spin {
    if value == 0_u64 {
      return value;
    }
  }
}

fn built(value: u64) -> result: u64 pure {
  let cells = array_filled::<u64, 1>(value: value);
  let one = settled(value: value);
  let zeroes = Zeroes(cells: cells);
  let first = zeroes.cells[0_u64];
  let sum = first +wrap one;
  return sum;
}
"#;

const CALLED: &str = r#"fn same(k: u64, done: u64) -> result: u64 pure contract {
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
"#;

const CALLED_ALONE: &str = r#"fn same(k: u64, done: u64) -> result: u64 pure contract {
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
"#;

const CALLED_ROUTED: &str = r#"struct Small {
  amount: u64;
  invariant low(small): small.amount <= 9_u64;
}

enum Choice {
  Held(small: Small);
}

fn pick(k: u64, choice: Choice) -> result: u64 pure contract {
  ensures result == k;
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
    let small = Small(amount: 0_u64);
    let choice = Choice::Held(small: small);
    let at = pick(k: k, choice: choice);
    invariant here: at == k;
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#;

const CALLED_BOOLEAN: &str = r#"fn pick(k: u64, open: Bool) -> result: u64 pure contract {
  requires open;
  ensures result == k;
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
    let open = k < count;
    let at = pick(k: k, open: open);
    invariant here: at == k;
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#;

const CALLED_RANGE: &str = r#"fn settled(n: u64, seen: &[u64]) -> result: u64 pure contract {
  requires n <= seen^.len;
  requires forall zero(x in 0_u64..n): seen^[x] == 0_u64;
  ensures result == n;
} {
  return n;
}

fn trail(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= seen^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] == 0_u64,
    apart(i, j) {
    }
  ) {
    let at = settled(n: k, seen: seen);
    invariant here: at == k;
    if at < out^.len {
      set out^[at] = k;
    }
    let here = seen^[k];
    if here != 0_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#;

const KEPT_INNER: &str = r#"fn trail(count: u64, limit: u64, out: &[u64]) -> result: unit writes(out) contract {
  requires count <= 1000_u64;
  requires limit <= 9_u64;
} {
  for (
    k in 0_u64..count,
    invariant bounded: limit <= 9_u64,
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
  }
  return unit;
}
"#;

const LOCAL: &str = r#"fn trail(count: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {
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
"#;

const INNER_AFFINE: &str = r#"fn trail(count: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {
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
"#;

const WRITE: &str = "      set out^[at] = k;\n";
const FILLED: &str = "    let own = slots_new::<u64, 4>();
    for (
      r in 0_u64..BOUND,
      invariant grown: own.len == r
    ) {
      place_back(window: &own, value: r);
    }
";
const STAMPS: &str = "fn stamp(part: &[u64], value: u64) -> result: unit writes(part) {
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
    if p >= 1_u64 {
BODY    }
    let reached = p + a;
    if reached > b {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
";
fn scattered(before: &str, write: &str) -> String {
    format!(
        "fn trail(count: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {{
  requires count <= order^.len;
}} {{
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {{
    }}
  ) {{
{before}    let at = order^[k];
    if at < out^.len {{
{write}    }}
    set done = done +wrap 1_u64;
  }}
  return done;
}}
"
    )
}
fn few(before: &str, write: &str) -> String {
    let source = scattered(before, write);
    let bounded = source.replace(
        "  requires count <= order^.len;\n",
        "  requires count <= order^.len;\n  requires count <= 4_u64;\n",
    );
    assert_ne!(bounded, source);
    bounded
}
#[test]
fn probe_1767_merged() {
    show("OPERATION_INTERVAL", OPERATION_INTERVAL);
    show("CONSTRUCTED", CONSTRUCTED);
    show("CONSTRUCTED_ALONE", CONSTRUCTED_ALONE);
    show("CONSTRUCTED_AFTER", CONSTRUCTED_AFTER);
    show("CALLED", CALLED);
    show("CALLED_ALONE", CALLED_ALONE);
    show("CALLED_ROUTED", CALLED_ROUTED);
    show("CALLED_BOOLEAN", CALLED_BOOLEAN);
    show("CALLED_RANGE", CALLED_RANGE);
    show("KEPT_INNER", KEPT_INNER);
    show("LOCAL", LOCAL);
    show("INNER_AFFINE", INNER_AFFINE);
}
#[test]
fn probe_1767_s0() {
    not_apart(&scattered("", WRITE));
    not_apart(&scattered(
        "    let spare = done - k;\n    let low = imin(spare, 5_u64);\n",
        WRITE,
    ));
}
#[test]
fn probe_1767_s1() {
    let guarded = "      if stored <= 5_u64 {\n        set out^[at] = k;\n      }\n";
    let stored = |value: &str| {
        format!(
            "    let cells = array_filled::<u64, 1>(value: 0_u64);\n    set cells[0_u64] = {value};\n    let stored = cells[0_u64];\n"
        )
    };
    not_apart(&scattered(&stored("k"), guarded));
    not_apart(&scattered(&stored("done - k"), guarded));
}
#[test]
fn probe_1767_s2() {
    let taken = FILLED.replace("BOUND", "k")
        + "    place_back(window: &own, value: k);\n    let slot = take_back(window: &own);\n";
    for before in [
        "    let slot = k + 1_u64;\n",
        "    let narrow = cvt::<u64, u8>(k);\n    let slot = cvt::<u8, u64>(narrow);\n",
        "    let part = &order^[0_u64..k];\n    let slot = part^.len;\n",
        taken.as_str(),
    ] {
        let source =
            few(before, "      set out^[slot] = k;\n").replace("if at < out^", "if slot < out^");
        permissions(&source, "trail");
    }
}
#[test]
fn probe_1767_s3() {
    let source = scattered(
        "    let spare = count - k;\n    let low = imin(spare, 5_u64);\n",
        "      set out^[k] = low;\n",
    )
    .replace("if at < out^.len", "if k < out^.len");
    // The permission is another matter: the ordinary proof of `count - k` may
    // use `counted`.
    permissions(&source, "trail");
}
#[test]
fn probe_1767_s4() {
    let source = |second: &str| {
        let scattered = scattered(
            &format!(
                "    let slot = pick(k: k, most: count, done: {second});\n    invariant here: slot == k;\n"
            ),
            "      set out^[slot] = k;\n",
        )
        .replace("if at < out^.len", "if slot < out^.len");
        format!(
            "fn pick(k: u64, most: u64, done: u64) -> result: u64 pure contract {{
  requires k <= most;
  requires k <= done;
  ensures result == k;
}} {{
  return k;
}}

{scattered}"
        )
    };
    not_apart(&source("done"));
    permitted(&permissions(&source("count"), "trail"), 0);
}
#[test]
fn probe_1767_s5() {
    let source = |high: &str, stated: &str, write: &str| {
        let before = format!(
            "    let span = Span(low: k, high: {high});\n    let low = base(span: &span, k: k, most: {high});\n    invariant {stated};\n"
        );
        format!(
            "struct Span {{
  low: u64;
  high: u64;
  invariant ordered(span): span.low <= span.high;
}}

fn base(span: &Span, k: u64, most: u64) -> result: u64 reads(span.low) contract {{
  requires k == span^.low;
  requires most == span^.high;
  ensures result == k;
  ensures result <= most;
}} {{
  return span^.low;
}}

{}",
            scattered(&before, write)
        )
    };
    not_apart(&source("done", "near: k <= done", WRITE));
    // One iteration proves the same invariant of `Span(low: k, high: count)`.
    let kept = source("count", "here: low == k", "      set out^[low] = k;\n")
        .replace("if at < out^.len", "if low < out^.len");
    permitted(&permissions(&kept, "trail"), 0);
}
#[test]
fn probe_1767_s6() {
    let source = "fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= 1000_u64;
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let base = k * 4_u64;
    let y = 0_u64;
    let z = 0_u64;
    loop @walk (
      invariant behind: z <= done,
      invariant small: y <= 3_u64
    ) {
      if 3_u64 <= y {
        break;
      }
      set y = y +wrap 1_u64;
      set z = k;
      continue @walk;
    }
    let at = base +wrap y;
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
";
    permissions(source, "trail");
    // Without `small` nothing bounds `y`, so nothing separates the writes.
    not_apart(&source.replace(
        "      invariant behind: z <= done,\n      invariant small: y <= 3_u64\n",
        "      invariant behind: z <= done\n",
    ));
}
#[test]
fn probe_1767_s7() {
    let source = |goal: &str| {
        format!(
            "fn need(at: u64, most: u64) -> result: u64 pure contract {{
  requires at < most;
}} {{
  return at;
}}

fn looked(count: u64, seen: &[u64], data: &[u64], out: &[u64]) -> result: u64 reads(seen), reads(data), writes(out) contract {{
  requires count <= seen^.len;
  requires count <= out^.len;
}} {{
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] < data^.len
  ) {{
    if 0_u64 < k {{
      let before = k - 1_u64;
      let at = seen^[before];
{goal}      set out^[k] = v;
    }}
    let here = seen^[k];
    if here >= data^.len {{
      loop @spin {{
        let idle = 0_u64;
      }}
    }}
  }}
  return 0_u64;
}}
"
        )
    };
    for goal in [
        "      let v = data^[at];\n",
        "      let v = at + 1_u64;\n",
        "      let v = need(at: at, most: data^.len);\n",
        "      invariant mid: at < data^.len;\n      let v = data^[at];\n",
    ] {
        rests_on_another(&permissions(&source(goal), "looked"), 0);
    }
    // No proof of this body uses the invariant.
    permitted(&permissions(&source("      let v = at;\n"), "looked"), 0);
}
#[test]
fn probe_1767_s8() {
    let source = STAMPS.replace(
        "BODY",
        "      let own = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
      let other = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
      stamp(part: &own.inner[0_u64..a], value: 1_u64);
      stamp(part: &other.inner[0_u64..16_u64], value: 2_u64);
      stamp(part: &own.inner[b..16_u64], value: 3_u64);
",
    );
    let judged = permissions(&source, "nested");
    rests_on_another(&judged, 0);
}
#[test]
fn probe_1767_s9() {
    let source = STAMPS.replace(
        "BODY",
        "      for (q in 0_u64..2_u64) {
        let own = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
        stamp(part: &own.inner[0_u64..a], value: 1_u64);
        stamp(part: &own.inner[b..16_u64], value: 2_u64);
      }
",
    );
    let judged = permissions(&source, "nested");
    rests_on_another(&judged, 0);
    permitted(&judged, 1);
}
#[test]
fn probe_1767_forms() {
    let taken = FILLED.replace("BOUND", "done")
        + "    if 0_u64 < k {\n      let popped = take_back(window: &own);\n    }\n";
    let forms = [
        (
            "    if 0_u64 < k {\n      let rest = 5_u64 % done;\n    }\n",
            "`5_u64 % done`",
        ),
        (
            "    if 0_u64 < k {\n      let wide = 256_u64 - done;\n      let narrow = cvt::<u64, u8>(wide);\n      let high = imax(narrow, 5_u8);\n    }\n",
            "`cvt::<u64, u8>(wide)`",
        ),
        (
            "    let part = &order^[k..done];\n    let n = part^.len;\n    let low = imin(n, 5_u64);\n",
            "`&order^[k..done]`",
        ),
        (taken.as_str(), "`take_back(window: &own)`"),
    ];
    for (before, step) in forms { println!("PROBE ~~~~ {step}"); not_apart(&few(before, WRITE)); }
}
