//! What a certificate and a counted permission take as a fact of one
//! iteration [RANGE-5, PAR-2]: nothing that holds only because the iterations
//! before it completed.

use crate::SemanticOutcome;

use super::with_semantics;

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// The check's outcome, and each counted loop and pair of `name` with its
/// verdict.
fn verdicts(source: &str, name: &str) -> String {
    let source = format!("{source}{MAIN}");
    with_semantics(source.as_bytes(), |outcome| match outcome {
        SemanticOutcome::Complete(program) => {
            let table = program.data.permission.named(name).expect("a table");
            let loops = table
                .loops
                .iter()
                .map(|judged| format!("{:?} {:?}", judged.statement, judged.verdict))
                .collect::<Vec<_>>();
            let pairs = table
                .pairs
                .iter()
                .map(|pair| format!("{:?}", pair.verdict))
                .collect::<Vec<_>>();
            format!("accepted; loops {loops:#?}; pairs {pairs:#?}")
        }
        other => format!("{other:?}").chars().take(1500).collect(),
    })
}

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

const KEPT_INNER: &str = r#"fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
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
"#;

const RANGE_OBLIGATION: &str = r#"fn looked(count: u64, seen: &[u64], data: &[u64], out: &[u64]) -> result: u64 reads(seen), reads(data), writes(out) contract {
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
"#;

const RANGE_KEPT: &str = r#"fn kept(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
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
"#;

const NESTED_CERTIFICATE: &str = r#"fn nested(count: u64, order: &[u64]) -> result: u64 reads(order) contract {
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
"#;

const NESTED_PAIR: &str = r#"fn stamp(part: &[u64], value: u64) -> result: unit writes(part) {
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
"#;

#[test]
fn scratch_probe_of_facts_other_iterations_establish() {
    let inner_range = INNER_AFFINE.replace(
        "invariant behind: y <= done",
        "invariant forall behind(x in 0_u64..order^.len) when order^[x] <= order^[x]: y <= done",
    );
    for (title, name, source) in [
        ("inner affine", "trail", INNER_AFFINE),
        ("inner range", "trail", inner_range.as_str()),
        ("operation interval", "trail", OPERATION_INTERVAL),
        ("kept inner invariant", "trail", KEPT_INNER),
        ("range obligation", "looked", RANGE_OBLIGATION),
        ("range invariant no obligation uses", "kept", RANGE_KEPT),
        ("nested certificate", "nested", NESTED_CERTIFICATE),
        ("nested pair", "nested", NESTED_PAIR),
    ] {
        println!("=== {title}\n{}", verdicts(source, name));
    }
}
