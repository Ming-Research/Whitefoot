//! [MOD-8] proof receipts: which analyses a check takes from a receipt and
//! which it runs afresh.

use super::CacheDirectory;
use crate::{CompilerLimits, OverlapLowering, SourceInput, driver};

#[test]
fn ordered_receipt_batch_matches_a_serial_writable_walk() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";
    let inputs = [
        SourceInput::new("incomplete.wf", b"fn"),
        SourceInput::from_host_path("main.wf", "old/main.wf", source),
        SourceInput::from_host_path("main.wf", "new/main.wf", source),
    ];
    let limits = CompilerLimits::default();
    let control_directory = CacheDirectory::new("ordered-receipt-control");
    let control = control_directory.open();
    let expected: Vec<_> = inputs
        .iter()
        .map(|input| {
            driver::check_with_cache(std::slice::from_ref(input), limits, &control)
                .map_err(|failure| failure.to_string())
        })
        .collect();
    assert!(expected[0].is_err());
    assert_eq!(expected[1..], [Ok(()), Ok(())]);

    let directory = CacheDirectory::new("ordered-receipt-batch");
    let cache = directory.open();
    assert!(driver::check_ordered_receipt_batch(&[], limits, &cache).is_empty());
    assert!(driver::check_ordered_receipt_batch(&inputs[..1], limits, &cache)[0].is_err());
    assert_eq!(
        cache.receipt_counts(),
        (0, 0),
        "syntax rejection uses no receipts"
    );
    assert_eq!(cache.receipt_misses(), (0, 0));
    let actual: Vec<_> = driver::check_ordered_receipt_batch(&inputs, limits, &cache)
        .into_iter()
        .map(|result| result.map_err(|failure| failure.to_string()))
        .collect();
    assert_eq!(actual, expected);
    let (reused, published) = cache.receipt_counts();
    assert!(reused > 0 && published > 0);
    assert_eq!((reused, published), control.receipt_counts());
    assert_eq!(cache.receipt_misses(), control.receipt_misses());
}

#[test]
fn receipt_batch_retries_in_order_when_a_case_needs_to_publish() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";
    let inputs = [
        SourceInput::from_host_path("main.wf", "old/main.wf", source),
        SourceInput::from_host_path("main.wf", "new/main.wf", source),
    ];
    let limits = CompilerLimits::default();
    let control_directory = CacheDirectory::new("receipt-batch-control");
    let control = control_directory.open();
    let counts = |cache: &driver::BuildCache| (cache.receipt_counts(), cache.receipt_misses());

    let mut expected_counts = vec![counts(&control)];
    let mut expected_results = Vec::new();
    for input in &inputs {
        let result = driver::check_with_cache(std::slice::from_ref(input), limits, &control);
        expected_results.push(result.map_err(|failure| failure.to_string()));
        expected_counts.push(counts(&control));
    }
    assert_eq!(expected_results, [Ok(()), Ok(())]);
    let (first, second) = (expected_counts[1].0, expected_counts[2].0);
    assert!(first.1 > 0, "the first case publishes");
    assert!(second.0 > first.0, "the second case reuses the receipt");
    assert_eq!(second.1, first.1, "the second case adds no receipt");

    let directory = CacheDirectory::new("receipt-batch-retry");
    let cache = directory.open();
    let mut retry_counts = Vec::new();
    let actual = driver::cache::check_receipt_batch_using(&inputs, limits, &cache, || {
        retry_counts.push(counts(&cache));
    });
    let actual = actual
        .into_iter()
        .map(|result| result.map_err(|failure| failure.to_string()))
        .collect::<Vec<_>>();
    assert_eq!(actual, expected_results);
    assert_eq!(
        retry_counts, expected_counts,
        "the retry sees only its own writes"
    );

    for input in &inputs {
        driver::check_with_cache(std::slice::from_ref(input), limits, &control)
            .expect("the warm control accepts");
    }
    let warm = driver::cache::check_receipt_batch_using(&inputs, limits, &cache, || {
        panic!("a fully warmed batch needs no serial retry");
    });
    assert!(warm.into_iter().all(|result| result.is_ok()));
    assert_eq!(counts(&cache), counts(&control));
}

/// A call through a reference borrowed again from one that takes one of two
/// fields at each of `levels` levels, `other` the last one's second.
fn joined_borrow(levels: usize, other: &str) -> String {
    let types = (1..=levels)
        .map(|level| {
            let below = if level == 1 {
                "u64".to_owned()
            } else {
                format!("T{}", level - 1)
            };
            format!("struct T{level} {{\n  a: {below};\n  b: {below};\n  c: {below};\n}}\n\n")
        })
        .collect::<String>();
    let steps = (0..levels)
        .rev()
        .map(|level| {
            let above = level + 1;
            let field = if level == 0 { other } else { "b" };
            format!("  let q{level} = &q{above}^.a;\n  if n > {level}_u64 {{\n    set q{level} = &q{above}^.{field};\n  }}\n")
        })
        .collect::<String>();
    format!(
        "{types}fn put(value: &u64) -> result: unit writes(value) {{\n  set value^ = 1_u64;\n  return unit;\n}}\n\nfn descents(root: &T{levels}, n: u64) -> result: unit writes(root) {{\n  let q{levels} = root;\n{steps}  put(value: &q0^);\n  return unit;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    )
}

/// [MOD-8, REF-1] the places a borrow through a joined reference names are
/// part of its function's key by what they are, not by the order the graph
/// took them in: every analysis builds a key, a warm check runs none afresh,
/// and another place on one arm is another key. The key grows with the graph
/// and not with the paths.
#[test]
fn a_borrow_of_joined_places_is_keyed_by_the_places() {
    use crate::semantic::counted;

    let limits = CompilerLimits::default();
    let mut before = None;
    for levels in [4, 6, 8] {
        let directory = CacheDirectory::new(&format!("joined-borrow-receipts-{levels}"));
        let cache = directory.open();
        let check = |source: &str| {
            let input = SourceInput::from_host_path("main.wf", "main.wf", source.as_bytes());
            driver::check_with_cache(&[input], limits, &cache)
                .unwrap_or_else(|failure| panic!("the borrow is accepted: {failure}"));
            cache.receipt_misses()
        };
        counted::take();
        let source = joined_borrow(levels, "b");
        let (missed, keyless) = check(&source);
        let key = counted::take().key;
        assert!(missed > 0, "the first check analyzes afresh");
        assert_eq!(keyless, 0, "every analysis builds a key");
        assert_eq!(check(&source), (missed, 0), "the second analyzes nothing");
        assert_eq!(
            check(&joined_borrow(levels, "c")),
            (missed + 2, 0),
            "another field on one arm is another key for the judgment and for the permissions"
        );
        assert!(key > 0);
        if let Some(before) = before {
            assert!(
                2 * key <= 5 * before,
                "{levels} levels: {key} after {before}"
            );
        }
        before = Some(key);
    }
}

/// [MOD-8, FN-4] what a call through a function parameter reads of the
/// formal's contract is part of its function's key: every analysis builds a
/// key, and a warm check runs none afresh. One program binds a formal that
/// promises a frame relation, the other one whose contract reads an entry
/// value through a written reference.
#[test]
fn a_call_through_a_formal_with_a_contract_is_taken_from_its_receipt() {
    let cases = [
        include_str!("../../../../tests/conformance/cases/fn4-pos-pure-frame-binding.wf"),
        include_str!(
            "../../../../tests/conformance/cases/msr3-pos-entry-written-reference-ensures.wf"
        ),
    ];
    for (index, source) in cases.into_iter().enumerate() {
        let directory = CacheDirectory::new(&format!("formal-contract-receipts-{index}"));
        let cache = directory.open();
        let inputs = [SourceInput::new("formal.wf", source.as_bytes())];
        let check = || {
            driver::check_with_cache(&inputs, CompilerLimits::default(), &cache)
                .expect("the case is accepted")
        };
        check();
        let (missed, keyless) = cache.receipt_misses();
        assert!(missed > 0, "case {index}: the cold check analyzes afresh");
        assert_eq!(keyless, 0, "case {index}: every analysis builds a key");
        check();
        assert_eq!(
            cache.receipt_misses(),
            (missed, 0),
            "case {index}: a warm check runs none afresh"
        );
    }
}

/// [MOD-8, STATE-1] a function whose proof reads a projected integer offset
/// keys its receipt by the place the offset stands for, not by the order the
/// compilation interned places in: every analysis builds a key, a warm check
/// runs none afresh, and an earlier function that interns other places first
/// leaves the later function's receipt in use.
#[test]
fn a_projected_offset_analysis_is_keyed_by_its_place() {
    let directory = CacheDirectory::new("projected-offset-receipts");
    let cache = directory.open();
    let cursor = "struct Cursor {\n  k: u64;\n  other: u64;\n}\n\n";
    let first = "fn first(table: &[Slots<u8, 8>], c: &Cursor, j: u64) -> result: u8 reads(table), reads(c.other) contract {\n  requires c^.other < table^.len;\n} {\n  if j < table^[c^.other].len {\n    return table^[c^.other][j];\n  }\n  return 1_u8;\n}\n\n";
    let select = r#"fn select(table: &[Slots<u8, 8>], s: &Cursor, i: u64) -> result: u8 reads(table), reads(s.k) contract {
  requires s^.k < table^.len;
} {
  if i < table^[s^.k].len {
    return table^[s^.k][i];
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    // The verdict, and how many analyses ran afresh: with a key, and with none.
    let analyzed = |source: &str| {
        let inputs = [SourceInput::new("projected-offsets.wf", source.as_bytes())];
        let fresh = driver::check(&inputs, CompilerLimits::default())
            .map_err(|failure| failure.to_string());
        let before = cache.receipt_misses();
        let cached = driver::check_with_cache(&inputs, CompilerLimits::default(), &cache)
            .map_err(|failure| failure.to_string());
        assert_eq!(cached, fresh, "receipts change no verdict");
        let after = cache.receipt_misses();
        (cached, (after.0 - before.0, after.1 - before.1))
    };
    let source = format!("{cursor}{select}");
    let (cold, (missed, keyless)) = analyzed(&source);
    assert_eq!(cold, Ok(()));
    assert!(missed > 0, "the cold check analyzes afresh");
    assert_eq!(
        keyless, 0,
        "every analysis, `select`'s included, builds a key"
    );
    assert_eq!(
        analyzed(&source),
        (Ok(()), (0, 0)),
        "a warm check takes every analysis from a receipt"
    );
    // `first` is checked before `select` and interns its own projected
    // offsets first, so every place `select` reads takes another dense id.
    assert_eq!(
        analyzed(&format!("{cursor}{first}{select}")),
        (Ok(()), (2, 0)),
        "only the new function's judgment and permissions are analyzed afresh"
    );
}

/// The interface of a one-module program: `pick` is public.
const PICK_INTERFACE: &[u8] =
    b"public fn pick(values: &[u64], i: u64) -> picked: u64 reads(values) contract {
  requires i < values^.len;
} doc \"Reads one value at a proved index.\";
";

/// `pick`'s definition, whose subscript the [OP-4] bound proves.
const PICK_BODY: &[u8] = b"fn pick(values: &[u64], i: u64) -> picked: u64 reads(values) contract {
  requires i < values^.len;
} {
  let picked = values^[i];
  return picked;
}
";

/// [MOD-8] the check of the module that declares a public function holds
/// both its interface declaration and its definition, two items a key spells
/// alike; a receipt still names the nodes of the definition, so the
/// function's analysis is recorded, and an edit elsewhere in the module
/// leaves it taken from its receipt.
#[test]
fn a_public_function_is_recorded_beside_its_interface_declaration() {
    let graph = crate::form_module_graph(
        SourceInput::new("modules.wfg", b"pkg: [];\n"),
        CompilerLimits::default(),
    )
    .expect("the graph forms");
    let directory = CacheDirectory::new("public-function-receipts");
    let cache = directory.open();
    // How many analyses each check ran afresh: with a key, and with none.
    let analyzed = |records: &[(&str, &[u8])]| {
        let inputs = super::module_inputs(&graph, records);
        let before = cache.receipt_misses();
        crate::check_module_program_with_cache(&graph, &inputs, CompilerLimits::default(), &cache)
            .unwrap_or_else(|failure| panic!("the module is accepted: {failure}"));
        let after = cache.receipt_misses();
        (after.0 - before.0, after.1 - before.1)
    };
    // The cold check analyzes `pick` and every other function the module
    // check analyzes, each with a key.
    let (cold, keyless) = analyzed(&[("module.wfm", PICK_INTERFACE), ("a.wf", PICK_BODY)]);
    assert!(cold > 0, "the cold check analyzes afresh");
    assert_eq!(keyless, 0, "every analysis builds a key");
    // A new private function changes the module's verdict, so the check
    // analyzes again, and only the new function afresh.
    let other: &[u8] = b"fn other() -> result: u64 pure {\n  return 1_u64;\n}\n";
    assert_eq!(
        analyzed(&[
            ("module.wfm", PICK_INTERFACE),
            ("a.wf", PICK_BODY),
            ("b.wf", other),
        ]),
        (1, 0),
        "`pick` is taken from the receipt its first check recorded"
    );
}

/// Recursive calls over proved-disjoint ranges of one owning-element run:
/// the pair's [PAR-1] range separation is proved by the flow.
const SEPARATED_CALLS: &str = r#"enum Frontier {
  doc "A sparse directory over stable element slots.";
  Vacant();
  Mark();
  Fork(left: Box<Frontier>, right: Box<Frontier>);
}

fn visit(frontier: &Frontier, values: &[Box<u64>], span: u64) -> ok: Bool reads(frontier), writes(values) {
  doc "Visits independent leaves and joins only their completion results.";
  let count = values^.len;
  match frontier^ {
    Vacant() => {
      return True();
    }
    Mark() => {
      if 0_u64 < count {
        let fresh = box_new::<u64>(value: 1_u64);
        set values^[0_u64] = move fresh;
        return True();
      }
      return False();
    }
    Fork(left: left_tree, right: right_tree) => {
      let half = span / 2_u64;
      let middle = imin(half, count);
      let left_ok = visit(frontier: &left_tree^.inner, values: &values^[0_u64..middle], span: half);
      let right_ok = visit(frontier: &right_tree^.inner, values: &values^[middle..count], span: half);
      let both_ok = band(left_ok, right_ok);
      return both_ok;
    }
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// A counted loop whose element writes the [OP-4] bounds proof gives an
/// affine index image.
const AFFINE_INDEX_MAP: &str = "fn main() -> status: std::process::ExitStatus pure {
  let out = array_filled::<u64, 128>(value: 0_u64);
  for @fill (i in 0_u64..64_u64) {
    let step = i;
    let slot = step * 2_u64;
    set out[slot] = i;
  }
  return std::process::exit_status(code: 0_u8);
}
";

/// A counted loop forming one range per iteration over a runtime stride,
/// which the [VIEW-2] formation proof partitions [PAR-2].
const RANGE_PARTITION: &str = r#"fn paint(output: &[u64]) -> result: u64 writes(output) {
  let count = output^.len;
  for (x in 0_u64..count) {
    set output^[x] = 1_u64;
  }
  return count;
}

fn partition(width: u64, padding: u64, base: u64) -> result: Box<Array<u64>> pure contract {
  requires width <= 8_u64;
  requires padding <= 8_u64;
  requires base <= 8_u64;
} {
  let stride = width + padding;
  let cells = 6_u64 * stride;
  let total = cells + base;
  let values = box_array_filled::<u64>(count: total, value: 0_u64);
  for (i in 0_u64..4_u64) {
    let offset = i * stride;
    let start = offset + base;
    let end = start + stride;
    invariant bounded: end <= total {
      use stride times (i + 1_u64 <= 6_u64);
    }
    let row = &values.inner[start..end];
    let painted = paint(output: row);
  }
  return move values;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = partition(width: 3_u64, padding: 2_u64, base: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
"#;

/// [MOD-8, PAR-1, PAR-2] an overlap lowering judges its permission table
/// from the evidence a receipt retains: a compile through a cache, cold and
/// then warm, emits the module and permission ledger a compile without one
/// emits, and the warm compile analyzes nothing afresh. Each program rests on
/// one kind of evidence, and each emits another module without overlap, so a
/// receipt that lost its evidence would change what the warm compile emits.
#[test]
fn an_overlap_lowering_takes_its_permission_evidence_from_receipts() {
    for (name, source) in [
        ("separated-calls", SEPARATED_CALLS),
        ("affine-index-map", AFFINE_INDEX_MAP),
        ("range-partition", RANGE_PARTITION),
    ] {
        let inputs = [SourceInput::new("program.wf", source.as_bytes())];
        let emitted = |overlap, cache| {
            let (module, ledger) = driver::compile_for_emission(
                &inputs,
                CompilerLimits::default(),
                overlap,
                cache,
                false,
            )
            .unwrap_or_else(|failure| panic!("{name} compiles: {failure}"));
            (module.into_string(), ledger)
        };
        let fresh = emitted(OverlapLowering::On, None);
        assert_ne!(
            fresh.0,
            emitted(OverlapLowering::Off, None).0,
            "{name}: the overlap lowering emits what its permission allows"
        );
        let directory = CacheDirectory::new(&format!("overlap-receipts-{name}"));
        let cache = directory.open();
        let cold = emitted(OverlapLowering::On, Some(&cache));
        let (missed, keyless) = cache.receipt_misses();
        assert!(missed > 0, "{name}: the cold compile analyzes afresh");
        assert_eq!(keyless, 0, "{name}: every analysis builds a key");
        assert_eq!(cold, fresh, "{name}: the cold compile");
        let (reused, recorded) = cache.receipt_counts();
        let warm = emitted(OverlapLowering::On, Some(&cache));
        assert_eq!(
            cache.receipt_misses(),
            (missed, 0),
            "{name}: the warm compile analyzes nothing afresh"
        );
        assert_eq!(
            cache.receipt_counts(),
            (reused + missed, recorded),
            "{name}: the warm compile takes every analysis from a receipt"
        );
        assert_eq!(warm, fresh, "{name}: the warm compile");
    }
}

/// Proofs that rest on an earlier member or iteration (#839): `read_at`'s
/// requirement rests on `check`'s return, the two stamps are apart only
/// because `check` returned with `n < 10`, and `spans`' subtraction rests on
/// its loop's invariant, which holds because `guard_at` returned in the
/// iteration before. The certificates of `rows` and `cells` hold only by the
/// inner loop's invariant and by what `settled` ensures, and the two stamps
/// in `split`'s arm are apart only because `ordered` returned (#1827).
const RESTING_ON_EARLIER_MEMBERS: &str = r#"fn check(n: u64) -> result: u64 pure contract {
  ensures result == n;
  ensures result < 10_u64;
} {
  loop @spin {
    if n < 10_u64 {
      return n;
    }
  }
}

fn read_at(v: &[u64], n: u64) -> result: u64 reads(v) contract {
  requires n < v^.len;
} {
  return v^[n];
}

fn after_return(v: &[u64], n: u64) -> result: u64 reads(v) contract {
  requires v^.len == 10_u64;
} {
  let m = check(n: n);
  let x = read_at(v: v, n: n);
  return x;
}

fn stamp(part: &[u64]) -> result: unit writes(part) {
  let count = part^.len;
  for (k in 0_u64..count) {
    set part^[k] = 1_u64;
  }
  return unit;
}

fn two_stamps(v: &[u64], n: u64, after: u64) -> result: unit writes(v) contract {
  requires v^.len == 11_u64;
  requires n <= 10_u64;
  requires after == n + 1_u64;
} {
  let m = check(n: n);
  stamp(part: &v^[n..after]);
  stamp(part: &v^[10_u64..11_u64]);
  return unit;
}

fn guard_at(n: u64, i: u64) -> result: u64 pure contract {
  ensures result == n;
  ensures i <= result;
} {
  loop @spin {
    if i <= n {
      return n;
    }
  }
}

fn spans(n: u64, k: u64) -> result: u64 pure contract {
  requires n < 1000_u64;
} {
  for (
    i in 0_u64..k,
    invariant up: i <= n + 1_u64
  ) {
    let base = n + 1_u64;
    let left = base - i;
    let g = guard_at(n: n, i: i);
  }
  return 0_u64;
}

fn rows(count: u64, steps: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= 1000_u64;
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
      j in 0_u64..steps,
      invariant few: j <= 3_u64
    ) {
      let p = base +wrap j;
      if p < out^.len {
        let v = out^[p];
      }
      if 3_u64 <= j {
        loop @spin {
          let idle = 0_u64;
        }
      }
    }
  }
  return 0_u64;
}

fn settled(value: u64) -> result: u64 pure contract {
  ensures result == value;
  ensures result < 4_u64;
} {
  if value < 4_u64 {
    return value;
  }
  loop @spin {
    let idle = 0_u64;
  }
}

fn peek(cell: &u64) -> result: u64 reads(cell) {
  return cell^;
}

fn cells(count: u64, at: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= 1000_u64;
  requires at < 4000_u64;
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
    let p = base + at;
    if p < out^.len {
      let one = settled(value: at);
      invariant small: at < 4_u64;
      let two = peek(cell: &out^[p]);
    }
  }
  return 0_u64;
}

fn ordered(low: u64, high: u64) -> result: u64 pure contract {
  ensures result == low;
  ensures result <= high;
} {
  if low <= high {
    return low;
  }
  loop @spin {
    let idle = 0_u64;
  }
}

fn sort_n(n: u64) -> result: Result<u64, u64> pure {
  return Ok<u64, u64>(value: n);
}

fn split(a: u64, b: u64, end: u64, part: &[u64]) -> result: u64 writes(part) contract {
  requires end <= part^.len;
  requires a <= end;
  requires b <= end;
} {
  let first = ordered(low: a, high: b);
  match sort_n(n: a) {
    Ok(value: good) => {
      stamp(part: &part^[0_u64..a]);
      stamp(part: &part^[b..end]);
    }
    Err(error: bad) => {
      let none = bad;
    }
  }
  return first;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// [MOD-8, PAR-1, PAR-2] what a member's, a separation's and an iteration's
/// proofs rest on reaches an overlap lowering from a receipt. A compile
/// without a cache refuses the pair whose second member rests on the first's
/// return, forms no run that holds `check` and both stamps, and refuses the
/// loop whose body rests on its invariant, and it refuses each layer whose
/// overlap a certificate or a statement around it rules out; a cold and then a
/// warm compile
/// through one cache emit the same module and ledger, and the warm compile
/// analyzes nothing afresh. A receipt that lost what the proofs rest on would
/// grant in the warm compile what the fresh one refuses.
#[test]
fn an_overlap_lowering_takes_what_its_proofs_rest_on_from_receipts() {
    let inputs = [SourceInput::new(
        "program.wf",
        RESTING_ON_EARLIER_MEMBERS.as_bytes(),
    )];
    let emitted = |cache| {
        let (module, ledger) = driver::compile_for_emission(
            &inputs,
            CompilerLimits::default(),
            OverlapLowering::On,
            cache,
            false,
        )
        .unwrap_or_else(|failure| panic!("the witnesses compile: {failure}"));
        (module.into_string(), ledger)
    };
    let fresh = emitted(None);
    let without = "is not derived without what the members before establish";
    super::assert_answers(
        &fresh.1,
        &[
            (
                "PAR-1",
                21,
                &format!(
                    "not granted: a requirement of a call `read_at(v: v, n: n)` (program.wf:22) {without}"
                ),
            ),
            (
                "PAR-2",
                59,
                &format!(
                    "not granted: the domain of an operation `base - i` (program.wf:64) {without}"
                ),
            ),
        ],
    );
    let separation = super::ledger_answer(&fresh.1, "PAR-2", 82);
    assert!(
        separation.starts_with("not granted: the separation of `for (")
            && separation.contains(without),
        "{separation}"
    );
    let directory = CacheDirectory::new("overlap-receipts-resting");
    let cache = directory.open();
    let cold = emitted(Some(&cache));
    let (missed, keyless) = cache.receipt_misses();
    assert!(missed > 0, "the cold compile analyzes afresh");
    assert_eq!(keyless, 0, "every analysis builds a key");
    assert_eq!(cold, fresh, "the cold compile");
    let warm = emitted(Some(&cache));
    assert_eq!(
        cache.receipt_misses(),
        (missed, 0),
        "the warm compile analyzes nothing afresh"
    );
    assert_eq!(warm, fresh, "the warm compile");
}

/// The records of a two-module program whose library module holds `library`.
fn module_program_records(library: &[u8]) -> Vec<(&'static str, &[u8])> {
    vec![
        (
            "lib/module.wfm",
            b"public fn spread(x: u64) -> result: u64 pure doc \"Spreads a value over two halves.\";\n",
        ),
        ("lib/lib.wf", library),
        (
            "module.wfm",
            b"public fn main() -> status: std::process::ExitStatus pure doc \"Runs the program.\";\n",
        ),
        (
            "main.wf",
            b"fn main() -> status: std::process::ExitStatus pure {\n  let value = pkg::lib::spread(x: 9_u64);\n  if value > 4_u64 {\n    return std::process::exit_status(code: 0_u8);\n  }\n  return std::process::exit_status(code: 1_u8);\n}\n",
        ),
    ]
}

/// [MOD-8, PAR-1] a module program built with the overlap lowering through
/// one cache analyzes afresh only what an edit changed: every analysis of
/// the build from nothing builds a key, a one-line edit of one function's
/// body runs that function's judgment and permissions afresh and takes the rest from receipts,
/// undoing the edit runs none afresh, and a build with nothing changed
/// reuses the recorded module and analyzes nothing. A cached build takes its
/// composition's analyses from the receipts its own module verdicts
/// recorded, so the output is compared with a build through no cache, which
/// reads no receipt. The program has a library module whose functions call
/// one another and an entry module that calls the library, so an edit of a
/// body reaches no caller's analysis.
#[test]
fn a_one_line_edit_of_a_module_program_reanalyzes_one_function() {
    let limits = CompilerLimits::default();
    let graph = crate::form_module_graph(
        SourceInput::new(
            "modules.wfg",
            b"pkg::lib: [];\npkg: [pkg::lib, std::process];\n\nentry app = pkg::main;\n",
        ),
        limits,
    )
    .expect("the graph forms");
    let library: &[u8] = b"fn larger(a: u64, b: u64) -> result: u64 pure {\n  let mid = a / 2_u64;\n  if a > b {\n    return a +wrap mid;\n  }\n  return b;\n}\n\nfn half(x: u64) -> result: u64 pure {\n  return x / 2_u64;\n}\n\nfn spread(x: u64) -> result: u64 pure {\n  let low = half(x: x);\n  let high = low +wrap low;\n  return larger(a: low, b: high);\n}\n";
    // One comparison in one function of `pkg::lib`, its operands swapped.
    let (line, swapped) = ("if a > b {", "if b < a {");
    let edited_library = std::str::from_utf8(library)
        .expect("a record is UTF-8")
        .replacen(line, swapped, 1)
        .into_bytes();
    assert_eq!(
        std::str::from_utf8(library).unwrap().matches(line).count(),
        1,
        "`{line}` stands once in lib/lib.wf"
    );
    assert_ne!(edited_library, library, "the edit changes lib/lib.wf");
    let unedited_records = module_program_records(library);
    let edited_records = module_program_records(&edited_library);
    let unedited = super::module_inputs(&graph, &unedited_records);
    let edited = super::module_inputs(&graph, &edited_records);
    let entry = crate::ModuleEntry::Named("app");
    let oracle =
        crate::compile_module_program(&graph, &unedited, entry, limits, OverlapLowering::On)
            .unwrap_or_else(|failure| panic!("the program compiles: {failure}"))
            .into_string();
    let directory = CacheDirectory::new("module-program-receipts");
    let cache = directory.open();
    // One build through the cache: its text, whether it reused the recorded
    // module, and how many analyses it took from receipts, ran afresh with
    // a key, and ran with none.
    let build = |inputs: &[SourceInput<'_>]| {
        let (reused, _) = cache.receipt_counts();
        let (missed, keyless) = cache.receipt_misses();
        let (module, recorded_module) = driver::build_module_entry(
            &graph,
            inputs,
            entry,
            limits,
            OverlapLowering::On,
            Some(&cache),
        )
        .unwrap_or_else(|failure| panic!("the program builds: {failure}"));
        let (now_reused, _) = cache.receipt_counts();
        let (now_missed, now_keyless) = cache.receipt_misses();
        (
            module.into_string(),
            recorded_module,
            now_reused - reused,
            (now_missed - missed, now_keyless - keyless),
        )
    };
    let (cold, recorded_module, _, (missed, keyless)) = build(&unedited);
    assert!(!recorded_module, "the cache starts empty");
    assert!(missed > 0, "the build from nothing analyzes afresh");
    assert_eq!(keyless, 0, "every analysis builds a key");
    assert!(
        cold == oracle,
        "the build from nothing emits what a build through no cache emits"
    );
    let (_, recorded_module, from_receipts, misses) = build(&edited);
    assert!(!recorded_module, "the edit changes the composition");
    assert_eq!(
        misses,
        (2, 0),
        "only the edited function's judgment and permissions are analyzed afresh"
    );
    assert!(from_receipts > 0, "the other analyses come from receipts");
    let (undone, recorded_module, from_receipts, misses) = build(&unedited);
    assert!(
        !recorded_module,
        "the program's one module slot holds the edited build"
    );
    assert_eq!(misses, (0, 0), "undoing the edit analyzes nothing afresh");
    assert!(from_receipts > 0, "every analysis comes from a receipt");
    assert!(
        undone == oracle,
        "a build whose analyses come from receipts emits what a build through no cache emits"
    );
    let counts = cache.receipt_counts();
    let (_, recorded_module, _, misses) = build(&unedited);
    assert!(recorded_module, "nothing changed, so the module is reused");
    assert_eq!(
        (cache.receipt_counts(), misses),
        (counts, (0, 0)),
        "a reused module analyzes nothing"
    );
}

/// The module text and permission ledger one single-file compile emits,
/// through `cache` when one is given.
fn emitted_program(
    name: &str,
    path: &str,
    source: &str,
    overlap: OverlapLowering,
    cache: Option<&driver::BuildCache>,
) -> (String, Vec<String>) {
    let inputs = [SourceInput::new(path, source.as_bytes())];
    let (module, ledger) =
        driver::compile_for_emission(&inputs, CompilerLimits::default(), overlap, cache, false)
            .unwrap_or_else(|failure| panic!("{name} compiles: {failure}"));
    (module.into_string(), ledger)
}

/// [MOD-8, OP-4, PAR-2] Only the constant changes. With stride two the
/// offsets are distinct and at most 126. Zero aliases every write and
/// three puts the last write at 189, beyond the 128 elements.
#[test]
fn a_stride_edit_revokes_permission_then_invalidates_the_bound() {
    let source = |stride| {
        let body = AFFINE_INDEX_MAP.replace("step * 2_u64", "step * stride");
        format!("const stride: u64 = {stride}_u64;\n\n{body}")
    };
    let directory = CacheDirectory::new("stride-edits");
    let cache = directory.open();
    let split = |stride| {
        let (module, _) = emitted_program(
            "stride",
            "stride.wf",
            &source(stride),
            OverlapLowering::On,
            Some(&cache),
        );
        module.contains("@wf__par_split_")
    };
    assert!(split(2));
    assert!(!split(0));
    let invalid = source(3);
    let inputs = [SourceInput::new("stride.wf", invalid.as_bytes())];
    let error = driver::check_with_cache(&inputs, CompilerLimits::default(), &cache)
        .expect_err("the last write is out of bounds");
    assert_eq!(error.rule_id(), Some("OP-4"), "{error}");
    let (used, _) = cache.receipt_counts();
    assert!(split(2));
    assert!(cache.receipt_counts().0 > used);
}

/// [MOD-8, PAR-1] only the body of `row` changes, and its row stays: once its
/// loop is a sum that splits, which reads the length of `w` first, a call of
/// it no longer overlaps the append beside it. A compile through the records
/// of the other body gives what one without records gives, each way.
#[test]
fn an_edit_that_makes_a_callee_s_loop_split_changes_what_its_call_overlaps() {
    let source = |update: &str| {
        format!(
            "fn row(w: &Slots<u64, 64>, i: u64) -> result: unit writes(w[i]) contract {{\n  requires i < w^.len;\n}} {{\n  for (j in 0_u64..4096_u64) {{\n    {update}\n  }}\n  return unit;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  let w = slots_new::<u64, 64>();\n  place_back(window: &w, value: 0_u64);\n  row(w: &w, i: 0_u64);\n  place_back(window: &w, value: 0_u64);\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        )
    };
    let split = source("set w^[i] = w^[i] +wrap j;");
    let ordered = source("let twice = w^[i] *wrap 2_u64;\n    set w^[i] = twice +wrap j;");
    let compiled = |source: &str, cache: Option<&driver::BuildCache>| {
        emitted_program("row", "row.wf", source, OverlapLowering::On, cache)
    };
    let narrowed = |(_, ledger): &(String, Vec<String>)| {
        ledger
            .iter()
            .any(|line| line.contains("narrowed: ") && line.contains("first reads the length"))
    };
    let [fresh_split, fresh_ordered] = [&split, &ordered].map(|source| compiled(source, None));
    assert!(narrowed(&fresh_split), "{:?}", fresh_split.1);
    assert!(!narrowed(&fresh_ordered), "{:?}", fresh_ordered.1);
    let directory = CacheDirectory::new("callee-split-edit");
    let cache = directory.open();
    for (source, fresh) in [
        (&ordered, &fresh_ordered),
        (&split, &fresh_split),
        (&ordered, &fresh_ordered),
    ] {
        assert!(
            compiled(source, Some(&cache)) == *fresh,
            "a compile from records is one without them"
        );
    }
}

/// [REL-5, MOD-8] A cached proof cannot supply the omitted variant test.
#[test]
fn dropping_a_truth_variant_invalidates_an_admitted_contract() {
    let directory = CacheDirectory::new("truth-edit");
    let cache = directory.open();
    let check = |suffix: &str| {
        let source = format!(
            "fn admit(flag: Bool) -> result: unit pure contract {{\n  requires flag{suffix};\n}} {{\n  return unit;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        );
        driver::check_with_cache(
            &[SourceInput::new("flag.wf", source.as_bytes())],
            CompilerLimits::default(),
            &cache,
        )
    };
    check(" is True").expect("the variant test is a relation");
    let error = check("").expect_err("a bare truth value is not a relation");
    assert_eq!(error.rule_id(), Some("REL-5"), "{error}");
    check(" is True").expect("restoring the test restores the contract");
}

/// [MOD-8, PAR-1, PAR-2] an analysis and its key do not depend on the
/// overlap lowering, so receipts a compile without overlap recorded serve a
/// compile with it: the overlap compile analyzes nothing afresh and emits
/// the module and permission ledger a compile through no cache emits. The
/// reference is the cacheless compile: cache state may change which
/// computation is reused, never what a build concludes (decision
/// one-safe-rust-crate-with-persistent-results), and permission is a
/// property of the program, not of a build option (decision
/// permission-is-apart-from-scheduling).
#[test]
fn receipts_recorded_without_overlap_serve_an_overlap_lowering() {
    for (name, source) in [
        ("separated-calls", SEPARATED_CALLS),
        ("affine-index-map", AFFINE_INDEX_MAP),
        ("range-partition", RANGE_PARTITION),
    ] {
        let fresh = emitted_program(name, "program.wf", source, OverlapLowering::On, None);
        let directory = CacheDirectory::new(&format!("receipts-across-overlap-{name}"));
        let cache = directory.open();
        emitted_program(
            name,
            "program.wf",
            source,
            OverlapLowering::Off,
            Some(&cache),
        );
        let (missed, keyless) = cache.receipt_misses();
        assert!(missed > 0, "{name}: the compile without overlap analyzes");
        assert_eq!(keyless, 0, "{name}: every analysis builds a key");
        let (reused, recorded) = cache.receipt_counts();
        let overlapped = emitted_program(
            name,
            "program.wf",
            source,
            OverlapLowering::On,
            Some(&cache),
        );
        assert_eq!(
            (cache.receipt_misses(), cache.receipt_counts()),
            ((missed, 0), (reused + missed, recorded)),
            "{name}: the overlap compile takes every analysis from a receipt"
        );
        assert_eq!(
            overlapped, fresh,
            "{name}: the overlap compile from receipts"
        );
    }
}

/// A function no other function names, put before every other item.
const UNRELATED_FIRST: &str =
    "fn unrelated(value: u64) -> result: u64 pure {\n  return value;\n}\n\n";

/// [MOD-8, PAR-1, PAR-2] a receipt names the nodes its permission evidence
/// stands at by their item and their path below it, so a compile in which
/// an unrelated function comes first, from a file of another name, moves
/// every item ordinal and node index the evidence held, yet takes every old
/// analysis from its receipt and emits what a compile of the same source
/// through no cache emits. The references are the cacheless compile, as in
/// `receipts_recorded_without_overlap_serve_an_overlap_lowering`, and the
/// decisions verdicts-and-analyses-are-recording-queries (row positions do
/// not decide reuse) and cache-keys-carry-no-host-path.
#[test]
fn receipt_evidence_is_rebound_after_an_earlier_item_is_inserted() {
    for (name, source) in [
        ("separated-calls", SEPARATED_CALLS),
        ("affine-index-map", AFFINE_INDEX_MAP),
        ("range-partition", RANGE_PARTITION),
    ] {
        let moved = format!("{UNRELATED_FIRST}{source}");
        let path = "elsewhere/moved-program.wf";
        let fresh = emitted_program(name, path, &moved, OverlapLowering::On, None);
        assert_ne!(
            fresh.0,
            emitted_program(name, path, &moved, OverlapLowering::Off, None).0,
            "{name}: the moved program's overlap lowering rests on its evidence"
        );
        let directory = CacheDirectory::new(&format!("receipts-rebound-{name}"));
        let cache = directory.open();
        emitted_program(
            name,
            "program.wf",
            source,
            OverlapLowering::On,
            Some(&cache),
        );
        let (missed, keyless) = cache.receipt_misses();
        assert!(missed > 0, "{name}: the first compile analyzes");
        assert_eq!(keyless, 0, "{name}: every analysis builds a key");
        let rebound = emitted_program(name, path, &moved, OverlapLowering::On, Some(&cache));
        assert_eq!(
            cache.receipt_misses(),
            (missed + 2, 0),
            "{name}: only the inserted function's judgment and permissions are analyzed afresh"
        );
        assert_eq!(rebound, fresh, "{name}: the compile from rebound receipts");
    }
}

/// A library module whose public function fills its array in a counted
/// loop, which [PAR-2] may overlap on the [OP-4] bound's affine map.
const GRID_GRAPH: &[u8] =
    b"pkg::grid: [];\npkg: [pkg::grid, std::process];\n\nentry app = pkg::main;\n";
const GRID_INTERFACE: &[u8] = b"public fn fill(cells: &Box<Array<u64>>) -> result: u64 writes(cells) doc \"Numbers every cell.\";\n";
const GRID_BODY: &[u8] = b"fn fill(cells: &Box<Array<u64>>) -> result: u64 writes(cells) {
  let count = cells^.inner.len;
  for (x in 0_u64..count) {
    set cells^.inner[x] = x;
  }
  return count;
}
";
const GRID_ROOT_INTERFACE: &[u8] =
    b"public fn main() -> status: std::process::ExitStatus pure doc \"Fills a grid.\";\n";
const GRID_ROOT_BODY: &[u8] = b"fn main() -> status: std::process::ExitStatus pure {
  let cells = box_array_filled::<u64>(count: 64_u64, value: 0_u64);
  let filled = pkg::grid::fill(cells: &cells);
  return std::process::exit_status(code: 0_u8);
}
";

/// [MOD-8, PAR-2] a library function's permission evidence travels in the
/// receipt its module's check records beside the function's interface
/// declaration, and an entry build whose composition takes that analysis
/// from the receipt, after an edit elsewhere, emits what a build of the same
/// inputs through no cache emits. The overlap builds take from receipts and
/// analyze afresh exactly what the same builds without overlap do, since an
/// analysis and its key do not depend on the overlap lowering. The reference
/// is the cacheless build, as in
/// `receipts_recorded_without_overlap_serve_an_overlap_lowering`.
#[test]
fn a_library_functions_permission_evidence_reaches_an_entry_build_from_its_receipt() {
    let graph = crate::form_module_graph(
        SourceInput::new("modules.wfg", GRID_GRAPH),
        CompilerLimits::default(),
    )
    .expect("the graph forms");
    let extra: &[u8] = b"fn extra() -> result: u64 pure {\n  return 1_u64;\n}\n";
    let unedited: Vec<(&str, &[u8])> = vec![
        ("grid/module.wfm", GRID_INTERFACE),
        ("grid/fill.wf", GRID_BODY),
        ("module.wfm", GRID_ROOT_INTERFACE),
        ("main.wf", GRID_ROOT_BODY),
    ];
    let mut edited = unedited.clone();
    edited.push(("extra.wf", extra));
    let entry = crate::ModuleEntry::Named("app");
    let uncached = |records: &[(&str, &[u8])], overlap| {
        crate::compile_module_program(
            &graph,
            &super::module_inputs(&graph, records),
            entry,
            CompilerLimits::default(),
            overlap,
        )
        .unwrap_or_else(|failure| panic!("the grid compiles: {failure}"))
        .into_string()
    };
    let oracle = uncached(&edited, OverlapLowering::On);
    assert_ne!(
        oracle,
        uncached(&edited, OverlapLowering::Off),
        "the overlap lowering of `fill`'s loop rests on its evidence"
    );
    // The unedited and then the edited inputs, built through one fresh
    // cache: the edited build's text, and for each build how many analyses
    // it took from receipts and how many it ran afresh, with a key and with
    // none.
    let sequence = |overlap, label: &str| {
        let directory = CacheDirectory::new(&format!("library-permission-evidence-{label}"));
        let cache = directory.open();
        let mut counts = Vec::new();
        let mut text = String::new();
        for records in [&unedited, &edited] {
            let (reused, _) = cache.receipt_counts();
            let (missed, keyless) = cache.receipt_misses();
            text = driver::build_module_entry(
                &graph,
                &super::module_inputs(&graph, records),
                entry,
                CompilerLimits::default(),
                overlap,
                Some(&cache),
            )
            .unwrap_or_else(|failure| panic!("the grid builds: {failure}"))
            .0
            .into_string();
            let (now_reused, _) = cache.receipt_counts();
            let (now_missed, now_keyless) = cache.receipt_misses();
            counts.push((
                now_reused - reused,
                now_missed - missed,
                now_keyless - keyless,
            ));
        }
        (text, counts)
    };
    let (_, without) = sequence(OverlapLowering::Off, "off");
    assert_eq!(
        (without[1].1, without[1].2),
        (2, 0),
        "without overlap, only the new function's judgment and permissions are analyzed afresh"
    );
    let (rebuilt, with) = sequence(OverlapLowering::On, "on");
    assert_eq!(
        with, without,
        "the overlap builds take from receipts and analyze afresh what the builds without overlap do"
    );
    assert!(
        rebuilt == oracle,
        "the build from receipts emits what a build through no cache emits"
    );
}
