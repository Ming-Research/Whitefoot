//! [PAR-1, PAR-2, PAR-3] the checker's permissions and separation certificates over programs only
//! the specification's rules accept.

use super::super::with_checked_program_using;
use super::{CompilationFailure, MAIN, judge, span};
use crate::semantic::kernel::permission::recording::{FunctionRecord, Recording};
use crate::semantic::kernel::permission::report::texts;
use crate::semantic::kernel::permission::{Apart, LoopPermission, Verdict};
use crate::semantic::kernel::tallies::{Counting, Tally};
use crate::{CompilerLimits, SourceInput};

/// The function `name` of a program of `items`, as the checker judges it, whether or not the
/// program is accepted.
fn judged(items: &str, name: &str) -> FunctionRecord {
    let (record, checked) = check_record(items, name);
    record.unwrap_or_else(|| panic!("the checker judges {name}: {checked:?}"))
}

/// Semantic failure can precede permission checking. Keep both observations
/// from the same run when the checker reaches the function.
fn check_record(items: &str, name: &str) -> (Option<FunctionRecord>, Result<(), CompilationFailure>) {
    let source = format!("{items}{MAIN}");
    let recording = Recording::start();
    let checked = with_checked_program_using(
        &[SourceInput::new("probe.wf", source.as_bytes())],
        None,
        CompilerLimits::default(),
        None,
        crate::VerdictScope::Bundle,
        |_, _| Ok(()),
    );
    let record = recording
        .finish()
        .into_iter()
        .flat_map(|group| group.functions)
        .find(|record| record.function == name);
    (record, checked)
}

fn report(record: &FunctionRecord) -> String {
    match &record.permissions {
        Ok(permissions) => texts(permissions, |node| record.spell(node)).join("\n"),
        Err(failure) => failure.0.clone(),
    }
}

/// Whether the statements that spell `first` and `second`, one after the
/// other, may overlap.
fn overlaps(record: &FunctionRecord, first: &str, second: &str) -> bool {
    let shown = report(record);
    let permissions = record.permissions.as_ref().unwrap_or_else(|_| panic!("{shown}"));
    let pair = permissions
        .pairs
        .iter()
        .find(|pair| record.spell(&pair.first).contains(first) && record.spell(&pair.second).contains(second))
        .unwrap_or_else(|| panic!("{first} and {second} are a pair: {shown}"));
    matches!(pair.verdict, Verdict::Granted)
}

const NODES: &str = "const letters: Array<u8, 2> =[97_u8, 98_u8];

struct Node {
  users: ConcurrentHashMap<u64>;
  next: Option<Box<Node>>;
}

fn total(entries: &Entries<u64>) -> result: u64 reads(entries) {
  return entries^.len;
}

fn fill(keys: &KeySet) -> result: unit writes(keys) {
  key_set_insert(keys: keys, key: &letters[0_u64..1_u64]);
  return unit;
}

";

/// [PAR-1, SHARE-2, STATE-5] entries selected again in each round, from a map
/// some unknown number of links below the root, depend on the key set they
/// are selected by and on no other: a write of that set keeps its order with a
/// use of them, and a write of another set does not.
#[test]
fn entries_a_loop_selects_below_a_cursor_depend_on_their_own_key_set() {
    for (row, written, overlap) in [("reads(keys), writes(other)", "other", true), ("reads(other), writes(keys)", "keys", false)] {
        let record = judged(
            &format!("{NODES}fn probe(root: &Node, keys: &KeySet, other: &KeySet) -> result: u64 reads(root), {row} {{\n  let size = other^.len;\n  let cursor = root;\n  let entries = &cursor^.users[keys^];\n  for (i in 0_u64..2_u64) {{\n    match cursor^.next {{\n      Some(value: child) => {{\n        set cursor = &child^.inner;\n      }}\n      None() => {{\n        break;\n      }}\n    }}\n    set entries = &cursor^.users[keys^];\n  }}\n  let count = total(entries: entries);\n  fill(keys: {written});\n  return count;\n}}\n"),
            "probe",
        );
        assert_eq!(overlaps(&record, "let count = total", "fill(keys:"), overlap, "{written}: {}", report(&record));
    }
}

/// [PAR-3] the first name of a certificate is the lower iteration, so a pair
/// of accesses is judged twice, each access once in the lower one: the read of
/// the next element meets the write only where the reader is the lower. The
/// pair is met in both source orders, since either alone would be right by the
/// place of the write in the body.
#[test]
fn a_certificate_judges_each_pair_with_either_access_in_the_lower_iteration() {
    let (write, read) = ("    set v^[i] = i;\n", "    let next = i + 1_u64;\n    let seen = v^[next];\n");
    for body in [[write, read].concat(), [read, write].concat()] {
        let source = format!(
            "fn probe(v: &[u64], count: u64) -> r: unit writes(v) contract {{\n  requires count < v^.len;\n}} {{\n  for (\n    i in 0_u64..count,\n    apart(a, b) {{\n    }}\n  ) {{\n{body}  }}\n  return unit;\n}}\n"
        );
        let record = judged(&source, "probe");
        let counted = certified(&record);
        assert!(matches!(counted.apart, Some(Apart::Rejects { .. })), "{source}\n{}", report(&record));
        assert!(!matches!(counted.verdict, Verdict::Granted), "{source}\n{}", report(&record));
    }
}

/// Each round fills its own row of `words` elements with its own number, a
/// width known only when the program runs.
const ROWS: &str = "fn fill(out: &[u64], value: u64) -> r: unit writes(out) {
  for (at in 0_u64..out^.len) {
    set out^[at] = value;
  }
  return unit;
}

fn probe(bits: &[u64], stop: u64, words: u64, count: u64) -> r: unit writes(bits) contract {
  requires words <= 65536_u64;
  requires count <= 4294967296_u64;
} {
  let total = words * count;
  if bits^.len == total {
  } else {
    return unit;
  }
  for (
    i in 0_u64..count,
    apart(a, b) {
      use words times (a + 1_u64 <= b);
    }
  ) {
    let start = words * i;
    let end = start + words;
    invariant within: end <= total {
      use words times (i + 1_u64 <= count);
    }
    fill(out: &bits^[start..end], value: i);
  }
  return unit;
}
";

/// `text` with its one `from` as `to`.
fn with(text: &str, from: &str, to: &str) -> String {
    assert_eq!(text.matches(from).count(), 1, "{from}");
    text.replace(from, to)
}

/// The loop of `probe` that carries a certificate.
fn certified(record: &FunctionRecord) -> &LoopPermission {
    record
        .permissions
        .as_ref()
        .ok()
        .and_then(|permissions| permissions.loops.iter().find(|counted| counted.apart.is_some()))
        .unwrap_or_else(|| panic!("a loop carries a certificate: {}", report(record)))
}

/// [PAR-3, PRF-1] the first name of a certificate is the lower of the two
/// iterations', and a multiplied step folds to the product each iteration
/// computes, so one step keeps the rows apart. A `break` before the product
/// leaves it: the product's domain is derived where the body begins. Its
/// operands may stand in either order, and in both [STATE-3].
#[test]
fn a_multiplied_step_over_two_iterations_keeps_their_rows_apart() {
    let leaving = with(ROWS, "    let start = words * i;\n", "    if i == stop {\n      break;\n    }\n    let start = words * i;\n");
    let swapped = with(ROWS, "let start = words * i", "let start = i * words");
    let both = with(ROWS, "    let start = words * i;\n", "    let again = i * words;\n    let start = words * i;\n");
    for source in [ROWS, &leaving, &swapped, &both] {
        let record = judged(source, "probe");
        assert_eq!(certified(&record).apart, Some(Apart::Holds), "{}", report(&record));
    }
    let record = judged(ROWS, "probe");
    assert!(matches!(certified(&record).verdict, Verdict::Granted), "{}", report(&record));
}

/// The rows where only tests in the body bound the product.
fn guarded_rows() -> String {
    let guarded = with(
        &with(ROWS, "  requires words <= 65536_u64;\n  requires count <= 4294967296_u64;\n", "  requires count <= bits^.len;\n"),
        "  let total = words * count;\n  if bits^.len == total {\n  } else {\n    return unit;\n  }\n",
        "",
    );
    with(
        &guarded,
        "    let start = words * i;\n    let end = start + words;\n    invariant within: end <= total {\n      use words times (i + 1_u64 <= count);\n    }\n    fill(out: &bits^[start..end], value: i);\n",
        "    if words <= 1000_u64 {\n      if i <= 1000_u64 {\n        let start = words * i;\n        let end = start + words;\n        if end <= bits^.len {\n          fill(out: &bits^[start..end], value: i);\n        }\n      }\n    }\n",
    )
}

/// [PAR-3, PRF-1] a step that says less, that folds to no product of the body,
/// or that names the iterations in the other order proves nothing. A product
/// whose domain a branch of the body gives is no product where the body
/// begins.
#[test]
fn a_multiplied_step_that_does_not_give_the_rows_leaves_the_certificate_rejected() {
    let step = "use words times (a + 1_u64 <= b);";
    let without = with(ROWS, &format!("      {step}\n"), "");
    let guarded = guarded_rows();
    for source in [
        with(ROWS, step, "use count times (a + 1_u64 <= b);"),
        with(ROWS, step, "use words times (a + 2_u64 <= b);"),
        with(ROWS, step, "use words times (b + 1_u64 <= a);"),
        with(ROWS, step, "use (a + 1_u64 <= b);"),
        without,
        guarded,
    ] {
        let record = judged(&source, "probe");
        let counted = certified(&record);
        assert!(matches!(counted.apart, Some(Apart::Rejects { .. } | Apart::Rejected(_))), "{source}\n{}", report(&record));
        assert!(!matches!(counted.verdict, Verdict::Granted), "{source}\n{}", report(&record));
    }
}

/// [PRF-1, DIAG-5] a product with one of a certificate's names is one the body
/// forms, which no `let` before the loop can: the repair asks for it there,
/// with its operands bounded before the loop. Carried out, the certificate
/// holds: [`many_products`] with one step is [`guarded_rows`] with the bounds
/// required of the caller in place of the tests.
#[test]
fn a_product_of_an_iteration_that_folds_to_nothing_is_repaired_in_the_body() {
    let unformed = with(ROWS, "use words times (a + 1_u64 <= b);", "use count times (a + 1_u64 <= b);");
    for (source, multiplicity) in [(unformed, "count"), (guarded_rows(), "words")] {
        let record = judged(&source, "probe");
        let Some(Apart::Rejected(rejection)) = &certified(&record).apart else {
            panic!("the step's product folds to nothing: {}", report(&record));
        };
        let words = rejection.repair().iter().map(|alternative| alternative.words()).collect::<Vec<_>>();
        assert_eq!(
            words,
            [format!(
                "compute the product of `{multiplicity}` with the loop's binder in a `let` of the loop's body, with both bounded before the loop or in its header so that the product is proved within its type where the body begins"
            )]
        );
        assert!(rejection.payload().contains("in the loop's body with its domain derived where the body begins"), "{}", rejection.payload());
    }
    let record = judged(&many_products(1), "probe");
    assert_eq!(certified(&record).apart, Some(Apart::Holds), "{}", report(&record));
}

/// A loop that fills its row of `bits` beside `steps` multiplications by
/// different widths, with a step for each. No two steps state one comparison
/// [PRF-1].
fn many_products(steps: usize) -> String {
    let each = |text: &dyn Fn(usize) -> String| (0..steps).map(text).collect::<String>();
    format!(
        "{}fn probe(bits: &[u64], {}count: u64) -> r: unit writes(bits) contract {{\n  requires count <= 1000_u64;\n{}}} {{\n  for (\n    i in 0_u64..count,\n    apart(a, b) {{\n{}    }}\n  ) {{\n{}    let end = start0 + words0;\n    if end <= bits^.len {{\n      fill(out: &bits^[start0..end], value: i);\n    }}\n  }}\n  return unit;\n}}\n",
        ROWS.split_once("fn probe").expect("the helper comes first").0,
        each(&|step| format!("words{step}: u64, ")),
        each(&|step| format!("  requires words{step} <= 1000_u64;\n")),
        each(&|step| match step {
            0 => "      use words0 times (a + 1_u64 <= b);\n".to_owned(),
            _ => format!("      use words{step} times (a <= b + {step}_u64);\n"),
        }),
        each(&|step| format!("    let start{step} = words{step} * i;\n")),
    )
}

/// Each step's products are compared with the body's multiplications, so
/// twice as many of both compare four times as many.
#[test]
fn the_products_of_a_certificate_grow_at_most_five_fold_when_its_steps_double() {
    let mut before = None;
    for steps in [2, 4, 8] {
        let counting = Counting::start();
        let record = judged(&many_products(steps), "probe");
        let products = counting.of(Tally::Product);
        drop(counting);
        assert_eq!(certified(&record).apart, Some(Apart::Holds), "{steps} steps: {}", report(&record));
        assert!(products > 0, "the products are counted");
        if let Some(before) = before {
            assert!(products <= 5 * before, "{products} at {steps} steps, {before} at half as many");
        }
        before = Some(products);
    }
}

/// [PAR-1, SHARE-2, REF-4] the `len` of the entries a key set selects is a
/// value of the reference, and the reference depends on that key set: a read
/// of it keeps its order with a write of the set, and not with one of another.
#[test]
fn the_length_of_selected_entries_depends_on_their_key_set() {
    for (row, written, overlap) in [("reads(keys), writes(other)", "other", true), ("reads(other), writes(keys)", "keys", false)] {
        let record = judged(
            &format!("{NODES}fn probe(root: &Node, keys: &KeySet, other: &KeySet) -> result: u64 reads(root), {row} {{\n  let size = other^.len;\n  let entries = &root^.users[keys^];\n  let count = entries^.len;\n  fill(keys: {written});\n  return count;\n}}\n"),
            "probe",
        );
        assert_eq!(overlaps(&record, "let count = entries", "fill(keys:"), overlap, "{written}: {}", report(&record));
    }
}

/// [PAR-3, OWN-7] the multiplied step separates each row from the others and
/// from nothing else: a round that also reads the first element after its row
/// reads the next round's, and one that reads the last before its row reads
/// the round before's, whichever of the two iterations is the lower.
#[test]
fn a_multiplied_step_leaves_a_read_of_a_neighbouring_row_overlapping() {
    let fill = "    fill(out: &bits^[start..end], value: i);\n";
    let after = with(ROWS, fill, &format!("    if end < total {{\n      let seen = bits^[end];\n    }}\n{fill}"));
    let before = with(ROWS, fill, &format!("{fill}    if 1_u64 <= start {{\n      let last = start - 1_u64;\n      let seen = bits^[last];\n    }}\n"));
    for source in [after, before] {
        let record = judged(&source, "probe");
        let counted = certified(&record);
        assert!(matches!(counted.apart, Some(Apart::Rejects { .. })), "{source}\n{}", report(&record));
        assert!(!matches!(counted.verdict, Verdict::Granted), "{source}\n{}", report(&record));
    }
}

/// [PRF-1, STATE-5] a step's multiplicity is the value its name has where the
/// loop is entered. A width a round changes is another value in the body, so
/// the body's product is not the step's: with widths 5 and then 1 the first
/// two rows are 0..5 and 1..2.
#[test]
fn a_width_the_loop_changes_gives_no_product_for_a_multiplied_step() {
    for (change, holds) in [("", true), ("    set width = 1_u64;\n", false)] {
        let source = format!(
            "{}fn probe(bits: &[u64], words: u64, count: u64) -> r: unit writes(bits) contract {{\n  requires words <= 1000_u64;\n  requires count <= 1000_u64;\n}} {{\n  let width = words;\n  for (\n    i in 0_u64..count,\n    invariant narrow: width <= 1000_u64,\n    apart(a, b) {{\n      use width times (a + 1_u64 <= b);\n    }}\n  ) {{\n    let start = width * i;\n    let end = start + width;\n    if end <= bits^.len {{\n      fill(out: &bits^[start..end], value: i);\n    }}\n{change}  }}\n  return unit;\n}}\n",
            ROWS.split_once("fn probe").expect("the helper comes first").0,
        );
        let record = judged(&source, "probe");
        let counted = certified(&record);
        assert_eq!(counted.apart == Some(Apart::Holds), holds, "{source}\n{}", report(&record));
        assert_eq!(matches!(counted.verdict, Verdict::Granted), holds, "{source}\n{}", report(&record));
    }
}

const NONE: &str = "const zero: Array<u64, 1> =[0_u64];\n\n";

/// [PAR-1, PAR-2] a header invariant only the specification's rules form is a fact the iterations
/// before establish, as any other: the inner loop's `y <= done`, and with it the domain of `k - y`,
/// is derived in order by the outer loop's `done == k`, and by one iteration alone only where it
/// names `k` itself.
#[test]
fn an_iteration_does_not_rest_on_its_loops_invariant_of_a_new_form() {
    for (counted, behind, granted) in [
        ("done == k", "y <= done", false),
        ("done == k + zero[0_u64]", "y <= done", false),
        ("done == k + zero[0_u64]", "y <= k", true),
    ] {
        let source = format!(
            "{NONE}fn probe(count: u64, out: &[u64]) -> r: u64 writes(out) contract {{\n  requires count <= out^.len;\n}} {{\n  let done = 0_u64;\n  for (\n    k in 0_u64..count,\n    invariant counted: {counted}\n  ) {{\n    let y = 0_u64;\n    for (\n      r in 0_u64..2_u64,\n      invariant behind: {behind}\n    ) {{\n      let gap = k - y;\n      set out^[k] = gap;\n      set y = k;\n    }}\n    set done = done +wrap 1_u64;\n  }}\n  return done;\n}}\n"
        );
        assert!(judge(&format!("{source}{MAIN}")).is_ok(), "accepted in order: {source}");
        let record = judged(&source, "probe");
        let shown = report(&record);
        let permissions = record.permissions.as_ref().unwrap_or_else(|_| panic!("{shown}"));
        let outer = permissions.loops.iter().find(|counted| record.spell(&counted.node).contains("counted:"));
        let outer = outer.unwrap_or_else(|| panic!("the outer loop is judged: {shown}"));
        assert_eq!(matches!(outer.verdict, Verdict::Granted), granted, "{counted}, {behind}: {shown}");
    }
}

/// [PAR-1] what a call owes by a range clause, or by a clause only the specification's rules form,
/// is an obligation of its statement: two calls that share no written place do not overlap where
/// the first one's postcondition proves it, and do where a requirement of the function does.
#[test]
fn a_call_does_not_rest_on_the_call_before_for_a_requirement_with_no_shared_record() {
    let table = "const table: Array<u64, 4> =[9_u64, 5_u64, 2_u64, 7_u64];\n\n";
    for clause in ["forall low(j in 0_u64..1_u64): rows^[j] <= 7_u64", "rows^[0_u64] <= table[3_u64]"] {
        for (given, granted) in [(String::new(), false), (format!(" contract {{\n  requires {clause};\n}}"), true)] {
            let source = format!(
                "{table}fn seen(rows: &Array<u64, 1>) -> r: u64 reads(rows) contract {{\n  ensures {clause};\n}} {{\n  loop @spin {{\n    if rows^[0_u64] <= 7_u64 {{\n      return rows^[0_u64];\n    }}\n  }}\n}}\n\nfn need(rows: &Array<u64, 1>) -> r: u64 reads(rows) contract {{\n  requires {clause};\n}} {{\n  return rows^[0_u64];\n}}\n\nfn probe(rows: &Array<u64, 1>) -> r: u64 reads(rows){given} {{\n  let one = seen(rows: rows);\n  let two = need(rows: rows);\n  return two;\n}}\n"
            );
            if granted {
                assert!(judge(&format!("{source}{MAIN}")).is_ok(), "accepted: {source}");
            }
            let record = judged(&source, "probe");
            assert_eq!(overlaps(&record, "let one", "let two"), granted, "{clause}: {}", report(&record));
        }
    }
}

/// A function whose two loops each update a cell of an array of its own, the
/// one through `both` and the other through `pass`. `both` adds to its first
/// referent itself and passes only its second on to `pass`, which passes its
/// own on as the first of `both`. The loops and the two functions stand in
/// either order.
pub(super) fn mutual_callees(both_loop_first: bool, both_first: bool) -> String {
    let both = "fn both(one: &u64, other: &u64, by: u64) -> result: unit writes(one), writes(other) {
  set one^ = one^ +wrap by;
  if 1_u64 < by {
    let less = by / 2_u64;
    pass(cell: other, by: less);
  }
  return unit;
}

";
    let pass = "fn pass(cell: &u64, by: u64) -> result: unit writes(cell) {
  let own = 0_u64;
  both(one: cell, other: &own, by: by);
  return unit;
}

";
    let through = |binder: &str, read: &str, call: &str| {
        format!("  for ({binder} in 0_u64..8_u64) {{\n    let {read} = a^[{binder}];\n    if {read} < 8_u64 {{\n{call}    }}\n  }}\n")
    };
    let by_both = through("k", "x", "      let spare = 0_u64;\n      both(one: &hist[x], other: &spare, by: k);\n");
    let by_pass = through("m", "y", "      pass(cell: &hist[y], by: m);\n");
    let ordered = |first: bool, one: &str, other: &str| if first { format!("{one}{other}") } else { format!("{other}{one}") };
    format!(
        "{}fn count(a: &Array<u64, 8>) -> result: u64 reads(a) {{\n  let hist = array_filled::<u64, 8>(value: 0_u64);\n{}  return hist[0_u64];\n}}\n",
        ordered(both_first, both, pass),
        ordered(both_loop_first, &by_both, &by_pass),
    )
}

/// [PAR-4] only the chain of calls that carry the cell has to be acyclic:
/// `pass` hands its cell to `both`, which adds to it itself and hands it to
/// no one. Whether a loop through either may overlap is a property of the
/// program, so it is the same whichever loop is judged first.
#[test]
fn a_cycle_that_carries_another_cell_leaves_an_accumulation_in_either_order() {
    let mut wrong = Vec::new();
    for (both_loop_first, both_first) in [(true, true), (true, false), (false, true), (false, false)] {
        let record = judged(&mutual_callees(both_loop_first, both_first), "count");
        let shown = report(&record);
        let permissions = record.permissions.as_ref().unwrap_or_else(|_| panic!("{shown}"));
        assert_eq!(permissions.loops.len(), 2, "{shown}");
        if !permissions.loops.iter().all(|counted| matches!(counted.verdict, Verdict::Granted)) {
            wrong.push(format!("== the loop of `both` first: {both_loop_first}, `both` declared first: {both_first}\n{shown}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [PAR-4] a chain of calls that carries the cell back to where it started is
/// no accumulation, whichever of its functions is asked about first: here
/// `both` hands the cell it adds to on to `pass`, which hands it to `both`.
#[test]
fn a_cycle_that_carries_the_cell_leaves_no_accumulation_in_either_order() {
    for (both_loop_first, both_first) in [(true, true), (true, false), (false, true), (false, false)] {
        let source = mutual_callees(both_loop_first, both_first)
            .replace("pass(cell: other, by: less);", "pass(cell: one, by: less);\n    set other^ = less;");
        let record = judged(&source, "count");
        let shown = report(&record);
        let permissions = record.permissions.as_ref().unwrap_or_else(|_| panic!("{shown}"));
        assert_eq!(permissions.loops.len(), 2, "{shown}");
        assert!(!permissions.loops.iter().any(|counted| matches!(counted.verdict, Verdict::Granted)), "{shown}");
    }
}

/// [OP-17, PAR-1..3] The runtime quotient is bounded by the length of a local array.
/// For the other rows the read is below 16 and can coincide with a different
/// iteration's write in 0..8. See also proof/Fixtures/MemberResults.lean.
#[test]
fn member_results_bound_reads_and_separate_them_from_writes() {
    for expr in [
        "i / 2_u64", "n / d", "i % 2_u64", "ishr(i, 1_u32)", "i +wrap 1_u64",
        "i *wrap 2_u64", "i -sat 2_u64", "imin(i, 3_u64)", "iand(i, 3_u64)", "i +checked 1_u64",
        "imulhi(i, 2_u64)", "reinterpret::<i64, u64>(3_i64)", "cvt::<u32, u64>(3_u32)", "cvt.checked::<i64, u64>(3_i64)",
    ] {
        for high in [false, true] {
            let w = if high { "i + 16_u64" } else { "i" };
            let accesses = format!("let seen = a^[k];\nlet w = {w};\nset a^[w] = i;");
            let body = if expr == "n / d" {
                let idx = if high { "i" } else { "0_u64" };
                format!("    let k = n / d;\n    let small = array_filled::<u64, 4>(value: 0_u64);\n    let seen = small[k];\n    set a^[{idx}] = i;")
            } else if expr.contains("checked") {
                let inside = accesses.replace('\n', "\n        ");
                format!("    let z = {expr};\n    match z {{\n      Ok(value: k) => {{\n        {inside}\n      }}\n      Err(error: err) => {{\n      }}\n    }}")
            } else {
                format!("    let k = {expr};\n    {}", accesses.replace('\n', "\n    "))
            };
            for apart in [false, true] {
                let head = if apart { "\n    i in 0_u64..8_u64,\n    apart(p, q) {\n    }\n  " } else { "i in 0_u64..8_u64" };
                let source = format!("fn probe(a: &Array<u64, 24>, n: u64, d: u64) -> result: unit writes(a) contract {{\n  requires 1_u64 <= d;\n  requires d <= 16_u64;\n  requires n < 4_u64 * d;\n}} {{\n  for ({head}) {{\n{body}\n  }}\n  return unit;\n}}\n");
                let (record, result) = check_record(&source, "probe");
                let record = record.unwrap_or_else(|| panic!("{source}{result:?}"));
                let shown = report(&record);
                let loops = &record.permissions.as_ref().unwrap_or_else(|_| panic!("{source}{shown}")).loops;
                assert_eq!(loops.len(), 1, "{source}{shown}");
                let counted = &loops[0];
                assert_eq!(matches!(counted.verdict, Verdict::Granted), high, "{source}{shown}");
                assert!(matches!((apart, high, &counted.apart),
                    (false, _, None) | (true, true, Some(Apart::Holds)) | (true, false, Some(Apart::Rejects { .. }))), "{source}{shown}");
                if apart && !high {
                    let failure = result.expect_err("the certificate must reject");
                    assert_eq!(failure.rule_id(), Some("PAR-3"), "{source}{failure}");
                } else {
                    assert!(result.is_ok(), "{source}{result:?}");
                }
            }
        }
    }
}

/// [OP-17, PAR-2] Each invalid control must fail at the intended call,
/// operation or subscript, before a permission can justify anything.
#[test]
fn member_result_guards_and_row_operands() {
    let check = |args: &str, req: &str, body: &str, rejected: Option<(&str, &str)>| {
        let req = req.replace("; ", ";\n  ");
        let body = body.replace("; ", ";\n    ");
        let source = format!(
            "fn limit(x: i64, y: i64) -> result: unit pure contract {{\n  requires x <= y;\n}} {{\n  return unit;\n}}\n\n\
             fn bounded(x: u64, y: u64) -> result: unit pure contract {{\n  requires x <= y;\n}} {{\n  return unit;\n}}\n\n\
             fn equal(x: u64, y: u64) -> result: unit pure contract {{\n  requires x == y;\n}} {{\n  return unit;\n}}\n\n\
             fn probe({args}) -> result: unit pure contract {{\n  requires {req};\n}} {{\n  for (i in 0_u64..8_u64) {{\n    {body}\n  }}\n  return unit;\n}}\n"
        );
        let (record, result) = check_record(&source, "probe");
        if let Some((rule, cited)) = rejected {
            let failure = result.expect_err("the target obligation must fail");
            assert_eq!(failure.rule_id(), Some(rule), "{source}{failure}");
            assert_eq!(&source[span(&failure)], cited, "{source}{failure}");
        } else {
            assert!(result.is_ok(), "{source}{result:?}");
            let record = record.expect("an accepted probe has a permission record");
            let loops = &record.permissions.as_ref().unwrap().loops;
            assert_eq!(loops.len(), 1);
            assert!(matches!(loops[0].verdict, Verdict::Granted), "{source}{}", report(&record));
        }
    };
    for same in [true, false] {
        let low = if same { "0_i64" } else { "-1_i64" };
        check("a: i64, d: i64", "1_i64 <= d", &format!("let q = a / d; if a >= {low} {{\n      limit(x: q, y: a);\n    }}"), (!same).then_some(("REL-6", "limit(x: q, y: a)")));
        let d = if same { 3 } else { 2 };
        check("a: u64", "a < 1000_u64",
            &format!("let r = a % 3_u64; let q = a / {d}_u64; let v = q * 3_u64; let sum = v + r; bounded(x: sum, y: a);"), (!same).then_some(("REL-6", "bounded(x: sum, y: a)")));
        let shift = if same { "s" } else { "t" };
        check("a: u64, s: u32, t: u32", "a <= 1000_u64; requires s <= 20_u32; requires t <= 20_u32",
            &format!("let m = ishl(1_u64, s); let q = ishr(a, {shift}); let d = a / m; let p1 = q * m; let p2 = d * m; equal(x: p1, y: p2);"), (!same).then_some(("REL-6", "equal(x: p1, y: p2)")));
        // The divisor may be zero. Only Ok supplies the exact row's domain.
        let step = "\n        let q = n / d;";
        let (ok, err) = if same { (step, "") } else { ("", step) };
        check("n: u64, d: u64", "d <= 16_u64",
            &format!("let z = n /checked d; match z {{\n      Ok(value: k) => {{{ok}\n      }}\n      Err(error: err) => {{{err}\n      }}\n    }}"),
            (!same).then_some(("OP-17", "n / d")));
        for (op, exact) in [("iabs", "iabs(x)"), ("ineg", "ineg(x)")] {
            let step = format!("\n        let y = {op}(x);");
            let (ok, err) = if same { (step.as_str(), "") } else { ("", step.as_str()) };
            check("x: i32", "x == x",
                &format!("let z = {op}.checked(x); match z {{\n      Ok(value: k) => {{{ok}\n      }}\n      Err(error: err) => {{{err}\n      }}\n    }}"), (!same).then_some(("OP-17", exact)));
        }
        for product in ["q * p", "p * q"] {
            check("a: u64, s: u32, t: u32", "a <= 1000_u64; requires s <= 20_u32; requires t <= 20_u32",
                &format!("let p = ishl(1_u64, {shift}); let q = ishr(a, s); let product = {product}; bounded(x: product, y: a);"), (!same).then_some(("REL-6", "bounded(x: product, y: a)")));
        }
    }
    for arm in 0..3 {
        let at = |k| match k {
            2 if arm == k => "\n    let y = x + 1_u64;",
            _ if arm == k => "\n        let y = x + 1_u64;",
            _ => "",
        };
        check("x: u64", "1_u64 <= x",
            &format!("let z = x +checked 1_u64; match z {{\n      Ok(value: k) => {{{}\n      }}\n      Err(error: err) => {{{}\n      }}\n    }}{}", at(0), at(1), at(2)), (arm != 0).then_some(("OP-17", "x + 1_u64")));
    }
    check("n: u64, d: u64", "1_u64 <= d; requires d <= 16_u64; requires n < 4_u64 * d",
        "let q = n / d; let k = q / 2_u64; let a = array_filled::<u64, 2>(value: 0_u64); let v = a[k];", None);
    check("n: u64, d: u64", "1_u64 <= d; requires d <= 16_u64; requires n < 5_u64 * d",
        "let q = n / d; let k = q / 2_u64; let a = array_filled::<u64, 2>(value: 0_u64); let v = a[k];", Some(("OP-4", "[k]")));
    check("n: u64, d: u64", "1_u64 <= d; requires d <= 16_u64; requires n < 8_u64 * d",
        "let q = n / d; let k = q / 2_u64; let h = k / 2_u64; let a = array_filled::<u64, 2>(value: 0_u64); let v = a[h];", Some(("OP-4", "[h]")));
    check("d: u64", "d <= 1_u64", "let q = i / d;", Some(("OP-17", "i / d")));
    check("n: u64, d: u64", "1_u64 <= d; requires d <= 16_u64; requires n < 5_u64 * d",
        "let q = n / d; let a = array_filled::<u64, 4>(value: 0_u64); let x = a[q];", Some(("OP-4", "[q]")));
}

/// [PAR-1..3] Compare the same pair with and without an empty certificate.
/// The ledger and the source verdict come from one check per program.
fn quotient_writes(factor: u64, body: &str, apart: bool, granted: bool) {
    let head = if apart { "\n    i in 0_u64..8_u64,\n    apart(p, q) {\n    }\n  " } else { "i in 0_u64..8_u64" };
    let source = format!("fn probe(a: &Array<u64, 24>, n: u64, d: u64) -> result: unit writes(a) contract {{
  requires 1_u64 <= d;
  requires d <= 16_u64;
  requires n < {factor}_u64 * d;
}} {{
  for ({head}) {{
    let k = n / d;
    {body}
  }}
  return unit;
}}
");
    let (record, result) = check_record(&source, "probe");
    let record = record.unwrap_or_else(|| panic!("{source}{result:?}"));
    let shown = report(&record);
    let loops = &record.permissions.as_ref().unwrap_or_else(|_| panic!("{source}{shown}")).loops;
    assert_eq!(loops.len(), 1);
    assert!(matches!((granted, &loops[0].verdict),
        (true, Verdict::Granted) | (false, Verdict::NotGranted(_))), "{source}{shown}");
    if apart && !granted {
        assert_eq!(result.expect_err("failed separation").rule_id(), Some("PAR-3"));
    } else {
        assert!(result.is_ok(), "{source}{result:?}");
    }
}

#[test]
fn quotient_branch_controls_identical_writes() {
    for limit in [2, 3] {
        for apart in [true, false] {
            quotient_writes(4, &format!("if k > {limit}_u64 {{\n      set a^[0_u64] = i;\n    }}"), apart, limit == 3);
        }
    }
}

#[test]
fn a_varying_offset_selects_no_constant_quotient_bound() {
    quotient_writes(4, "let seen = a^[k];\n    let w = i + 16_u64;\n    set a^[w] = i;", false, false);
}

/// [PAR-1, PAR-2] Either access is possible alone in all four programs.
/// Only the conditions together can separate these identical places.
#[test]
fn both_access_conditions_decide_ordinary_overlap() {
    for (comparison, granted) in [("<=", false), ("==", true)] {
        let source = format!("fn probe(out: &Array<u64, 4>) -> result: unit writes(out) {{
  for (k in 0_u64..4_u64) {{
    if k {comparison} 1_u64 {{
      set out^[0_u64] = k;
    }}
  }}
  return unit;
}}
");
        let (record, result) = check_record(&source, "probe");
        result.expect("a sequential loop");
        let record = record.unwrap();
        let loops = &record.permissions.as_ref().unwrap().loops;
        assert_eq!(loops.len(), 1);
        assert_eq!(matches!(loops[0].verdict, Verdict::Granted), granted, "{}", report(&record));
    }
    for (limit, granted) in [(1, false), (2, true)] {
        let source = format!("fn probe(out: &Array<u64, 4>, k: u64) -> result: unit writes(out) {{
  if k < 2_u64 {{
    set out^[0_u64] = 1_u64;
  }}
  if k >= {limit}_u64 {{
    set out^[0_u64] = 2_u64;
  }}
  return unit;
}}
");
        let (record, result) = check_record(&source, "probe");
        result.expect("sequential statements");
        let record = record.unwrap();
        assert_eq!(overlaps(&record, "if k <", "if k >="), granted, "{}", report(&record));
    }
}

/// [PAR-2, DER-1, OP-17] Only the else edge excludes both 0 and 1.
/// With the weaker bound, n = 4 and d = 1 take it in every iteration.
#[test]
fn excluded_match_labels_select_nested_quotient_bounds() {
    let body = "let h = k / 2_u64;
    match h {
      0_u64 => {
        let x = 0_u64;
      }
      1_u64 => {
        let y = 1_u64;
      }
      else => {
        set a^[0_u64] = i;
      }
    }";
    quotient_writes(5, body, false, false);
    quotient_writes(4, body, false, true);
}

/// Whether each counted loop of `probe`, the outer before the inner, may
/// overlap its iterations; the program is accepted.
fn loops_granted(body: &str) -> (Vec<bool>, String) {
    let source = format!("fn probe(out: &Array<u64, 4>, k: u64) -> result: unit writes(out) {{\n{body}\n  return unit;\n}}\n");
    let (record, result) = check_record(&source, "probe");
    assert!(result.is_ok(), "{source}{result:?}");
    let record = record.unwrap();
    let shown = report(&record);
    let loops = &record.permissions.as_ref().unwrap_or_else(|_| panic!("{shown}")).loops;
    (loops.iter().map(|item| matches!(item.verdict, Verdict::Granted)).collect(), format!("{source}{shown}"))
}

/// [PAR-1, PAR-2] Each iteration's facts are about its own values. Two
/// iterations take an inner binder, an inner loop's exit or a branch each for
/// itself, so facts that no one iteration has together contradict nothing.
#[test]
fn facts_of_two_iterations_do_not_contradict_through_one_name() {
    let cases: [(&str, &str, &[bool]); 6] = [
        ("iteration 1 writes and iteration 2 reads", "  for (i in 0_u64..4_u64) {
    if i == 1_u64 {
      set out^[0_u64] = i;
    }
    if i == 2_u64 {
      let seen = out^[0_u64];
    }
  }", &[false]),
        ("iteration 1 writes and reads", "  for (i in 0_u64..4_u64) {
    if i == 1_u64 {
      set out^[0_u64] = i;
      let seen = out^[0_u64];
    }
  }", &[true]),
        ("every i writes once, at j == i", "  for (i in 0_u64..4_u64) {
    for (j in 0_u64..4_u64) {
      if j == i {
        set out^[0_u64] = j;
      }
    }
  }", &[false, true]),
        ("a read inside the inner loop and a write past its exit", "  for (i in 0_u64..4_u64) {
    for (j in 0_u64..4_u64) {
      let seen = out^[0_u64];
    }
    if i == 1_u64 {
      set out^[0_u64] = i;
    }
  }", &[false, true]),
        ("a cell read before the write it guards", "  for (i in 0_u64..4_u64) {
    let seen = out^[1_u64];
    if seen == 0_u64 {
      set out^[1_u64] = 1_u64 +wrap i;
    }
  }", &[false]),
        ("opposite branches on one value of no iteration", "  for (i in 0_u64..4_u64) {
    if k < 2_u64 {
      let seen = out^[0_u64];
    } else {
      if i == 1_u64 {
        set out^[0_u64] = i;
      }
    }
  }", &[true]),
    ];
    let mut wrong = Vec::new();
    for (name, body, expected) in cases {
        let (granted, shown) = loops_granted(body);
        if granted != expected {
            wrong.push(format!("{name}: {granted:?}, not {expected:?}\n{shown}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [PAR-1] A statement after a loop does not take the loop's exit condition
/// as its own, and a condition on a variable the first statement sets is on
/// the value each statement reads. All four pairs write one place in order.
#[test]
fn a_statement_does_not_contradict_what_the_one_before_it_left() {
    let cases = [
        ("  for (i in 0_u64..4_u64) {
    set out^[0_u64] = i;
  }
  set out^[0_u64] = 9_u64;", "for (i", "= 9_u64"),
        ("  let c = 0_u64;
  loop {
    if c >= 4_u64 {
      break;
    }
    set out^[0_u64] = c;
    set c = c +wrap 1_u64;
  }
  set out^[0_u64] = 9_u64;", "loop {", "= 9_u64"),
        ("  let c = k;
  if c < 2_u64 {
    set out^[0_u64] = 1_u64;
    set c = 9_u64;
  }
  if c >= 2_u64 {
    set out^[0_u64] = 2_u64;
  }", "if c <", "if c >="),
        ("  if k < 2_u64 {
    set out^[0_u64] = 1_u64;
  }
  for (i in 0_u64..4_u64) {
    if i >= 2_u64 {
      set out^[0_u64] = i;
    }
  }", "if k <", "for (i"),
    ];
    let mut wrong = Vec::new();
    for (body, first, second) in cases {
        let source = format!("fn probe(out: &Array<u64, 4>, k: u64) -> result: unit writes(out) {{\n{body}\n  return unit;\n}}\n");
        let (record, result) = check_record(&source, "probe");
        assert!(result.is_ok(), "{source}{result:?}");
        let record = record.unwrap();
        if overlaps(&record, first, second) {
            wrong.push(format!("{source}{}", report(&record)));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [OP-17, DER-1] The payload of `Ok` has the exact quotient's bounds, which
/// `propagate` takes as a `match` does, at the word's width and at a byte's. Each bound is met: with the
/// weaker premise n = 4 * d reads one element past the array.
#[test]
fn a_checked_payload_keeps_its_bound_past_a_match() {
    let program = |ty: &str, factor: u32, step: &str| {
        format!("fn probe(n: {ty}, d: {ty}, a: &Array<u64, 4>) -> result: Result<u64, DivError> reads(a) contract {{
  requires 1_{ty} <= d;
  requires d <= 16_{ty};
  requires n < {factor}_{ty} * d;
}} {{
{step}
}}
")
    };
    let forwarded = "  let outcome = n /checked d;
  let k = propagate outcome;
  let v = a^[k];
  return Ok<u64, DivError>(value: v);";
    let narrow = "  match n /checked d {
    Ok(value: k) => {
      let at = cvt::<u8, u64>(k);
      let v = a^[at];
      return Ok<u64, DivError>(value: v);
    }
    Err(error: refused) => {
      return Err<u64, DivError>(error: refused);
    }
  }";
    for (ty, step, site) in [("u64", forwarded, "[k]"), ("u8", narrow, "[at]")] {
        let good = program(ty, 4, step);
        let (_, result) = check_record(&good, "probe");
        assert!(result.is_ok(), "{good}{result:?}");
        let bad = program(ty, 5, step);
        let failure = check_record(&bad, "probe").1.expect_err("an index past the array");
        assert_eq!(failure.rule_id(), Some("OP-4"), "{bad}{failure:?}");
        assert_eq!(&bad[span(&failure)], site, "{failure}");
    }
}
