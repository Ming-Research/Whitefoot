//! [OWN-13] a match through a reference on a subscripted element whose type is
//! not copy: "Matching through a reference leaves the scrutinee live and binds
//! each payload as a reference", whatever storage the subscript selects.
//!
//! The kinds are the indexable bases of [OP-4]: an `Array`, a `Slots` and a
//! `Ring` of either capacity, a `Paged`, an `Entries`, a map, and the run a
//! `&[T]` or a `&Run<T>` names or a segment or page subscript selects. Two
//! readers judge a subscripted place: the container read (a map entry, a
//! window, array or entries element, and a field below one of these) and the
//! run element's own judgment. Each kind below is one source, judged under
//! both rule sets, since the rule reads no rule set. The same referent read
//! outside a match is judged by its position's own rule, as a place through
//! `^` with no subscript is.

use crate::{CompilationFailure, CompilerLimits, RuleSet, SourceInput};

/// The element types the sources share: an enum with an affine payload, and a
/// struct whose field `len` is spelled as a measure member [MSR-1, TYPE-10].
const DECLARATIONS: &str = "enum Slot {
  Empty();
  Held(owner: Box<u64>);
}

struct Cell {
  len: Slot;
  spare: Slot;
}

struct Store {
  slot: Slot;
  items: Array<Slot, 2>;
}
";

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// One function per kind of subscripted storage, each matching a `Slot` it
/// selects through `^`, reading and writing through the payload binder.
const KINDS: [(&str, &str); 16] = [
    (
        "a map entry in a statement's block",
        "const names: Array<u8, 1> =[97_u8];

fn bump(store: &Shared<ConcurrentHashMap<Box<u64>>>) -> result: u64 reads(store) waits {
  let key = &names[0_u64..1_u64];
  let seen = 0_u64;
  atomic t = &store^ {
    match t^[key] {
      Some(value: kept) => {
        set kept^.inner = kept^.inner +wrap 1_u64;
        set seen = kept^.inner;
      }
      None() => {
      }
    }
  }
  return seen;
}
",
    ),
    (
        "a map entry in a callee",
        "fn peek(map: &ConcurrentHashMap<Box<u64>>, key: &[u8]) -> value: u64 reads(map), reads(key) {
  match map^[key] {
    Some(value: kept) => {
      return kept^.inner;
    }
    None() => {
      return 0_u64;
    }
  }
}
",
    ),
    (
        "a window element",
        "fn window_element(window: &Slots<Slot, 2>, at: u64) -> result: u64 writes(window) {
  if at < window^.len {
    match window^[at] {
      Held(owner: kept) => {
        set kept^.inner = kept^.inner +wrap 1_u64;
        return kept^.inner;
      }
      Empty() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
    ),
    (
        "a runtime window's element",
        "fn runtime_window_element(cell: &Box<Slots<Slot>>, at: u64) -> result: u64 writes(cell) {
  if at < cell^.inner.len {
    match cell^.inner[at] {
      Held(owner: kept) => {
        set kept^.inner = kept^.inner +wrap 2_u64;
        return kept^.inner;
      }
      Empty() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
    ),
    (
        "a runtime array's element",
        "fn runtime_array_element(cell: &Box<Array<Slot>>, at: u64) -> result: u64 writes(cell) {
  if at < cell^.inner.len {
    match cell^.inner[at] {
      Held(owner: kept) => {
        set kept^.inner = kept^.inner +wrap 3_u64;
        return kept^.inner;
      }
      Empty() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
    ),
    (
        "an array element behind a reference",
        "fn array_element(values: &Array<Slot, 2>, at: u64) -> result: u64 writes(values) {
  if at < values^.len {
    match values^[at] {
      Held(owner: kept) => {
        set kept^.inner = kept^.inner +wrap 10_u64;
        return kept^.inner;
      }
      Empty() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
    ),
    (
        "a range element",
        "fn range_element(run: &[Slot], at: u64) -> result: u64 writes(run) {
  if at < run^.len {
    match run^[at] {
      Held(owner: kept) => {
        set kept^.inner = kept^.inner +wrap 20_u64;
        return kept^.inner;
      }
      Empty() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
    ),
    (
        "a ring element",
        "fn ring_element(ring: &Ring<Slot, 4>, at: u64) -> result: u64 writes(ring) {
  if at < ring^.len {
    match ring^[at] {
      Held(owner: kept) => {
        set kept^.inner = kept^.inner +wrap 50_u64;
        return kept^.inner;
      }
      Empty() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
    ),
    (
        "a runtime ring's element",
        "fn runtime_ring_element(cell: &Box<Ring<Slot>>, at: u64) -> result: u64 writes(cell) {
  if at < cell^.inner.len {
    match cell^.inner[at] {
      Held(owner: kept) => {
        set kept^.inner = kept^.inner +wrap 60_u64;
        return kept^.inner;
      }
      Empty() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
    ),
    (
        "a paged window's element",
        "fn paged_element(cell: &Box<Paged<Slot>>, at: u64) -> result: u64 writes(cell) {
  if at < cell^.inner.len {
    match cell^.inner[at] {
      Held(owner: kept) => {
        set kept^.inner = kept^.inner +wrap 70_u64;
        return kept^.inner;
      }
      Empty() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
    ),
    (
        "an element of a key set's entries",
        "fn entries_element(entries: &Entries<Box<u64>>, at: u64) -> result: u64 writes(entries) {
  if at < entries^.len {
    match entries^[at] {
      Some(value: kept) => {
        set kept^.inner = kept^.inner +wrap 80_u64;
        return kept^.inner;
      }
      None() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
    ),
    (
        "an element of a paged run reference",
        "fn paged_run_element(run: &Run<Slot>, at: u64) -> result: u64 writes(run) {
  if at < run^.len {
    match run^[at] {
      Held(owner: kept) => {
        set kept^.inner = kept^.inner +wrap 90_u64;
        return kept^.inner;
      }
      Empty() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
    ),
    (
        "an element of the page a page subscript selects",
        "fn page_element(cell: &Box<Paged<Slot>>, k: u64, at: u64) -> result: u64 writes(cell) {
  if k < cell^.inner.pages.len {
    if at < cell^.inner.pages[k].len {
      match cell^.inner.pages[k][at] {
        Held(owner: kept) => {
          set kept^.inner = kept^.inner +wrap 100_u64;
          return kept^.inner;
        }
        Empty() => {
          return 0_u64;
        }
      }
    }
  }
  return 1000_u64;
}
",
    ),
    (
        "an element of the segment a segment subscript selects",
        "fn segment_element(cell: &Box<Segments<Slot>>, segment: u64, at: u64) -> result: u64 writes(cell) {
  if segment < cell^.inner.len {
    if at < cell^.inner[segment].len {
      match cell^.inner[segment][at] {
        Held(owner: kept) => {
          set kept^.inner = kept^.inner +wrap 110_u64;
          return kept^.inner;
        }
        Empty() => {
          return 0_u64;
        }
      }
    }
  }
  return 1000_u64;
}
",
    ),
    (
        "a field below a window element",
        "fn element_field(cells: &Slots<Cell, 1>, at: u64) -> result: u64 writes(cells) {
  if at < cells^.len {
    match cells^[at].spare {
      Held(owner: kept) => {
        set kept^.inner = kept^.inner +wrap 40_u64;
        return kept^.inner;
      }
      Empty() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
    ),
    (
        "a field below a window element spelled as a measure member",
        "fn measure_named_field(cells: &Slots<Cell, 1>, at: u64) -> result: u64 writes(cells) {
  if at < cells^.len {
    match cells^[at].len {
      Held(owner: kept) => {
        set kept^.inner = kept^.inner +wrap 30_u64;
        return kept^.inner;
      }
      Empty() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
    ),
];

fn judge(source: &str, rule_set: RuleSet) -> Result<(), CompilationFailure> {
    crate::check_under(
        &[SourceInput::new("inspected.wf", source.as_bytes())],
        CompilerLimits::default(),
        rule_set,
    )
}

/// The verdict `source` meets under `rule_set`: `accepted`, or the cited rule
/// with the bytes it cites and the rejection's summary.
fn verdict(source: &str, rule_set: RuleSet) -> String {
    let Err(failure) = judge(source, rule_set) else {
        return "accepted".to_owned();
    };
    let cited = failure.source_coordinate().map_or("", |coordinate| {
        let start = usize::try_from(coordinate.start().value()).expect("offset fits");
        let end = usize::try_from(coordinate.end().value()).expect("offset fits");
        &source[start..end]
    });
    format!(
        "{} at `{cited}`: {failure}",
        failure.rule_id().unwrap_or("no rule")
    )
}

/// [OWN-13] every kind of subscripted storage is matched through `^` in place:
/// the element stays where it is and the payload binder names it, under both
/// rule sets. The test lists every kind's verdict before it fails, so a run
/// on a commit without the rule's reading says which kinds it refused.
#[test]
fn a_match_through_a_reference_reads_every_kind_of_subscripted_element_in_place() {
    let mut verdicts = Vec::new();
    for (kind, function) in KINDS {
        let source = format!("{DECLARATIONS}\n{function}{MAIN}");
        for rule_set in [RuleSet::Active, RuleSet::Draft] {
            verdicts.push((kind, rule_set, verdict(&source, rule_set)));
        }
    }
    let refused = verdicts
        .iter()
        .filter(|(_, _, verdict)| verdict != "accepted")
        .count();
    let listed = verdicts
        .iter()
        .map(|(kind, rule_set, verdict)| format!("{kind} under {rule_set:?}: {verdict}"))
        .collect::<Vec<_>>()
        .join("\n");
    assert_eq!(
        refused, 0,
        "each kind is matched in place under both rule sets:\n{listed}"
    );
}

/// The three positions other than a match that inspect a referent, each with
/// a subscripted place through `^` and the same position over a place through
/// `^` with no subscript, the rule each must cite, and the bytes it cites.
const POSITIONS: [(&str, &str, &str, &str); 6] = [
    (
        "an `if` condition over a subscripted element",
        "fn condition(items: &Array<Slot, 2>) -> result: u64 reads(items) {
  if items^[0_u64] {
    return 1_u64;
  }
  return 0_u64;
}
",
        "GRAM-6",
        "items^[0_u64]",
    ),
    (
        "an `if` condition over a referent",
        "fn condition(slot: &Slot) -> result: u64 reads(slot) {
  if slot^ {
    return 1_u64;
  }
  return 0_u64;
}
",
        "GRAM-6",
        "slot^",
    ),
    (
        "an atomic guard over a subscripted element",
        "fn guard(store: &Shared<Store>) -> result: u64 reads(store) waits {
  let seen = 0_u64;
  atomic s = &store^ when s^.items[0_u64] {
    set seen = 1_u64;
  }
  return seen;
}
",
        "GRAM-6",
        "s^.items[0_u64]",
    ),
    (
        "an atomic guard over a referent",
        "fn guard(store: &Shared<Store>) -> result: u64 reads(store) waits {
  let seen = 0_u64;
  atomic s = &store^ when s^.slot {
    set seen = 1_u64;
  }
  return seen;
}
",
        "GRAM-6",
        "s^.slot",
    ),
    (
        "a counted loop's endpoint over a subscripted element",
        "fn endpoint(items: &Array<Slot, 2>) -> result: u64 reads(items) {
  let total = 0_u64;
  for (at in 0_u64..items^[0_u64]) {
    set total = total +wrap 1_u64;
  }
  return total;
}
",
        "TYPE-5",
        "items^[0_u64]",
    ),
    (
        "a counted loop's endpoint over a referent",
        "fn endpoint(slot: &Slot) -> result: u64 reads(slot) {
  let total = 0_u64;
  for (at in 0_u64..slot^) {
    set total = total +wrap 1_u64;
  }
  return total;
}
",
        "TYPE-5",
        "slot^",
    ),
];

/// [GRAM-6, TYPE-5] an `if` condition, an atomic guard and a counted loop's
/// endpoint read a referent without taking it, so a non-copy subscripted
/// element there meets the position's own rule, the rule the same position
/// cites over a referent with no subscript. [DIAG-1] ranks GRAM-6 and TYPE-5
/// before OWN-1. The test lists every position's verdict before it fails.
#[test]
fn a_subscripted_referent_outside_a_match_meets_its_positions_own_rule() {
    let mut wrong = 0;
    let mut listed = Vec::new();
    for (position, function, rule, cited) in POSITIONS {
        let source = format!("{DECLARATIONS}\n{function}{MAIN}");
        let verdict = verdict(&source, RuleSet::Active);
        if !verdict.starts_with(&format!("{rule} at `{cited}`:")) {
            wrong += 1;
        }
        listed.push(format!(
            "{position} (expected {rule} at `{cited}`): {verdict}"
        ));
    }
    assert_eq!(
        wrong,
        0,
        "each position cites its own rule:\n{}",
        listed.join("\n")
    );
}
