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

/// A copy-payload enum for the controls below: a match through `^` on a copy
/// element was admitted before [OWN-13]'s reading reached non-copy elements,
/// so its verdict is the same before and after the change.
const TALLY: &str = "enum Tally {
  Counted(n: u64);
  Uncounted();
}

fn bump_box(value: &Box<u64>) -> result: unit writes(value) {
  set value^.inner = value^.inner +wrap 1_u64;
  return unit;
}

const names: Array<u8, 1> =[97_u8];
";

/// One misused match through `^`: what it does, the function, the rule the
/// specification says it breaks, and text the rejection must hold: the
/// place or argument the rule names, or for [REF-2] the binder whose
/// reference is used after it died.
type Misuse = (&'static str, &'static str, &'static str, &'static str);

/// Judges each misuse under `rule_set` and returns the lines of every one
/// whose rejection does not cite `rule` at bytes starting with `cited`. Under
/// the draft a use without `move` is no consumption [EXEC-3], so only its
/// spelling is refused, by OWN-16 where the active rules cite OWN-1.
fn misjudged(misuses: &[Misuse], rule_set: RuleSet) -> (usize, String) {
    let mut wrong = 0;
    let mut listed = Vec::new();
    for (what, function, rule, cited) in misuses {
        let source = format!("{DECLARATIONS}\n{TALLY}\n{function}{MAIN}");
        let verdict = verdict(&source, rule_set);
        let rule = match (rule_set, *rule) {
            (RuleSet::Draft, "OWN-1") if !cited.contains("move ") => "OWN-16",
            (_, rule) => rule,
        };
        if !verdict.starts_with(&format!("{rule} at ")) || !verdict.contains(cited) {
            wrong += 1;
        }
        listed.push(format!(
            "{what} under {rule_set:?} (expected {rule} with `{cited}`): {verdict}"
        ));
    }
    (wrong, listed.join("\n"))
}

/// Judges each misuse under both rule sets; a key-set target is judged under
/// the active rules alone, since the draft's [SHARE-2] refuses the target
/// itself before its block is read.
fn assert_each_misuse_cites_its_rule(misuses: &[Misuse]) {
    let mut wrong = 0;
    let mut listed = Vec::new();
    for rule_set in [RuleSet::Active, RuleSet::Draft] {
        let judged = misuses
            .iter()
            .filter(|(_, function, _, _)| {
                rule_set == RuleSet::Active || !function.contains("^[keys]")
            })
            .copied()
            .collect::<Vec<_>>();
        let (count, lines) = misjudged(&judged, rule_set);
        wrong += count;
        listed.push(lines);
    }
    assert_eq!(
        wrong,
        0,
        "each misuse cites its rule:\n{}",
        listed.join("\n")
    );
}

/// [SET-1] a `set` target through a local reference variable is writable
/// only when the path it names is, and through a reference parameter only
/// when its row declares `writes` of that path; [OWN-13] makes the payload
/// binder a reference naming the scrutinee path extended by the payload step.
/// So a `set` through the payload of an element of storage whose row declares
/// only `reads` cites SET-1 at the target, and [EFF-2] refuses the same write
/// made by a callee, since the function then exhibits a write its row omits.
/// Each kind of the per-kind test whose row writes is judged again with
/// `reads` in place of `writes`; a map callee that writes and a window whose
/// payload is handed to a writer follow; the two controls with no subscript
/// cite the same rules before and after the change.
#[test]
fn a_write_through_a_matched_payload_needs_a_row_that_writes_the_element() {
    let mut wrong = 0;
    let mut listed = Vec::new();
    let map_writer = "fn poke(map: &ConcurrentHashMap<Box<u64>>, key: &[u8]) -> value: u64 reads(map), reads(key) {
  match map^[key] {
    Some(value: kept) => {
      set kept^.inner = 7_u64;
      return kept^.inner;
    }
    None() => {
      return 0_u64;
    }
  }
}
";
    let control = "fn referent(slot: &Slot) -> result: u64 reads(slot) {
  match slot^ {
    Held(owner: kept) => {
      set kept^.inner = 7_u64;
      return kept^.inner;
    }
    Empty() => {
      return 0_u64;
    }
  }
}
";
    let window_handed_to_a_writer =
        "fn handed_to_a_writer(window: &Slots<Slot, 2>, at: u64) -> result: u64 reads(window) {
  if at < window^.len {
    match window^[at] {
      Held(owner: kept) => {
        bump_box(value: kept);
        return kept^.inner;
      }
      Empty() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
";
    let control_handed_to_a_writer =
        "fn referent_handed_to_a_writer(slot: &Slot) -> result: u64 reads(slot) {
  match slot^ {
    Held(owner: kept) => {
      bump_box(value: kept);
      return kept^.inner;
    }
    Empty() => {
      return 0_u64;
    }
  }
}
";
    let mut sources = KINDS
        .iter()
        .filter(|(_, function)| function.contains("writes("))
        .map(|(kind, function)| {
            (
                (*kind).to_owned(),
                function.replace("writes(", "reads("),
                "SET-1 at `kept^.inner`",
            )
        })
        .collect::<Vec<_>>();
    sources.push((
        "a map entry in a callee that writes".to_owned(),
        map_writer.to_owned(),
        "SET-1 at `kept^.inner`",
    ));
    sources.push((
        "the control: a referent with no subscript".to_owned(),
        control.to_owned(),
        "SET-1 at `kept^.inner`",
    ));
    sources.push((
        "a window element's payload handed to a writer".to_owned(),
        window_handed_to_a_writer.to_owned(),
        "EFF-2 at",
    ));
    sources.push((
        "the control: a referent's payload handed to a writer".to_owned(),
        control_handed_to_a_writer.to_owned(),
        "EFF-2 at",
    ));
    for (kind, function, expected) in &sources {
        let source = format!("{DECLARATIONS}\n{TALLY}\n{function}{MAIN}");
        for rule_set in [RuleSet::Active, RuleSet::Draft] {
            let verdict = verdict(&source, rule_set);
            if !verdict.starts_with(expected) {
                wrong += 1;
            }
            listed.push(format!(
                "{kind} under {rule_set:?} (expected {expected}..): {verdict}"
            ));
        }
    }
    assert_eq!(
        wrong,
        0,
        "each write through a payload its row does not write is refused:\n{}",
        listed.join("\n")
    );
}

/// [REF-2] a payload reference names the scrutinee path extended by the
/// payload step [OWN-13], so a write of a proper prefix of that path, a
/// release of it or a window-selection change [OP-10] invalidates it, and a
/// later use cites REF-2 at that use. The last two rows are controls that
/// cite REF-2 before and after the change: a copy element, and a referent
/// with no subscript.
#[test]
fn a_payload_reference_into_a_subscripted_element_dies_with_the_element() {
    let misuses: [Misuse; 14] = [
        (
            "a window element replaced by `set`",
            "fn replaced(window: &Slots<Slot, 2>, at: u64) -> result: u64 writes(window) {
  if at < window^.len {
    match window^[at] {
      Held(owner: kept) => {
        set window^[at] = Slot::Empty();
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
            "REF-2",
            "binder: kept\n",
        ),
        (
            "a window cleared",
            "fn cleared(window: &Slots<Slot, 2>, at: u64) -> result: u64 writes(window) {
  if at < window^.len {
    match window^[at] {
      Held(owner: kept) => {
        clear(window: window);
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
            "REF-2",
            "binder: kept\n",
        ),
        (
            "a window element exchanged by `swap`",
            "fn exchanged(window: &Slots<Slot, 2>, at: u64) -> result: u64 writes(window) {
  if at < window^.len {
    match window^[at] {
      Held(owner: kept) => {
        let spare = Slot::Empty();
        swap(first: &window^[at], second: &spare);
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
            "REF-2",
            "binder: kept\n",
        ),
        (
            "a runtime window grown",
            "fn grown(cell: &Box<Slots<Slot>>, at: u64) -> result: u64 writes(cell) {
  if at < cell^.inner.len {
    match cell^.inner[at] {
      Held(owner: kept) => {
        let capacity = cell^.inner.cap;
        grow(cell: cell, capacity: capacity);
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
            "REF-2",
            "binder: kept\n",
        ),
        (
            "a ring cleared",
            "fn ring_cleared(ring: &Ring<Slot, 4>, at: u64) -> result: u64 writes(ring) {
  if at < ring^.len {
    match ring^[at] {
      Held(owner: kept) => {
        clear(window: ring);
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
            "REF-2",
            "binder: kept\n",
        ),
        (
            "a paged window grown under a page element",
            "fn page_grown(cell: &Box<Paged<Slot>>, k: u64, at: u64) -> result: u64 writes(cell) {
  if k < cell^.inner.pages.len {
    if at < cell^.inner.pages[k].len {
      match cell^.inner.pages[k][at] {
        Held(owner: kept) => {
          let capacity = cell^.inner.cap;
          grow_paged(cell: cell, capacity: capacity);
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
            "REF-2",
            "binder: kept\n",
        ),
        (
            "an element of a key set's entries replaced",
            "fn entry_replaced(entries: &Entries<Box<u64>>, at: u64) -> result: u64 writes(entries) {
  if at < entries^.len {
    match entries^[at] {
      Some(value: kept) => {
        set entries^[at] = None<Box<u64>>();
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
            "REF-2",
            "binder: kept\n",
        ),
        (
            "a map cleared under its entry",
            "fn map_cleared(map: &ConcurrentHashMap<Box<u64>>, key: &[u8]) -> value: u64 reads(key), writes(map) {
  match map^[key] {
    Some(value: kept) => {
      map_clear::<Box<u64>>(map: map);
      return kept^.inner;
    }
    None() => {
      return 0_u64;
    }
  }
}
",
            "REF-2",
            "binder: kept\n",
        ),
        (
            "an element of a `&Run<T>` replaced",
            "fn run_replaced(run: &Run<Slot>, at: u64) -> result: u64 writes(run) {
  if at < run^.len {
    match run^[at] {
      Held(owner: kept) => {
        set run^[at] = Slot::Empty();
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
            "REF-2",
            "binder: kept\n",
        ),
        (
            "an element of a `&[T]` replaced",
            "fn range_replaced(range: &[Slot], at: u64) -> result: u64 writes(range) {
  if at < range^.len {
    match range^[at] {
      Held(owner: kept) => {
        set range^[at] = Slot::Empty();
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
            "REF-2",
            "binder: kept\n",
        ),
        (
            "an element of a `&Array<T, N>` replaced",
            "fn array_replaced(array: &Array<Tally, 2>, at: u64) -> result: u64 writes(array) {
  if at < array^.len {
    match array^[at] {
      Counted(n: seen) => {
        set array^[at] = Tally::Uncounted();
        return seen^;
      }
      Uncounted() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
            "REF-2",
            "binder: seen\n",
        ),
        (
            "a payload reference given out of a value match, then its element replaced",
            "fn given_out(window: &Slots<Slot, 2>, other: &Box<u64>, at: u64) -> result: u64 reads(other), writes(window) {
  if at < window^.len {
    let r = match window^[at] {
      Held(owner: kept) => {
        give kept;
      }
      Empty() => {
        give other;
      }
    }
    set window^[at] = Slot::Empty();
    return r^.inner;
  }
  return 1000_u64;
}
",
            "REF-2",
            "binder: r\n",
        ),
        (
            "the control: a copy element replaced",
            "fn copy_replaced(window: &Slots<Tally, 2>, at: u64) -> result: u64 writes(window) {
  if at < window^.len {
    match window^[at] {
      Counted(n: seen) => {
        set window^[at] = Tally::Uncounted();
        return seen^;
      }
      Uncounted() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
            "REF-2",
            "binder: seen\n",
        ),
        (
            "the control: a referent with no subscript replaced",
            "fn referent_replaced(slot: &Slot) -> result: u64 writes(slot) {
  match slot^ {
    Held(owner: kept) => {
      set slot^ = Slot::Empty();
      return kept^.inner;
    }
    Empty() => {
      return 0_u64;
    }
  }
}
",
            "REF-2",
            "binder: kept\n",
        ),
    ];
    assert_each_misuse_cites_its_rule(&misuses);
}

/// [OWN-1] a consuming use of a place reached through a reference is refused
/// at that place, and [OWN-13] makes the payload binder a reference, so the
/// stored value is never taken out through it, moved or bare. The last row is
/// the control with no subscript, which cites OWN-1 at `kept^` before and
/// after the change.
#[test]
fn a_payload_matched_through_a_reference_is_never_taken_out() {
    let misuses: [Misuse; 4] = [
        (
            "a window element's payload moved out",
            "fn moved_out(window: &Slots<Slot, 2>, at: u64) -> result: u64 writes(window) {
  if at < window^.len {
    match window^[at] {
      Held(owner: kept) => {
        let taken = move kept^;
        return taken.inner;
      }
      Empty() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
            "OWN-1",
            "at `move kept^`",
        ),
        (
            "a window element's payload read bare",
            "fn read_bare(window: &Slots<Slot, 2>, at: u64) -> result: u64 writes(window) {
  if at < window^.len {
    match window^[at] {
      Held(owner: kept) => {
        let taken = kept^;
        return taken.inner;
      }
      Empty() => {
        return 0_u64;
      }
    }
  }
  return 1000_u64;
}
",
            "OWN-1",
            "at `kept^`",
        ),
        (
            "an entry's value moved out in a callee",
            "fn entry_moved_out(map: &ConcurrentHashMap<Box<u64>>, key: &[u8]) -> value: u64 reads(key), writes(map) {
  match map^[key] {
    Some(value: kept) => {
      let taken = move kept^;
      return taken.inner;
    }
    None() => {
      return 0_u64;
    }
  }
}
",
            "OWN-1",
            "at `move kept^`",
        ),
        (
            "the control: a referent with no subscript",
            "fn referent_moved_out(slot: &Slot) -> result: u64 writes(slot) {
  match slot^ {
    Held(owner: kept) => {
      let taken = move kept^;
      return taken.inner;
    }
    Empty() => {
      return 0_u64;
    }
  }
}
",
            "OWN-1",
            "at `move kept^`",
        ),
    ];
    assert_each_misuse_cites_its_rule(&misuses);
}

/// [SHARE-2] every path formed through a `SharedRead` target binding is read
/// only, through reference aliases, projections and call substitution, and a
/// write is refused at the written place or at the argument whose row writes
/// it. A payload bound by a match through `^` on an element the binding
/// selects is such a path [OWN-13]. The last row is the control with no
/// subscript, which cites SHARE-2 before and after the change.
#[test]
fn a_payload_matched_through_a_read_only_binding_is_read_only() {
    let misuses: [Misuse; 5] = [
        (
            "a whole target's map entry written",
            "fn entry_written(store: &SharedRead<ConcurrentHashMap<Box<u64>>>, key: &[u8]) -> result: u64 reads(store), reads(key) waits {
  let seen = 0_u64;
  atomic t = &store^ {
    match t^[key] {
      Some(value: kept) => {
        set kept^.inner = 5_u64;
        set seen = kept^.inner;
      }
      None() => {
      }
    }
  }
  return seen;
}
",
            "SHARE-2",
            "at `kept^.inner`",
        ),
        (
            "a whole target's map entry handed to a writer",
            "fn entry_handed_to_a_writer(store: &SharedRead<ConcurrentHashMap<Box<u64>>>, key: &[u8]) -> result: u64 reads(store), reads(key) waits {
  let seen = 0_u64;
  atomic t = &store^ {
    match t^[key] {
      Some(value: kept) => {
        bump_box(value: kept);
        set seen = kept^.inner;
      }
      None() => {
      }
    }
  }
  return seen;
}
",
            "SHARE-2",
            "at `kept",
        ),
        (
            "an element of a key-set target's entries written",
            "fn entries_written(store: &SharedRead<ConcurrentHashMap<Box<u64>>>) -> result: u64 reads(store) waits {
  let keys = key_set_new(capacity: 1_u64);
  key_set_insert(keys: &keys, key: &names[0_u64..1_u64]);
  let seen = 0_u64;
  atomic entries = &store^[keys] {
    if 0_u64 < entries^.len {
      match entries^[0_u64] {
        Some(value: kept) => {
          set kept^.inner = 5_u64;
          set seen = kept^.inner;
        }
        None() => {
        }
      }
    }
  }
  return seen;
}
",
            "SHARE-2",
            "at `kept^.inner`",
        ),
        (
            "an array element of a state written",
            "fn items_written(store: &SharedRead<Store>) -> result: u64 reads(store) waits {
  let seen = 0_u64;
  atomic s = &store^ {
    match s^.items[0_u64] {
      Held(owner: kept) => {
        set kept^.inner = 5_u64;
        set seen = kept^.inner;
      }
      Empty() => {
      }
    }
  }
  return seen;
}
",
            "SHARE-2",
            "at `kept^.inner`",
        ),
        (
            "the control: a state field with no subscript written",
            "fn slot_written(store: &SharedRead<Store>) -> result: u64 reads(store) waits {
  let seen = 0_u64;
  atomic s = &store^ {
    match s^.slot {
      Held(owner: kept) => {
        set kept^.inner = 5_u64;
        set seen = kept^.inner;
      }
      Empty() => {
      }
    }
  }
  return seen;
}
",
            "SHARE-2",
            "at `kept^.inner`",
        ),
    ];
    assert_each_misuse_cites_its_rule(&misuses);
}
