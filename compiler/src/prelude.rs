//! Ordinary PRE-1 declaration records, parsed by the same grammar as source declarations.
//! An opaque record has a refused constructor [TYPE-2] and the cell `Box` has
//! one field; function signatures have no body. The host declarations are
//! the standard library's host modules [PRE-2], not prelude records.

use crate::source::PreludeSource;
use crate::spec::RuleSet;

/// One prelude record: its logical path, its kind and its text.
pub(crate) type Record = (&'static str, PreludeSource, &'static str);

/// The prelude records a unit is formed with under `rule_set`, in order.
/// The draft's records are the active ones with `shared_map_new` replaced by
/// `map_new` in its place and two records' effect rows in [EFF-1]'s order, so
/// both lists have one length and one order.
pub(crate) fn declarations(rule_set: RuleSet) -> impl Iterator<Item = &'static Record> {
    DECLARATIONS.iter().map(move |record| match (rule_set, record.0) {
        (RuleSet::Draft, SHARED_MAP_NEW) => &DRAFT_MAP_NEW,
        (RuleSet::Draft, PLACE_BACK) => &DRAFT_PLACE_BACK,
        (RuleSet::Draft, INSERT_AT) => &DRAFT_INSERT_AT,
        (RuleSet::Active | RuleSet::Draft, _) => record,
    })
}

/// The paths of the active records the draft replaces.
const SHARED_MAP_NEW: &str = "prelude/shared_map_new.wf";
const PLACE_BACK: &str = "prelude/place_back.wf";
const INSERT_AT: &str = "prelude/insert_at.wf";

/// [EFF-1] the draft orders one parameter's entries by their paths.
static DRAFT_PLACE_BACK: Record = (
    PLACE_BACK,
    PreludeSource::Function,
    r#"fn place_back<W, T>(window: &W, value: T) -> result: unit writes(window.len), writes(window.next) contract {
  requires window^.len < window^.cap;
  ensures window^.len == entry(window)^.len + 1_u64;
};
"#,
);
static DRAFT_INSERT_AT: Record = (
    INSERT_AT,
    PreludeSource::Function,
    r#"fn insert_at<W, T>(window: &W, index: u64, value: T) -> result: unit writes(window.filled), writes(window.len), writes(window.next) contract {
  requires index <= window^.len;
  requires window^.len < window^.cap;
  ensures window^.len == entry(window)^.len + 1_u64;
};
"#,
);

/// [SHARE-1] under the draft's rules a map is an ordinary affine value, made
/// alone and placed wherever an affine value may be.
static DRAFT_MAP_NEW: Record = (
    "prelude/map_new.wf",
    PreludeSource::Function,
    r#"fn map_new<V: drop>(capacity: u64) -> result: ConcurrentHashMap<V> pure;
"#,
);

pub(crate) const DECLARATIONS: &[Record] = &[
    // [PRE-1] writes the five storage shapes first, then the cell. [TYPE-2]
    // makes each of the six an opaque struct
    // with a constructor entry that exists to be refused, and [TYPE-9] keeps
    // their element storage compiler-owned: a declaration can state neither
    // the elements nor the omitted-capacity form, so what the body carries is
    // exactly the readonly measure fields [MSR-1].
    //
    // The fence writes the capacity parameter `const N: u64`. That spelling
    // does not parse: [GRAM-2]'s `gparam := "const" IDENT ":" type` takes a
    // lexical IDENT, and [TYPE-2] says so outright -- "in this
    // specification's prose `N` stands for a written const argument; source
    // writes a `const` IDENT, lowercase under [FORM-3], as the [PRE-1] rows
    // do". The rows below therefore write `const n: u64`, exactly as
    // `slots_new<T, const n: u64>` of the same fence does.
    //
    // [OWN-1] `Array` carries no capability modifier, so an instance has the
    // capabilities of its element; `Slots`, `Ring` and `Box` are `nocopy`.
    (
        "prelude/Array.wf",
        PreludeSource::Opaque,
        r#"opaque struct Array<T, const n: u64> {
  readonly len: u64;
}
"#,
    ),
    (
        "prelude/Slots.wf",
        PreludeSource::Opaque,
        r#"opaque nocopy struct Slots<T, const n: u64> {
  readonly len: u64;
  readonly cap: u64;
}
"#,
    ),
    (
        "prelude/Ring.wf",
        PreludeSource::Opaque,
        r#"opaque nocopy struct Ring<T, const n: u64> {
  readonly len: u64;
  readonly cap: u64;
  readonly head: u64;
}
"#,
    ),
    // `Segments` has no constant-capacity form, so its declaration carries no
    // capacity parameter; its one measure is the segment count [MSR-1].
    (
        "prelude/Segments.wf",
        PreludeSource::Opaque,
        r#"opaque nocopy struct Segments<T> {
  readonly len: u64;
}
"#,
    ),
    (
        "prelude/Paged.wf",
        PreludeSource::Opaque,
        r#"opaque nocopy struct Paged<T> {
  readonly len: u64;
  readonly cap: u64;
}
"#,
    ),
    // [PRE-1] writes the cell after the five shapes. [TYPE-2] makes it an
    // opaque struct with one field and a constructor
    // entry that exists to be refused.
    //
    // [GRAM-2]'s `gparam := TYPEID (":" (TYPEID | capability_bound))?` makes
    // the bound optional and [PROV-6] reads an absent bound as no capability,
    // so `Box<T>` admits a content of every class, as `box_new<T>` of the
    // same fence does.
    (
        "prelude/Box.wf",
        PreludeSource::Opaque,
        r#"opaque nocopy struct Box<T> {
  inner: T;
}
"#,
    ),
    // [SHARE-1]'s handle: the state lives in the shared object, not in the
    // handle, so the record declares no field. A handle to a linear state is
    // linear [PROV-6], and its last `shared_close` receives the state.
    (
        "prelude/Shared.wf",
        PreludeSource::Opaque,
        r#"opaque nocopy struct Shared<T> {
}
"#,
    ),
    (
        "prelude/SharedRead.wf",
        PreludeSource::Opaque,
        r#"opaque nocopy struct SharedRead<T: drop> {
}
"#,
    ),
    (
        "prelude/Frozen.wf",
        PreludeSource::Opaque,
        r#"opaque nocopy struct Frozen<T: drop> {
  readonly inner: T;
}
"#,
    ),
    // A keyed table [SHARE-1]: its entries are reached only through the entry
    // bindings of an atomic statement, so it declares no field; `V: drop`
    // because releasing a table drops every value its entries hold.
    (
        "prelude/ConcurrentHashMap.wf",
        PreludeSource::Opaque,
        r#"opaque nocopy struct ConcurrentHashMap<V: drop> {
}
"#,
    ),
    // A key set [SHARE-1] and the entries an entry binding names over one
    // [SHARE-2]: their readonly fields declare the measures [MSR-1].
    (
        "prelude/KeySet.wf",
        PreludeSource::Opaque,
        r#"opaque nocopy struct KeySet {
  readonly len: u64;
  readonly bytes: u64;
}
"#,
    ),
    (
        "prelude/Entries.wf",
        PreludeSource::Opaque,
        r#"opaque nocopy struct Entries<V: drop> {
  readonly len: u64;
}
"#,
    ),
    (
        "prelude/DecisionCell.wf",
        PreludeSource::Opaque,
        r#"opaque nocopy struct DecisionCell {
}
"#,
    ),
    (
        "prelude/box_new.wf",
        PreludeSource::Function,
        r#"fn box_new<T>(value: T) -> result: Box<T> pure;
"#,
    ),
    (
        "prelude/array_filled.wf",
        PreludeSource::Function,
        r#"fn array_filled<T: copy, const n: u64>(value: T) -> result: Array<T, n> pure contract {
  ensures result.len == n;
  ensures forall filled(k in 0_u64..result.len): result[k] == value;
};
"#,
    ),
    (
        "prelude/slots_new.wf",
        PreludeSource::Function,
        r#"fn slots_new<T, const n: u64>() -> result: Slots<T, n> pure contract {
  ensures result.len == 0_u64;
  ensures result.cap == n;
};
"#,
    ),
    (
        "prelude/ring_new.wf",
        PreludeSource::Function,
        r#"fn ring_new<T, const n: u64>() -> result: Ring<T, n> pure contract {
  ensures result.len == 0_u64;
  ensures result.cap == n;
  ensures result.head == 0_u64;
};
"#,
    ),
    (
        "prelude/box_array_filled.wf",
        PreludeSource::Function,
        r#"fn box_array_filled<T: copy>(count: u64, value: T) -> result: Box<Array<T>> pure contract {
  ensures result.inner.len == count;
  ensures forall filled(k in 0_u64..result.inner.len): result.inner[k] == value;
};
"#,
    ),
    (
        "prelude/box_segments_filled.wf",
        PreludeSource::Function,
        r#"fn box_segments_filled<T: copy>(lengths: &[u64], value: T) -> result: Box<Segments<T>> reads(lengths) contract {
  ensures result.inner.len == lengths^.len;
  ensures forall sized(d in 0_u64..result.inner.len): result.inner[d].len == lengths^[d];
  ensures forall filled(d in 0_u64..result.inner.len, k in 0_u64..result.inner[d].len): result.inner[d][k] == value;
};
"#,
    ),
    (
        "prelude/box_slots_new.wf",
        PreludeSource::Function,
        r#"fn box_slots_new<T>(capacity: u64) -> result: Box<Slots<T>> pure contract {
  ensures result.inner.len == 0_u64;
  ensures result.inner.cap == capacity;
};
"#,
    ),
    (
        "prelude/box_ring_new.wf",
        PreludeSource::Function,
        r#"fn box_ring_new<T>(capacity: u64) -> result: Box<Ring<T>> pure contract {
  ensures result.inner.len == 0_u64;
  ensures result.inner.cap == capacity;
  ensures result.inner.head == 0_u64;
};
"#,
    ),
    (
        "prelude/box_paged_new.wf",
        PreludeSource::Function,
        r#"fn box_paged_new<T>(capacity: u64) -> result: Box<Paged<T>> pure contract {
  ensures result.inner.len == 0_u64;
  ensures result.inner.cap == capacity;
};
"#,
    ),
    (
        "prelude/slots_from_array.wf",
        PreludeSource::Function,
        r#"fn slots_from_array<T, const n: u64>(values: Array<T, n>) -> result: Slots<T, n> pure contract {
  ensures result.len == n;
  ensures result.cap == n;
};
"#,
    ),
    (
        "prelude/slots_into_array.wf",
        PreludeSource::Function,
        r#"fn slots_into_array<T, const n: u64>(values: Slots<T, n>) -> result: Array<T, n> pure contract {
  requires values.len == n;
  ensures result.len == n;
};
"#,
    ),
    (
        "prelude/place_back.wf",
        PreludeSource::Function,
        r#"fn place_back<W, T>(window: &W, value: T) -> result: unit writes(window.next), writes(window.len) contract {
  requires window^.len < window^.cap;
  ensures window^.len == entry(window)^.len + 1_u64;
};
"#,
    ),
    (
        "prelude/take_back.wf",
        PreludeSource::Function,
        r#"fn take_back<W, T>(window: &W) -> value: T writes(window.last), writes(window.len) contract {
  requires window^.len > 0_u64;
  ensures window^.len + 1_u64 == entry(window)^.len;
};
"#,
    ),
    (
        "prelude/insert_at.wf",
        PreludeSource::Function,
        r#"fn insert_at<W, T>(window: &W, index: u64, value: T) -> result: unit writes(window.filled), writes(window.next), writes(window.len) contract {
  requires index <= window^.len;
  requires window^.len < window^.cap;
  ensures window^.len == entry(window)^.len + 1_u64;
};
"#,
    ),
    (
        "prelude/remove_at.wf",
        PreludeSource::Function,
        r#"fn remove_at<W, T>(window: &W, index: u64) -> value: T writes(window.filled), writes(window.len) contract {
  requires index < window^.len;
  ensures window^.len + 1_u64 == entry(window)^.len;
};
"#,
    ),
    (
        "prelude/append.wf",
        PreludeSource::Function,
        r#"fn append<W, X>(destination: &W, source: &X) -> result: unit writes(destination.free), writes(destination.len), writes(source.filled), writes(source.len) contract {
  requires source^.len <= destination^.cap - destination^.len;
  ensures destination^.len >= entry(destination)^.len;
  ensures destination^.len >= entry(source)^.len;
  ensures source^.len == 0_u64;
};
"#,
    ),
    (
        "prelude/split_off.wf",
        PreludeSource::Function,
        r#"fn split_off<W, X>(source: &W, index: u64, destination: &X) -> result: unit writes(source.filled), writes(source.len), writes(destination.free), writes(destination.len) contract {
  requires index <= source^.len;
  requires source^.len - index <= destination^.cap - destination^.len;
  ensures source^.len == index;
  ensures destination^.len >= entry(destination)^.len;
};
"#,
    ),
    (
        "prelude/grow.wf",
        PreludeSource::Function,
        r#"fn grow<T>(cell: &Box<Slots<T>>, capacity: u64) -> result: unit writes(cell) contract {
  requires capacity >= cell^.inner.cap;
  ensures cell^.inner.cap == capacity;
  ensures cell^.inner.len == entry(cell)^.inner.len;
};
"#,
    ),
    (
        "prelude/grow_paged.wf",
        PreludeSource::Function,
        r#"fn grow_paged<T>(cell: &Box<Paged<T>>, capacity: u64) -> result: unit writes(cell) contract {
  requires capacity >= cell^.inner.cap;
  ensures cell^.inner.cap == capacity;
  ensures cell^.inner.len == entry(cell)^.inner.len;
};
"#,
    ),
    (
        "prelude/paged_page_len.wf",
        PreludeSource::Function,
        r#"fn paged_page_len<T>() -> result: u64 pure contract {
  ensures result >= 1_u64;
};
"#,
    ),
    (
        "prelude/place_front.wf",
        PreludeSource::Function,
        r#"fn place_front<W, T>(window: &W, value: T) -> result: unit writes(window) contract {
  requires window^.len < window^.cap;
  ensures window^.len == entry(window)^.len + 1_u64;
  ensures window^.cap == entry(window)^.cap;
  ensures window^.head >= 0_u64;
  ensures window^.head <= window^.cap;
};
"#,
    ),
    (
        "prelude/take_front.wf",
        PreludeSource::Function,
        r#"fn take_front<W, T>(window: &W) -> value: T writes(window) contract {
  requires window^.len > 0_u64;
  ensures window^.len + 1_u64 == entry(window)^.len;
  ensures window^.cap == entry(window)^.cap;
  ensures window^.head >= 0_u64;
  ensures window^.head <= window^.cap;
};
"#,
    ),
    (
        "prelude/clear.wf",
        PreludeSource::Function,
        r#"fn clear<W, T: drop>(window: &W) -> result: unit writes(window.filled), writes(window.len) contract {
  ensures window^.len == 0_u64;
  ensures window^.cap == entry(window)^.cap;
};
"#,
    ),
    (
        "prelude/swap.wf",
        PreludeSource::Function,
        r#"fn swap<T>(first: &T, second: &T) -> result: unit writes(first), writes(second);
"#,
    ),
    (
        "prelude/shared_new.wf",
        PreludeSource::Function,
        r#"fn shared_new<T>(value: T) -> result: Shared<T> pure;
"#,
    ),
    (
        "prelude/shared_map_new.wf",
        PreludeSource::Function,
        r#"fn shared_map_new<V: drop>(capacity: u64) -> result: Shared<ConcurrentHashMap<V>> pure;
"#,
    ),
    (
        "prelude/shared_share.wf",
        PreludeSource::Function,
        r#"fn shared_share<T>(shared: &Shared<T>) -> result: Shared<T> reads(shared);
"#,
    ),
    (
        "prelude/shared_read.wf",
        PreludeSource::Function,
        r#"fn shared_read<T: drop>(shared: &Shared<T>) -> result: SharedRead<T> reads(shared);
"#,
    ),
    (
        "prelude/shared_read_share.wf",
        PreludeSource::Function,
        r#"fn shared_read_share<T: drop>(shared: &SharedRead<T>) -> result: SharedRead<T> reads(shared);
"#,
    ),
    (
        "prelude/frozen_new.wf",
        PreludeSource::Function,
        r#"fn frozen_new<T: drop>(value: T) -> result: Frozen<T> pure;
"#,
    ),
    (
        "prelude/frozen_share.wf",
        PreludeSource::Function,
        r#"fn frozen_share<T: drop>(frozen: &Frozen<T>) -> result: Frozen<T> reads(frozen);
"#,
    ),
    (
        "prelude/map_count.wf",
        PreludeSource::Function,
        r#"fn map_count<V: drop>(map: &ConcurrentHashMap<V>) -> count: u64 reads(map);
"#,
    ),
    (
        "prelude/map_scan.wf",
        PreludeSource::Function,
        r#"fn map_scan<V: drop>(map: &ConcurrentHashMap<V>, cursor: u64, count: u64, keys: &KeySet) -> next: u64 reads(map), writes(keys) contract {
  ensures keys^.len >= entry(keys)^.len;
};
"#,
    ),
    (
        "prelude/map_scan_within.wf",
        PreludeSource::Function,
        r#"fn map_scan_within<V: drop>(map: &ConcurrentHashMap<V>, cursor: u64, count: u64, limit: u64, keys: &KeySet) -> result: ScanStep reads(map), writes(keys) contract {
  ensures keys^.len >= entry(keys)^.len;
  ensures entry(keys^.bytes) <= keys^.bytes;
  ensures keys^.bytes <= entry(keys^.bytes) + limit;
};
"#,
    ),
    (
        "prelude/map_clear.wf",
        PreludeSource::Function,
        r#"fn map_clear<V: drop>(map: &ConcurrentHashMap<V>) -> result: unit writes(map);
"#,
    ),
    (
        "prelude/key_set_new.wf",
        PreludeSource::Function,
        r#"fn key_set_new(capacity: u64) -> result: KeySet pure contract {
  ensures result.len == 0_u64;
};
"#,
    ),
    (
        "prelude/key_set_insert.wf",
        PreludeSource::Function,
        r#"fn key_set_insert(keys: &KeySet, key: &[u8]) -> index: u64 reads(key), writes(keys) contract {
  ensures keys^.len >= entry(keys)^.len;
  ensures keys^.len <= entry(keys)^.len + 1_u64;
  ensures index < keys^.len;
};
"#,
    ),
    (
        "prelude/key_set_bytes.wf",
        PreludeSource::Function,
        r#"fn key_set_bytes(keys: &KeySet) -> bytes: u64 reads(keys) contract {
  ensures bytes == keys^.bytes;
};
"#,
    ),
    (
        "prelude/key_set_read_key.wf",
        PreludeSource::Function,
        r#"fn key_set_read_key(keys: &KeySet, index: u64, out: &[u8]) -> length: u64 reads(keys), writes(out) contract {
  requires index < keys^.len;
};
"#,
    ),
    (
        "prelude/free_empty.wf",
        PreludeSource::Function,
        r#"fn free_empty<W>(window: W) -> result: unit pure contract {
  requires window.len == 0_u64;
};
"#,
    ),
    (
        "prelude/release.wf",
        PreludeSource::Function,
        r#"fn release<T: drop>(value: T) -> result: unit pure;
"#,
    ),
    (
        "prelude/decision_cell_new.wf",
        PreludeSource::Function,
        r#"fn decision_cell_new() -> result: DecisionCell pure;
"#,
    ),
    (
        "prelude/decision_cell_share.wf",
        PreludeSource::Function,
        r#"fn decision_cell_share(cell: &DecisionCell) -> result: DecisionCell reads(cell);
"#,
    ),
    (
        "prelude/decision_cell_read.wf",
        PreludeSource::Function,
        r#"fn decision_cell_read(cell: &DecisionCell) -> result: DecisionState reads(cell);
"#,
    ),
    (
        "prelude/claim_written.wf",
        PreludeSource::Function,
        r#"fn claim_written(cell: &DecisionCell) -> result: DecisionState reads(cell);
"#,
    ),
    (
        "prelude/claim_killed.wf",
        PreludeSource::Function,
        r#"fn claim_killed(cell: &DecisionCell) -> result: DecisionState reads(cell);
"#,
    ),
    (
        "prelude/shared_close.wf",
        PreludeSource::Function,
        r#"fn shared_close<T>(shared: Shared<T>) -> result: Option<T> pure waits;
"#,
    ),
];

#[cfg(test)]
mod tests {
    #![allow(clippy::panic)]
    use crate::{
        ACTIVE_KERNEL_SPEC_HASH, CanonicalOutcome, CompilerLimits, FinalizeOutcome, LexOutcome,
        ParseOutcome, ResolutionOutcome, SemanticOutcome, SourceBundle, SourceInput,
        TerminalOutcome, audit_canonical, check_semantics, classify_terminals, finalize, lex,
        parse, resolve,
    };

    #[test]
    fn declarations_are_parsed_resolved_and_checked_as_ordinary_signatures() {
        let limits = CompilerLimits::default();
        let bundle = SourceBundle::with_prelude(
            &[SourceInput::new(
                "ordinary.wf",
                b"fn transfer(value: Bool) -> result: Bool pure {\n  return value;\n}\n",
            )],
            limits.source,
        )
        .expect("ordinary prelude source bundle");
        let LexOutcome::Complete(lexed) = lex(&bundle, limits.lexer) else {
            panic!("ordinary prelude lexing");
        };
        let TerminalOutcome::Complete(classified) =
            classify_terminals(&lexed, ACTIVE_KERNEL_SPEC_HASH, limits.terminals)
        else {
            panic!("ordinary prelude terminals");
        };
        let parsed = parse(classified, limits.parser);
        let ParseOutcome::Complete(parsed) = parsed else {
            panic!("ordinary prelude grammar: {parsed:?}");
        };
        let FinalizeOutcome::Complete(finalized) = finalize(parsed, limits.finalizer) else {
            panic!("ordinary prelude topology");
        };
        let canonical = audit_canonical(*finalized, limits.canonical);
        let CanonicalOutcome::Complete(canonical) = canonical else {
            panic!("ordinary prelude canonical bytes: {canonical:?}");
        };
        let resolved = resolve(canonical);
        let ResolutionOutcome::Complete(resolved) = resolved else {
            panic!("ordinary prelude resolution: {resolved:?}");
        };
        let checked = check_semantics(&resolved, crate::VerdictScope::BUNDLE);
        let SemanticOutcome::Complete(checked) = checked else {
            panic!("ordinary declaration and owned transfer: {checked:?}");
        };
        let mut signatures = checked
            .data
            .executable_functions()
            .filter(|function| function.body.is_none())
            .map(|function| function.name.as_str())
            .collect::<Vec<_>>();
        signatures.sort_unstable();
        // [PRE-1] keeps no host record: the host signatures are the standard
        // library's [PRE-2], which this unit names none of. Of the
        // compiler-owned rows the key set's four functions [SHARE-1] and
        // the decision cell's five functions [PRE-1] take no type parameter,
        // so each is one ordinary checked function; every other row is
        // generic, and [FN-2] gives it a checked function only per concrete
        // instance, of which this unit, calling none of them, has none.
        let ungeneric = [
            "claim_killed",
            "claim_written",
            "decision_cell_new",
            "decision_cell_read",
            "decision_cell_share",
            "key_set_bytes",
            "key_set_insert",
            "key_set_new",
            "key_set_read_key",
        ];
        assert_eq!(signatures, ungeneric);
        for row in crate::lowering::COMPILER_OWNED_PRELUDE_ROWS {
            assert_eq!(
                checked
                    .data
                    .executable_functions()
                    .any(|function| function.name == row),
                ungeneric.contains(&row),
                "{row} is generic and this unit instantiates it nowhere, or takes no type parameter"
            );
        }
        assert!(
            !checked
                .data
                .executable_functions()
                .any(|function| function.name == "main")
        );
        let transferred = checked
            .data
            .executable_functions()
            .find(|function| function.name == "transfer")
            .expect("ordinary source function");
        assert!(transferred.body.is_some());
    }

    /// [PRE-1] the records are the specification's text: the opaque struct
    /// fence and the function fence, record for record and in order. The
    /// fences write the capacity parameter as `const n: u64`, the spelling a
    /// record parses with.
    #[test]
    fn the_records_are_the_specification_text() {
        let section = crate::spec::ACTIVE_KERNEL_SPEC_TEXT
            .split("\n[PRE-1] ")
            .nth(1)
            .and_then(|rest| rest.split("\n[PRE-2] ").next())
            .expect("the specification states PRE-1");
        let fences: Vec<&str> = section.split("```\n").skip(1).step_by(2).collect();
        let [structs, _enums, functions] = fences.as_slice() else {
            panic!("PRE-1 states its structs, enums and functions in three fences");
        };
        let mut stated: Vec<String> = structs
            .split("\n\n")
            .map(|record| format!("{}\n", record.trim_end()))
            .collect();
        let mut function = String::new();
        for line in functions.lines() {
            if line.starts_with("fn ") && !function.is_empty() {
                stated.push(std::mem::take(&mut function));
            }
            function.push_str(line);
            function.push('\n');
        }
        stated.push(function);
        let carried: Vec<&str> = super::declarations(crate::RuleSet::Draft)
            .map(|(_, _, source)| *source)
            .collect();
        assert_eq!(carried, stated);
    }

    /// [PRE-1] each record the draft replaces is a record of its appendix A.
    #[test]
    fn the_drafts_own_records_are_its_appendix_text() {
        let appendix = include_str!("../../spec/next/kernel-appendix.md");
        for (path, _, text) in [&super::DRAFT_MAP_NEW, &super::DRAFT_PLACE_BACK, &super::DRAFT_INSERT_AT] {
            assert!(appendix.contains(text), "{path} is not the draft's text");
        }
    }
}
