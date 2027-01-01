//! The repairs the checker's answers print: an effect row's order, a window's length its row leaves
//! out and a measure it writes [EFF-1], an operation's domain [OP-17], a subscript's bounds [OP-4],
//! a requirement's or a postcondition's own subscript and a contract's instance [REL-6] not
//! derived, refuted, unproved or over a ceiling of the derivation [DER-2], each route of its repair
//! (decisions `repair-routes-follow-the-goal` and `over-ceiling-goal-moves-its-computation-out`)
//! carried out as written and accepted with no goal proved only in a contradictory state.

use std::sync::OnceLock;

use super::super::check;
use super::RepairPair;
use super::harness::{contradictory_successes, declared_functions};
use crate::semantic::decisions::{Decision, decisions};
use crate::{CompilerLimits, SourceInput};

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

// Exercise the two routes that depend on where a truth value came from.
// Each alternative goes through the same contradiction check as the guard.
macro_rules! truth_goal {
    ($producer:literal, $probe:literal) => {
        concat!(
            "fn need(a: Bool, b: Bool) -> result: unit pure contract {\n  requires a == b;\n} {\n  return unit;\n}\n\n",
            $producer, $probe,
            "\n  return unit;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"
        ).as_bytes()
    };
}

pub(super) const SOURCES: &[RepairPair] = &[
    RepairPair {
        name: "unit-entry.wf",
        rejected: b"fn main() -> status: unit pure {\n  return unit;\n}\n",
        rule: "PROG-3",
        sentences: &[
            "]: InvalidEntrySignature\n",
            "\n  signature: fn main() -> status: unit pure\n",
            "\n  required_signature: nongeneric, () or (input: std::process::Inputs) -> status: std::process::ExitStatus\n",
            "\n  mechanical_fix: use a nongeneric entry and return a status built with std::process::exit_status\n",
        ],
        repaired: &[b"fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"],
    },
    RepairPair {
        name: "source-effect-entries-out-of-order.wf",
        rejected: br#"struct Span {
  low: u64;
  high: u64;
}

fn zero_all(span: &Span, count: &u64) -> result: unit writes(count), writes(span.low), writes(span.high) {
  set span^.low = 0_u64;
  set span^.high = 0_u64;
  set count^ = 0_u64;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a row writes the entries of one category in the order of the parameters at their roots, and those of one parameter in the byte order of their paths\n",
            "\n  mechanical_fix: reorder the entries: every `reads` entry before the first `writes` entry, within each category the entries of an earlier parameter first, and those of one parameter by the bytes of their paths, as `rows.len` before `rows.next`\n",
        ],
        repaired: &[br#"struct Span {
  low: u64;
  high: u64;
}

fn zero_all(span: &Span, count: &u64) -> result: unit writes(span.high), writes(span.low), writes(count) {
  set span^.low = 0_u64;
  set span^.high = 0_u64;
  set count^ = 0_u64;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        // [EFF-1, EFF-2] a page chosen in the body is a write of the filled slots, and choosing it only reads the length.
        name: "source-page-at-a-computed-index-without-the-length.wf",
        rejected: br#"fn clear_first(p: &Paged<u64>) -> result: unit writes(p.filled) {
  let j = 0_u64;
  if j < p^.pages.len {
    let page = &p^.pages[j];
    if 0_u64 < page^.len {
      set page^[0_u64] = 0_u64;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a row that names a part or a page of a window also names that window's length, in either category, or the window itself, since an operation that reaches the part observes the length\n",
            "\n  mechanical_fix: name `p.len`: declare the row as `reads(p.len), writes(p.filled)` where the function leaves the length as it is, as when it selects a page or replaces an element, or as `writes(p.filled), writes(p.len)` where it changes the length; or, where the function reaches no such part, delete `writes(p.filled)`, and write `pure` where no entry is left\n",
        ],
        repaired: &[
            br#"fn clear_first(p: &Paged<u64>) -> result: unit reads(p.len), writes(p.filled) {
  let j = 0_u64;
  if j < p^.pages.len {
    let page = &p^.pages[j];
    if 0_u64 < page^.len {
      set page^[0_u64] = 0_u64;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-1] a page chosen by a parameter.
        name: "source-page-without-the-length.wf",
        rejected: br#"fn page_length(p: &Paged<u64>, k: u64) -> result: u64 reads(p.pages[k].len) contract {
  requires k < p^.pages.len;
} {
  let page = &p^.pages[k];
  return page^.len;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a row that names a part or a page of a window also names that window's length, in either category, or the window itself, since an operation that reaches the part observes the length\n",
            "\n  mechanical_fix: name `p.len`: declare the row as `reads(p.len), reads(p.pages[k].len)` where the function leaves the length as it is, as when it selects a page or replaces an element, or as `reads(p.pages[k].len), writes(p.len)` where it changes the length; or, where the function reaches no such part, delete `reads(p.pages[k].len)`, and write `pure` where no entry is left\n",
        ],
        repaired: &[
            br#"fn page_length(p: &Paged<u64>, k: u64) -> result: u64 reads(p.len), reads(p.pages[k].len) contract {
  requires k < p^.pages.len;
} {
  let page = &p^.pages[k];
  return page^.len;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-1] a written part whose operation changes the length.
        name: "source-part-without-the-length-it-changes.wf",
        rejected: br#"fn drop_last(w: &Slots<u64, 4>) -> result: unit writes(w.last) contract {
  requires w^.len > 0_u64;
} {
  let gone = take_back(window: w);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a row that names a part or a page of a window also names that window's length, in either category, or the window itself, since an operation that reaches the part observes the length\n",
            "\n  mechanical_fix: name `w.len`: declare the row as `reads(w.len), writes(w.last)` where the function leaves the length as it is, as when it selects a page or replaces an element, or as `writes(w.last), writes(w.len)` where it changes the length; or, where the function reaches no such part, delete `writes(w.last)`, and write `pure` where no entry is left\n",
        ],
        repaired: &[
            br#"fn drop_last(w: &Slots<u64, 4>) -> result: unit writes(w.last), writes(w.len) contract {
  requires w^.len > 0_u64;
} {
  let gone = take_back(window: w);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-1] a part of a window inside a part of another: each window's length, one read and one written among the rows.
        name: "source-nested-part-without-both-lengths.wf",
        rejected: br#"struct Held {
  items: Slots<u64, 4>;
}

fn count_items(h: &Held) -> result: u64 reads(h.items.len) {
  return h^.items.len;
}

interface Stage {
  fn visit(w: &Slots<Held, 2>) -> result: unit writes(w.last.items.last);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a row that names a part or a page of a window also names that window's length, in either category, or the window itself, since an operation that reaches the part observes the length\n",
            "\n  mechanical_fix: name `w.len` and `w.last.items.len`: declare the row as `reads(w.last.items.len), reads(w.len), writes(w.last.items.last)` where the function leaves the length as it is, as when it selects a page or replaces an element, or as `writes(w.last.items.last), writes(w.last.items.len), writes(w.len)` where it changes the length, choosing `reads` or `writes` for each of these lengths on its own; or, where the function reaches no such part, delete `writes(w.last.items.last)`, and write `pure` where no entry is left\n",
        ],
        repaired: &[
            br#"struct Held {
  items: Slots<u64, 4>;
}

fn count_items(h: &Held) -> result: u64 reads(h.items.len) {
  return h^.items.len;
}

interface Stage {
  fn visit(w: &Slots<Held, 2>) -> result: unit reads(w.last.items.len), reads(w.len), writes(w.last.items.last);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"struct Held {
  items: Slots<u64, 4>;
}

fn count_items(h: &Held) -> result: u64 reads(h.items.len) {
  return h^.items.len;
}

interface Stage {
  fn visit(w: &Slots<Held, 2>) -> result: unit writes(w.last.items.last), writes(w.last.items.len), writes(w.len);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"struct Held {
  items: Slots<u64, 4>;
}

fn count_items(h: &Held) -> result: u64 reads(h.items.len) {
  return h^.items.len;
}

interface Stage {
  fn visit(w: &Slots<Held, 2>) -> result: unit reads(w.len), writes(w.last.items.last), writes(w.last.items.len);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"struct Held {
  items: Slots<u64, 4>;
}

fn count_items(h: &Held) -> result: u64 reads(h.items.len) {
  return h^.items.len;
}

interface Stage {
  fn visit(w: &Slots<Held, 2>) -> result: unit pure;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-1] a front operation writes the whole window, whose head it moves.
        name: "source-written-head.wf",
        rejected: br#"fn drop_first(r: &Ring<u64, 4>) -> result: unit writes(r.head) contract {
  requires r^.len > 0_u64;
} {
  let gone = take_front(window: r);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a write entry names no measure but the `len` of a window, with which its page count and the length of a page change; an operation that changes another measure writes the value that has it, or the whole `Box` where the measure is fixed when the content is allocated, as a capacity or the length of a segment is\n",
            "\n  mechanical_fix: if the function changes `r.head`, replace this entry with `writes(r)`, placed among the `writes` entries by the bytes of the paths, and delete each other entry at or below `r`; otherwise delete this entry, and write `pure` where no entry is left\n",
        ],
        repaired: &[
            br#"fn drop_first(r: &Ring<u64, 4>) -> result: unit writes(r) contract {
  requires r^.len > 0_u64;
} {
  let gone = take_front(window: r);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-1] the other alternative: nothing changes the head.
        name: "source-written-head-of-a-row-with-no-change.wf",
        rejected: br#"fn look(r: &Ring<u64, 4>) -> result: unit writes(r.head) {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a write entry names no measure but the `len` of a window, with which its page count and the length of a page change; an operation that changes another measure writes the value that has it, or the whole `Box` where the measure is fixed when the content is allocated, as a capacity or the length of a segment is\n",
            "\n  mechanical_fix: if the function changes `r.head`, replace this entry with `writes(r)`, placed among the `writes` entries by the bytes of the paths, and delete each other entry at or below `r`; otherwise delete this entry, and write `pure` where no entry is left\n",
        ],
        repaired: &[
            br#"fn look(r: &Ring<u64, 4>) -> result: unit pure {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-1] growth replaces the content of the box, so the row writes the box.
        name: "source-written-capacity-of-a-box.wf",
        rejected: br#"fn enlarge(c: &Box<Slots<u64>>) -> result: unit writes(c.inner.cap) contract {
  requires c^.inner.cap <= 8_u64;
} {
  grow(cell: c, capacity: 8_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a write entry names no measure but the `len` of a window, with which its page count and the length of a page change; an operation that changes another measure writes the value that has it, or the whole `Box` where the measure is fixed when the content is allocated, as a capacity or the length of a segment is\n",
            "\n  mechanical_fix: if the function changes `c.inner.cap`, replace this entry with `writes(c)`, placed among the `writes` entries by the bytes of the paths, and delete each other entry at or below `c`; otherwise delete this entry, and write `pure` where no entry is left\n",
        ],
        repaired: &[
            br#"fn enlarge(c: &Box<Slots<u64>>) -> result: unit writes(c) contract {
  requires c^.inner.cap <= 8_u64;
} {
  grow(cell: c, capacity: 8_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-1] a write of the content beside it does not cover the box, and is deleted with it.
        name: "source-written-capacity-beside-the-content.wf",
        rejected: br#"struct Store {
  cells: Box<Slots<u64>>;
  used: u64;
}

fn enlarge(s: &Store) -> result: unit writes(s.cells.inner), writes(s.cells.inner.cap) contract {
  requires s^.cells.inner.cap <= 8_u64;
} {
  grow(cell: &s^.cells, capacity: 8_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a write entry names no measure but the `len` of a window, with which its page count and the length of a page change; an operation that changes another measure writes the value that has it, or the whole `Box` where the measure is fixed when the content is allocated, as a capacity or the length of a segment is\n",
            "\n  mechanical_fix: if the function changes `s.cells.inner.cap`, replace this entry with `writes(s.cells)`, placed among the `writes` entries by the bytes of the paths, and delete each other entry at or below `s.cells`; otherwise delete this entry, and write `pure` where no entry is left\n",
        ],
        repaired: &[
            br#"struct Store {
  cells: Box<Slots<u64>>;
  used: u64;
}

fn enlarge(s: &Store) -> result: unit writes(s.cells) contract {
  requires s^.cells.inner.cap <= 8_u64;
} {
  grow(cell: &s^.cells, capacity: 8_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-1] a measure of a value in a window's part: the new entry names the part, so the row names that window's length.
        name: "source-written-measure-in-a-part.wf",
        rejected: br#"struct Held {
  items: Slots<u64, 4>;
}

fn count_items(h: &Held) -> result: u64 reads(h.items.len) {
  return h^.items.len;
}

interface Stage {
  fn visit(w: &Slots<Held, 2>) -> result: unit writes(w.last.items.cap);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a write entry names no measure but the `len` of a window, with which its page count and the length of a page change; an operation that changes another measure writes the value that has it, or the whole `Box` where the measure is fixed when the content is allocated, as a capacity or the length of a segment is\n",
            "\n  mechanical_fix: if the function changes `w.last.items.cap`, replace this entry with `writes(w.last.items)`, placed among the `writes` entries by the bytes of the paths, and delete each other entry at or below `w.last.items`, and also name `w.len`, each unless another entry names that length or its window, with `reads` where the function leaves the length as it is and with `writes` where it changes it; otherwise delete this entry, and write `pure` where no entry is left\n",
        ],
        repaired: &[
            br#"struct Held {
  items: Slots<u64, 4>;
}

fn count_items(h: &Held) -> result: u64 reads(h.items.len) {
  return h^.items.len;
}

interface Stage {
  fn visit(w: &Slots<Held, 2>) -> result: unit reads(w.len), writes(w.last.items);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"struct Held {
  items: Slots<u64, 4>;
}

fn count_items(h: &Held) -> result: u64 reads(h.items.len) {
  return h^.items.len;
}

interface Stage {
  fn visit(w: &Slots<Held, 2>) -> result: unit writes(w.last.items), writes(w.len);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"struct Held {
  items: Slots<u64, 4>;
}

fn count_items(h: &Held) -> result: u64 reads(h.items.len) {
  return h^.items.len;
}

interface Stage {
  fn visit(w: &Slots<Held, 2>) -> result: unit pure;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-1] the page count changes with the length, which the row names in its place.
        name: "source-written-page-count.wf",
        rejected: br#"fn add(p: &Paged<u64>) -> result: unit writes(p.next), writes(p.pages.len) contract {
  requires p^.len < p^.cap;
} {
  place_back(window: p, value: 1_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a write entry names no measure but the `len` of a window, with which its page count and the length of a page change; an operation that changes another measure writes the value that has it, or the whole `Box` where the measure is fixed when the content is allocated, as a capacity or the length of a segment is\n",
            "\n  mechanical_fix: if the function changes `p.pages.len`, replace this entry with `writes(p.len)`, placed among the `writes` entries by the bytes of the paths, and delete each other entry at or below `p.len` or for `p.pages.len`; otherwise delete this entry, and write `pure` where no entry is left\n",
        ],
        repaired: &[
            br#"fn add(p: &Paged<u64>) -> result: unit writes(p.len), writes(p.next) contract {
  requires p^.len < p^.cap;
} {
  place_back(window: p, value: 1_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-1] the row names the length already.
        name: "source-written-page-count-beside-the-length.wf",
        rejected: br#"fn add(p: &Paged<u64>) -> result: unit writes(p.len), writes(p.next), writes(p.pages.len) contract {
  requires p^.len < p^.cap;
} {
  place_back(window: p, value: 1_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a write entry names no measure but the `len` of a window, with which its page count and the length of a page change; an operation that changes another measure writes the value that has it, or the whole `Box` where the measure is fixed when the content is allocated, as a capacity or the length of a segment is\n",
            "\n  mechanical_fix: delete this entry: another `writes` entry of the row covers the change\n",
        ],
        repaired: &[
            br#"fn add(p: &Paged<u64>) -> result: unit writes(p.len), writes(p.next) contract {
  requires p^.len < p^.cap;
} {
  place_back(window: p, value: 1_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-1] a segment gets another length only with another allocation, so the row writes the box.
        name: "source-written-length-of-a-segment.wf",
        rejected: br#"fn renew(c: &Box<Segments<u64>>, fresh: Box<Segments<u64>>, i: u64) -> result: unit writes(c.inner[i].len) {
  set c^ = move fresh;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a write entry names no measure but the `len` of a window, with which its page count and the length of a page change; an operation that changes another measure writes the value that has it, or the whole `Box` where the measure is fixed when the content is allocated, as a capacity or the length of a segment is\n",
            "\n  mechanical_fix: if the function changes `c.inner[i].len`, replace this entry with `writes(c)`, placed among the `writes` entries by the bytes of the paths, and delete each other entry at or below `c`; otherwise delete this entry, and write `pure` where no entry is left\n",
        ],
        repaired: &[
            br#"fn renew(c: &Box<Segments<u64>>, fresh: Box<Segments<u64>>, i: u64) -> result: unit writes(c) {
  set c^ = move fresh;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-1] the length of a page changes with the window's, which the row names in its place.
        name: "source-written-length-of-a-page.wf",
        rejected: br#"fn add(p: &Paged<u64>, k: u64) -> result: unit writes(p.next), writes(p.pages[k].len) contract {
  requires p^.len < p^.cap;
} {
  place_back(window: p, value: 1_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a write entry names no measure but the `len` of a window, with which its page count and the length of a page change; an operation that changes another measure writes the value that has it, or the whole `Box` where the measure is fixed when the content is allocated, as a capacity or the length of a segment is\n",
            "\n  mechanical_fix: if the function changes `p.pages[k].len`, replace this entry with `writes(p.len)`, placed among the `writes` entries by the bytes of the paths, and delete each other entry at or below `p.len` or for `p.pages.len`; otherwise delete this entry, and write `pure` where no entry is left\n",
        ],
        repaired: &[
            br#"fn add(p: &Paged<u64>, k: u64) -> result: unit writes(p.len), writes(p.next) contract {
  requires p^.len < p^.cap;
} {
  place_back(window: p, value: 1_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-1] the row names the window's length already.
        name: "source-written-length-of-a-page-beside-the-window.wf",
        rejected: br#"fn add(p: &Paged<u64>, k: u64) -> result: unit writes(p.len), writes(p.next), writes(p.pages[k].len) contract {
  requires p^.len < p^.cap;
} {
  place_back(window: p, value: 1_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: a write entry names no measure but the `len` of a window, with which its page count and the length of a page change; an operation that changes another measure writes the value that has it, or the whole `Box` where the measure is fixed when the content is allocated, as a capacity or the length of a segment is\n",
            "\n  mechanical_fix: delete this entry: another `writes` entry of the row covers the change\n",
        ],
        repaired: &[
            br#"fn add(p: &Paged<u64>, k: u64) -> result: unit writes(p.len), writes(p.next) contract {
  requires p^.len < p^.cap;
} {
  place_back(window: p, value: 1_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "source-domain-unproved.wf",
        rejected: br#"fn probe(dividend: i64, divisor: i64) -> result: i64 pure contract {
  requires divisor <= 9_i64;
} {
  let quotient = dividend / divisor;
  return quotient;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "OP-17",
        sentences: &[
            "]: UnprovedObligation\n",
            "\n  obligation: dividend /defined divisor\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires dividend /defined divisor;` to the function, so that each caller establishes it; or guard `dividend / divisor` with `if dividend /defined divisor { ... }`, so that it is reached only where `dividend /defined divisor` holds\n",
        ],
        repaired: &[
            br#"fn probe(dividend: i64, divisor: i64) -> result: i64 pure contract {
  requires divisor <= 9_i64;
  requires dividend /defined divisor;
} {
  let quotient = dividend / divisor;
  return quotient;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn probe(dividend: i64, divisor: i64) -> result: i64 pure contract {
  requires divisor <= 9_i64;
} {
  if dividend /defined divisor {
    let quotient = dividend / divisor;
    return quotient;
  }
  return 0_i64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "source-domain-refuted.wf",
        rejected: br#"fn probe() -> result: i64 pure {
  let quotient = 7_i64 / 0_i64;
  return quotient;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "OP-17",
        sentences: &[
            "]: UnprovedObligation\n",
            "\n  obligation: 7_i64 /defined 0_i64\n",
            "\n  disposition: Refuted\n",
            "\n  mechanical_fix: change what reaches `7_i64 / 0_i64`: its operands, arguments or returned value, or the statements and requirements that fix them, so that `7_i64 /defined 0_i64` holds there, or change the operation or clause that poses it\n",
        ],
        repaired: &[br#"fn probe() -> result: i64 pure {
  let quotient = 7_i64 / 2_i64;
  return quotient;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "source-bounds-unproved.wf",
        rejected: br#"fn pick(values: &[u64], at: u64) -> result: u64 reads(values) {
  let got = values^[at];
  return got;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "OP-4",
        sentences: &[
            "]: UnprovedObligation\n",
            "\n  obligation: at < values^.len\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires at < values^.len;` to the function, so that each caller establishes it; or guard `values^[at]` with `if at < values^.len { ... }`, so that it is reached only where `at < values^.len` holds\n",
        ],
        repaired: &[
            br#"fn pick(values: &[u64], at: u64) -> result: u64 reads(values) contract {
  requires at < values^.len;
} {
  let got = values^[at];
  return got;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn pick(values: &[u64], at: u64) -> result: u64 reads(values) {
  if at < values^.len {
    let got = values^[at];
    return got;
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "source-bounds-of-a-local-unproved.wf",
        rejected: br#"fn pick(values: &[u64], at: u64) -> result: u64 reads(values) {
  let t = at;
  let got = values^[t];
  return got;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "OP-4",
        sentences: &[
            "]: UnprovedObligation\n",
            "\n  obligation: t < values^.len\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires at < values^.len;` to the function, so that each caller establishes it; or guard `values^[t]` with `if t < values^.len { ... }`, so that it is reached only where `t < values^.len` holds\n",
        ],
        repaired: &[
            br#"fn pick(values: &[u64], at: u64) -> result: u64 reads(values) contract {
  requires at < values^.len;
} {
  let t = at;
  let got = values^[t];
  return got;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn pick(values: &[u64], at: u64) -> result: u64 reads(values) {
  let t = at;
  if t < values^.len {
    let got = values^[t];
    return got;
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "source-bounds-refuted.wf",
        rejected: br#"fn pick(values: &[u64], at: u64) -> result: u64 reads(values) contract {
  requires values^.len <= at;
} {
  let got = values^[at];
  return got;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "OP-4",
        sentences: &[
            "]: UnprovedObligation\n",
            "\n  obligation: at < values^.len\n",
            "\n  disposition: Refuted\n",
            "\n  mechanical_fix: change what reaches `values^[at]`: its operands, arguments or returned value, or the statements and requirements that fix them, so that `at < values^.len` holds there, or change the operation or clause that poses it\n",
        ],
        repaired: &[br#"fn pick(values: &[u64], at: u64) -> result: u64 reads(values) contract {
  requires at < values^.len;
} {
  let got = values^[at];
  return got;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "source-requirement-unproved.wf",
        rejected: br#"fn caller(value: u64) -> result: unit pure contract {
  requires value <= 7_u64;
} {
  callee(n: value);
  return unit;
}

fn callee(n: u64) -> result: unit pure contract {
  requires n <= 5_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Requirement\n",
            "\n  instance: value <= 5_u64\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires value <= 5_u64;` to the function, so that each caller establishes it; or guard `callee(n: value)` with `if value <= 5_u64 { ... }`, so that it is reached only where `value <= 5_u64` holds\n",
        ],
        repaired: &[
            br#"fn caller(value: u64) -> result: unit pure contract {
  requires value <= 7_u64;
  requires value <= 5_u64;
} {
  callee(n: value);
  return unit;
}

fn callee(n: u64) -> result: unit pure contract {
  requires n <= 5_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn caller(value: u64) -> result: unit pure contract {
  requires value <= 7_u64;
} {
  if value <= 5_u64 {
    callee(n: value);
  }
  return unit;
}

fn callee(n: u64) -> result: unit pure contract {
  requires n <= 5_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "source-requirement-subscript-unbounded.wf",
        rejected: br#"fn inspect(rows: &[Slots<u8, 8>], at: u64) -> result: unit pure contract {
  requires rows^[at].len >= 1_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Requirement\n",
            "\n  instance: at < rows^.len\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires at < rows^.len;` to the contract ahead of the requirement that reads `rows^[at]`, so that each caller establishes it\n",
        ],
        repaired: &[br#"fn inspect(rows: &[Slots<u8, 8>], at: u64) -> result: unit pure contract {
  requires at < rows^.len;
  requires rows^[at].len >= 1_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "source-requirement-subscript-bounded-later.wf",
        rejected: br#"fn inspect(rows: &[Slots<u8, 8>], at: u64) -> result: unit pure contract {
  define inside = at < rows^.len;
  requires rows^[at].len >= 1_u64;
  requires inside;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Requirement\n",
            "\n  instance: at < rows^.len\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: move `requires inside;`, with any `define` it needs, ahead of the requirement that reads `rows^[at]`: it already gives `at < rows^.len`\n",
        ],
        repaired: &[br#"fn inspect(rows: &[Slots<u8, 8>], at: u64) -> result: unit pure contract {
  define inside = at < rows^.len;
  requires inside;
  requires rows^[at].len >= 1_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "source-requirement-subscript-bounded-later-below-another.wf",
        rejected: br#"fn inspect(rows: &[Slots<Slots<u8, 8>, 4>], i: u64, k: u64) -> result: unit pure contract {
  requires i < rows^.len;
  requires rows^[i][k].len >= 1_u64;
  requires k < rows^[i].len;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Requirement\n",
            "\n  instance: k < rows^[i].len\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: move `requires k < rows^[i].len;`, with any `define` it needs, ahead of the requirement that reads `rows^[i][k]`: it already gives `k < rows^[i].len`\n",
        ],
        repaired: &[br#"fn inspect(rows: &[Slots<Slots<u8, 8>, 4>], i: u64, k: u64) -> result: unit pure contract {
  requires i < rows^.len;
  requires k < rows^[i].len;
  requires rows^[i][k].len >= 1_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "source-requirement-of-a-call-result.wf",
        rejected: br#"fn caller() -> result: unit pure {
  let made = produce();
  consume(n: made);
  return unit;
}

fn produce() -> result: u64 pure {
  return 3_u64;
}

fn consume(n: u64) -> result: unit pure contract {
  requires n <= 5_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Requirement\n",
            "\n  instance: made <= 5_u64\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add an `ensures` to `produce` that gives what `made <= 5_u64` needs of its result; or guard `consume(n: made)` with `if made <= 5_u64 { ... }`, so that it is reached only where `made <= 5_u64` holds\n",
        ],
        repaired: &[
            br#"fn caller() -> result: unit pure {
  let made = produce();
  consume(n: made);
  return unit;
}

fn produce() -> result: u64 pure contract {
  ensures result <= 5_u64;
} {
  return 3_u64;
}

fn consume(n: u64) -> result: unit pure contract {
  requires n <= 5_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn caller() -> result: unit pure {
  let made = produce();
  if made <= 5_u64 {
    consume(n: made);
  }
  return unit;
}

fn produce() -> result: u64 pure {
  return 3_u64;
}

fn consume(n: u64) -> result: unit pure contract {
  requires n <= 5_u64;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // [REL-6] a definition too long to write out is named in the payload,
    // and the requirement is restated by its declarations.
    RepairPair {
        name: "source-long-definition-requirement-unproved.wf",
        rejected: br#"fn need(v: &[u64], n: u64) -> result: unit pure contract {
  define d0 = n + n;
  define d1 = d0 + d0;
  define d2 = d1 + d1;
  define d3 = d2 + d2;
  define d4 = d3 + d3;
  define d5 = d4 + d4;
  define d6 = d5 + d5;
  define d7 = d6 + d6;
  requires forall small(k in 0_u64..v^.len): v^[k] < d7;
} {
  return unit;
}

fn relay(v: &[u64], n: u64) -> result: unit pure {
  need(v: v, n: n);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "\n  instance: forall small(k in 0_u64..v^.len): v^[k] < \u{2039}the value d7 that the callee's contract defines\u{203a}\n",
            "\n  mechanical_fix: restate the requirement of `need` in the function's `contract`, so that each caller establishes it: add `define d0 = n + n;`, `define d1 = d0 + d0;`, `define d2 = d1 + d1;`, `define d3 = d2 + d2;`, `define d4 = d3 + d3;`, `define d5 = d4 + d4;`, `define d6 = d5 + d5;`, `define d7 = d6 + d6;`, `requires forall small(k in 0_u64..v^.len): v^[k] < d7;`\n",
        ],
        repaired: &[br#"fn need(v: &[u64], n: u64) -> result: unit pure contract {
  define d0 = n + n;
  define d1 = d0 + d0;
  define d2 = d1 + d1;
  define d3 = d2 + d2;
  define d4 = d3 + d3;
  define d5 = d4 + d4;
  define d6 = d5 + d5;
  define d7 = d6 + d6;
  requires forall small(k in 0_u64..v^.len): v^[k] < d7;
} {
  return unit;
}

fn relay(v: &[u64], n: u64) -> result: unit pure contract {
  define d0 = n + n;
  define d1 = d0 + d0;
  define d2 = d1 + d1;
  define d3 = d2 + d2;
  define d4 = d3 + d3;
  define d5 = d4 + d4;
  define d6 = d5 + d5;
  define d7 = d6 + d6;
  requires forall small(k in 0_u64..v^.len): v^[k] < d7;
} {
  need(v: v, n: n);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // The same call after the function has changed what it passes: no
    // requirement of its own states the callee's clause.
    RepairPair {
        name: "source-long-definition-requirement-of-a-changed-argument.wf",
        rejected: br#"fn need(v: &[u64], n: u64) -> result: unit pure contract {
  define d0 = n + n;
  define d1 = d0 + d0;
  define d2 = d1 + d1;
  define d3 = d2 + d2;
  define d4 = d3 + d3;
  define d5 = d4 + d4;
  define d6 = d5 + d5;
  define d7 = d6 + d6;
  requires forall small(k in 0_u64..v^.len): v^[k] < d7;
} {
  return unit;
}

fn relay(v: &[u64], n: u64) -> result: unit pure {
  set n = n +wrap 1_u64;
  need(v: v, n: n);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "\n  mechanical_fix: change what reaches `need(v: v, n: n)`: its operands, arguments or returned value, or the statements and requirements that fix them, so that forall small(k in 0_u64..v^.len): v^[k] < \u{2039}the value d7 that the callee's contract defines\u{203a} holds there, or change the operation or clause that poses it\n",
        ],
        repaired: &[br#"fn need(v: &[u64], n: u64) -> result: unit pure contract {
  define d0 = n + n;
  define d1 = d0 + d0;
  define d2 = d1 + d1;
  define d3 = d2 + d2;
  define d4 = d3 + d3;
  define d5 = d4 + d4;
  define d6 = d5 + d5;
  define d7 = d6 + d6;
  requires forall small(k in 0_u64..v^.len): v^[k] < d7;
} {
  return unit;
}

fn relay(v: &[u64], n: u64) -> result: unit pure contract {
  define d0 = n + n;
  define d1 = d0 + d0;
  define d2 = d1 + d1;
  define d3 = d2 + d2;
  define d4 = d3 + d3;
  define d5 = d4 + d4;
  define d6 = d5 + d5;
  define d7 = d6 + d6;
  requires forall small(k in 0_u64..v^.len): v^[k] < d7;
} {
  need(v: v, n: n);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [REL-6, DIAG-5] a requirement states what a parameter held at entry, so
    // the requirement offered after the function has assigned one states the
    // value it assigned and does not name it.
    RepairPair {
        name: "source-range-requirement-of-an-assigned-argument.wf",
        rejected: br#"fn need(v: &[u64], n: u64) -> result: unit pure contract {
  requires forall small(k in 0_u64..v^.len): v^[k] < n;
} {
  return unit;
}

fn relay(v: &[u64], n: u64) -> result: unit pure {
  set n = 4_u64;
  need(v: v, n: n);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "\n  mechanical_fix: add `requires forall small(k in 0_u64..v^.len): v^[k] < 4_u64;` to the function, so that each caller establishes it; or establish `forall small(k in 0_u64..v^.len): v^[k] < n` before `need(v: v, n: n)` in a counted loop over its range: write it as an invariant in the loop's header with the loop's binder as the end of the range, and let the body write each element so that it holds, or leave where a test of the element fails; a clause over several ranges takes one loop inside another\n",
        ],
        repaired: &[br#"fn need(v: &[u64], n: u64) -> result: unit pure contract {
  requires forall small(k in 0_u64..v^.len): v^[k] < n;
} {
  return unit;
}

fn relay(v: &[u64], n: u64) -> result: unit pure contract {
  requires forall small(k in 0_u64..v^.len): v^[k] < 4_u64;
} {
  set n = 4_u64;
  need(v: v, n: n);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [REL-6, SET-1] a requirement names what a reference parameter named at
    // entry, so none is offered once the function has set it to another path.
    RepairPair {
        name: "source-range-requirement-of-a-reassigned-reference.wf",
        rejected: br#"fn need(v: &Array<u64, 4>, n: u64) -> result: unit pure contract {
  requires forall small(k in 0_u64..4_u64): v^[k] < n;
} {
  return unit;
}

fn relay(v: &Array<u64, 4>, w: &Array<u64, 4>, n: u64) -> result: unit pure {
  set v = &w^;
  need(v: v, n: n);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "\n  mechanical_fix: establish `forall small(k in 0_u64..4_u64): v^[k] < n` before `need(v: v, n: n)` in a counted loop over its range: write it as an invariant in the loop's header with the loop's binder as the end of the range, and let the body write each element so that it holds, or leave where a test of the element fails; a clause over several ranges takes one loop inside another\n",
        ],
        repaired: &[br#"fn need(v: &Array<u64, 4>, n: u64) -> result: unit pure contract {
  requires forall small(k in 0_u64..4_u64): v^[k] < n;
} {
  return unit;
}

fn relay(v: &Array<u64, 4>, w: &Array<u64, 4>, n: u64) -> result: unit reads(w) {
  set v = &w^;
  for (
    i in 0_u64..4_u64,
    invariant forall small(k in 0_u64..i): v^[k] < n
  ) {
    let got = v^[i];
    if got >= n {
      return unit;
    }
  }
  need(v: v, n: n);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [REL-6] a callee's range requirement, spelled over the caller's
    // argument, with its first conclusion not derived.
    RepairPair {
        name: "source-range-requirement-unproved.wf",
        rejected: br#"fn need(value: &[u64]) -> result: unit pure contract {
  requires forall small(k in 0_u64..value^.len): value^[k] < 4_u64, value^[k] != 2_u64;
} {
  return unit;
}

fn relay(v: &[u64]) -> result: unit pure contract {
  requires forall low(k in 0_u64..v^.len): v^[k] < 4_u64;
} {
  need(value: v);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "\n  place: Requirement\n",
            "\n  instance: forall small(k in 0_u64..v^.len): v^[k] < 4_u64, v^[k] != 2_u64\n",
            "\n  atom: v^[k] != 2_u64\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires forall small(k in 0_u64..v^.len): v^[k] < 4_u64, v^[k] != 2_u64;` to the function, so that each caller establishes it; or establish `forall small(k in 0_u64..v^.len): v^[k] < 4_u64, v^[k] != 2_u64` before `need(value: v)` in a counted loop over its range: write it as an invariant in the loop's header with the loop's binder as the end of the range, and let the body write each element so that it holds, or leave where a test of the element fails; a clause over several ranges takes one loop inside another\n",
        ],
        repaired: &[
            br#"fn need(value: &[u64]) -> result: unit pure contract {
  requires forall small(k in 0_u64..value^.len): value^[k] < 4_u64, value^[k] != 2_u64;
} {
  return unit;
}

fn relay(v: &[u64]) -> result: unit pure contract {
  requires forall low(k in 0_u64..v^.len): v^[k] < 4_u64;
  requires forall small(k in 0_u64..v^.len): v^[k] < 4_u64, v^[k] != 2_u64;
} {
  need(value: v);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn need(value: &[u64]) -> result: unit pure contract {
  requires forall small(k in 0_u64..value^.len): value^[k] < 4_u64, value^[k] != 2_u64;
} {
  return unit;
}

fn relay(v: &[u64]) -> result: unit reads(v) contract {
  requires forall low(k in 0_u64..v^.len): v^[k] < 4_u64;
} {
  for (
    i in 0_u64..v^.len,
    invariant forall small(k in 0_u64..i): v^[k] < 4_u64, v^[k] != 2_u64
  ) {
    let got = v^[i];
    if got == 2_u64 {
      return unit;
    }
  }
  need(value: v);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // [REL-4, REL-6] a read in the range of the function's own requirement.
    RepairPair {
        name: "source-range-endpoint-unproved.wf",
        rejected: br#"fn probe(rows: &Slots<Slots<u8, 8>, 4>, at: u64, v: &[u8]) -> result: unit pure contract {
  requires forall small(k in 0_u64..rows^[at].len) when k < v^.len: v^[k] <= 3_u8;
} {
  doc "No requirement bounds the subscript the upper end of the range reads at.";
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "\n  place: Requirement\n",
            "\n  atom: at < rows^.len\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires at < rows^.len;` before `requires forall small(k in 0_u64..rows^[at].len) when k < v^.len: v^[k] <= 3_u8`, so that each caller establishes it and the read in the clause's range is defined\n",
        ],
        repaired: &[
            br#"fn probe(rows: &Slots<Slots<u8, 8>, 4>, at: u64, v: &[u8]) -> result: unit pure contract {
  requires at < rows^.len;
  requires forall small(k in 0_u64..rows^[at].len) when k < v^.len: v^[k] <= 3_u8;
} {
  doc "The first requirement bounds the subscript the upper end of the range reads at.";
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // [REL-6] the function's own range postcondition at an exit.
    RepairPair {
        name: "source-range-postcondition-unproved.wf",
        rejected: br#"fn made(n: u64, v: u64) -> result: Box<Array<u64>> pure contract {
  requires n <= 1000_u64;
  ensures forall small(k in 0_u64..result.inner.len): result.inner[k] <= 9_u64;
} {
  let cells = box_array_filled::<u64>(count: n, value: v);
  return move cells;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "\n  place: Postcondition\n",
            "\n  instance: forall small(k in 0_u64..result.inner.len): result.inner[k] <= 9_u64\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: change what reaches `return move cells;`: its operands, arguments or returned value, or the statements and requirements that fix them, so that `forall small(k in 0_u64..result.inner.len): result.inner[k] <= 9_u64` holds there, or change the operation or clause that poses it\n",
        ],
        repaired: &[
            br#"fn made(n: u64, v: u64) -> result: Box<Array<u64>> pure contract {
  requires n <= 1000_u64;
  requires v <= 9_u64;
  ensures forall small(k in 0_u64..result.inner.len): result.inner[k] <= 9_u64;
} {
  let cells = box_array_filled::<u64>(count: n, value: v);
  return move cells;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // [REL-6] a loop's range invariant at an input of its header.
    RepairPair {
        name: "source-range-invariant-unproved.wf",
        rejected: br#"fn fill(n: u64, v: u64) -> result: Box<Array<u64>> pure contract {
  requires n <= 1000_u64;
} {
  let cells = box_array_filled::<u64>(count: n, value: 0_u64);
  for (
    k in 0_u64..n,
    invariant forall built(q in 0_u64..k): cells.inner[q] == v
  ) {
    set cells.inner[k] = n;
  }
  return move cells;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "\n  place: LoopHeaderInvariant\n",
            "\n  instance: forall built(q in 0_u64..k): cells.inner[q] == v\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: change what reaches `invariant forall built(q in 0_u64..k): cells.inner[q] == v`: its operands, arguments or returned value, or the statements and requirements that fix them, so that `forall built(q in 0_u64..k): cells.inner[q] == v` holds there, or change the operation or clause that poses it\n",
        ],
        repaired: &[
            br#"fn fill(n: u64, v: u64) -> result: Box<Array<u64>> pure contract {
  requires n <= 1000_u64;
} {
  let cells = box_array_filled::<u64>(count: n, value: 0_u64);
  for (
    k in 0_u64..n,
    invariant forall built(q in 0_u64..k): cells.inner[q] == v
  ) {
    set cells.inner[k] = v;
  }
  return move cells;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "source-postcondition-refuted.wf",
        rejected: br#"fn small() -> result: u64 pure contract {
  ensures result <= 5_u64;
} {
  return 7_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Postcondition\n",
            "\n  disposition: Refuted\n",
            "\n  mechanical_fix: change what reaches `return 7_u64;`: its operands, arguments or returned value, or the statements and requirements that fix them, so that `7_u64 <= 5_u64` holds there, or change the operation or clause that poses it\n",
        ],
        repaired: &[br#"fn small() -> result: u64 pure contract {
  ensures result <= 5_u64;
} {
  return 5_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "source-truth-value-unproved.wf",
        rejected: br#"fn need(a: Bool, b: Bool) -> result: unit pure contract {
  requires a == b;
} {
  return unit;
}

fn probe(x: Bool) -> result: unit pure {
  let off = False();
  need(a: x, b: off);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Requirement\n",
            "\n  instance: x is False\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires x is False;` to the function, so that each caller establishes it; or guard `need(a: x, b: off)` with `if bnot(x) { ... }`, so that it is reached only where `x is False` holds\n",
        ],
        repaired: &[
            br#"fn need(a: Bool, b: Bool) -> result: unit pure contract {
  requires a == b;
} {
  return unit;
}

fn probe(x: Bool) -> result: unit pure contract {
  requires x is False;
} {
  let off = False();
  need(a: x, b: off);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn need(a: Bool, b: Bool) -> result: unit pure contract {
  requires a == b;
} {
  return unit;
}

fn probe(x: Bool) -> result: unit pure {
  let off = False();
  if bnot(x) {
    need(a: x, b: off);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "source-truth-at-header.wf",
        rejected: truth_goal!("", "fn probe(n: u64) -> result: unit pure {\n  let x = True();\n  let on = True();\n  for (i in 0_u64..n) {\n    need(a: x, b: on);\n    set x = True();\n  }"),
        rule: "REL-6",
        sentences: &[
            "\n  instance: x is True\n",
            "\n  mechanical_fix: add an invariant that gives `x is True` to the enclosing loop, so that each iteration establishes it; or guard `need(a: x, b: on)` with `if x { ... }`, so that it is reached only where `x is True` holds\n",
        ],
        repaired: &[
            truth_goal!("", "fn probe(n: u64) -> result: unit pure {\n  let x = True();\n  let on = True();\n  for (\n    i in 0_u64..n,\n    invariant ready: x is True\n  ) {\n    need(a: x, b: on);\n    set x = True();\n  }"),
            truth_goal!("", "fn probe(n: u64) -> result: unit pure {\n  let x = True();\n  let on = True();\n  for (i in 0_u64..n) {\n    if x {\n      need(a: x, b: on);\n    }\n    set x = True();\n  }"),
        ],
    },
    RepairPair {
        name: "source-truth-from-call.wf",
        rejected: truth_goal!("fn pick() -> result: Bool pure {\n  return True();\n}\n\n", "fn probe() -> result: unit pure {\n  let x = pick();\n  let on = True();\n  need(a: x, b: on);"),
        rule: "REL-6",
        sentences: &[
            "\n  instance: x is True\n",
            "\n  mechanical_fix: add an `ensures` to `pick` that gives what `x is True` needs of its result; or guard `need(a: x, b: on)` with `if x { ... }`, so that it is reached only where `x is True` holds\n",
        ],
        repaired: &[
            truth_goal!("fn pick() -> result: Bool pure contract {\n  ensures result is True;\n} {\n  return True();\n}\n\n", "fn probe() -> result: unit pure {\n  let x = pick();\n  let on = True();\n  need(a: x, b: on);"),
            truth_goal!("fn pick() -> result: Bool pure {\n  return True();\n}\n\n", "fn probe() -> result: unit pure {\n  let x = pick();\n  let on = True();\n  if x {\n    need(a: x, b: on);\n  }"),
        ],
    },
    RepairPair {
        name: "source-variant-unproved.wf",
        rejected: br#"enum Color {
  Red();
  Green();
}

fn need(a: Color, b: Color) -> result: unit pure contract {
  requires a == b;
} {
  return unit;
}

fn probe(x: Color) -> result: unit pure {
  let red = Color::Red();
  need(a: x, b: red);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Requirement\n",
            "\n  instance: x is Red\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires x is Red;` to the function, so that each caller establishes it; or move `need(a: x, b: red)` into the arms of a `match` where `x is Red` holds, so that it is reached only there\n",
        ],
        repaired: &[
            br#"enum Color {
  Red();
  Green();
}

fn need(a: Color, b: Color) -> result: unit pure contract {
  requires a == b;
} {
  return unit;
}

fn probe(x: Color) -> result: unit pure contract {
  requires x is Red;
} {
  let red = Color::Red();
  need(a: x, b: red);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"enum Color {
  Red();
  Green();
}

fn need(a: Color, b: Color) -> result: unit pure contract {
  requires a == b;
} {
  return unit;
}

fn probe(x: Color) -> result: unit pure {
  let red = Color::Red();
  match x {
    Red() => {
      need(a: x, b: red);
    }
    Green() => {
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // A postcondition's subscript is owed at each exit that selects the clause:
        // a requirement bounds it at all of them, and a test bounds it at the
        // returns it encloses, which here are all the clause selects.
        name: "postcondition-subscript-unproved.wf",
        rejected: br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: Option<u64> reads(rows) contract {
  ensures when Some(value: v): v <= rows^[i].len;
} {
  if rows^[0_u64].len > 0_u64 {
    return None<u64>();
  }
  return Some<u64>(value: 0_u64);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Postcondition\n",
            "\n  instance: i < rows^.len\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires i < rows^.len;` to the function, so that each caller establishes it; or establish `i < rows^.len` before `return Some<u64>(value: 0_u64);` and before every other exit that this postcondition covers\n",
        ],
        repaired: &[
            br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: Option<u64> reads(rows) contract {
  requires i < rows^.len;
  ensures when Some(value: v): v <= rows^[i].len;
} {
  if rows^[0_u64].len > 0_u64 {
    return None<u64>();
  }
  return Some<u64>(value: 0_u64);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: Option<u64> reads(rows) contract {
  ensures when Some(value: v): v <= rows^[i].len;
} {
  if rows^[0_u64].len > 0_u64 {
    return None<u64>();
  }
  if i < rows^.len {
    return Some<u64>(value: 0_u64);
  }
  return None<u64>();
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // A test of the length after the append is no evidence for the length at
        // entry, which the clause reads: a requirement bounds that one, or a test
        // made before the append.
        name: "postcondition-entry-subscript-unproved.wf",
        rejected: br#"fn grow_claim(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: u64 writes(rows.len), writes(rows.next) contract {
  requires rows^.len < rows^.cap;
  ensures r <= entry(rows)^[i].len;
} {
  let fresh = slots_new::<u8, 8>();
  place_back(window: rows, value: move fresh);
  if i < rows^.len {
    return 0_u64;
  }
  loop {
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Postcondition\n",
            "\n  instance: i < entry(rows)^.len\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires i < rows^.len;` to the function, so that each caller establishes it; or establish `i < rows^.len` before the body changes a value it reads, on the way to `return 0_u64;` and to every other exit that this postcondition covers: the postcondition reads the values at function entry, and a test after the change reads the later ones\n",
        ],
        repaired: &[
            br#"fn grow_claim(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: u64 writes(rows.len), writes(rows.next) contract {
  requires i < rows^.len;
  requires rows^.len < rows^.cap;
  ensures r <= entry(rows)^[i].len;
} {
  let fresh = slots_new::<u8, 8>();
  place_back(window: rows, value: move fresh);
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn grow_claim(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: u64 writes(rows.len), writes(rows.next) contract {
  requires rows^.len < rows^.cap;
  ensures r <= entry(rows)^[i].len;
} {
  if i < rows^.len {
    let fresh = slots_new::<u8, 8>();
    place_back(window: rows, value: move fresh);
    return 0_u64;
  }
  loop {
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // The clause reads `i` at its value at entry [MSR-3], so what the body binds
        // `i` to later neither bounds the subscript nor breaks its bound.
        name: "postcondition-rebound-offset-unproved.wf",
        rejected: br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64, j: u64) -> r: Option<u64> pure contract {
  ensures when Some(value: v): v <= rows^[i].len;
} {
  set i = j;
  if i < 4_u64 {
    return Some<u64>(value: 0_u64);
  }
  return None<u64>();
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Postcondition\n",
            "\n  instance: i < rows^.len\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires i < rows^.len;` to the function, so that each caller establishes it; or establish `i < rows^.len` before the body changes a value it reads, on the way to `return Some<u64>(value: 0_u64);` and to every other exit that this postcondition covers: the postcondition reads the values at function entry, and a test after the change reads the later ones\n",
        ],
        repaired: &[
            br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64, j: u64) -> r: Option<u64> pure contract {
  requires i < rows^.len;
  ensures when Some(value: v): v <= rows^[i].len;
} {
  set i = j;
  if i < 4_u64 {
    return Some<u64>(value: 0_u64);
  }
  return None<u64>();
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn width(rows: &Array<Slots<u8, 8>, 4>, i: u64, j: u64) -> r: Option<u64> reads(rows.len) contract {
  ensures when Some(value: v): v <= rows^[i].len;
} {
  if i < rows^.len {
    set i = j;
    if i < 4_u64 {
      return Some<u64>(value: 0_u64);
    }
  }
  return None<u64>();
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // No test makes a refuted bound true: what fixes the subscript changes.
        name: "postcondition-entry-subscript-refuted.wf",
        rejected: br#"fn grow_claim(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: u64 writes(rows.len), writes(rows.next) contract {
  requires i == rows^.len;
  requires rows^.len < rows^.cap;
  ensures r <= entry(rows)^[i].len;
} {
  let fresh = slots_new::<u8, 8>();
  place_back(window: rows, value: move fresh);
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: Postcondition\n",
            "\n  instance: i < entry(rows)^.len\n",
            "\n  disposition: Refuted\n",
            "\n  mechanical_fix: change what reaches `entry(rows)^[i]`: its operands, arguments or returned value, or the statements and requirements that fix them, so that `i < entry(rows)^.len` holds there, or change the operation or clause that poses it\n",
        ],
        repaired: &[
            br#"fn grow_claim(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: u64 writes(rows.len), writes(rows.next) contract {
  requires i < rows^.len;
  requires rows^.len < rows^.cap;
  ensures r <= entry(rows)^[i].len;
} {
  let fresh = slots_new::<u8, 8>();
  place_back(window: rows, value: move fresh);
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // [REL-4, REL-6] a read whose subscript is itself a read, in a function's
    // own requirement.
    RepairPair {
        name: "source-nested-subscript-in-a-requirement.wf",
        rejected: br#"fn narrow(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {
  requires i < b^.len;
  requires a^[b^[i].len].len <= 3_u64;
} {
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "\n  place: Requirement\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires b^[i].len < a^.len;` to the contract ahead of the requirement that reads `a^[b^[i].len]`, so that each caller establishes it\n",
        ],
        repaired: &[
            br#"fn narrow(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {
  requires i < b^.len;
  requires b^[i].len < a^.len;
  requires a^[b^[i].len].len <= 3_u64;
} {
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // [REL-4, REL-6] the same read in a postcondition, owed at the exit.
    RepairPair {
        name: "source-nested-subscript-in-a-postcondition.wf",
        rejected: br#"fn width(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {
  requires i < b^.len;
  ensures r <= a^[b^[i].len].len;
} {
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "\n  place: Postcondition\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires b^[i].len < a^.len;` to the function, so that each caller establishes it; or establish `b^[i].len < a^.len` before `return 0_u64;` and before every other exit that this postcondition covers\n",
        ],
        repaired: &[
            br#"fn width(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {
  requires i < b^.len;
  requires b^[i].len < a^.len;
  ensures r <= a^[b^[i].len].len;
} {
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn width(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64) -> r: u64 reads(a.len), reads(b) contract {
  requires i < b^.len;
  ensures r <= a^[b^[i].len].len;
} {
  if b^[i].len < a^.len {
    return 0_u64;
  }
  loop {
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
];

/// How many guards the over-ceiling pair writes before its call: each fixes
/// one more value the quotient is compared with, so the `/` row's family
/// [OP-17] has more instances than the ceiling allows [DER-2].
const GUARDS: u64 = 300;

/// The guards of the over-ceiling pair, each returning where the quotient
/// exceeds one more bound.
fn guards() -> String {
    (0..GUARDS)
        .map(|step| {
            format!(
                "  if q > {}_u64 {{\n    return unit;\n  }}\n",
                1000 + GUARDS - step
            )
        })
        .collect()
}

const AT_MOST: &str = "
fn at_most(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}
";

/// A requirement over a quotient the guards compare with 300 constants is
/// over the instances ceiling [DER-2]; moving the division into a function
/// whose `ensures` gives the one relation the requirement reads brings the
/// problem back within it. The program is generated, so the pair is built
/// once and kept for the test binary.
pub(super) fn over_ceiling() -> &'static RepairPair {
    static PAIR: OnceLock<RepairPair> = OnceLock::new();
    PAIR.get_or_init(|| {
        let leak = |text: String| -> &'static [u8] { Box::leak(text.into_boxed_str()).as_bytes() };
        let rejected = format!(
            "fn probe(a: u64, b: u64) -> result: unit pure contract {{\n  requires 1_u64 <= b;\n}} {{\n  let q = a / b;\n{}  at_most(value: q, limit: a);\n  return unit;\n}}\n{AT_MOST}{MAIN}",
            guards()
        );
        let repaired = format!(
            "fn quotient(a: u64, b: u64) -> result: u64 pure contract {{\n  requires 1_u64 <= b;\n  ensures result <= a;\n}} {{\n  let q = a / b;\n  return q;\n}}\n\nfn probe(a: u64, b: u64) -> result: unit pure contract {{\n  requires 1_u64 <= b;\n}} {{\n  let q = quotient(a: a, b: b);\n{}  at_most(value: q, limit: a);\n  return unit;\n}}\n{AT_MOST}{MAIN}",
            guards()
        );
        RepairPair {
            name: "source-over-the-instances-ceiling.wf",
            rejected: leak(rejected),
            rule: "REL-6",
            sentences: &[
                "]: UndischargedRelation\n",
                "\n  place: Requirement\n",
                "\n  instance: q <= a\n",
                "\n  disposition: OverInstances\n",
                "\n  mechanical_fix: move the computation whose values reach `at_most(value: q, limit: a)` into a function of its own whose `ensures` gives only what `q <= a` reads of its result, and call that function in its place, so that fewer facts reach the goal\n",
            ],
            repaired: Box::leak(vec![leak(repaired)].into_boxed_slice()),
        }
    })
}

/// Nine struct declarations, the last of 512 integers, as many as a join
/// bounds of one value [STATE-4].
fn many() -> String {
    let mut text = "struct Manya {\n  left: u64;\n  right: u64;\n}\n\n".to_owned();
    for (below, level) in ('a'..='h').zip('b'..='i') {
        text.push_str(&format!(
            "struct Many{level} {{\n  left: Many{below};\n  right: Many{below};\n}}\n\n"
        ));
    }
    text
}

/// A program whose `Wide` is a struct of 512 integers and `last`, declared in
/// the order `fields` gives, and whose `scaled` is `function` after its name.
fn wide_value(fields: &str, function: &str) -> String {
    format!(
        "{}struct Wide {{\n{fields}}}\n\nfn scaled({function}}}\n{MAIN}",
        many()
    )
}

/// An integer after the first 512 of a joined value has no bound [STATE-4], so the square of one
/// that is at most 7 in each input is open. The repair names it and says why; bound to a binding of
/// its own before the branches join, its product is accepted. The inputs are elements of two
/// arrays, since the checker bounds the product of a value built or written in the branches.
pub(super) fn past_the_bounded_parts() -> &'static RepairPair {
    static PAIR: OnceLock<RepairPair> = OnceLock::new();
    PAIR.get_or_init(|| {
        let leak = |joined: &str, body: &str| -> &'static [u8] {
            let function = format!(
                "flag: Bool, left: &Array<Wide, 2>, right: &Array<Wide, 2>, index: u64) -> result: u64 reads(left), reads(right) contract {{\n  requires index < 2_u64;\n}} {{\n  if left^[index].last > 7_u64 {{\n    return 0_u64;\n  }}\n  if right^[index].last > 7_u64 {{\n    return 0_u64;\n  }}\n  let {joined} = if flag {{\n    give left^[index]{field};\n  }} else {{\n    give right^[index]{field};\n  }}\n{body}",
                field = if joined == "last" { ".last" } else { "" },
            );
            Box::leak(wide_value("  many: Manyi;\n  last: u64;\n", &function).into_boxed_str()).as_bytes()
        };
        RepairPair {
            name: "source-past-the-bounded-parts.wf",
            rejected: leak("value", "  let product = value.last * value.last;\n  return product;\n"),
            rule: "OP-17",
            sentences: &[
                "]: UnprovedObligation\n",
                "\n  obligation: value.last *defined value.last\n",
                "\n  disposition: Unproved\n",
                "\n  mechanical_fix: guard `value.last * value.last` with `if value.last *defined value.last { ... }`, so that it is reached only where `value.last *defined value.last` holds; or bind `value.last` on its own before the branches join, give that binding its value in each branch and use it in place of `value.last` in `value.last * value.last`, since `value.last` comes after the first 512 integers and lengths of the value the branches join and the join gives it no bound\n",
            ],
            repaired: Box::leak(
                vec![
                    leak(
                        "value",
                        "  if value.last *defined value.last {\n    let product = value.last * value.last;\n    return product;\n  }\n  return 0_u64;\n",
                    ),
                    leak("last", "  let product = last * last;\n  return product;\n"),
                ]
                .into_boxed_slice(),
            ),
        }
    })
}

/// [STATE-4, DIAG-1] the same goal on an integer among the first 512, whose
/// bound is too wide for it, is refused with nothing said of the ones after
/// them; and so is a binding given an integer after them once the branches
/// joined, which the repair names.
#[test]
fn only_an_integer_past_the_bounded_parts_is_repaired_by_a_binding() {
    let fix = |fields: &str, body: &str| {
        let function = format!(
            "flag: Bool, given: Wide) -> result: u64 pure {{\n  let value = given;\n{body}"
        );
        let source = wide_value(fields, &function);
        let failure = check(
            &[SourceInput::new("wide-value.wf", source.as_bytes())],
            CompilerLimits::default(),
        )
        .expect_err("the product may overflow");
        assert_eq!(failure.rule_id(), Some("OP-17"), "{failure}");
        failure.to_string()
    };
    let set = |greatest: &str| {
        format!(
            "  if flag {{\n    set value.last = 3_u64;\n  }} else {{\n    set value.last = {greatest};\n  }}\n"
        )
    };
    let within = fix(
        "  last: u64;\n  many: Manyi;\n",
        &format!(
            "{}  let product = value.last * value.last;\n  return product;\n",
            set("10000000000000000000_u64")
        ),
    );
    assert!(
        within.contains("guard `value.last * value.last`"),
        "{within}"
    );
    assert!(
        !within.contains("on its own before the branches join"),
        "{within}"
    );
    let bound = fix(
        "  many: Manyi;\n  last: u64;\n",
        &format!(
            "{}  let taken = value.last;\n  let product = taken * taken;\n  return product;\n",
            set("7_u64")
        ),
    );
    assert!(
        bound.contains("` on its own before the branches join"),
        "{bound}"
    );
}

/// Guarding a goal the state refutes is no repair [DIAG-1]: where the guard's entering state is
/// contradictory, the goal inside it is proved only because of that, and the checker reports it.
#[test]
fn a_guard_around_a_refuted_op17_goal_succeeds_only_in_a_contradictory_state() {
    let uninhabited = br#"fn bump(x: u8) -> r: u8 pure contract {
  requires x < 0_u8;
} {
  if x +defined 1_u8 {
    let y = x + 1_u8;
    return y;
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let (contradictions, decided) =
        decisions(|| contradictory_successes("guarded-refuted-goal.wf", uninhabited));
    let contradictions =
        contradictions.expect("a guard in a contradictory entering state is accepted");
    assert!(
        decided.iter().any(|(function, decision)| function == "bump"
            && *decision == Decision::Decided { accepted: true }),
        "the checker decides `bump`: {decided:?}"
    );
    assert!(
        contradictions
            .iter()
            .any(|found| found.starts_with("a IntegerDomain goal") && found.ends_with("in `bump`")),
        "the operation inside the contradictory state is proved by contradiction: {contradictions:?}"
    );
}

/// Each pair's rejection says what the pair pins, and the checker's own answers accept every
/// repaired source.
#[test]
fn the_checker_decides_each_repaired_source() {
    let mut wrong = Vec::new();
    for pair in SOURCES.iter().chain([past_the_bounded_parts()]) {
        let check = |source: &[u8]| {
            decisions(|| {
                check(
                    &[SourceInput::new(pair.name, source)],
                    CompilerLimits::default(),
                )
            })
        };
        let said = check(pair.rejected)
            .0
            .err()
            .map_or_else(|| "accepted".to_owned(), |failure| failure.to_string());
        for sentence in pair.sentences {
            if !format!("{said}\n").contains(sentence) {
                wrong.push(format!(
                    "{}: `{}` is missing from:\n{said}",
                    pair.name,
                    sentence.trim()
                ));
            }
        }
        for (index, source) in pair.repaired.iter().enumerate() {
            let (verdict, made) = check(source);
            let declared = declared_functions(source);
            let judged = made
                .iter()
                .filter(|(function, _)| declared.contains(function) && function != "main")
                .collect::<Vec<_>>();
            if verdict.is_err()
                || judged.is_empty()
                || judged
                    .iter()
                    .any(|(_, decision)| *decision != Decision::Decided { accepted: true })
            {
                wrong.push(format!(
                    "{}, repair {index}: {verdict:?}; {judged:?}",
                    pair.name
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [REL-6] a counted loop's header invariant that reads the element at the loop's own binder is
/// given its repair whether the base input fails, as over a run that may be empty, or the next one
/// does, as over a run whose length its type gives; and each form it offers is accepted.
#[test]
fn a_header_subscript_at_the_loops_binder_is_repaired_with_a_range_clause() {
    let pair = super::REPAIRS
        .iter()
        .find(|pair| pair.name == "loop-invariant-element-at-the-binder.wf")
        .expect("the pair is pinned");
    let fix = pair.sentences.last().expect("the pair pins its repair");
    // The bound fails where the loop is entered, and, over an array whose
    // first element fits, only after an iteration.
    let first_fits =
        " reads(table) contract {\n  requires rows^[0_u64].len <= 4_u64;\n} {\n  let n";
    for array in [false, true] {
        let check = |source: &[u8]| {
            let mut source = String::from_utf8(source.to_vec()).expect("a source is text");
            if array {
                source = source
                    .replace(
                        "rows: &Slots<Slots<u8, 8>, 8>",
                        "rows: &Array<Slots<u8, 8>, 8>",
                    )
                    .replace(" reads(table) {\n  let n", first_fits);
            }
            decisions(|| {
                check(
                    &[SourceInput::new(pair.name, source.as_bytes())],
                    CompilerLimits::default(),
                )
            })
        };
        let (verdict, made) = check(pair.rejected);
        let failure = verdict.expect_err("the element need not exist at every header");
        assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
        assert!(format!("{failure}\n").contains(fix), "{failure}");
        assert!(
            made.iter()
                .any(|made| *made == ("total".to_owned(), Decision::Decided { accepted: false })),
            "{made:?}"
        );
        for source in pair.repaired {
            let (verdict, _) = check(source);
            assert!(verdict.is_ok(), "{verdict:?}");
        }
    }
}
