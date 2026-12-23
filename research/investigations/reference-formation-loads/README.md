# What forming a reference through a Box loads

Question: can an accepted program reach storage through a reference parameter
that its effect row does not name, so that no caller compared it with a write
through another reference parameter (#1841)?

Measured on 2026-12-23 with the compiler of main 7c803c1f1:

| Program | Verdict | What ran |
| --- | --- | --- |
| `form_after_write.wf` | accepted | Its LLVM text loads a pointer from the `Inner` that the assignment released. Built from that text at `-O0` with AddressSanitizer it stops with `heap-use-after-free` in `wf_stale`. At `-O2` the load, whose result nothing uses, is deleted, and the program ends with 0. |
| `form_before_write.wf` | accepted | The row is `reads(r.a), writes(p)` and the caller passes `&h.b` as `p`. The reference into `r^.b` is formed before the write that releases its target and used after it. The unoptimized build stops with `heap-use-after-free` in `wf_stale`; the default build ends with 0. |
| `form_unnamed_box.wf` | accepted | The parallel ledger permits `pair(put, form)`, though `form` loads the pointer that `put` replaces. A later stage of the compiler kept the two in order in this program (`release/borrow conflict`). |
| `narrow_read.wf` | accepted | It reads `r^.a` after a write through `p`, which the caller pointed at `w.b`, and ends with 0. |
| `actual_require.wf` | accepted | The supplied function's requirement reads a place that the formal does not name. It ends with 0. |

The spelling with `reads(r.b)` added to `form_after_write.wf` is rejected at
[EFF-2]: the rules count no read for the formation, so the entry is extra. So
is `reads(r.b)` added to `form_before_write.wf`.

A reference into a window is not open to this: with `requires r^.w.len > 0_u64`,
a reference `&r^.w[0_u64]` and a `clear` of `p`, the call with `p: &h.w, r: &h`
is rejected at [EFF-5], because the requirement's read of the length is compared.

The workflow that ran them is `.github/workflows/tmp-1841.yml` at commit
4dd7f705e (runs 51318186355, 51319068957 and 51319928784), and at commit
b075e0b86 for `form_before_write.wf` and the window (run 51321673836).

## Cause

The active specification (the table of [EFF-2], "Forming a reference to a path
or range") and the draft (the `borrow_expr` row of [GRAM-13]) say that naming
the referent adds no read. Where the place's path goes through a `Box`, the
compiled code loads the pointer that the `Box` holds when the reference is
formed. That load is in no effect row, so neither the comparison of a call's
arguments [EFF-5] nor the parallel permission [PAR-1] sees it. Forming a page
reference already contributes a read [REF-4], which is the precedent.

## Proposed change

This is a proposal. Nothing of it is implemented or run.

Forming a reference reads each `Box` whose referent its place's path enters.
An entry at or above the Box's place covers that read. An entry at or below
the Box's referent covers it too, since a call that compares such a path
holds the Box apart as well: a write of the Box or of anything above it
overlaps every path below it. A function that forms a reference and passes it
to a callee that reads or writes below it therefore needs no new entry. A
function whose row names nothing through the Box needs one, such as
`reads(r.b)` in `form_after_write.wf` and `form_before_write.wf`; their calls
are then rejected at [EFF-5].

In the compiler the formation is judged in
`compiler/src/semantic/check/references.rs` (`check_place_borrow_through` and
the segment borrow), which already adds a page's length read. The read has to
reach both the row's effects and the statement's accesses, which the parallel
permission reads. The suggested row should leave out a read that another entry
covers.

Alternatives considered:

- Count the read always, also where the row names a path through the Box. The
  rule is one sentence shorter, but most functions that pass a Box's content
  to a writer would need one more entry, for no gain in safety.
- End every reference under a parameter that the row does not name, once
  another reference parameter is written. It rejects `form_after_write.wf`
  with no change of rows, but leaves the parallel permission as it is, rejects
  safe programs that only pass the reference on, and contradicts the draft's
  rule that places of different roots do not overlap [OWN-7].

Not counted yet: how many programs of the standard library, the cases and the
downstream projects would need a new entry.
