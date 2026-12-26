# Which statements end which references

Question: for each statement form that writes, takes or releases contents, and
each way a reference reaches a place, do both checkers refuse a later use of
the reference as REF-2 asks?

Two programs were written for each pair that could be written: one that uses
the reference after the event (`-N`, to be refused) and a near one that uses it
before the event or writes elsewhere (`-P`, to be accepted). Both rule sets
judged each program through `check_under`, on the compiler of main `d044fed1f`.

| Commit with the programs (`tests/tmp-probe/`) | Files | CI run |
|---|---|---|
| `12daf4aad` | 416 | 51744089877 |
| `8a1733b3e` | 201 | 51744987018 |
| `95f785bac` | 73, mostly templates of the second run corrected | 51745970503 |
| `10291da6c` | 442, window operations against the spellings of the window | 51747675362 |
| `1add1a937` | 1, run with and without AddressSanitizer | 51749026649 |

## Results

- **An in-place update's later argument.** One that selects a map entry by a
  key inside the taken target is accepted by both checkers
  (`key-update-copy-by-alias-N`, `key-update-ref-by-alias-N`), the defect of
  #2044. These two programs only hold the function and never call it; #2044 ran
  callers of the same form, which read the taken bytes (runs 51741954455 and
  51742469017).
- **A window that shrinks below a reference spelled through a range.** The
  active checker alone accepts 20 programs: the reference to a slot or range of
  the window goes through a range of `Slots`, a range of that range, a run of
  `Paged` or a range of a segment, the window is named without that range, and
  a user function's row or `split_off` moves its end. The draft's rules refuse
  all 20.
- **The same below `all`.** Both checkers accept 40 programs whose reference
  goes through `all` or a range of it and whose window is named through its
  segment, for each of `take_back`, `remove_at`, `clear`, `split_off` and a user
  function's row.
- With #2035's branch at 72c91dd2d merged, both checkers refuse all 60 by REF-2
  (commit 286456e2d, run 51747674797).
- The second kind reads released memory. `run-box-below-range-after-pop-N`
  takes and releases a `Box` out of the window and then reads its content
  through the old reference. The active checker accepts it, and AddressSanitizer
  reports a heap-use-after-free in it. The compiler of 72c91dd2d refuses it by
  REF-2 (run 51749962886).
- A window operation on a window reached through `all` was refused by EFF-5
  before REF-2 was asked, also where the reference was read before the call. That
  was a fault of the compiler, which refused harmless programs and accepted none:
  it gave the bounds of `all` no identity, so the step differed from itself and
  the callee's `last` and `len` of one window were not told apart. REF-4 fixes
  the bounds when the reference is formed, so one formation is one step. The
  compiler now says so, and the cells of such operations have their cases. Terms
  still spell the run without its formation.
- Two formations of `all` over one `s`, with distinct indices below them
  (`first^[0]` written, `second^[1].value` kept): the active checker refuses the
  later use by REF-2, and the new checker accepts it (run 51871869475). REF-4
  says that no relation names the bounds of `all`, so OWN-7 has nothing by which
  the two range steps are one. The new checker compares `all` as one step
  whatever formation it came from, and so does the Lean model (`segAll` in
  `proof/Whitefoot/Places.lean`). What the rule should say is with the owner in
  #2060, so nothing here decides it. The difference lets the new checker read no
  released memory. No operation changes the bounds of a `Segments`, so its
  segments move only when the `Box` that holds them is replaced. Both checkers
  refuse by REF-2 each use of a reference after its storage was replaced, over
  `Segments<Box<u64>>`:
  - `kept` below the second formation, after the same box, or one at an index
    nothing compares, was replaced through the first;
  - `kept` or the first formation, after the whole `Segments` was replaced by
    `set`, `swap` or a call;
  - the first formation, after the same replacement made between the two.

  The bound of an index below the later formation must then be proved again
  (OP-4). A box replaced through the first formation before the second is formed
  ends the references into that box and leaves the first formation valid.
  Three of these are cases of the table (run 51875262621); the others were
  judged as programs of commit `c8318a268` (run 51875263204).
- A call may shorten a window and still promise a length that covers the slot a
  reference names. The programs of commit `1024c1437` give each pair of
  spellings such a call (run 51876981331). Where the window was named by its
  index alone, both checkers kept the reference. Where it was reached through a
  range, a page, a segment, `all` or a key set, and the reference went the same
  way, the active checker refused the use by REF-2 and the new checker accepted
  it. That was a fault of the active checker, older than this work: it asked for
  the length of the resolved place, while the promise is published over the
  argument as the call writes it, and a range keeps the two spellings apart. It
  now asks over the argument, as the new checker does. The accepted cases of the
  cells `path/*/shrink/X/X` prove the bound after the call.
  The first form of the fix compared the argument with the reference's window
  only where the index was a literal or both came from one evaluation. It now
  also takes an index variable or a field as one index where the reference and
  the argument each read it and nothing wrote it between them.
- Where the index of the window is written after the reference was formed, by a
  statement, by the call itself or by the commit of its result, the active
  checker still refuses the use and the new checker accepts it (programs of
  commit `2a0a3d4a4`, run 51880839067). This is not about ranges: a window named by its index alone gives the same two
  verdicts. The two windows are one or two. If they are one, the promise covers
  the slot, and if they are two, the call left the first as it was. The new
  checker's derivation decides both, and the active one has no family of proofs
  that does. So the use is safe, and no case of the table holds such a program.
  The same two verdicts are given where two ranges are formed with one variable
  endpoint, because the active checker does not compare the endpoints of two
  formations.
- Where the window and the reference are spelled in two ways, such as
  `outer^[0]` and `part^[0]`, or by two formations of one key, both checkers
  refuse the use whatever the callee promises, because nothing says that the
  two name one window. The accepted cases of those cells therefore use the
  reference before the call.
- A whole element replaced beside a reference through `all` (#2035) and a range
  clause that reads an ended reference (#2016) were judged by those works and
  not again here.
- Three `-N` programs were accepted because the expectation was wrong:
  `map-entry-scan-N` writes a key set the entry does not follow,
  `row-range-outside-N` writes a range that excludes the element, and
  `proof-entry-N` names no reference.
- A program refused under another rule than REF-2 is still refused for the same
  event: OWN-1 where the owner is named directly, EFF-5 where the call compares
  the key set, REF-1 where a payload is written as a place.
- Other differences were mistakes in the templates (GRAM, FORM, EFF-1, SET-1,
  LIV-1, OP-5) and say nothing of REF-2.

## The library and the downstream programs

The compilers of main `d044fed1f` and of #2035's 72c91dd2d print the same for
each program below, so #2035 refuses nothing in them that main accepts.

| Program | Commit | What both say | Run |
|---|---|---|---|
| the standard library | `72c91dd2d` | accepted | 51749962886 |
| Firn, `firn/modules.wfg` and its entry | `4ae418e0d` | accepted | 51752642247 |
| Halo, 16 module graphs | `6be1efed8` | 15 accepted; `halo-coroutines/witnesses` refused by FN-9 and MOD-5 | 51749962886 |
| Snowghost, `renderer/modules.wfg` | `906f23487` | accepted | 51749962886 |

The compiler of main `1aa6f7789`, which holds #2035, #2044 and #2016, was then
compared with main `8d1aee757`, which holds none of them, on the same commits of
the three programs and the standard library (run 51868632724): both print the
same for every graph. So none of the three
works refuses a program there that main accepts. Nor does the one identity of a
formation of `all`: with it the compiler prints the same as main `1aa6f7789`
for all of them (run 51871869472). Nor does asking a window's bound over the
argument, compared with the commit before it (run 51877913872). With the
final form of that fix the compiler prints the same as main `3c0734252` for
all of them (run 51880838695).

Two research graphs name directories that do not exist, so neither compiler
judged them: Firn's `hash-map-release` and Snowghost's `incremental/x12`.

## Why the checkers miss

The point where an event is applied and the check of a use are shared:
`compiler/src/semantic/check/references.rs` does both for both rule sets, and the
new checker only answers the separation questions left open. The relation of the
written place to the reference's path is written more than once:
`places/compare.rs` and `check/separations.rs` for the active checker,
`kernel/meeting.rs` for the new one. A fault there can be in one checker only.

| Kind | Defect | Missed by |
|---|---|---|
| the relation of the written place, or of the window, to the reference's path | #2035, the shrinking window above, and the map entries of observation O5904 | both, or the active checker alone |
| the event is applied later than the evaluation order says | #2044 | both |
| a read does not pass the validity check | #2016 | both |

## The table that is kept

`tests/conformance/reference-table.jsonl` names the refused and the accepted
case of each cell, and its head comment defines the lines. It is not the
product of statements and reference paths that was probed here. The defects
found were cells of other pairs: a window named directly beside a reference
through a range, and an operand evaluated after its own statement's take. The
product also repeats itself, because a statement hands each place it changes to
one function for that kind of event, and that function does not see the
statement:

| Relation | Applied by, for both checkers | Decided by |
|---|---|---|
| prefix: a write or a take | `invalidate_references_with_separation` | `places/compare.rs` and `check/separations.rs`; `kernel/meeting.rs` in the new checker |
| window bound: a moved boundary | `invalidate_window_references`, `preserve_window_references` | the same |
| scope root: a scope exit | `invalidate_references_leaving_scope` | the binding alone |

If a statement stops using these functions, or a relation or a kind of event is
added, the whole product must be judged again. No check notices that. A
selector that the draft adds only in its prose is noticed when the new checker
gains its step, not before.

| Cells | Count | Of them no program can be written |
|---|---|---|
| `path`: the spelling of the event against that of the reference | 117 | 0 |
| `step`: each kind of step, with the event above it and the reference below it | 36 | 2 |
| `order`: a construct's own take or write against its later operands | 45 | 12 |
| `event`: each form of event once | 52 | 0 |
| `use`: each form of use once | 39 | 0 |
| all | 289 | 14 |

The 14 are: a write below a frozen object's handle (1, nothing writes one) and
below a measure (1, it is one number); references, range endpoints and key sets in a construction
or a `return` (8, no field and no result is a reference); and the same in the
offsets of an assignment's target (4, they are values). Each cell states its
reason.

The cells the probes had not judged (pairs of `Segments` spellings under a
write, rings, references through a page, interface and formal calls) showed no
further defect. The whole corpus and the whole ledger were judged on main
`1aa6f7789` with these cases (run 51868632724). All 3986 corpus cases had their
verdict. The ledger missed 15 accepted cases, all by OP-5 and none by REF-2:
they tested one window's length for zero under two spellings, and the draft
decides the second test by the first. The second test now asks for more than one
slot, there and in the refused cases of the same form.

## Lean

`proof/Fixtures/ReferenceTable.lean` judges the same cells by the ownership
analysis (`evStep` in `proof/Whitefoot/References.lean`): every pair of
spellings of one element under a write, under a take from the window's end and
under a call that removes or inserts slots, and every form of event and of use
that the model has. Each refusal has an accepted neighbour. The analysis accepts
nothing there that REF-2 refuses.

When the forms were first compared, it accepted more than REF-2 in one event: an
update's later arguments were judged before the take. #2044 added that judgment
(`updateArgumentRejections`), and `proof/Fixtures/MapReferencesTesting.lean`
covers it. Reads in invariants are #2028. The model has no event for:

- the uses in invariants, `use` steps, `apart` steps and range clauses, since
  its events are a body's and not its proofs';
- each prelude function by name. It states an end take as `pop`, and every
  other window or map operation as a call with the paths its row writes;
- `break`, `continue`, `give` and the end of a round. It states them as scope
  exits, assignments and transfers between nodes.
