# What forming a reference loads

Question: can an accepted program reach storage while it forms a reference,
though no effect row names that storage, so that no caller compared it with a
write and no parallel permission saw it (#1844, found in #1841)?

Answer, measured on 2026-12-23 on main 9e58df49b: yes. The cause was the
compiled code, which loaded a pointer that nothing needed. The rules stay as
they are, and the compiler now loads such a pointer only where something reads
or writes through the reference ([Choice and result](#choice-and-result)). The
sections before that one describe the compiler as it was measured.

## Cause

Both specifications say that naming a referent adds no read: the table of
[EFF-2] in the active one, the `borrow_expr` row of [GRAM-13] in the draft. A
compiled reference is an address. Where its path enters a `Box`, the compiler
loads the pointer that the `Box` holds at the formation, whether or not
anything is later read or written through the reference. An access at or below
the reference puts a path below that `Box` in the row, and every write that
replaces the `Box` overlaps that path [OWN-7]. A formation with no such access
leaves the load unnamed. In the loop judgment [PAR-2] the formation adds
nothing to an iteration's footprint in the same way.

The same happens without a `Box`, each time with a row that names nothing of
the storage read:

- the page directory of a `Paged` element and the head of a `Ring` element (the
  `Ring` was read in the compiler, not run);
- the length of a window when a range with written endpoints is formed;
- the count and bounds of a `Segments` when one segment or `.all` is formed;
- the table of a map when `&m^[key]` or `&m^[keys^]` is formed. One entry is
  looked up in the table at the formation.

A page reference is no gap: [REF-4] counts the length it reads. A map entry is
formed only while an atomic statement holds the map, and the lookup still
reads the table, which no row names.

## Programs

All are accepted.

| Program | What ran |
| --- | --- |
| `form_after_write.wf` | Its text built at `-O0` with AddressSanitizer stops with `heap-use-after-free` in `wf_stale`. At the ordinary `-O2` LLVM deletes the load and no run fails. |
| [`unused_reference_handed_out.wf`](../../../tests/programs/unused_reference_handed_out.wf) | The loaded address is an argument of a recursive call, and the load survives `-O2`. With `--sanitize address`, `--par --sanitize address` and `--par --sanitize thread`, 5 of 5 runs stop with `heap-use-after-free` at `-O2`. Without a sanitizer 5 of 5 runs end with 0. |
| `loop_iterations.wf` | The loop is permitted and split. Its chunk loads `cells[other].b` and the pointer below it while another iteration may replace `cells[other]`. No sanitizer run reported it. |
| `form_unnamed_box.wf` | The ledger permits `pair(put, form)`. A later stage kept the two in order (`release/borrow conflict`). `form`, which is `pure`, loads the pointer. |
| `paged_element.wf` | `form`, which is `pure`, loads the page directory. |
| `segment_element.wf` | `form`, which is `pure`, loads the segment count and bounds, for one segment and for `.all`. |
| `range_below_box.wf` | `form`, which is `pure`, loads the `Box` pointer for a range that its callee ignores. |
| `map_entry.wf`, `map_entries.wf` | The row is `reads(key)` or `reads(keys)`; adding `reads(m)` is rejected at [EFF-2] as extra. `form` loads the table of `m`, and for one entry calls the lookup. |

The last four rows were read in the emitted text on 2026-12-23 (runs 51391553008 and
51392185473); each runs and ends with 0.

The runs of `unused_reference_handed_out.wf` in the table used seeds 30 and
31. With the seeds 10 and 11 now in the file, 3 of 3 runs of its test stopped
with `heap-use-after-free` under each sanitizer (run 51396764801).

## Counts for a new read

A temporary report in the checker compared each formation with the row, the
statement pair and the loop it stands in (commit a4586fcea, run 51322373326).
"None" counts formations through a `Box` with no access at or below the
`Box`; "inside" counts those with an access below it only.

| Set | Functions | None: functions / entries | Inside: functions / entries | Pairs none / inside | Loops permitted | Loop reports none / inside |
| --- | --- | --- | --- | --- | --- | --- |
| Cases and programs | 3440 | 1 / 1 | 50 / 53 | 14 / 0 | 265 | 0 / 9 |
| Standard library | 183 | 0 / 0 | 24 / 24 | not judged | not judged | not judged |
| `firn-test` | 3127 | 12 / 23 | 138 / 149 | 0 / 16 | 87 | 0 / 0 |
| `halo-e2e` | 1468 | 0 / 0 | 56 / 63 | 0 / 16 | 114 | 0 / 0 |
| `snowghost` | 3873 | 0 / 0 | 184 / 237 | 1 / 12 | 523 | 0 / 90 |

The one function under "none" in the cases forms its reference below an atomic
statement's binder, whose object the row already names. The 12 of `firn-test`
printed the same unnamed kind of root; that they are the same case is a guess.
Loop reports count formations, not loops.

## Trial: no load where nothing uses the address

At commit ec814c1f6 the compiler left out each address load whose address no
load, store or other operation uses, following addresses through block
parameters, calls and split loops, and following a range reference's length
apart from its address.

- On `unused_reference_handed_out.wf`, tried at the earlier commit 59a6383b4 (run
  51334541405), all seven ways of building it, five with a sanitizer, ran 5 of
  5 times without a report.
- The loop's chunk, `form` and the `Paged` `form` load nothing (runs
  51337344035 and 51340767767).
- No reference parameter whose address the code uses lacks an entry in the row:
  0 of 3919 in the cases and programs, 5815 in `firn-test`, 2547 in
  `halo-e2e` and 3804 in `snowghost` (run 51337344035). So each load that
  stays is one that callers compared.
- It left out 166 of 4739, 30 of 7492, 1 of 6248 and 2 of 8561 such loads.
- Run 51337344035: 4366 compiler tests passed and one failed,
  `a_narrow_range_read_can_share_an_owner_with_a_back_append`, which asserts
  that a range formation loads the window's length "currently". 227 of 230
  corpus tests passed; the other three stop a program on purpose and ran out of
  time in a workflow that did not decline core dumps. They passed on the
  project's fast check (run 51341728892).

No generated program was timed.

The trial treated map entry lookups as uses. No program in these sets forms
an entry that nothing uses, so the counts say nothing about that form.

## Approaches compared

- Leave the rules and load only for a use. No program changes its verdict.
- Count a read of each `Box` on the path, needing no entry where the row names
  something inside it. An entry inside suffices for exactly that `Box`: a write
  that replaces it is a prefix of its path and so of the entry's. It does not
  suffice for a deeper `Box`, or for `v[k].b` when the entry came from
  `v[j].b.inner`, whose written row path stops at `v`. The `Paged`, `Ring` and
  length loads need rules of their own.
- The same with an entry always required: the "inside" column.
- End references under a parameter that the row does not name once another
  reference parameter is written. Not counted. It leaves the loop and the
  statement pair as they are, and contradicts the rule that places of
  different roots do not overlap [OWN-7].

## Choice and result

The first approach was chosen: no program changes its verdict and both
specifications stay as they are. The other three change the rules, and either
need further rules for the loads without a `Box`, make many existing functions
write more effects, or leave the loop and the statement pair open.

The compiler now removes every formation nothing reads or writes through: below
a `Box`, of a `Paged` or `Ring` element, of a segment, `.all` or a page, of a
range, and of a map's entry or entries. A call passes a pointer to no storage
for a parameter its callee's row does not name, and a split loop does so for a
capture its chunk does not use. Such a parameter carries no `dereferenceable`
attribute. A used range takes its length from its endpoints and no longer loads
the length of its window. A build with debug assertions stops with an internal
error if a body uses a reference parameter its row does not name.

The four unused forms in the table's last rows, the `Ring` element, the split
loop and the used range each have a test on the emitted text in
`compiler/src/backend/tests/unused_references.rs`. Each failed before the change
(run 51396766015) and passed with it (run 51396771347). The test of
`unused_reference_handed_out.wf`, 3 of 3 runs under each sanitizer, reported
nothing with it (run 51396765128). No generated program was timed.
