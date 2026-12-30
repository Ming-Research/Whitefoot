# Proof receipts for every function

## Question

A whole-program check analyzes each function's entailment (phase B) and
keeps a proof receipt of an accepted analysis under a key built from its
inputs [MOD-8]; a later check with the same key takes the receipt instead of
analyzing again. On 2026-12-02 a measurement of Firn's `firn-test` rebuild
after a one-line change (the study of item #651, with the compiler Firn pins,
`63b7cbb03820`) found phase B at 9.50 s with `--par` and 4.81 s without, and
named three causes:

1. 508 functions build no key: the key text names a `CapturedPlaceId`, which
   has no stable spelling, so `StableText::push` gives up
   (`compiler/src/semantic/check/receipts.rs`).
2. A `--par` build takes no receipt at all (`receipts_for` in
   `compiler/src/driver.rs`): the overlap lowering reads the permission
   table, and a receipt does not retain the analysis results the permission
   judgment reads.
3. With an absolute graph path, 6 analyses of `pkg::server` miss their
   receipts: some key varies with the path's spelling.

This investigation asks whether spelling captured places by their structure,
retaining the permission judgment's evidence in the receipt and reading
receipts in a `--par` build bring Firn's phase B after a one-line change to
about 0.75 s in both modes, with the same LLVM text and program, and what
the third cause is.

## Arms and measure

- Base: `whitefootc` at the pin `63b7cbb03820`. Main's compiler refused
  Firn-wf `a4963ed` on 2026-12-03 (MOD-4,
  `research/investigations/object-judgment-repeats/README.md`); if it still
  does, the comparison is the pin against the pin with this work's change
  applied, which is the build Firn uses.
- Changed: the pin with the diff of this work's `compiler/src` from its merge
  base applied.
- Main pair: the work's merge base against its head, on the repository's own
  `apps/firn`, after `if idle != 0_u64 {` in `apps/firn/server/server.wf` is
  written `if 0_u64 != idle {`. It checks byte identity and reuse on main; its
  times are reported, not judged.
- Workload: Firn-wf `a4963ed`, Firn's `firn-test` build, `--graph
  firn/modules.wfg --entry firn --cache <dir> -o <out>` from Firn's root,
  with `--par --par-call-grain off` and without. Each arm builds once from
  nothing into its own cache per mode. Each round copies that cache, applies
  req-a (`firn/server/promoted.wf`: `if held_bytes > 1073741824_u64 {`
  becomes `if 1073741824_u64 < held_bytes {`) and rebuilds. Three rounds
  alternate the arms' order.
- Host and timing: the self-hosted 14900K runner, every compiler process on
  CPU 2, processor seconds of the compiler and the clang and linker it waits
  for, read with `getrusage(RUSAGE_CHILDREN)`.
- Counts and phase B: each arm again with a measurement-only patch, applied
  in the temporary workflow and never merged, that prints, when asked, one
  line per analysis the check could take from a receipt (key-less with the
  word it could not spell, hit or miss) and the seconds of each analysis
  inventory. Phase B is the sum over the inventories the check may take
  receipts for (the concrete inventories; the symbolic validation of generic
  templates is not phase B).
- Output: the two arms' rebuilds after req-a. Their `--emit-llvm` texts are
  compared with `cmp`; their programs are compared byte by byte against a
  control, the base arm's two rounds, which differ in the embedded runtime
  source path and the build-id (#648). The changed arm's compared rebuild
  must show reused analyses: a cold build reads no receipt.
- Path: one arm's cache filled by a build with a relative graph path, then a
  build of the same tree with an absolute graph path, then a build of a copy
  of the tree in another directory with an absolute path. The patch writes
  every key text when asked, so a key that misses can be compared with the
  key the earlier build recorded.

## Predictions and criterion

Written before the first run.

- Base, after req-a: about 508 key-less analyses; phase B about 9.5 s with
  `--par` and about 4.8 s without.
- Changed, after req-a: no key-less analysis; phase B about 0.75 s in both
  modes (key building about 0.5 s, reading receipts 0.1 s, the edited
  function's analysis and the rest 0.15 s; an estimate, not a measurement).
- The rebuild's processor seconds fall by about 8.75 s with `--par` and
  about 4 s without.
- Receipts grow by the permission evidence and shrink by keeping each
  receipt's item spellings once; no figure is predicted for the net size.
- A cold build costs about the same: the change adds the key building of the
  508 functions and the receipt encoding, both small against the analyses.
- Rejected if: after the change phase B with `--par` exceeds 2.0 s in any
  round, or the changed arm's rebuild gives LLVM text different from the
  base arm's.

On 2026-12-04, after one complete run, the owner decided that this work
takes no timing measurement and runs no further measuring workflow. The
predictions and the criterion above were therefore not judged, and every
figure below is a reference from that one run, not a condition the change
was accepted on. What the change is accepted on is the compiler's own
tests, which read from the cache which analyses a check took from receipts
and which it ran afresh.

## Results

### What was compared

Firn-wf `a4963ed` left Firn's history when Firn was rewritten on
2026-12-04 (`git checkout` refused it in run 47293287282). Its rewritten
counterpart `456618ab5266` holds the same `firn/` tree (`03abcd8963ed`) and
the same Halo `lib/` tree (`f5a8a1e964ce`), read from GitHub's tree objects,
so the runs build that commit. Main's compiler still refuses it with MOD-4
(`InvalidAliasTarget`), so the pair is the pin `63b7cbb03820` against the pin
with this work's `compiler/src` diff from its merge base applied. The pin
predates the page-extent capture, so the port drops the two receipt arms
that name it (the workflow's `port.py`); nothing else needed changing.

Two runs stopped while fetching Firn, before any build: 47293287282 (exit
128 from git) and 47294502785 (`unable to read tree (a4963ed…)` in each of
three attempts). One run completed, 47295542009 on 2026-12-04, at head
`60b43d151`, whose `compiler/src` is this branch's except for a test file;
its compiler ran on the self-hosted i9-14900K. Its numbers below are read
from the run's notices. Two later runs, 47302079051 and 47303766198, were
cancelled before they reported.

In that run main's compiler (the merge base `3aae02861`) still refused
`456618ab5266` with MOD-4 (`InvalidAliasTarget`, `alias OrderedNode =
std::collections::ordered_map::OrderedNode;`).

### Key coverage and phase B

The counted rebuild after the one-line change, one per arm and mode, read
by the measurement-only patch: analyses with no key, analyses taken from a
receipt (hit) and run afresh with a key (miss), and phase B, the seconds of
the analysis inventories. With `--par` the base compiler gives the analyses
no cache, so most of its phase B lies in inventories that read no receipt
(the second figure in parentheses).

| Program, mode | Arm | No key | Hit | Miss | Phase B, s |
|---|---|---|---|---|---|
| Firn `456618ab5266`, `--par` | pin | 11 | 494 | 1 | 19.82 (19.14 without receipts) |
| | pin with the change | 0 | 3,487 | 1 | 1.18 |
| Firn `456618ab5266`, without `--par` | pin | 519 | 2,963 | 6 | 5.18 |
| | pin with the change | 0 | 3,487 | 1 | 1.11 |
| `apps/firn`, `--par` | merge base | 1 | 197 | 1 | 1.95 (1.92 without receipts) |
| | branch | 0 | 1,010 | 1 | 0.20 |
| `apps/firn`, without `--par` | merge base | 157 | 852 | 2 | 1.39 |
| | branch | 0 | 1,010 | 1 | 0.20 |

The symbolic validation of generic templates, not phase B, took 1.1 to
3.8 s in each Firn rebuild and 0.08 s in each `apps/firn` rebuild.

Whole rebuilds after the one-line change, processor seconds of the
compiler with clang and the linker, one build per arm in each of three
rounds:

| Program, mode | Arm | Round 1 | Round 2 | Round 3 |
|---|---|---|---|---|
| Firn, `--par` | pin | 82.31 | 96.43 | 124.70 |
| | pin with the change | 78.55 | 74.30 | 108.32 |
| Firn, without `--par` | pin | 58.29 | 58.28 | 58.25 |
| | pin with the change | 54.47 | 54.57 | 54.31 |
| `apps/firn`, `--par` | merge base | 9.91 | 9.94 | 9.92 |
| | branch | 8.14 | 8.12 | 8.13 |
| `apps/firn`, without `--par` | merge base | 6.66 | 6.68 | 6.66 |
| | branch | 5.46 | 5.47 | 5.48 |

### Output

The `--emit-llvm` texts of the two arms' counted rebuilds were equal in all
four pairs: 39,572,725 bytes (Firn, `--par`), 25,700,738 (Firn), 6,253,801
(`apps/firn`, `--par`) and 3,828,406 (`apps/firn`). The changed arm of each
pair had taken every analysis but one from a receipt (the table above).

The linked programs of the two arms differed in 23 to 26 bytes in every
round (26 for Firn with `--par`, 25 without, 24 and 23 for `apps/firn`),
while the control, the base arm's programs of rounds 1 and 2, differed in
none. The control shared the base arm's compiler and cache directory, which
the two arms do not, so it does not stand for the difference between arms;
the runs meant to build a fitting control were cancelled, and the cause is
not found. Guess: the build-id or another field the link derives from the
compiler's identity or the cache path.

### Receipt size and the build from nothing

The cache after the build from nothing:

| Program, mode | Arm | Receipts | Receipt bytes | Mean per receipt | Whole cache, bytes |
|---|---|---|---|---|---|
| Firn, `--par` | pin | 2,519 | 79,023,884 | 31.4 KB | 142,510,408 |
| | pin with the change | 3,418 | 152,400,677 | 44.6 KB | 215,887,201 |
| Firn, without `--par` | pin | 2,905 | 97,284,607 | 33.5 KB | 142,885,962 |
| | pin with the change | 3,418 | 152,400,677 | 44.6 KB | 198,002,032 |
| `apps/firn`, `--par` | merge base | 621 | 10,053,962 | 16.2 KB | 22,344,159 |
| | branch | 946 | 24,456,368 | 25.9 KB | 36,746,565 |
| `apps/firn`, without `--par` | merge base | 789 | 13,319,771 | 16.9 KB | 22,398,022 |
| | branch | 946 | 24,456,368 | 25.9 KB | 33,534,619 |

With the change the receipts are the same with `--par` and without, as the
analysis does not depend on the overlap mode. They are more, since the
functions that had no key now record one, and larger on average; how much
of the growth is the permission evidence and how much the functions that
newly record was not measured.

The build from nothing, processor seconds, one build each: Firn with
`--par` 103.98 (pin) and 110.66 (with the change), without `--par` 81.12
and 78.92; `apps/firn` with `--par` 14.78 (merge base) and 13.24 (branch),
without 11.60 and 10.61.

### Keys and the graph path's spelling

The cause #651 left open was found by the corpus-wide test of this work
(`compiler/tests/receipt_coverage/`) before any path build on Firn: on its
first run nine module-form cases each analyzed one or two functions afresh
in the check under other paths, all with a key. A diagnostic copy of the
test (runs 47294504954 and 47294837503, not merged) printed, for each such
analysis, the key both checks built and whether the first check recorded a
receipt for it: both checks built the same key, and the first had recorded
none. The receipt names each node it keeps by the item the node lies in,
and it spelled that item as the key does, giving a public function's
interface declaration and its definition one spelling, so that a key reads
the same whichever of the two a check resolved a use to. The check of the
module that declares the function holds both records, so that spelling
named two items, the receipt could not name the definition's nodes, and no
receipt was written; the diagnostic showed it for
`vec::grow_vector_swap_remove`'s bounds evidence (item 8, the definition,
beside item 3, the interface declaration). Every check that reached such a
function's analysis ran it afresh, whatever the path: the path only decided
whether a check reached it, since a check under the same spelling reused the
module's verdict and analyzed nothing. The receipt now names a node's item
by the item's own key, record included, and the key keeps its spelling
(`fc71a3656`). The driver test
`a_public_function_is_recorded_beside_its_interface_declaration` is the
minimal witness: on the code before the fix (`c1294b1f9`, run 47296280984)
the check after an added private function analyzed two functions afresh
where one is new, and after it one.

The run's path step built Firn three times into one cache with the pin
and with the change: with a relative graph path, with an absolute one, and
from a copy of the tree in another directory. The second and third builds
reused the program's verdicts and analyzed nothing, so on Firn this step
could not show whether a key depends on the path; the corpus-wide test
checks that with only the receipts kept.

### What turns the tests red

Each temporary commit below changed one thing on the branch at
`2c0a61226` and was not merged.

| Commit | What it changed | Run | What failed |
|---|---|---|---|
| `aaf4626a7` | receipts encode no bounds evidence | 47287359622 | `an_overlap_lowering_takes_its_permission_evidence_from_receipts`: the warm compile of `affine-index-map` emits another module |
| `88536a7a0` | receipts record no proved separation | 47287377114 | the same test: the warm compile of `separated-calls` emits another module |
| `3eec9d6e1` | every key carries the display path | 47287381661 | `every_accepted_analysis_is_taken_from_its_receipt_under_other_paths`: all 1,571 accepted cases analyze afresh under other paths |
| `4a29d10b4` | `CapturedPlaceId` and `FormalOffsetId` have no spelling again, as before this work | 47287363303 | `captured_places_are_numbered_by_first_appearance`, `a_projected_offset_analysis_is_keyed_by_its_place`, and the corpus test, where 48 cases analyze afresh with no key |

Before the change itself: the projected-offset test and the page-extent
spelling test failed on the code before the spelling change (`9d0da03e5`,
run 47287367675: one analysis with no key, and `PageExtent(88)` where the
node is meant); the overlap test failed on the code before the evidence was
kept (`16e805ae4`, run 47286368806: with `--par` the compile read no
receipt and analyzed nothing afresh through the cache).

The test that stands for the Firn measurement in the acceptance,
`a_one_line_edit_of_firn_reanalyzes_one_function`, builds the repository's
`apps/firn` with the overlap lowering: once through no cache, then through
one cache from nothing, after the one-line change above, with the change
undone and with nothing changed. It counts the analyses taken from receipts
and run afresh, and compares the texts of the cached builds with the
uncached one. On the compiler before the change (`compiler/src` of
`9d0da03e5` with the test, `91e17433541f`, run 47423396247) the build from
nothing had 137 analyses with no key; on the branch (`64d669f93`, run
47425420431) it passes: one analysis afresh after the change, none with the
change undone, the same text as the uncached build.

## Limitations

- One complete run, one build per arm in each round; no spread is known.
  The Firn rebuilds with `--par` vary by up to 42 s between rounds of one
  arm, so their totals compare nothing.
- Firn ran on the pin with the change ported, not on this work's compiler;
  the port drops the page-extent capture, which the pin does not have.
- Phase B is the patch's sum of inventory seconds on one processor; the
  patch's own printing is inside it.
- The program bytes that differ between arms are not explained (Output).

## The temporary workflow

`.github/workflows/tmp-receipt-coverage.yml` ran on the 14900K for a pushed
head whose commit message held `[measure]`. It applied the
measurement-only patch and its helper scripts inline, so nothing else of it
was kept, and it was removed from the branch on the owner's decision of
2026-12-04; its last form is in the branch's history at `11745fed3`.
