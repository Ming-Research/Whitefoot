# One shared object per atomic statement: what the stopped branch holds

This record belongs to item 477 (block C10 of [the skeleton](SKELETON.md)). Its
sections up to "The rebound binding" hold what was measured on 2026-12-05, on
main at a8a50977f, about the branch `one-object-core` (the stopped pull
request 523, head fd2a01fe1) and about the front end it has to enter, before
any of that code reached main. The sections from "Part 1 on main" on hold what
item 477 brought to main and what its runs under the draft's rules found. Its
readers are the works that bring the rest of that code to main, items 458 and
465, and item 487, which re-judges the shared-state cases. The design of the
branch itself is in
[the shared-state record](../shared-state/DESIGN.md#one-object-per-statement).

## The branch against main

- The merge base is 94f1eb6f8, and main has 1250 commits since
  (`git rev-list --count 94f1eb6f8..a8a50977f`).
- The branch changes 344 files, +6677 and −7163 lines
  (`git diff --stat 94f1eb6f8 origin/one-object-core`); 98 of them are under
  `compiler/src` (+3780, −4630) and 185 are conformance case sources (22
  added, 57 deleted, 103 modified, 3 renamed).
- A trial merge into main, made without a worktree
  (`git merge-tree --write-tree a8a50977f origin/one-object-core`), reports 19
  conflicts. Six files have content conflicts, nine hunks in all:
  `apps/firn/server/server.wf`, `compiler/src/backend/concurrent_map_test.c`,
  `compiler/src/driver/diagnostic.rs`, `compiler/src/driver/pinned_repairs.rs`,
  `compiler/src/driver/pinned_repairs/shared_maps.rs` and
  `compiler/src/semantic/check/control/atomic.rs`. The other 13 are design
  tree files the branch edits under `design/compiler/` and `design/language/`,
  which main has since moved under `design/decisions/`.
- The files that carry the statement itself are the same on main as at the
  merge base (`git diff --numstat 94f1eb6f8 a8a50977f -- <file>` prints
  nothing, or one line changed in `check/control/atomic.rs`):
  `compiler/src/lowering/builder/atomic.rs`, `lowering/builder/targets.rs`,
  `semantic/check/control/atomic.rs`, `backend/emitter/shared.rs`,
  `backend/keyed_table.c` and `backend/completion/bridge.c`. So the branch's
  changes to them still apply as text. Whether the merged tree builds was not
  tried.

## The branch replaces, it does not add

The branch amends the active specification (its commit 99bd7b880) and removes
the forms the amendment retires in the same files that gain the new ones:

| Commit | Area | Added | Removed |
| --- | --- | --- | --- |
| 874c80fbd | `compiler/src/semantic`, tests apart | 287 | 1551 |
| 874c80fbd | `compiler/src/lowering`, tests apart | 877 | 646 |
| 874c80fbd | the runtime's C sources | 88 | 20 |
| 0fd79df49 | the runtime's C sources | 185 | 615 |

(`git show --numstat` of each commit.) Commit 874c80fbd adds the one-object
statement to the runtime while its support for several objects is still
there, and 0fd79df49 removes that support afterwards. The runtime of the
commits between them therefore serves both statements, as the skeleton's
runtime section requires of main before the switch. That those commits passed
the branch's checks is inferred from the branch's history, not rerun.

## What the amendment narrows and what it extends

Read from the branch's change to `spec/kernel-spec.md`
(`git diff 94f1eb6f8 origin/one-object-core -- spec/kernel-spec.md`):

| Kind | Change | Rules there |
| --- | --- | --- |
| narrows | an `atomic_stmt` has one target, a handle place alone; entry and key-set targets leave | GRAM-4, SHARE-2 |
| narrows | `shared_map_new` leaves | SHARE-1, PRE-1 |
| narrows | each affine type invariant is unproved at every edge leaving a block in which some `set` rebinds the binding | TYPE-11, RANGE-3 |
| extends | a `ConcurrentHashMap<V>` is an ordinary affine value made by `map_new`, so it may be a field, a local or an element | TYPE-9, SHARE-1, PRE-1 |
| extends | `t[k]` and `&t[ks]` select entries on any map place | OP-4, SHARE-1 |
| extends | a guard or block reads a watch's cancellation flag without holding its state | PRE-2, SHARE-2, SHARE-3, PAR-1, PAR-2 |
| lowering | the state's lock units: one for each map reached through struct fields, one for the rest, taken in field order | SHARE-3 |

The grammar change is the first row only, and it removes alternatives, so
today's parser reads every program of the amended language.

Two facts follow for the plan of block C10:

- The extending rows are refused today while the tree is formed: the
  placement of a map is checked in `compiler/src/semantic/check/types.rs`
  (the rejection `SemanticRule::Type9`), in structural checking. The skeleton
  gives the new checker the tree after structural checking, so a program with
  a map as a field does not reach it unless structural checking itself is
  told which rules to form the tree by.
- The lowering row is new code for source the active specification refuses,
  while the skeleton holds that the switch changes verdicts and not lowering.
  It has to be on main before the switch and reachable only under the
  draft's rules.

## The rebound binding

The branch's two witnesses use one target each, so today's compiler reads
them. Both were run on main at a8a50977f through the conformance adapter, each
beside a twin with the same source that expects acceptance, on the scratch
commit 4d39007ca (parent a8a50977f, not merged), in the fast workflow's run
47573414914:

| Case | Expectation | Result |
| --- | --- | --- |
| `type11-neg-atomic-rebound-binder` | reject TYPE-11 | failed: reached Accept |
| its twin | accept | passed |
| `type11-neg-range-atomic-rebound-binder` | reject TYPE-11 | passed |
| its twin | accept | failed: rejected TYPE-11, `UndischargedRangeFact` at the statement |

So main still accepts the affine form: a block that makes the state's `low`
equal its `high`, rebinds its binding to a local value and puts that value in
order. The range form is refused, because the range walk judges the invariant
over the value the binding has at the block's entry.

The active TYPE-11 owes the invariant at a leaving edge "over its binding's
referent", which after the rebinding is the local value, so the acceptance
follows the active rule's text. The branch's commit a4cdb05b4 changes that
text and the entailment walk
(`compiler/src/semantic/entailment/flow/{walk,judge,postconditions}.rs`), and
records the three rules it weighed in its copy of
`research/investigations/shared-state/DESIGN.md` ("A rebound binding at a
leaving edge"). Main's walk has none of it: `judge_atomic_exit` in
`flow/walk.rs` judges each invariant with no regard to a rebinding.

## Part 1 on main

The owner split the work in four (question `c10-parts`, option 1): part 1, item
477, puts the draft's shared-state rules in the front end; part 2 brings the
lock units within one object to lowering, the emitter and the runtime; part 3
lets a guard or block read a cancellation flag, by another form than the
branch's ([part 3 on main](#part-3-on-main)); part 4 removes the
statement of several objects after the switch. Part 1 adds a rule set to the
front end, `RuleSet` in `compiler/src/spec.rs`. The active rules are the
acceptance path, the command line's and the build caches' rules; the draft's
are reached only by the compiler's tests and the conformance adapter's ledger
test, and no check under them reads or writes a cache. Under the draft's
rules:

- an atomic statement names one target, a handle place alone, and since part 3
  any targets on cancellation states beside it: another second target, an entry target and a key-set target are each refused citing SHARE-2
  in structural checking (`compiler/src/semantic/check/control/atomic.rs`);
- a `ConcurrentHashMap<V>` is placed as any affine value [TYPE-9], made by
  `map_new`, which the draft's prelude has where the active one has
  `shared_map_new`, and `t[k]` and `&t[ks]` select entries on a local map too;
- each affine type invariant of the state is unproved at every edge leaving a
  block that rebinds its binding [TYPE-11], with the branch's repair naming the
  rebinding `set`.

Lowering stopped at a map outside a shared object's whole state as an
unsupported capability until [part 2](#part-2-on-main). Run b also found that the branch's commit e8209da89 belongs to part 1:
a match through a reference reads a non-copy element in place [OWN-13]. The
active specification states the same, so that change holds under both rule
sets (`compiler/src/semantic/check/expressions/flat_storage.rs`), for every
kind of subscripted storage (below, "A match through a reference on a
subscripted element").

### A match through a reference on a subscripted element

On main the reader of a place through `^` with no subscript reads a non-copy
value in place where its position inspects the referent
(`compiler/src/semantic/check/expressions/places.rs`), and the two readers of
a subscripted place refused it citing OWN-1. With e8209da89's reading, both
readers do what the first does. The kinds are the indexable bases the active
[OP-4] lists, an element subscript's base being an `Array<T, N>`, an
`Array<T>`, a `Slots<T, N>`, a `Slots<T>`, a `Ring<T, N>`, a `Ring<T>`, a
`Paged<T>`, an `Entries<V>`, a `ConcurrentHashMap<V>`, or a run of T elements
that a `&[T]` or a `&Run<T>` names or a segment or page subscript selects. The
compiler test
`semantic::tests::inspected_elements::a_match_through_a_reference_reads_every_kind_of_subscripted_element_in_place`
judges one source per kind under both rule sets, each matching an enum whose
payload is a `Box<u64>` (an `Option<Box<u64>>` for the map and the entries)
through `^` and writing through the payload binder. On the scratch commit
f33ebcb7f (parent 3c548bfe7, not merged), which leaves the reading out, the
fast workflow's run 47774451567 refused every source under both rule sets
citing OWN-1 at the subscripted place; run 47774461784 on 3c548bfe7 accepted
every one under both. The first six bases were first judged the same way on
the scratch commit 951178060 (run 47714088621) and on 88183bf6d (run
47714091446).

| [OP-4] base | Spelled through `^` | Reader | Without the reading (run 47774451567) | With it (run 47774461784) | Covered by |
| --- | --- | --- | --- | --- | --- |
| `Array<T, N>` | `values^[at]` | the container read | OWN-1 at `values^[at]` | accepted | `own13-pos-affine-element-matched-through-reference`, `array_element` |
| `Array<T>` | `cell^.inner[at]` | the container read | OWN-1 at `cell^.inner[at]` | accepted | `runtime_array_element`, carried uncalled by `own13-pos-affine-element-matched-through-reference`: [OP-13] builds a runtime-capacity `Array` only by `box_array_filled`, over a copy element, so no program holds one of `Slot` values; `conformance::adapter::uncalled_readers::each_reader_a_run_case_carries_uncalled_is_emitted` finds its definition in the case's emitted module |
| `Slots<T, N>` | `window^[at]` | the container read | OWN-1 at `window^[at]` | accepted | `own13-pos-affine-element-matched-through-reference`, `window_element`, the counted loop whose body is the match, `window_total`, and the loop whose header is the match, `window_dispatch` |
| `Slots<T>` | `cell^.inner[at]` | the container read | OWN-1 at `cell^.inner[at]` | accepted | `own13-pos-affine-element-matched-through-reference`, `runtime_window_element` |
| `Ring<T, N>` | `ring^[at]` | the container read | OWN-1 at `ring^[at]` | accepted | `own13-pos-affine-element-matched-through-reference`, `ring_element`, over a ring whose head a `take_front` moved to slot 1 |
| `Ring<T>` | `cell^.inner[at]` | the container read | OWN-1 at `cell^.inner[at]` | accepted | `own13-pos-affine-element-matched-through-reference`, `runtime_ring_element`, over a ring whose head a `take_front` moved to slot 1 |
| `Paged<T>` | `cell^.inner[at]` | the container read | OWN-1 at `cell^.inner[at]` | accepted | `own13-pos-affine-element-matched-through-reference`, `paged_element` |
| `Entries<V>` | `entries^[at]` | the container read | OWN-1 at `entries^[at]` | accepted | `own13-pos-shared-map-entry-matched-through-reference`, a key-set target's block that writes through the binder and a second key-set statement that only reads |
| `ConcurrentHashMap<V>`, in a statement's block | `t^[key]` | the container read | OWN-1 at `t^[key]` | accepted | `own13-pos-shared-map-entry-matched-through-reference`, `bump` |
| `ConcurrentHashMap<V>`, in a callee | `map^[key]` | the container read | OWN-1 at `map^[key]` | accepted | `own13-pos-shared-map-entry-matched-through-reference`, `peek` |
| the run a `&[T]` names | `run^[at]` | the run element's judgment | OWN-1 at `run^[at]` | accepted | `own13-pos-affine-element-matched-through-reference`, `range_element`, also over a run from offset one |
| the run a `&Run<T>` names | `run^[at]` | the run element's judgment | OWN-1 at `run^[at]` | accepted | `own13-pos-affine-element-matched-through-reference`, `paged_run_element`, over `&paged.inner[1_u64..2_u64]` |
| the run a segment subscript selects | `cell^.inner[segment][at]` | the run element's judgment | OWN-1 at `cell^.inner[segment][at]` | accepted | `segment_element`, carried uncalled by `own13-pos-affine-element-matched-through-reference`: [OP-13] builds a `Segments` only by `box_segments_filled`, over a copy element; the same emission test finds its definition |
| the run a page subscript selects | `cell^.inner.pages[k][at]` | the run element's judgment | OWN-1 at `cell^.inner.pages[k][at]` | accepted | `own13-pos-affine-element-matched-through-reference`, `page_element` |
| a field below a `Slots<T, N>` element | `cells^[at].spare` | the container read | OWN-1 at `cells^[at].spare` | accepted | `own13-pos-affine-element-matched-through-reference`, `element_field` |
| a field below a `Slots<T, N>` element spelled as a measure member | `cells^[at].len` | the container read, from the measure's reader | OWN-1 at `cells^[at].len` | accepted | `own13-pos-affine-element-matched-through-reference`, `measure_named_field` |

A place rooted in a named constant is not spelled through `^`, so the reading
admits nothing there. A ring's part reads a ring whose head is not zero, since
with head zero a ring's slot is the slot a `Slots` forms and a read at the
wrong address would pass; the paged run starts at offset one for the same
reason. The paged parts chain their writes: the run, the page and the window
each write the same element and read the previous part's write back.

Each `run` case was refused on a commit without the reading: on the scratch
commit 4efccb7b4 (parent e79a39d77, not merged; run 47775151839) the map case
cites OWN-1 at `map^[key]` and the other OWN-1 at `window^[at]`, each its first
match. On e79a39d77 both reach exit 42, with the walk, in run 47775133398,
through main's lowering unchanged; the sanitizer workflow runs both before the
merge. The emission test passed in that run and failed on the scratch commit
50487037d (parent e79a39d77, not merged; run 47775142876), whose case lacks
`runtime_array_element`, naming that reader.

A loop whose header ends in a match is lowered by the dispatch split, one
function per arm, a path of its own beside the match in straight-line code
and in a counted loop. The case's `window_dispatch` is that loop over the
window element. A scratch compiler test on the scratch commit 08f6947d7
(parent b15da4c98, not merged) emitted the case and read the dispatch ledger
in run 47717020506: `wf_window_dispatch` is split into 2 arms and carries the
matched `Slot`'s address between the parts, while `wf_window_total`, whose
header is the counter's test, is emitted whole. On b15da4c98 the case reaches
exit 42, with the walk, in run 47717024222.

A statement whose guard and block write nothing through an entry or key-set
target holds its entries beside other readers, so a write through a payload
binder of the newly accepted match must count as a write of the entry. The
tests `semantic::tests::atomic_reads::a_statement_that_writes_through_its_binder_holds_its_entry_alone`
and `a_statement_that_writes_only_other_places_reads_its_entry` gain a
key-set target and a whole target whose block matches a `Box` element through
`^` and writes it through the binder, directly and through a callee, classed
as writers, and the same blocks reading it, classed as readers; both passed
in run 47774461784. Without the reading the checker refuses those sources
(run 47774451567), so the readers' test is their failing side.

An `if` condition, an atomic guard and a counted loop's endpoint also inspect
a referent. There a non-copy element is still refused, now by the position's
own rule, the rule the position cites for a place through `^` with no
subscript; [DIAG-1] ranks GRAM-6 and TYPE-5 before OWN-1. The test
`semantic::tests::inspected_elements::a_subscripted_referent_outside_a_match_meets_its_positions_own_rule`
pins each, in runs 47714088621 (without the reading) and 47714091446 (with
it):

| Position | A subscripted place through `^`, without the reading | With it | A place through `^` with no subscript, both |
| --- | --- | --- | --- |
| `if` condition | OWN-1 | GRAM-6 | GRAM-6 |
| atomic guard | OWN-1 | GRAM-6 | GRAM-6 |
| counted loop's endpoint | OWN-1 | TYPE-5 | TYPE-5 |

### A second target: SHARE-2 here, GRAM-4 on the branch

For items 458 and 487. The branch removes the target list from `atomic_stmt`
in the active grammar, so its case `gram4-neg-atomic-two-targets` expects
GRAM-4. The compiler's grammar tables are generated from the active
specification alone (`compiler/build.rs`), and the draft's grammar cannot yet
be formed under a rule set (item 458), so part 1 refuses a second target in
structural checking and cites SHARE-2 at the second target. A ledger entry
whose target cites the draft's grammar rule for such a case fails the ledger
test until the draft's grammar is formed under the rule set; the refusal then
moves to the parser.

### Cases that cannot pass the ledger test before parts 2 and 3

For item 487. The branch changes two host records that part 1 leaves alone:
`release_map_reserve` takes the map itself (`lib/std/process/module.wfm`), and
a `CancelWatch` gains a readable `fired` flag (`lib/std/time/module.wfm`).
Under part 1's draft rules a case that reads `fired` is refused TYPE-5 or
EFF-1, and a case that passes a map to `release_map_reserve` is refused TYPE-5,
or accepted where it passes the handle the active record takes. Run b lists
the 16 such cases of the branch: a ledger entry for one cannot pass before
part 2 (the record), and one that reads `fired` of a watch cannot pass at all,
since part 3 did not take that form. Item 1778 made the record of part 2:
the draft's appendix B and the library records the compiler forms under the
draft's rules give `release_map_reserve` the map itself, and the ledger holds
its cases.

### Run a: the manifest under the draft's rules

The scratch commit c3a7b3682 (parent 4e89bb7ce, not merged) adds a module to
the conformance adapter that reaches each manifest case's source verdict
under `RuleSet::Draft`, through the same draft entries the ledger test uses,
and compares it with the manifest by the walk's matcher, a `run` expectation
compared as acceptance. The fast workflow's run 47707433257 ran it in twelve
parts. 154 of the 3216 cases differ, each for a shared-state rule of the
draft, read at the cited place of the case's source:

- 88 cases call `shared_map_new`, which the draft's prelude does not have:
  each is refused OP-1 (`UnresolvedUse`) at the first call.
- 64 cases name a second target: each is refused SHARE-2
  (`AtomicTargetNotShared`) at the second target. Part 3 gives back their
  manifest verdict to the four whose further targets are all cancellation
  states: the three `cancel-guard-run-*` and
  `share-run-guard-deadline-through-a-cancel-watch`.
- 2 cases place a map where the active TYPE-9 refuses it:
  `type9-neg-map-field` (manifest: reject TYPE-9) is accepted, and
  `type9-neg-map-box-content` (manifest: reject TYPE-9) is refused EFF-2
  (`EffectMismatch`) at its `reads(cell)`, the case's next fault once the
  placement stands.

No manifest case reached the refusal of an entry or key-set target: each case
that writes one calls `shared_map_new` first.

The two cases this work adds (above, "A match through a reference on a
subscripted element") were judged the same way on the scratch commit
9a5a4908f (parent 478834656, not merged), in the fast workflow's run
47714877009. `own13-pos-shared-map-entry-matched-through-reference`
(manifest: run, exit 42) is refused OP-1 (`UnresolvedUse`) at its
`shared_map_new` call, a case of the first group, so 155 cases differ.
`own13-pos-affine-element-matched-through-reference` (manifest: run, exit 42)
is accepted and does not differ. That run judged both cases before
b15da4c98 and 3c548bfe7 added their later parts, and they were not judged
again: the map case's `shared_map_new` call still comes before every added
statement, and the affine case's added parts name no shared object and no
map, the only places the two rule sets differ. No other manifest case was
added or changed between run a and this work's head.

This is item 487's worklist; the manifest verdicts of the first two groups
follow.

#### No `shared_map_new` in the draft's prelude (89 cases)
- Manifest accept: `inv1-pos-key-set-entry-length-call`.
- Manifest run, with its exit status: `own13-pos-shared-map-entry-matched-through-reference` (42; run 47714877009), `eff1-pos-entries-indexed-payload-row` (41), `share-pos-key-set-bytes-read` (42), `share-pos-key-set-insert-index` (41), `share-pos-key-set-insertion-order` (37), `share-pos-map-as-the-state` (6), `share-pos-map-callee-key-and-set` (13), `share-pos-map-clear-wakes-a-guard` (42), `share-pos-map-clear` (42), `share-pos-map-count-after-writes` (5), `share-pos-map-entries-start-none` (13), `share-pos-map-entries-through-a-set-reference` (5), `share-pos-map-entry-beside-an-object` (80), `share-pos-map-entry-swapped` (3), `share-pos-map-entry-through-a-copy` (6), `share-pos-map-entry-through-indexed-handle` (28), `share-pos-map-guard-on-entry` (9), `share-pos-map-handle-in-an-entry` (18), `share-pos-map-key-set-counts` (6), `share-pos-map-key-set-entries` (8), `share-pos-map-key-written-in-the-block` (1), `share-pos-map-keyed-counter` (7), `share-pos-map-release-reserve-read-handle` (42), `share-pos-map-release-reserve` (42), `share-pos-map-scan-across-statements` (42), `share-pos-map-scan-beside-other-contexts` (42), `share-pos-map-scan-every-key-once` (42), `share-pos-map-scan-into-a-used-set` (42), `share-pos-map-scan-order-across-maps` (42), `share-pos-map-scan-short-and-prefix-keys` (42), `share-pos-map-scan-within-byte-account` (42), `share-pos-map-scan-within-byte-unconditional` (42), `share-pos-map-scan-within-long-keys` (42), `share-pos-map-swapped` (22), `share-pos-map-two-handles-one-entry` (9), `share-pos-map-two-keys-one-entry` (9), `share-pos-map-whole-target-alias` (22), `share-pos-map-whole-target-count-sees-own-writes` (21), `share-pos-map-whole-target-entries-over-set` (3), `share-pos-map-whole-target-entry` (22), `share-pos-map-whole-target-guard` (1), `share-pos-map-whole-target-passed-to-callee` (1), `share-pos-targets-same-map-whole-and-entry` (71), `share2-pos-binding-named-only-in-inactive-apart-use` (0), `share2-pos-binding-named-only-in-inactive-range-invariant` (0), `share2-pos-binding-named-only-in-inactive-range-use` (0), `share2-pos-binding-named-only-in-invariant-stmt` (0), `share2-pos-binding-named-only-in-loop-invariant` (0), `share2-pos-binding-named-only-in-range-invariant` (0), `share2-pos-binding-named-only-in-use-step` (0), `shared-read-run-map-selections` (0), `type9-pos-map-type-argument-behind-a-handle` (3).
- Manifest reject EFF-2: `share-neg-map-key-read-outside-row`.
- Manifest reject INV-1: `inv1-neg-key-set-scan-stale-length`.
- Manifest reject OP-4: `share-neg-map-entries-past-the-set`, `share-neg-map-entries-place-not-borrowed`, `share-neg-map-key-set-holder-offset`, `share-neg-map-moved-key-set-offset`, `share-neg-map-reference-key-set-offset`, `share-neg-map-subscript-offset-not-a-key`.
- Manifest reject REF-2: `share-neg-map-clear-invalidates-entries`, `share-neg-map-entry-after-swap`, `share-neg-map-key-set-written`, `share-neg-map-key-write-invalidates-payload`, `share-neg-map-row-write-invalidates-entry`, `share-neg-map-scan-invalidates-entries-over-its-set`, `share-neg-map-scan-within-invalidates-entries`, `share-neg-map-selected-key-set-write-invalidates`.
- Manifest reject REF-4: `share-neg-map-entries-as-a-range`.
- Manifest reject SHARE-2: `share-neg-guard-reads-clock-in-a-generic-instance`, `share-neg-guard-reads-clock-in-a-map-entry`, `share-neg-guard-reads-clock-in-key-set-entries`, `share-neg-map-clear-in-a-guard`, `share-neg-map-entry-target-unused`, `share-neg-map-key-moved`, `share-neg-map-key-not-bytes`, `share-neg-map-key-range-reads-a-target`, `share-neg-map-key-reads-a-target`, `share-neg-map-release-reserve-in-a-guard`, `share-neg-target-handle-twice`, `share-neg-target-reads-a-binding`, `shared-read-neg-map-helper-write`.
- Manifest reject TYPE-5: `share-neg-map-key-computed-in-block`, `share-neg-map-release-reserve-of-a-state`.
- Manifest reject TYPE-7: `type7-neg-atomic-entries-implicit-header-measure`, `type7-neg-atomic-entries-implicit-index`.
- Manifest reject TYPE-9: `type9-neg-map-entry-value`, `type9-neg-map-type-argument-in-a-result`.

#### A second target (64 cases)
- Manifest accept: `eff5-pos-contract-atomic-disjoint-fields`, `hold-pos-joined-held-alias`, `share-pos-targets-repeated-type-parameter-disjoint`, `snapshot-pos-forwarded-capture`, `snapshot-pos-function-actual`, `snapshot-pos-generic-resource-free`, `snapshot-pos-held-capture`, `snapshot-pos-owned-closure`, `snapshot-pos-readonly-alias`, `type11-pos-range-atomic-alias-break-reset`, `type11-pos-range-atomic-alias-conditional-reset`, `type11-pos-range-atomic-alias-continue-reset`, `type11-pos-range-atomic-alias-give-reset`, `type11-pos-range-atomic-alias-helper-reset`, `type11-pos-range-atomic-alias-mixed-types`, `type11-pos-range-atomic-alias-propagate-reset`, `type11-pos-range-atomic-alias-readonly`, `type11-pos-range-atomic-alias-reset-reference-handles`, `type11-pos-range-atomic-alias-reset`, `type11-pos-range-atomic-alias-return-reset`.
- Manifest run, with its exit status: `cancel-guard-run-never` (0), `cancel-guard-run-readiness` (0), `cancel-guard-run-views-agree` (0), `fn8-pos-guard-through-alias-of-rebound-atomic-binder` (0), `share-pos-indexed-handle-places-proved-apart` (47), `share-pos-indexed-handle-places-range-reference-proved-apart` (42), `share-pos-targets-different-types-disjoint` (7), `share-pos-targets-guard-over-two-objects` (9), `share-pos-targets-opposite-orders` (6), `share-pos-targets-same-object-two-handles` (6), `share-run-guard-deadline-through-a-cancel-watch` (7), `share1-pos-statement-naming-an-object-twice-counts-it-once` (9), `shared-read-run-alias-helper` (0).
- Manifest reject EFF-5: `eff5-neg-contract-atomic-targets`, `share-neg-targets-const-expression-overlaps`, `share-neg-targets-const-parameter-overlaps`, `share-neg-targets-same-type-one-call`, `share-neg-targets-type-parameter-overlaps`.
- Manifest reject FN-8: `cancel-guard-neg-disjunction-not-readiness`, `fn8-neg-guard-through-rebound-atomic-binder`.
- Manifest reject HOLD-1: `hold-neg-joined-unheld-alias`, `hold-neg-write-after-call`, `snapshot-neg-local-cut`, `snapshot-neg-projected-write`, `snapshot-neg-shared-write`.
- Manifest reject RANGE-3: `range3-neg-atomic-range-alias-conditional`, `range3-neg-atomic-range-alias-helper-write`, `range3-neg-atomic-range-alias-intermediate-reference-handles`, `range3-neg-atomic-range-alias-intermediate`, `range3-neg-atomic-range-alias-partial-partition`.
- Manifest reject REF-2: `share-neg-targets-same-type-one-root`.
- Manifest reject SNAP-1: `snapshot-neg-frozen`, `snapshot-neg-generic-resource`, `snapshot-neg-host-handle`, `snapshot-neg-inactive-payload`, `snapshot-neg-shared-read`, `snapshot-neg-shared`.
- Manifest reject TYPE-11: `type11-neg-range-atomic-alias-break-distinct`, `type11-neg-range-atomic-alias-continue-distinct`, `type11-neg-range-atomic-alias-fallthrough-distinct`, `type11-neg-range-atomic-alias-give-distinct`, `type11-neg-range-atomic-alias-propagate-distinct`, `type11-neg-range-atomic-alias-rebound-target`, `type11-neg-range-atomic-alias-return-distinct`.

### Run b: the branch's own cases

The same scratch commit holds the 128 case sources the branch adds, modifies
or renames to (22 added, 103 modified and the 3 renames' new names, from
`git diff --name-status 94f1eb6f8 origin/one-object-core --
tests/conformance/cases`), with their lines of the branch's manifest, and
judges them the same way in run 47707433257. 20 differ:

| Case | Branch's manifest | Under part 1's draft rules | Cause |
| --- | --- | --- | --- |
| `gram4-neg-atomic-two-targets` | reject GRAM-4 | SHARE-2 at the second target | the grammar (above) |
| `cancel-guard-neg-disjunction-not-readiness` | reject FN-8 | TYPE-5 at `.fired` | the flag, part 3 |
| `cancel-guard-neg-flag-borrowed` | reject PRE-2 | TYPE-5 at `.fired` | the flag, part 3 |
| `cancel-guard-neg-flag-moved` | reject PRE-2 | TYPE-5 at `.fired` | the flag, part 3 |
| `cancel-guard-neg-flag-names-no-fact` | reject FN-8 | TYPE-5 at `.fired` | the flag, part 3 |
| `cancel-guard-neg-flag-read-outside-atomic` | reject PRE-2 | TYPE-5 at `.fired` | the flag, part 3 |
| `cancel-guard-neg-flag-row-misses-the-watch` | reject EFF-2 | EFF-1 at `cancel.fired` in the row | the flag, part 3 |
| `cancel-guard-neg-flag-written` | reject TYPE-2 | TYPE-5 at `.fired` | the flag, part 3 |
| `cancel-guard-run-flag-rows-name-the-flag` | run, exit 0 | EFF-1 at `cancel.fired` in the row | the flag, part 3 |
| `cancel-guard-run-flag-through-element` | run, exit 0 | TYPE-5 at `.fired` | the flag, part 3 |
| `cancel-guard-run-readiness` | run, exit 0 | TYPE-5 at `.fired` | the flag, part 3 |
| `share-run-guard-deadline-through-a-cancel-watch` | run, exit 7 | TYPE-5 at `.fired` | the flag, part 3 |
| `share-neg-map-release-reserve-of-a-handle` | reject TYPE-5 | accept | `release_map_reserve`'s record, part 2 |
| `share-neg-map-release-reserve-in-a-guard` | reject SHARE-2 | TYPE-5 at the map argument | `release_map_reserve`'s record, part 2 |
| `share-neg-map-release-reserve-read-meter` | reject EFF-2 | TYPE-5 at the map argument | `release_map_reserve`'s record, part 2 |
| `share-pos-map-release-reserve` | run, exit 42 | TYPE-5 at the map argument | `release_map_reserve`'s record, part 2 |
| `share-pos-map-release-reserve-read-handle` | run, exit 42 | TYPE-5 at the map argument | `release_map_reserve`'s record, part 2 |
| `own13-pos-map-entry-matched-through-reference` | run, exit 42 | OWN-1 at the match scrutinee `map^[key]` | the port lacked e8209da89 |
| `share-pos-map-entry-swapped` | run, exit 3 | OWN-1 at the match scrutinee `t^[name]` | the port lacked e8209da89 |
| `share-pos-map-handle-in-an-entry` | run, exit 18 | OWN-1 at the match scrutinee `o^[key]` | the port lacked e8209da89 |

The last three had none of the causes the plan listed in advance: they were a
fault of the port, which commit a0b2576bd fixes by bringing e8209da89's
change. No difference came from a change main made to a case or a rule since
94f1eb6f8, and no `run` case differed for being compared as acceptance.

The scratch commit 0943f4787 (parent a0b2576bd, not merged) ran both lists
again, in the fast workflow's run 47708778480: run a gave the same 154 cases
with the same verdicts, and run b the 17 differences above without the three
the port had lacked.

### Run c: the existing repair pairs under the draft's rules

The same scratch commit runs the pinned repairs harness's check of each active
pair under `RuleSet::Draft` (`check_pair` with the rule set), in eight parts
of run 47707433257. 21 of the 439 pairs fail. Each is settled one of three
ways: its repair is reworded for the draft, or pinned again in the draft's
forms, by a pair of the draft table
(`compiler/src/driver/pinned_repairs/draft_shared_state.rs`); it waits for
part 3; or its rejection does not arise under the draft's rules at all, so
there is nothing to pin, and the pair goes with the active forms in part 4.

| Pair | Under the draft's rules | Settled |
| --- | --- | --- |
| `atomic-target-is-not-a-shared-handle.wf` | prints the draft's wording | reworded: `draft-atomic-target-is-not-a-shared-handle.wf` |
| `atomic-statement-inside-another.wf` | prints the draft's wording | reworded: `draft-atomic-statement-inside-another.wf` |
| `map-whole-target-unused.wf` | its two targets are refused SHARE-2 before the unused binding | reworded: `draft-atomic-binding-unused.wf` |
| `concurrent-map-taken-apart.wf` | `shared_map_new` unresolved | reworded: `draft-concurrent-map-taken-apart.wf` |
| `map-subscript-offset-not-a-key.wf` | `shared_map_new` unresolved | the same repair in the draft's forms: `draft-map-subscript-offset-not-a-key.wf` |
| `map-entries-place-not-borrowed.wf` | `shared_map_new` unresolved | the same repair in the draft's forms: `draft-map-entries-place-not-borrowed.wf` |
| `share-neg-map-entries-as-a-range.wf` | `shared_map_new` unresolved | the same repair in the draft's forms: `draft-map-entries-as-a-range.wf` |
| `call-separation-entries-run-payload.wf` | `shared_map_new` unresolved | the same repair in the draft's forms: `draft-call-separation-entries-run-payload.wf` |
| `call-separation-atomic-entries-binder.wf` | `shared_map_new` unresolved, and its key-set target is a form the draft refuses | the same repair with the entries borrowed in the block: `draft-call-separation-atomic-entries-borrow.wf` |
| `snapshot-neg-shared.wf` | its two targets are refused SHARE-2 | the same repair with one state: `draft-snapshot-neg-shared.wf` |
| `atomic-guard-reads-wall-clock.wf` | its second program holds a cancellation state as a second target, refused SHARE-2 | the same repair, which the draft accepts since part 3: `draft-atomic-guard-reads-wall-clock.wf` |
| `map-mixed-entry-and-whole.wf` | `shared_map_new` unresolved; entry and whole targets together | no rejection under the draft: part 4 |
| `share-neg-map-key-reads-a-target.wf` | `shared_map_new` unresolved; an entry target's key | no rejection under the draft: part 4 |
| `share-neg-map-key-not-bytes.wf` | `shared_map_new` unresolved; an entry target's key | no rejection under the draft: part 4 |
| `map-key-set-moved.wf` | `shared_map_new` unresolved; a key-set target's set | no rejection under the draft: part 4 |
| `call-separation-atomic-entry-binders.wf` | `shared_map_new` unresolved; two entry targets | no rejection under the draft: part 4 |
| `indexed-handle-places-possibly-equal.wf` | its two targets are refused SHARE-2 | no rejection under the draft: part 4 |
| `indexed-handle-places-range-reference-possibly-equal.wf` | its two targets are refused SHARE-2 | no rejection under the draft: part 4 |
| `indexed-handle-places-same-index.wf` | its two targets are refused SHARE-2 | no rejection under the draft: part 4 |
| `map-placement-type-argument.wf` | `shared_map_new` unresolved; the draft places a map in a type argument | no rejection under the draft: part 4 |
| `map-placement-field.wf` | the front end accepts it, and lowering too since part 2 | no rejection under the draft: part 4 |

The module pair tables (`module_pairs.rs`, `module_kind_pairs.rs`) name no
shared object, map or atomic statement, so the run left them out. The draft
table also pins the repairs the draft's rules add: a second target, an entry
target, a key-set target, a map constructed with its type's name and a block
that rebinds its binding.

### Part 2 on main

Item 1778 brings the draft's maps to lowering, the emitter and the runtime.
A program compiled under the draft's rules is run only by tests:
`compiler/tests/programs/draft_maps.rs` over `tests/programs/next/`, and the
ledger test, which runs each `run` target whose program calls `map_new` and
compares its exit code. It differs from the stopped branch in five ways.

- **Writes.** The branch kept a record of every written key on a map no
  statement holds, from its first write on. A map that one context alone
  reaches, by owning it, by its object's lock or by a whole hold, is now
  written in the index at once, and only nodes that may be `None` are listed,
  to be removed when no reference can name them. The checker says per
  statement whether a named reference to an entry may still be valid. The
  release of a whole hold wakes the map's guards whenever the statement may
  have written the map, which lowering knows and the runtime does not: a
  write below an entry's payload calls no function of it.
- **In-place updates.** `set s^.m = f(map: move s^.m)` gave the callee the
  map's own address and stored the one it returned, though another statement
  may read that address without the object's lock. The callee now gets a new
  map with the entries, and the result's entries are exchanged back. A write
  of a value that holds maps at struct field paths stores none of their
  addresses, not even unchanged: ThreadSanitizer reported that store as a race
  with a statement that reads the address (run 51228904913).
- **Keys.** A statement whose paths release or move the key's bytes or their
  owner takes the map whole, as one that rebinds or writes the key does.
- **Clears.** The values a `map_clear` takes out are released when the
  statement has given up every lock, wherever the map lies.
- **Reserve.** A field map passed directly to `release_map_reserve` takes no
  lock for that use.

`cancellation.wf` is the one program of the branch for this part that is left
out: it reads a watch's `fired`, a form part 3 did not take.

### Part 3 on main

Item 1823. The owner chose the active rules' spelling (question
`cancel_flag_form`, option 1): a statement names at most one object whose
state may change more than once, and beside it any number of cancellation
states, each through the read-only handle `cancel_state` returns.

```
let stop = std::time::cancel_state(watch: &watch);
atomic work = &ready, state = &stop when bor(work^, state^.fired) {
  set correct = bnot(state^.fired);
}
```

- **The rule reads a property, not a name.** The type property table has a
  column, Settles once [TYPE-12], and SHARE-2 counts the handles whose state's
  cell does not hold `yes`. A host module's table gives a struct its cell
  [PRE-2]; today `CancelState` alone has `yes`. A type parameter, and a type
  that contains a cancellation state, has `no`.
- **Why the state settles.** `cancel_fire` alone changes it, once. The draft
  makes `CancelState` `nocopy`: while it was a copy type, a program could copy
  the state out of a statement, put it in an object of its own and write it
  there, and both such programs were accepted (run 51549901924).
- **One point.** The flag and the object are read and written at the
  statement's one point [SHARE-3], so a relation the guard states about the
  flag holds in the block, and a firing wakes a waiting guard as any write of a
  named state does.
- **No relation between the places.** The settled states are only read, so two
  handles may name one of them and no two handle places are compared.
- **Lowering.** The statement of several objects serves the form. An object
  whose state holds maps gives one lock for each part also when a cancellation
  state stands beside it; lowering had taken such a statement by its targets
  alone and left the maps without a lock. So the runtime's hold of several
  objects stays in use after the switch, and part 4 removes the other forms.

The branch's form, a flag read through the watch and not held, was not taken:
two reads in one statement may differ, and no fact about the flag carries from
the guard into the block. The branch's `cancel-guard-*-flag-*` cases test that
form and have no counterpart here.

The Lean model judges the form in SHARE-2 and in the property table, and its
execution model runs it ([LEAN-L12/1980.md](LEAN-L12/1980.md)). Two things
remain. Chapter 7's relation does not admit a statement that names a state
beside its target (#2125). A state that settles once, named beside the target
through a handle that may write, stops the statement at a reason
`StuckOwners.lean` lists as not modeled.

### Repairs of parts 2 and 3

- Part 3: the guard that reads a clock (`SHARE2_WAIT_FOR_THE_TIME_OUTSIDE_THE_GUARD`
  in `compiler/src/semantic/check/control/atomic.rs`) keeps one wording for
  both rule sets, pinned under the draft by
  `draft-atomic-guard-reads-wall-clock.wf`.
- Part 2: none. It refuses nothing.

### The rebinding rule switched off

The scratch commit 04ed0ee29 (parent 4e89bb7ce, not merged) switches off the
draft's rebinding rule, the line that records a statement's first rebinding.
In the fast workflow's run 47707425616 the test
`driver::draft_rules::tests::draft_rules_owe_the_state_its_invariant_after_a_rebinding`
failed there: the affine witness was accepted under the draft's rules.
