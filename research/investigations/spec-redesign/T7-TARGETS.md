# T7: the targets of the PAR, SHARE and WAIT cases that the draft front end cannot reach yet

Item 487. This record serves the checker blocks named below, and the reviewers of the other T items; it is
removed when its rows are in a ledger file. It holds three things the ledger `tests/conformance/next/ledger/t7.jsonl`
does not: the ledger lines whose target the draft front end ([`RuleSet::Draft`]) cannot reach, the written forms of
PAR-2 and the case that holds each, and the cases of other families that the one-object rules change.

## Which cases are T7's

A case belongs to the T item of the family of the first rule its manifest line cites: `PAR`, `SHARE` or `WAIT` for
this item. That gives 255 cases (PAR 66, SHARE 164, WAIT 25). A case of another family that a one-object rule changes
is listed below for its own T item, and this item writes no entry for it.

## What the ledger holds

The ledger has 286 entries. The ledger test judged 227 of them, each a case with a target, under the draft's rules and
found every one at its target (runs 47799878682 and 47800313535); the other 59 are removals, which run nothing.

| Entries | Count | What they are |
| --- | --- | --- |
| `renumbered` | 148 | the case keeps its verdict and cites one of PAR-2, SHARE-1, WAIT-2, OP-1, PRE-2 or another id the rule map splits; `rules` names the new ids its source uses |
| `tightened`, retargeted | 16 | a second target of one atomic statement: SHARE-2 refuses it |
| `tightened`, removed | 59 | a case whose source makes its map with `shared_map_new` or names an entry or key-set target; 49 are replaced by the one-object form of the same case, 10 by the SHARE-2 rejection cases |
| `new-case` | 63 | 49 one-object forms of removed cases, 6 cases of the one-object design, the three SHARE-2 rejection cases of a second, an entry and a key-set target, one guard over the two fields of one state, and the four PAR-2 cases below |

Of the 255 cases 32 have no entry. 29 cite no id the rule map splits and the draft's rules give their manifest verdict.
Three owe an entry until the rows below move: the `release_map_reserve` cases.

Item 479 then moved the two `renumbered` lines of `share1-neg-frozen-range-wrong-value` and
`share1-neg-frozen-range-type-invariant`, whose target cited DER-1, a rule that rejects nothing, to the rows below with
the target REL-6: the ledger has 284 entries, 146 of them `renumbered`, and those two cases owe an entry until they move.

No case of the family uses `std::snapshot`, `capture_export` or a `held` clause, so the fourth class of the
conclusion's section 6 (a retired capability) is empty here.

## Where the draft front end differs from the manifest

The front end ran every case once under the draft's rules (the probe commits of this item). 177 cases got the manifest
verdict. 78 differ, each for one of two causes:

- 62 cases call `shared_map_new`, which the draft's prelude does not have (OP-1, `UnresolvedUse`, at the call): the
  one-object design makes a map with `map_new`, and the draft's appendix A still declares `shared_map_new`
  and no `map_new`. The ledger follows the front end and the one-object design; appendix A, the SHARE-1 rows of `12.tsv`
  and the front end are to say one thing before the switch.
- 16 cases name a second target: SHARE-2 refuses it (`AtomicTargetNotShared`) at the second target.

No difference came from chapter 12 against the front end: PAR-1, PAR-2 and PAR-4 reject nothing, so no PAR case has
another verdict, and the permission a loop gets is not observable in a verdict.

## Ledger lines not yet reachable

Each line is a ledger line that is correct once the block named reaches it, and the block moves it into
`ledger/t7.jsonl`. Their sources are in `tests/conformance/next/cases/`, but for the two `share1-` cases, which are
manifest cases.

| Case | Reached by |
| --- | --- |
| `share-pos-map-release-reserve` | the record of `release_map_reserve`, which takes the map in the one-object design (part 2 of ONE-OBJECT.md; block C10) |
| `share-pos-map-release-reserve-one-object` | the same record (C10) |
| `share-neg-map-release-reserve-in-a-guard` | the same record (C10) |
| `share-neg-map-release-reserve-in-a-guard-one-object` | the same record (C10) |
| `share-neg-map-release-reserve-of-a-state` | the same record (C10) |
| `share-neg-map-release-reserve-of-a-handle` | the same record (C10): under the draft's appendix B, whose record takes the handle, the handle form is the accepted one and this row's target would be accept |
| `par3-pos-certificate-over-ordered-runs` | the wiring of the new checker, whose permission holds the certificate: the draft front end judges `apart` by the active rules, which reject it |
| `par3-neg-certificate-over-sorted-starts` | the same wiring, with its positive case: the new checker rejects the certificate |
| `share-run-guard-deadline-through-a-cancel-watch-one-object` | the readable `fired` flag of a watch (part 3 of ONE-OBJECT.md; C10), which appendix B's `CancelWatch` lacks |
| `cancel-guard-neg-disjunction-not-readiness-one-object` | the same flag (C10) |
| `share1-neg-frozen-range-wrong-value` | the draft's rules citing REL-6 where a range relation's instance is not derived (C3, item 470), or a rule map row that sends RANGE-3's owed sites to REL-6: the active derivation cites RANGE-3, whose one row maps it to DER-1, a rule that rejects nothing |
| `share1-neg-frozen-range-type-invariant` | the same (C3) |
| `share2-pos-binding-named-only-in-inactive-range-use-one-object` | the new checker deciding, under the draft's rules, a function that states a range fact (item 1664). Its ledger entry, whose obligation pair records the two checkers' conclusions, is replaced then |
| `share2-pos-binding-named-only-in-inactive-apart-use-one-object` | the same, for a function with a certified loop |
| `share2-pos-binding-named-only-in-needed-inactive-apart-use-one-object` | the new checker deciding, under the draft's rules, a function with a certified loop. The active range judgment forgets every location at an atomic statement (RANGE-2), so it refuses the write's subscript at OP-4; the redesigned rules keep each fact about its version [STATE-3]. The new checker also names no value yet for `t^.len`, a read of the object the atomic statement holds; with a constant as that step's argument its certificate holds, and it needs both steps on `inv` (the test `the_share2_apart_case_needs_its_written_instances`) |

```jsonl
{"id":"share-pos-map-release-reserve","removed":true,"replaced_by":["share-pos-map-release-reserve-one-object"],"class":"tightened","why":"The old source is no longer a case of the redesigned language: it makes its map with `shared_map_new`. Its one-object form, share-pos-map-release-reserve-one-object, keeps the case's point. Outside the four accept-to-reject classes of conclusion section 6; the ground is the chapter 12 row of section 5 (atomic statements, one statement one shared object; #111, #477), the SHARE-1 and SHARE-2 rows of spec/next/rules/12.tsv (the map-making function joins the map semantics; one target) and the map as a placed value made by `map_new` in the one-object design (C10)."}
{"id":"share-pos-map-release-reserve-one-object","target":{"kind":"run","exit":42},"rules":["SHARE-1","EXEC-2","PRE-1","PRE-2","SHARE-2"],"class":"new-case","why":"One-object form of share-pos-map-release-reserve (the stopped one-object branch's source of the case, with a new id): std::process::release_map_reserve takes the map itself and a memory meter: inside one atomic statement directly and through a callee, and inside another through a second handle, preserving entries and later insertion [SHARE-1, SHARE-2, PRE-2]. Rule map: SHARE-1 -> SHARE-1 (the state, read-only share and frozen object), EXEC-2 (creation, share and end of handles are the machine's), PRE-1 (the map and key-set function semantics are appendix A's), PRE-2 (release_map_reserve is appendix B's); PRE-2 -> PRE-2 (the host module record)."}
{"id":"share-neg-map-release-reserve-in-a-guard","removed":true,"replaced_by":["share-neg-map-release-reserve-in-a-guard-one-object"],"class":"tightened","why":"The old source is no longer a case of the redesigned language: it makes its map with `shared_map_new`. Its one-object form, share-neg-map-release-reserve-in-a-guard-one-object, keeps the case's point. Outside the four accept-to-reject classes of conclusion section 6; the ground is the chapter 12 row of section 5 (atomic statements, one statement one shared object; #111, #477), the SHARE-1 and SHARE-2 rows of spec/next/rules/12.tsv (the map-making function joins the map semantics; one target) and the map as a placed value made by `map_new` in the one-object design (C10)."}
{"id":"share-neg-map-release-reserve-in-a-guard-one-object","target":{"kind":"reject","rule":"SHARE-2"},"rules":["SHARE-2","PRE-2"],"class":"new-case","why":"One-object form of share-neg-map-release-reserve-in-a-guard (the stopped one-object branch's source of the case, with a new id): A guard calls release through a callee whose row reads the map the statement's binding names and writes the memory meter; that write violates SHARE-2. Rule map: PRE-2 -> PRE-2 (the host module record)."}
{"id":"share-neg-map-release-reserve-of-a-state","removed":true,"replaced_by":["share-neg-map-release-reserve-of-a-handle"],"class":"tightened","why":"The old source makes its map with `shared_map_new`, which the one-object design replaces by `map_new`; the one-object branch replaces the case by share-neg-map-release-reserve-of-a-handle, whose handle form is the point under its changed `release_map_reserve` record. Outside the four accept-to-reject classes of conclusion section 6; the ground is the chapter 12 row of section 5 (atomic statements, one statement one shared object; #111, #477), the SHARE-1 and SHARE-2 rows of spec/next/rules/12.tsv (the map-making function joins the map semantics; one target) and the map as a placed value made by `map_new` in the one-object design (C10)."}
{"id":"share-neg-map-release-reserve-of-a-handle","target":{"kind":"reject","rule":"TYPE-5"},"rules":["SHARE-1","EXEC-2","PRE-2","TYPE-5"],"class":"new-case","why":"A case of the one-object design (a map placed as an array element or field, entries of equal keys, held handles after a clear): std::process::release_map_reserve takes the map itself, so passing the Shared handle that holds it is a TYPE-5 error. Rule map: SHARE-1 -> SHARE-1 (the state, read-only share and frozen object), EXEC-2 (creation, share and end of handles are the machine's), PRE-2 (release_map_reserve is appendix B's); PRE-2 -> PRE-2 (the host module record)."}
{"id":"par3-pos-certificate-over-ordered-runs","target":{"kind":"accept"},"rules":["PAR-3","PAR-1","PAR-2","OWN-7"],"class":"new-case","why":"Snowghost form 1: the iterations pass runs of the items whose endpoints are data, ordered by a requirement (the end of one line is at most the start of the next); an `apart(i, j)` certificate without steps asks the one derivation to prove that two iterations' accesses are disjoint, and with the requirement it does."}
{"id":"par3-neg-certificate-over-sorted-starts","target":{"kind":"reject","rule":"PAR-3"},"rules":["PAR-3","PAR-1","PAR-2","OWN-7"],"class":"new-case","why":"The variant of par3-pos-certificate-over-ordered-runs whose requirement orders only the runs' starts: a run may reach into the next one, so two iterations may write one item and the certificate does not hold; PAR-3 rejects it at the certificate."}
{"id":"share-run-guard-deadline-through-a-cancel-watch-one-object","target":{"kind":"run","exit":7},"rules":["SHARE-2","SHARE-3","PRE-2","HOST-2","WAIT-2","EXEC-7","WAIT-3"],"class":"new-case","why":"One-object form of share-run-guard-deadline-through-a-cancel-watch: the guard reads a cancellation flag through a watch without holding the cancellation state, which the stopped one-object branch's `CancelWatch.fired` field gives; the draft's appendix B has no such field, so the draft front end cannot judge it before the flag is part of the host record. The recommended rewrite of a guard that waits for a time: a spawned context waits for the deadline with sleep_until and fires a cancellation source, and the guard reads that source's flag through a watch's `fired` without holding the cancellation state [PRE-2, Rule map: PRE-2 -> PRE-2 (the host module record), HOST-2 (when a host call completes); WAIT-2 -> WAIT-2 (strands, joins and legal waits), EXEC-7 (a host outcome is an input)."}
{"id":"cancel-guard-neg-disjunction-not-readiness-one-object","target":{"kind":"reject","rule":"REL-6"},"rules":["SHARE-2","REL-6","STATE-2","PRE-2"],"class":"new-case","why":"One-object form of cancel-guard-neg-disjunction-not-readiness: the guard reads a cancellation flag through a watch without holding the cancellation state, which the stopped one-object branch's `CancelWatch.fired` field gives; the draft's appendix B has no such field, so the draft front end cannot judge it before the flag is part of the host record. A fired cancellation makes bor(readiness, watch.fired) true while readiness is false. Rule map: FN-8 -> REL-6; PRE-2 -> PRE-2 (the host module record)."}
{"id": "share1-neg-frozen-range-wrong-value", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["SHARE-1", "EXEC-2", "DER-1", "EFF-2", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict is the manifest's and the draft rules reach it. Rule map: SHARE-1 -> SHARE-1 (the state, read-only share and frozen object), EXEC-2 (creation, share and end of handles are the machine's); EFF-2 -> EFF-2. The rejection the manifest cites as RANGE-3 is REL-6's: the range relation's instance is owed at the site its place's REL-3 row names and is not derived there. DER-1, the one derivation, rejects nothing."}
{"id": "share1-neg-frozen-range-type-invariant", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["SHARE-1", "EXEC-2", "REL-3", "REL-6", "DER-1"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict is the manifest's and the draft rules reach it. Rule map: SHARE-1 -> SHARE-1 (the state, read-only share and frozen object), EXEC-2 (creation, share and end of handles are the machine's); TYPE-11 -> REL-3, REL-6. The rejection the manifest cites as RANGE-3 is REL-6's: the range relation's instance is owed at the site its place's REL-3 row names and is not derived there. DER-1, the one derivation, rejects nothing."}
{"id":"share2-pos-binding-named-only-in-inactive-range-use-one-object","target":{"kind":"reject","rule":"PRF-1"},"rules":["PRF-1","DER-3","FN-2","SHARE-2"],"class":"now-redundant","why":"The invariant follows from the three requirements by the theory step alone, so the certificate's basis decides its target and the certificate is redundant, judged once for the written body [PRF-1, DER-3, FN-2]. share2-pos-binding-named-only-in-needed-inactive-range-use-one-object keeps the case's point with a certificate that is needed."}
{"id":"share2-pos-binding-named-only-in-inactive-apart-use-one-object","target":{"kind":"reject","rule":"PRF-1"},"rules":["PRF-1","PAR-3","DER-3","FN-2","SHARE-2"],"class":"now-redundant","why":"The loop's body writes nothing that two iterations share, so the basis decides the certificate's obligation with no step and the certificate is redundant, judged once for the written body [PRF-1, PAR-3, DER-3, FN-2]. share2-pos-binding-named-only-in-needed-inactive-apart-use-one-object keeps the case's point with a certificate that is needed."}
{"id":"share2-pos-binding-named-only-in-needed-inactive-apart-use-one-object","target":{"kind":"accept"},"rules":["SHARE-2","PRF-1","PRF-2","REL-1","REL-3","PAR-3","DER-1","FN-2","MSR-1"],"class":"new-case","why":"The point of share2-pos-binding-named-only-in-inactive-apart-use-one-object, whose own certificate is redundant, with a certificate that is needed: an atomic binding appears only as the argument of a separation certificate's step on a requirement that is inactive at Bool [REL-3, PRF-1]. The two rounds of automatic instances reach order, and the written instances of inv at the two iterations separate their writes [DER-1, PAR-3]."}
```

The two `par3-` sources are the natural spelling and the overlapping variant of Snowghost's form 1 (commit `a3e80b9`
of Snowghost-wf, `research/investigations/layout/par-forms/`), copied as they stand; the draft front end judges an
`apart` certificate by the active rules, which refuse both, so neither source has been run.

## The written forms of PAR-2

The conclusion's section 5 lists six revisions of PAR-2 that each added written forms. The new rule states them
once: the value written to a cell is the cell's previous value combined, by a row of the operation table that has an
accumulation identity, with a value that reads none of the accumulated cells [PAR-4]. Each form has a case; the
first two columns follow `spec/log.md`.

| Revision | Written form | Cases |
| --- | --- | --- |
| v0.81 | writes to the subtree of an element | `par2-pos-element-subtree-writes`, `par2-pos-paged-element-subtree` |
| v0.97 | element loops read the measures of the root they write | `par2-pos-affine-element-measure-read`, `par2-pos-range-origin-measure-read`, `par2-pos-indexed-measures` |
| v0.102 | indexed reductions, one case for each operation | `par2-pos-indexed-add-wrap`, `-multiply-wrap`, `-iand`, `-ior`, `-ixor`, `-imin`, `-imax`, `-band`, `-bor`, `-bxor` |
| v0.107 | the result put in a temporary | `par2-pos-indexed-temporary`; it is used twice, read or rebound: `par2-neg-indexed-temporary-twice`, `-root-read`, `-root-write`, `-index-write`, `-contribution-write`, `-chain`, `-rebound`, `-borrow` |
| v0.107 | unsigned `+sat`, and signed `+sat` excluded | `par2-pos-unsigned-saturating`, `par2-neg-signed-saturating` |
| v0.107 | marks and record fields | `par2-pos-indexed-marks`, `par2-pos-indexed-constant-mark`, `par2-pos-indexed-fields`, and the variants `par2-neg-indexed-mark-constants`, `-mark-operation`, `-mark-subscript-read`, `-field-whole-write`, `-field-sibling-read` |
| v0.114 | a copy of the cell in `let c`, used once | `par2-pos-indexed-copied-cell`; used twice, read at the root, or of another cell: `par2-neg-indexed-copied-cell-twice`, `-root-read`, `-wrong-cell` |
| v0.114 | the update made in a helper | `par2-pos-indexed-helper-call`, `par2-pos-indexed-aliased-updates`, and the variants `par2-neg-indexed-helper-*` |
| v0.121 | reads of sibling fields of the element | `par2-pos-affine-sibling-field-read` |
| new | a contribution that reads another accumulator | `par2-neg-indexed-contribution-read`, and the new `par2-run-sum-counts-reads-another-accumulator` |
| new | Snowghost's forms 4 and 5, the natural spelling | `par2-run-sum-counts-natural`, `par2-run-emit-fragments-natural`, and the variant `par2-run-emit-fragments-reads-the-previous-slot` |

A `par2-neg-` case is accepted and runs in order: a permission that is not granted changes no verdict, so no case of the
family rejects at PAR-1 or PAR-2. The four new `par2-run-` cases ran under the active compiler, sequentially and with the
`--par` lowering, and reached one status (0); the guard case `share-run-guard-over-two-fields-of-one-state` reached 9 in both.

## Permissions that the new rules give or refuse

Chapter 12 gives a permission no verdict, so a case can lock only the result of the loop it holds; whether the loop is
overlapped is asserted by the block that implements overlap permission (C9, `kernel/permission`), beside the active
checker, in the compiler test `the_drafts_permission_cases_get_their_stated_permissions`
(`compiler/src/semantic/tests/kernel_permission.rs`). Each row is what that test asserts, the PAR rule it rests on, and
whether the row is certain or inferred. Both `par3-` functions state a requirement, a fact source. The permission judges
a certificate in a state that has run the fact sources, so the ordered runs' certificate holds and gives its loop's
permission, and the sorted starts' rejects. Without its certificate a loop is judged in a state without the fact
sources, so the first of the two rows without one stays inferred.

| Case | Loop | Permission | Rests on |
| --- | --- | --- | --- |
| `par2-run-sum-counts-natural` | `sum_scalars` and `sum_fields` | given | each cell is written by unsigned `+sat` with a value that reads no accumulated cell: a pair of accumulating accesses [PAR-1], accumulation by values [PAR-4], identity 0; certain |
| `par2-run-sum-counts-reads-another-accumulator` | `sum_scalars` and `sum_fields` | not given | the value added to `entries` reads `contexts`, an accumulated cell, so [PAR-4] gives no accumulation and the iterations' accesses to it overlap [PAR-1]; certain |
| `par2-run-emit-fragments-natural` | `emit_fragments` | not given | the loop's call counts as `place_back`'s declared row [EFF-5], which writes `out^.inner.len`, so the two iterations' writes of it meet [PAR-1]; certain |
| `par2-run-emit-fragments-reads-the-previous-slot` | `emit_fragments` | not given | an iteration reads the slot the previous one wrote, so a write and a read overlap [PAR-1]; certain |
| `par3-pos-certificate-over-ordered-runs` without its `apart` certificate | `align_lines` | given only where the derivation proves the ordered runs apart from the requirement; inferred | [PAR-1], [PAR-2]; with the certificate, [PAR-3] asks the derivation for the same proof |
| `par3-neg-certificate-over-sorted-starts` without its certificate | `align_lines` | not given | the requirement orders only the runs' starts, so two runs may share an item [PAR-1] |

The docs of the two `par2-run-` variants say that no permission is granted; the doc of the `par3-neg-` source says that
its certificate does not hold.

## The written forms under accumulation by values

C9 (`kernel/permission`) judges each case of the table "The written forms of PAR-2" by the draft's [PAR-4], and a
compiler test (`the_named_cases_accumulate_as_par4_reads_them`, `compiler/src/driver/tests/kernel_corpus.rs`) asserts
what it gives. [PAR-4] judges a write by the value it writes and a read by where its value goes, and leaves to [PAR-1]
every access that is not of the accumulated cell; so a `par2-neg-` variant that differs from its positive case only in
how the update is spelled, or in an access of another place, is granted, where the active rule, which judged the
spelling, refused it. A grant that the active checker does not give changes no verdict and is only counted
(decision `ledger-pairs-only-permission-regressions`).

| Case | Under [PAR-4] | Ground |
| --- | --- | --- |
| `par2-neg-indexed-temporary-twice` | granted, `+wrap` | the copy `duplicate` is a binding the iteration declares and never reads, so the cell's value reaches only the write |
| `par2-neg-indexed-temporary-root-read` | granted, `+wrap` | the read of `cells.inner.len` is a measure, disjoint from every element [OWN-7] |
| `par2-neg-indexed-temporary-root-write` | granted, `+wrap` | `cells.inner[1_u64]` and `cells.inner[0_u64]` are two cells, each written by `+wrap` |
| `par2-neg-indexed-temporary-contribution-write` | granted, `+wrap` | the value added is the one `amount` held at the read; the later write of `amount`, a binding of the iteration, does not change it |
| `par2-neg-indexed-temporary-chain` | granted, `+wrap` | `forwarded` holds the row's result, equal by value [EXEC-1] |
| `par2-neg-indexed-temporary-rebound` | granted, `+wrap` | writing `updated` after the cell's write changes no value the cell's write took |
| `par2-neg-indexed-temporary-borrow` | granted, `+wrap` | a borrow forms no access of its referent [PAR-1] |
| `par2-neg-indexed-temporary-index-write` | not granted | the write of `cells.inner[1_u64]` writes a value read from `cells.inner[0_u64]`, which is no row applied to that cell's value |
| `par2-neg-indexed-mark-constants` | granted, marks | `cells[0_u64]` and `cells[1_u64]` are two cells, each with one marked value |
| `par2-neg-indexed-mark-operation` | granted, a mark and `+wrap` | the mark and the operation write two cells |
| `par2-neg-indexed-field-whole-write` | granted, `+wrap` and a mark | `rows[1_u64]` is written whole with one value built of constants, a mark, and is disjoint from `rows[0_u64].count` |
| `par2-neg-indexed-field-sibling-read` | granted, `+wrap` | the read of `rows[0_u64].tag` is disjoint from `rows[0_u64].count` |
| `par2-neg-indexed-copied-cell-twice` | granted, `+wrap` | as `-temporary-twice`, for the cell's value copied before the row |
| `par2-neg-indexed-contribution-read` | granted, `+wrap` | `cells.inner[1_u64]` is no cell the members accumulate, so the contribution may read it |
| `par2-neg-indexed-copied-cell-root-read` | not granted | the one derivation does not prove `i % 2_u64` apart from 3, since it opens an operation's result only as a constant |
| `par2-neg-indexed-copied-cell-wrong-cell`, `par2-neg-indexed-mark-subscript-read`, `par2-neg-signed-saturating` | not granted | the write is no row applied to the cell's own value; the subscript reads the cell; signed `+sat` has no identity [OP-17] |
| `par2-pos-indexed-marks` | granted, marks | `one`, `also_one` and `1_u8` are one value [EXEC-1]: a const item reads as its value |

Through a call, [PAR-4] accumulates a write only where the callee reads the referent only as its accumulations' old
values. Every `par2-neg-indexed-helper-` case's loop is refused, as its name says, though for its own reasons: two rows
on one cell (`-aliased-operations`), a read of the cell that reaches no accumulation (`-aliased-read`), a callee that
reads the referent's length to guard its element (`-argument-read`, `-check-before-update`, `-mixed-operations`, where
`-check-before-update` also branches on the cell's value), a callee that calls itself (`-recursive`), and a written
value that is no accumulation (`-unsummarized`). The length read refuses `par2-pos-indexed-helper-call` too, and with
it the ledger's PAR-2 pairs of that case; whether a read of a measure should keep a helper's accumulation is a question
for chapter 12.

## Cases of other families that the one-object rules change

Each line lists the cases for the T item of its first rule. The first group calls `shared_map_new`; the second name a
second target of an atomic statement (the list of `ONE-OBJECT.md`, "A second target"); the stopped branch's own cases
`own13-pos-map-entry-matched-through-reference` and `own13-neg-map-entry-matched-as-own-place` (T6), `type9-*` (T4),
`gram4-neg-atomic-two-targets` (T8), `type11-neg-atomic-rebound-binder` and `type11-neg-range-atomic-rebound-binder` (T4:
a block that rebinds its binding writes the shared state and then points at a local value) and the `cancel-guard-*` flag
cases (T8) are for their own T items too.

- T3, second target: `fn8-neg-guard-through-rebound-atomic-binder`, `fn8-pos-guard-through-alias-of-rebound-atomic-binder`, `hold-neg-joined-unheld-alias`, `hold-neg-write-after-call`, `hold-pos-joined-held-alias`, `snapshot-neg-local-cut`, `snapshot-neg-projected-write`, `snapshot-neg-shared-write`, `snapshot-pos-forwarded-capture`, `snapshot-pos-function-actual`
- T3, shared_map_new: `inv1-neg-key-set-scan-stale-length`, `inv1-pos-key-set-entry-length-call`
- T4, second target: `range3-neg-atomic-range-alias-conditional`, `range3-neg-atomic-range-alias-helper-write`, `range3-neg-atomic-range-alias-intermediate`, `range3-neg-atomic-range-alias-intermediate-reference-handles`, `range3-neg-atomic-range-alias-partial-partition`, `type11-neg-range-atomic-alias-break-distinct`, `type11-neg-range-atomic-alias-continue-distinct`, `type11-neg-range-atomic-alias-fallthrough-distinct`, `type11-neg-range-atomic-alias-give-distinct`, `type11-neg-range-atomic-alias-propagate-distinct`, `type11-neg-range-atomic-alias-rebound-target`, `type11-neg-range-atomic-alias-return-distinct`, `type11-pos-range-atomic-alias-break-reset`, `type11-pos-range-atomic-alias-conditional-reset`, `type11-pos-range-atomic-alias-continue-reset`, `type11-pos-range-atomic-alias-give-reset`, `type11-pos-range-atomic-alias-helper-reset`, `type11-pos-range-atomic-alias-mixed-types`, `type11-pos-range-atomic-alias-propagate-reset`, `type11-pos-range-atomic-alias-readonly`, `type11-pos-range-atomic-alias-reset`, `type11-pos-range-atomic-alias-reset-reference-handles`, `type11-pos-range-atomic-alias-return-reset`
- T4, shared_map_new: `share-neg-map-key-computed-in-block`, `share-pos-map-handle-in-an-entry`, `shared-read-run-map-selections`, `type7-neg-atomic-entries-implicit-header-measure`, `type7-neg-atomic-entries-implicit-index`, `type9-neg-map-entry-value`, `type9-neg-map-type-argument-in-a-result`, `type9-pos-map-type-argument-behind-a-handle` (done: its one-object form is in `t4.jsonl`)
- T5, shared_map_new: `share-neg-map-entries-past-the-set`, `share-neg-map-entries-place-not-borrowed`, `share-neg-map-key-set-holder-offset`, `share-neg-map-moved-key-set-offset`, `share-neg-map-reference-key-set-offset`, `share-neg-map-subscript-offset-not-a-key`, `share-pos-map-entry-swapped`
- T6, second target: `eff5-neg-contract-atomic-targets`, `eff5-pos-contract-atomic-disjoint-fields`
- T6, shared_map_new: `eff1-pos-entries-indexed-payload-row`, `own13-pos-shared-map-entry-matched-through-reference`, `share-neg-map-clear-invalidates-entries`, `share-neg-map-entries-as-a-range`, `share-neg-map-entry-after-swap`, `share-neg-map-key-write-invalidates-payload`, `share-neg-map-row-write-invalidates-entry`, `share-neg-map-scan-invalidates-entries-over-its-set`, `share-neg-map-scan-within-invalidates-entries`
- T8, second target: `cancel-guard-run-never`, `cancel-guard-run-readiness`, `cancel-guard-run-views-agree`, `snapshot-neg-frozen`, `snapshot-neg-generic-resource`, `snapshot-neg-host-handle`, `snapshot-neg-inactive-payload`, `snapshot-neg-shared`, `snapshot-neg-shared-read`, `snapshot-pos-generic-resource-free`, `snapshot-pos-held-capture`, `snapshot-pos-owned-closure`, `snapshot-pos-readonly-alias`
- T8, shared_map_new: `share-pos-map-release-reserve-read-handle`

The two cases of the stopped branch that rebind an atomic statement's binding are for T4, since their first rule is
TYPE-11. Their lines in the branch's manifest give the lead; the draft front end reached the branch's verdict (reject
TYPE-11) on both, which the rule map names REL-6 (a type invariant not derived at an exit). T4 takes the lines as they
stand or chooses otherwise; their sources are the branch's, `git show
origin/one-object-core:tests/conformance/cases/<id>.wf`.

```jsonl
{"id":"type11-neg-atomic-rebound-binder","target":{"kind":"reject","rule":"REL-6"},"rules":["REL-3","REL-6","SHARE-2","REF-1"],"class":"new-case","why":"The affine form of a rebound binding: the block makes the state's low equal its high, rebinds a to a local value and writes an ordered pair through a; the current binding is ordered, the state is not, and the invariant is owed on leaving the block."}
{"id":"type11-neg-range-atomic-rebound-binder","target":{"kind":"reject","rule":"REL-6"},"rules":["REL-3","REL-6","DER-1","SHARE-2","REF-1"],"class":"new-case","why":"The range form: writing one through a, rebinding a to a local value and writing zero through a leaves the current binding healthy while the state holds one, so the invariant fails on leaving the block."}
```
