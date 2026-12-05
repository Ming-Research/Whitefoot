# One shared object per atomic statement: what the stopped branch holds

This record belongs to item 477 (block C10 of [the skeleton](SKELETON.md)). It
holds what was measured on 2026-12-05, on main at a8a50977f, about the branch
`one-object-core` (the stopped pull request 523, head fd2a01fe1) and about the
front end it has to enter. Its readers are the works that bring that code to
main and item 487, which re-judges the shared-state cases. Nothing here is an
implemented capability of main.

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
