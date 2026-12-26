# Written proof gaps, reproduced (#1974)

What the research of #1974 saw on main at `8d1aee757`. Each program here was
compiled by both rule sets: *active* is the checker of `spec/kernel-spec.md`,
*draft* the one of `spec/next/kernel-spec.md`. The programs that become
conformance cases moved to `tests/conformance/next/cases/`, whose name the
table gives; this record keeps the rest and the work counts. The columns are
what main gave before the change of #1974.

A *trial* is an experimental change of the draft's checker behind a flag. The
trials are in commit `c9618aaca` of this work's history and were removed after
it.

| program | active | draft | draft with the trial |
|---|---|---|---|
| `p2-range-same`, `p2-range-le` | PRF-1 | PRF-1, a repeated step | |
| `prf1-neg-a-range-step-repeats-with-its-equality-swapped` | PRF-1 | REL-6: not judged a repeat | |
| `p4-loop-unchanged` | RANGE-1 | REL-5 condition 2 | |
| `der1-pos-a-sum-over-two-values-one-three-way-join-gives` | INV-1 | accepted | |
| `der1-neg-a-sum-one-arm-of-a-three-way-join-exceeds` | INV-1 | REL-6 | |
| `p5-name-range` | accepted | accepted | |
| `p5-guarded-range`, `p5-differ-range` | accepted | REL-6 | REL-6 (rule names) |
| `p5-guarded-restated` | accepted | accepted | |
| `op4-pos-one-map-entry-read-twice-by-one-byte-key` | OP-2 | OP-17 | accepted (key content) |
| `op4-pos-one-field-map-entry-read-twice-by-one-byte-key`, `op4-pos-one-field-map-entry-read-again-below-its-own-read`, `pre1-neg-two-selections-by-one-key-set` | TYPE-9 | OP-17 | accepted (key content) |
| `op4-neg-a-map-entry-written-between-two-reads-by-one-key`, `op4-neg-a-map-key-s-bytes-written-between-two-reads`, `op4-neg-a-map-key-parameter-s-bytes-written-between-two-reads`, `op4-neg-two-map-keys-that-may-differ` | TYPE-9 | OP-17 | OP-17 |
| `op4-neg-one-map-key-in-two-atomic-statements` | OP-2 | OP-17 | OP-17 |
| `ref4-pos-a-page-reference-s-length-is-the-page-s`, `ref4-pos-an-index-a-call-bounds-by-a-page-reference` | INV-1, FN-8 | accepted | |
| `ref4-neg-a-page-that-may-grow-after-its-reference` | refused | REL-6 | |
| `p8-all-take-back`, `p8-all-user`, `p8-all-user-held` | EFF-5 | EFF-5 | accepted (`all`), by active too |
| `p8-two-maybe-one`, `p8-all-and-segment` | EFF-5 | EFF-5 | EFF-5 |
| `p8-range-user` | accepted | accepted | |

The key content trial also gave a key set's selection the set's content, so it
accepted `pre1-neg-two-selections-by-one-key-set`. The draft refuses that program by design: each
formation of `&m^[ks]` captures a selection of its own (PRE-1, decision
`positions-separate-entries-of-one-selection`). Only the results for byte-run
keys support a change.

The `p8-*` programs are kept for #2060, which is to accept those the trial does.

## The lengths of joined references

A reference variable takes `ps` or `qs` in the arms of each branch, whose
lengths are at least `ys^.len`, and a later relation needs the joined lengths.
Without bounds on those lengths the relation over two or more of them is
open; with bounds it is proved. The counts are calls of the theory step.

| joins | without bounds | with bounds | the same program over integers |
|---|---|---|---|
| 4 | 12 | 57 | 57 |
| 8 | 20 | 113 | 113 |
| 16 | 36 | 225 | 225 |
| 32 | 68 | 449 | 449 |

Over the 3,546 cases of the corpus the joins bound 85 such lengths. No verdict
of the ledger, the active corpus or the compiler's library tests changes with
the bounds, or with the trials of the key's content, `all` and rule names. Two
pinned diagnostics change their wording with the key's content: a key is named
as a value a parameter held at entry.

With a key's content, a test of an entry after a write by the same key is
decided (OP-5). Of the 42 programs in `tests/programs/next/`, three tested a
literal they had just written: `map_values`, `map_references_held` and
`map_entries_inner_references`. They now write the result of a call, whose
signature says nothing of it, so their runs still compare the entry. The cases
`op5-neg-a-map-entry-tested-after-its-write-by-the-same-key` and
`op5-pos-a-map-entry-tested-after-a-write-of-an-unstated-value` hold the two
forms.

A key keeps its value across a write whose constant positions do not meet its
bytes. The state now reads any element that way, as it already did across a
write at another constant index, so a test of such an element against the value
it was given is decided too. A position a named const gives settles nothing
alone: its value is a fact of its declaration, which the derivation opens. The
draft's STATE-3 states it once for both, and
the `op5-…` cases on an element beside a write and the
`op4-neg-a-map-key-whose-…` cases hold its boundaries. Two cases of the active corpus test one:
`own7-pos-two-row-ranges-separate` and `share-pos-key-set-read-key`. The draft
refuses them at OP-5, and each has a pair, `<case>-test-undecided`, that runs.

The work of the draft's checker over the corpus, with the compiler of main at
`4361da7d2` and with the change's, over the same cases (run 51865877693):

| count | before | after |
|---|---|---|
| theory calls | 789,196 | 788,894 |
| literals handed to them | 11,553,452 | 11,545,379 |
| probes, trials | 397,094, 35,416 | 396,574, 35,416 |
| obligations the shortcut proves | 53,580 | 53,600 |

The Lean state model bounds the same lengths (`lengthPlace` in
`proof/Whitefoot/StateJoin.lean`). Its proofs hold with no statement changed,
and `proof/Fixtures/JoinRunLengths.lean` derives the sum of two joined lengths
and does not where one arm states nothing (run 51780597492 on `6cad55c54`).

## One choice per join in the Lean model

Commit `d533d9a3f` of this work's history tried it.
The completed problem keeps one choice per joined value; where the decision
reads the choices (`Elab.ctxWith`, `Elab.undecided`), those of one join become
one, whose cases each join the cases of one input. `St`, `elaborate` and every
statement of `DerivationStatements.lean` stay as they are. One theorem's proof
changes (`derDecisionSound`), by four new lemmas. The Lean build with every
fixture passes, the three-arms problem is derived for the bound 6 and not for
5 in all seven orders, and the theorem, conformance, run and syntax stages
pass (run 51765506052, whose one failure is that the trial's fixture was not
listed in `Fixtures.lean`).
