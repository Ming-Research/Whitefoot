# Written proof gaps, reproduced (#1974)

What the research of #1974 saw on main at `8d1aee757`. Each program here was
compiled by both rule sets: *active* is the checker of `spec/kernel-spec.md`,
*draft* the one of `spec/next/kernel-spec.md`. The programs that become
conformance cases move to `tests/conformance/next/cases/`; this record keeps
the rest and the work counts.

A *trial* is an experimental change of the draft's checker behind a flag. The
trials are in commit `c9618aaca` of this work's history and were removed after
it.

| program | active | draft | draft with the trial |
|---|---|---|---|
| `p2-range-same`, `p2-range-le` | PRF-1 | PRF-1, a repeated step | |
| `p2-range-swap` | PRF-1 | REL-6: not judged a repeat | |
| `p4-loop-unchanged` | RANGE-1 | REL-5 condition 2 | |
| `p5-three-arms-holds` | INV-1 | accepted | |
| `p5-three-arms-fails` | INV-1 | REL-6 | |
| `p5-name-range` | accepted | accepted | |
| `p5-guarded-range`, `p5-differ-range` | accepted | REL-6 | REL-6 (rule names) |
| `p5-guarded-restated` | accepted | accepted | |
| `p6-map-twice` | OP-2 | OP-17 | accepted (key content) |
| `p6-field-twice`, `p6-field-twice-nested`, `p6-keyset-twice` | TYPE-9 | OP-17 | accepted (key content) |
| `p6-field-written-between`, `p6-key-bytes-written-between`, `p6-key-param-bytes-written-between`, `p6-other-key` | TYPE-9 | OP-17 | OP-17 |
| `p6-shared-two-statements` | OP-2 | OP-17 | OP-17 |
| `p7-two-reads`, `p7-index-after-call` | INV-1, FN-8 | accepted | |
| `p7-after-growth` | refused | REL-6 | |
| `p8-all-take-back`, `p8-all-user`, `p8-all-user-held` | EFF-5 | EFF-5 | accepted (`all`), by active too |
| `p8-two-maybe-one`, `p8-all-and-segment` | EFF-5 | EFF-5 | EFF-5 |
| `p8-range-user` | accepted | accepted | |

The key content trial also gave a key set's selection the set's content, so it
accepted `p6-keyset-twice`. The draft refuses that program by design: each
formation of `&m^[ks]` captures a selection of its own (PRE-1, decision
`positions-separate-entries-of-one-selection`). Only the results for byte-run
keys support a change.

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

## One choice per join in the Lean model

Commit `d533d9a3f` of this work's history tries it and was reverted after it.
The completed problem keeps one choice per joined value; where the decision
reads the choices (`Elab.ctxWith`, `Elab.undecided`), those of one join become
one, whose cases each join the cases of one input. `St`, `elaborate` and every
statement of `DerivationStatements.lean` stay as they are. One theorem's proof
changes (`derDecisionSound`), by four new lemmas. The Lean build with every
fixture passes, the three-arms problem is derived for the bound 6 and not for
5 in all seven orders, and the theorem, conformance, run and syntax stages
pass (run 51765506052, whose one failure is that the trial's fixture was not
listed in `Fixtures.lean`).
