# A trial switch to the draft's rules

Question: if the draft's rules decided every verdict today, which existing
tests and conformance cases would fail, why, and which open item resolves each?

This is a measurement on 2026-12-26 of 366f7d4da, a commit of the branch of
#2155 that contains #1955. It changes no verdict: the trial was a throw-away
commit that never merges. It replaces the trial of 2026-12-25 on 20cd8823b,
whose files are in this directory's history.

## Method

`trial.patch` is the trial commit as a patch. Every ordinary entry of the
compiler (`check`, the module entries, the source bundles and the driver's
front end) passes `RuleSet::Draft` where it passed `RuleSet::Active`. Each
function that keeps the active checker's verdict is noted with the reason. The
manifest, the tests and their expected values are unchanged, so a failure is a
difference between today's expected value and the draft's answer.

Run 51970864839 on the commit 4b19654ac ran the library tests in six shards,
the conformance walk in three, the receipts test, and the program and
command-line tests, each to its end (`--no-fail-fast`). The longest took 407 s.

A test program stops at its first rejection, so a program listed under one
cause may have others behind it.

## Conformance cases

4,059 cases were walked: 2,896 as the manifest says, 1,163 otherwise.
`conformance-differences.tsv` names each of the 1,163 and the item that
resolves it.

| Cases | Standing | Resolved by |
| --- | --- | --- |
| 1,162 | a ledger entry gives the new verdict | the switch (#480), which writes the ledger into the manifest |
| 1 | a ready line, `range2-neg-ordinary-variable-product` | the work its line names |

No case differs without a line. Every ledger entry judged in the walk has its
verdict, and 27 rejections meet their target only through the rule map. At
the commit measured, that is: with #2146's citations none does any more.

## Tests

315 tests fail: 272 library tests, the receipts test and the corpus walk, and
41 of the program and command-line tests. `failed-tests.tsv` names each with
its cause, assigned by a script from the first lines of the failure's text, and
the item that resolves it.

| Tests | Cause | Resolved by |
| --- | --- | --- |
| 102 | the program names `shared_map_new`, or another library name the draft does not declare | the switch |
| 73 | the test pins an active rule id, diagnostic text or active verdict | the switch |
| 51 | the draft's own tests, which also assert the active verdict | the switch, which deletes the active half |
| 26 | the test compares the two checkers or states the active rules | the switch, which deletes the comparison |
| 15 | an atomic statement with several changing targets, or an entry target (SHARE-2) | the switch |
| 13 | the test pins an explanation or repair that only the active checker's results give | #2155, then the rule ids at the switch |
| 11 | a requirement that is a bare Bool, or another form REL-5 refuses | the switch |
| 9 | the program or a clause of it does not parse with the draft's grammar | the switch |
| 8 | the program has a condition the draft proves, so redundant (OP-5) | the switch |
| 3 | a step form the draft drops (PRF-1) | the switch |
| 2 | an effect row out of the draft's canonical order (EFF-1) | the switch |
| 2 | the conformance walk and the walk with receipts, above | the switch |

`an_entry_arm_beside_leaf_arms_is_judged_on_its_own` expects REF-2, and the
draft's rules accept the program. It stores a `u64` leaf while a cursor of
unknown depth points into the same map entry. The draft's REF-2 says a store to
a primitive leaf preserves such a cursor, so the acceptance looks right; this
is a reading, not a run of the program.

## Functions that keep the active verdict

At this commit a function the new checker does not decide keeps the active
verdict. #2155 gives each of these an outcome of the draft's own.

| Reason | Functions |
| --- | --- |
| no run of the new checker | functions without a body, and functions settled from a receipt |
| a postcondition no exit selects | cases about exactly that, which are rejected |
| an unanswered record: a subscript's bound, a call's requirement, an atomic exit's invariant, a local invariant | `probe` and `kept` of the draft's own tests, whose type invariant concludes a domain query |
| a fact source that did not form | one `main` of the conformance cases |
| a state that did not form | `hand`, one function of a library test |

## A certificate step over the node limit

A step's relation is formed over at most 4096 nodes [REL-2]. The active checker
refuses a step of 2050 terms or more first, both sides counted together, and
that rejection, "exceeds the fixed formation capacity", still stands under the
draft's rules. A step of 2049 terms is the one size the draft refuses itself:
its rejection says how to write the sum as one product. When #480 deletes the
active checker, a longer step must print that repair too
(`driver/pinned_repairs/draft_oversized.rs`).

## What lowering reads from code the switch deletes

`semantic/permission.rs` and `semantic/loop_permission.rs` hold the active
overlap judgment and also data only lowering reads: `written_places`,
`actualization`, `indexed` and `storage_pairs`. The new checker's `Permissions`
(`semantic/kernel/permission.rs`) holds none of them. #2079 gives
`written_places` another source; #2102 moves the other three.

## Limits

Firn, Halo and Snowghost were not compiled. The runtime's C tests, the
sanitizers and the Lean models do not depend on which rules decide and were
not run. No time was measured.
