# A trial switch to the draft's rules

Question: if the draft's rules decided every verdict today, which existing
tests and conformance cases would fail, why, and which open item resolves each?

This is a measurement of `main` at 20cd8823b on 2026-12-25. It changes no
verdict: the trial was two throw-away commits that never merge.

## Method

`trial.patch` is the second trial commit as a patch. Every ordinary entry of
the compiler (`check`, the module entries, the source bundles and the driver's
front end) passes `RuleSet::Draft` where it passed `RuleSet::Active`. Each
function that keeps the active checker's verdict is noted with the reason. The
manifest, the tests and their expected values are unchanged, so a failure is a
difference between today's expected value and the draft's answer.

| Run | Commit | What it ran |
| --- | --- | --- |
| 51887780620 | 61d1bcdae | the library tests, the conformance walk, the receipts test; `rest` stopped at its first failing binary |
| 51888807597 | 919451f8e | the walk again, with the ledger's lists, and `rest` with `--no-fail-fast` |

A test program stops at its first rejection, so a program listed under one
cause may have others behind it.

## Conformance cases

3,725 cases were walked: 2,880 as the manifest says, 845 otherwise.
`conformance-differences.tsv` names each of the 845 and the item that resolves it.

| Cases | Standing | Resolved by |
| --- | --- | --- |
| 838 | a ledger entry gives the new verdict | the switch (#480), which writes the ledger into the manifest |
| 1 | a ready line, `range2-neg-ordinary-variable-product` | the work its line names |
| 3 | neither; accepted, though they read through an ended reference in a range conclusion or guard: `ref2-neg-range-conclusion-after-clear`, `ref2-neg-range-guard-after-clear`, `ref2-neg-range-header-reads-a-body-local-after-continue` | #2036 |
| 3 | neither; still rejected, by another rule: `type7-neg-range-referent-range-move` and `type7-neg-range-referent-range-borrow` (REL-5), `ref2-neg-target-entries-length-after-its-key-set-is-written` (SHARE-2) | #2079, which adds their entries |

The last six were unknown before. The ledger's test judges only cases that have
an entry, and 680 manifest cases have no entry and no ready line, because the
rule map says their verdict stands. No test asked the draft's rules about them.

## Tests

336 tests fail: 280 library tests, the receipts test, and 55 of the program and
command-line tests. `failed-tests.tsv` names each with its cause, assigned by a
script from the failure's text, and the item that resolves it.

| Tests | Cause | Resolved by |
| --- | --- | --- |
| 91 | the program makes its map with `shared_map_new`, which the draft's prelude does not declare | the switch: `map_new` does not exist under the active rules |
| 63 | the test pins an active rule id or diagnostic text, such as FN-9 where the draft cites REL-6 | the switch |
| 51 | the program has a condition the draft proves, so redundant (OP-5) | #2103, where a form both rule sets accept exists; the rest at the switch |
| 38 | the draft's own tests, which also assert the active verdict | the switch, which deletes the active half |
| 31 | an effect row out of the draft's canonical order (EFF-1) | #2103, likewise |
| 20 | the test compares the two checkers or states the active command line | the switch, which deletes the comparison |
| 13 | an atomic statement with several changing targets, or an entry target (SHARE-2) | the switch, then #1779 |
| 9 | a requirement that is a bare Bool, or another form REL-5 refuses | the switch |
| 2 | a step form the draft drops (PRF-1) | the switch |
| 18 | read one by one, below | the switch |

The 18: eleven assert an active rule id or an active acceptance and print no
diagnostic; the four receipt tests expect FN-8 or FN-9 where REL-6 is cited;
`a_folded_row_is_not_offered_as_the_row_a_body_exhibits` has a different
diagnostic. `base64_has_typed_results_and_no_host_allocation` is refused at
FN-8 at a `define`, which by reading is the wrapping arithmetic REL-1 does not
admit (guess, not rerun with another form).
`full_array_zero_extents_and_zero_byte_elements_execute_without_payload_access`
is refused at TYPE-2, whose containment rule the draft changes for empty
arrays.

One test differs in a way worth a second look.
`an_entry_arm_beside_leaf_arms_is_judged_on_its_own` expects REF-2, and the
draft's rules accept the program. It stores a `u64` leaf while a cursor of
unknown depth points into the same map entry. The draft's REF-2 says a store to
a primitive leaf preserves such a cursor, so the acceptance looks right; this
is a reading, not a run of the program.

## Functions that keep the active verdict

Under the draft's rules a function the new checker cannot decide keeps the
active verdict. Library, prelude and test functions without a body are left
out here.

| Reason | Functions | Resolved by |
| --- | --- | --- |
| a fact source that did not form | the 40 or so standard functions that call a function parameter, and tests like them | #1955 |
| a step the draft does not admit (`use 2 times`, a bare name) | `grow_vector_truncate`, `priority_queue_sift_sink_indexed` and cases about such steps | the switch |
| a call requirement of a function parameter | `relay`, `twice`, `use_reader`, `measure`, `round` | #1955 |
| a postcondition no exit selects | cases about exactly that | none needed: the function is rejected |

## The ledger

| Count | #2079's text | main at 20cd8823b |
| --- | --- | --- |
| ready lines | 178 | 150 |
| manifest cases that owe an entry | 49 | 42 |
| rejections that meet their target only through the rule map | 222 | 260 |
| ready lines whose target is reached | | 1, `const2-neg-enum-const-with-a-window-payload`, which its line said to keep; it is in the ledger since #1946 |

`map-only.tsv` lists the 260: the case, the rule id the compiler cites, the
target's id and how many destinations the cited id has. They form 34 pairs of
ids. 64 of them, those that go from FN-8, FN-9, INV-1, RANGE-1, TYPE-11 or
CALL-4 to a REL rule, come from the active formation judging a clause first,
which #1946 changed; the other 196 are citations alone, which #2079 changed.

Item 2146 had the draft's rules cite REL-5 for a relation the active code finds
not formed, with the relation's place and the condition it fails. Four
rejections still meet their target only through the map, and #1955 answers
them: `fn9-neg-recursive-cross-module-member-return`,
`fn9-neg-recursive-formal-stronger-actual`,
`type11-neg-formal-written-length-strengthening` and
`type11-neg-interface-bound-call`.

22 ready lines wait for a front end that reads the draft's grammar. Under
`RuleSet::Draft` the compiler still parses with the active grammar. #2101 changes
that.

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
