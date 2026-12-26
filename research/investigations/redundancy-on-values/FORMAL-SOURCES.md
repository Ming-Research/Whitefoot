# Branch conditions judged on the formal fact sources

Item #1956. Under the draft's rules the new checker judges every branch
condition [OP-5] by the basis [DER-3] on the facts of `kernel/sources`, at the
end of the condition's block and before its edges' facts. This record compares
its answers with the active checker's, one condition at a time, and lists what
waits for the switch (#480).

Method: the condition is decided true where the basis finds the facts with the
literals of its false edge [STATE-2] contradictory, where a fact states it
under no condition, or where its parts settle it, and false the other way
round. It is admitted where the facts alone are contradictory. A generic body
is judged at its template only [FN-2].

## Counts

| Set | Both admit | Both decide | Only the new decides | Only the active decides | At a template |
| --- | --- | --- | --- | --- | --- |
| `tests/conformance/cases` | 3642 | 17 | 202 | 1 | 133 |
| `tests/conformance/next/cases` | 1549 | 1 | 20 | 0 | 2 |
| `tests/programs` | 3010 | 0 | 15 | 0 | 1229 |
| `lib/std`, every module | 197 | 0 | 0 | 0 | 40 |

Run 51590811196, commit 7e1a93db0. "At a template" is a condition of a
concrete instance, which the new checker judges once, at the template.

The commit holds #1825, by which a construction function's result has the value
it was given. The new checker therefore decides 61 conditions more than in the
run before it (51588056723, commit 902063164): 40 in the first set, 14 in the
draft's cases and 7 in the programs. Twelve of the 14 are in seven cases that
this item then rewrote so that their tests stay open; the table of differences
leaves them out.

#1841 later added a case with one more condition of the kind, 203 in the first
set (run 51766221017): `v == 0_u64` in
`eff5-pos-captured-length-outlives-the-replaced-window`, where `v` is an
element of an array filled with 0. The table of differences does not list it.

Twenty-two conditions are in no column, the same in both runs:

- 20 in the module `data` of `mod1-pos-ordered-graph-and-entries`,
  `mod4-pos-aliases`, `mod5-neg-missing-edge` and
  `mod7-pos-spelling-and-define-sharing-may-differ`, for which the recording
  holds no answer of the active checker. The new checker admits all 20. The
  active one accepts three of the programs, so it admits their conditions too,
  and it rejects the other at MOD-5. Why the recording has no answer was not
  traced.
- One in `rel4-pos-a-page-length-in-an-ensures`, which the active checker
  refuses as unsupported before it judges the function. The new one admits it.
- One in `share-pos-map-scan-within-long-keys`, which the new checker leaves
  unanswered. By reading, it is `buffer != expected` over 65,536 elements, more
  parts than the checker lists.

One case is left out, `rel6-neg-instances-of-two-rounds-past-the-ceiling`. The
new checker does not finish it within 3000 s
([checker-case-counts](../checker-case-counts/)).

Downstream, at the commits `.github/measure-programs.pin` names (run
51590811196, commit 7e1a93db0):

| Program | Records both answered | Only the new decides | Only the active decides | Redundant certificates | Literals of the condition judgments, of all |
| --- | --- | --- | --- | --- | --- |
| Firn | 19,019 | 2 | 0 | 0 | 1,092,732 of 4,171,700 |
| Halo | 11,168 | 0 | 0 | 0 | 528,917 of 1,614,276 |
| Snowghost | 25,638 | 9 | 0 | 1 | 848,911 of 4,179,950 |

These rows were taken before #1749 changed the derivation and how the theory
step reads a nested combination [DER-1, DER-3], and were not taken again.

No function of the three went unjudged. The literals count the theory
work [DER-3] of the new derivation; the conditions, their deciding facts
included, take less than all its other questions in each program.
Snowghost has 11 records with no answer, all local invariants whose
certificate has a step the draft's grammar does not admit: ten decimal
multiplicities and one bare name.

## Why they differ

[FORMAL-SOURCES.tsv](FORMAL-SOURCES.tsv) lists each condition on which the two
differ, with the condition, the facts that decide it as the rejection names
them (cut where the run's log cut them), and one of three reasons:

- `values`: no fact is needed. The state keeps the value a write, a copy, a
  constant's element, a construction function, a window operation or an
  arithmetic row gives, and the tested values settle the condition. The active checker keeps no such value.
- `facts`: the facts listed settle it, over those values. The active checker
  either lacks one of them or does not relate it to the tested value.
- `contradictory state`: only the active checker decides
  `op10-neg-place-back-full-window`. Its test follows a call whose requirement
  is refuted, so the state is contradictory and OP-5 admits the test. The case
  rejects at the call either way.

## Faults the comparison found

1. **The page count was taken for the length** after a `place_back` on a
   `Paged` window. The draft's check accepted a false requirement
   `2 <= p^.pages.len` (run 51516755448). Item #1800 corrected it.
2. **A domain query over constants had no value in the basis.** OP-17 gives it
   one. `op5-neg-redundant-refuted-domain-guard` was admitted (run 51515338919)
   and is decided false (run 51516761001).
3. **The basis split cases.** It wrote a relation's negation as every way it
   can hold and asked each, which DER-3 does not allow. Two runs on Firn
   exhausted the runner's memory (51515338919 and 51516758077); with one set of
   literals Firn finished (51518430451).

## A combination whose parts are known

Without the split, the basis admitted a combination that the active checker
rejects as decided (run 51523717048, commit 5de823bc0). DER-3 now decides a
combination by its parts, and a relation that a fact states under no
condition:

| Condition | What is known | Active checker | Theory step alone | Basis now |
| --- | --- | --- | --- | --- |
| `band(p, q)` | `p` and `q` true | decided true | admits | decided true |
| `band(a, b)`, two comparisons | requirements that give both | decided true | admits | decided true |
| `bor(p, q)` | `p` and `q` false | decided false | admits | decided false |
| `band(p, q)` | inside `if band(p, q)` | decided true | admits | decided true |
| `both`, bound to `band(p, q)` | inside `if both` | decided true | admits | decided true |
| `band(p, q)` | `p` false | decided false | decided false | decided false |

`bxor` is not decided by its parts: it is no conjunction or disjunction of
them in the draft, and `x-nominal-bool-ops-run` keeps its tests.

The parts decide no further condition and no certificate in Firn, Halo or
Snowghost (run 51552435448).

## The ledger

A case whose draft verdict changes is an OP-5 rejection in
`tests/conformance/next/ledger/`, with a pair that keeps the old verdict: the
program without the test, or, where the test observes the run, the program
with the tested value passed through a function that promises nothing of it.
The run above judged 3,269 entries with a target. All but 23 reached it, and
those 23 are what #1825 decides anew: they are rewritten as this section says.
Eight accepted cases that #1825 decides had no entry before and have one now,
each with its pair: three `ent5-pos-replacement-length-*`,
`gram5-pos-exprs-places`, `liv2-pos-read-out-at-a-binding-a-field-and-a-deref`,
`ref2-pos-disjoint-element-field-reference-after-place-front`,
`set2-pos-box-descriptor-replace` and `stor2-pos-box-bool-read-run`.

- Where a case also rejects under another rule at another node, DIAG-4 leaves
  open which rejection is reported first. The checker reports a goal it cannot
  prove before a condition it decides, since that goal may be the fact that
  decides the condition, so a case with such a goal keeps its target.
  So do two `ent3-neg-bool-origin-*`, `ent5-neg-loop-rule-drops-preloop-fact`
  and `ent5-neg-disjoint-range-endpoint-rebound-before-write`, whose entries
  keep the rejection at OP-4.
  `fn10-neg-one-entry-over-a-local-key-set` breaks FN-10, which is no goal, and
  is reported at OP-5; its pair, without the decided condition, checks FN-10.
  A goal inside the branch the condition never takes is not reported, since the
  repair deletes it.
- `op5-pos-redundant-comparison-not-l0` and
  `share-pos-map-scan-within-long-keys` are removed cases. The draft's grammar
  refuses the first one's decimal multiplicities, and
  `prf1-neg-certificate-redundant-by-weighted-bounds` replaces it
  ([C6-COMPARISON](../spec-redesign/C6-COMPARISON.md)).
- The comparison above reads the draft's cases under the active front end, which
  refuses a map as a shared object's state, so the walk of the whole ledger
  judges those conditions. It found two decided (run 51702144971), in
  `share-pos-map-entry-swapped-one-object` and
  `shared-read-run-map-selections-one-object`: one insertion into a new key set
  gives it one key [PRE-1]. Both now read the count through a function that
  promises nothing of it, and keep their targets.
  The same holds of `tests/programs/next`, which
  `compiler/tests/programs/draft_maps.rs` compiles and runs under the draft's
  rules (run 51711176886). `map_range_elements` loses its decided test, and
  `memory_statistics` passes the values of its three through such a function.
  Two more read a cancellation's flag twice in one statement, whose hold keeps
  it unchanged (run 51743618047):
  `share2-run-cancellation-handle-replaced-in-the-block` and the program
  `cancellation_beside_maps`. Each now passes one reading through such a
  function, and keeps its target.

## What waits for the switch (#480)

- The conditions of a function the front end keeps for the active checker
  (`Kept` in `check/draft_acceptance.rs`) are still the active checker's.
- `semantic/entailment/flow/conditions.rs` goes with the active checker.
- The deletion request [DIAG-3] has no command-line option yet.
- No accepted source reaches a decided condition that calls a function: a
  postcondition over a `Bool` result is refused at FN-9 today. The words and
  the judgment are tested in `driver/tests/redundant_deletion/calls.rs`; add a
  program rejected end to end.
- A certificate whose target is a combination cannot be written under the
  active grammar. `semantic/tests/kernel_certificate.rs` judges one built by
  hand; add a program.
- Tests to change, since the draft rejects them:
  - Firn: `commands::list_room` and `server::config_dir_walk`.
  - Snowghost: five in `css/selectors::sibling_positions`, and one each in
    `style::word_index`, `layout::atom_is`, `oracle/layout::mode_of` and
    `tools/html_entities::entity_before`; and the certificate `winners_within`
    of `match_all`.
  - `tests/programs`: the fifteen conditions the table lists, in
    `arena_workspace`, `indexed_calls`, `indexed_marks_fields` (three),
    `memory_statistics` (three), `option_slots`, `run_queue`, `run_views` (two)
    and `short_lived_windows` (three); and the certificate `room` in
    three functions of `byte_string`.
