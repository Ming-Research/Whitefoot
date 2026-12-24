# Ledger lines of T8 that no checker judges yet

Item 488 (T8) writes a ledger entry only where the draft's compiler reaches the
entry's target (`conformance::adapter::ledger::the_ledger_reaches_its_target_under_the_draft_rules`
fails on any other). The lines below have the target that
`spec/next/kernel-spec.md` and its appendix give and are ready to be moved
whole into `tests/conformance/next/ledger/t8.jsonl`; the draft's compiler cannot
judge them today, and their manifest cases stay owed in the count that
`.github/check-spec-next.py` prints until they move. The checker block that
merges the capability moves each line, in the same change that makes the ledger
test judge it, and deletes its row here; the file goes at the switch (item 480,
C13) at the latest. Item 1664 moved 13 `range3-neg-*` lines (run 51233935207).

| Case | Moves when | Why the draft's compiler cannot judge it today |
| --- | --- | --- |
| `gram10-neg-enum-multi-field-clause` | The draft's grammar is formed under a rule set, which no block of C2 to C12 does, so C13 at the latest; C5 (relation language) moves it earlier if it forms the route production | The compiler's draft rule set reads today's grammar, whose `result_route` binds one field, and rejects the second binder at GRAM-2; the draft's REL-1 production binds one or more (`spec/next/README.md`, the rule map; `ONE-OBJECT.md`: the draft's grammar cannot yet be formed under a rule set) |
| `range3-neg-helper-length-only` | Item 1103 (type invariants with a range clause) | `append_target` owes the range invariant of `Context`, and a function that owes one keeps the active verdict, which cites RANGE-3; the rule map takes that to DER-1, a rule that rejects nothing |
| `range1-neg-unchanged-entry-rooted`, `range1-neg-unchanged-guard`, `range1-neg-unchanged-measure`, `range1-neg-unchanged-ordinary-relation`, `range1-neg-unchanged-whole-window` | The draft's rules judge a relation the formation forms by the derivation in place of the active checker's refusal: C3 (item 470) at the earliest, C13 (item 480) at the latest | The relation formation forms each (`research/investigations/relation-formation/README.md`, item 479's section), as REL-5 does, so the draft's rules print no formation refusal; the active checker's RANGE-1 refusal still stops the unit, and RANGE-1's rows hold neither acceptance nor REL-6 |

```
```
