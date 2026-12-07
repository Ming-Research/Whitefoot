# Ledger lines of T8 that no checker judges yet

Item 488 (T8) writes a ledger entry only where the draft's compiler reaches the
entry's target (`conformance::adapter::ledger::the_ledger_reaches_its_target_under_the_draft_rules`
fails on any other). The two lines below have the target that
`spec/next/kernel-spec.md` and its appendix give and are ready to be moved
whole into `tests/conformance/next/ledger/t8.jsonl`; the draft's compiler cannot
judge them today, and their manifest cases stay owed in the count that
`.github/check-spec-next.py` prints until they move. The checker block that
merges the capability moves each line, in the same change that makes the ledger
test judge it, and deletes its row here; the file goes at the switch (item 480,
C13) at the latest.

| Case | Moves when | Why the draft's compiler cannot judge it today |
| --- | --- | --- |
| `gram10-neg-enum-multi-field-clause` | The draft's grammar is formed under a rule set, which no block of C2 to C12 does, so C13 at the latest; C5 (relation language) moves it earlier if it forms the route production | The compiler's draft rule set reads today's grammar, whose `result_route` binds one field, and rejects the second binder at GRAM-2; the draft's REL-1 production binds one or more (`spec/next/README.md`, the rule map; `ONE-OBJECT.md`: the draft's grammar cannot yet be formed under a rule set) |
| `share-pos-map-release-reserve-read-handle` | C10 (concurrency: one shared object per atomic statement, a map a field of a shared state) | Under the draft's rules the compiler's prelude has no `shared_map_new`, so the case is refused at OP-1 where it calls it, while the draft's appendix A still lists `shared_map_new` (`spec/next/kernel-appendix.md` line 226) and appendix B declares `release_map_reserve` over `&Shared<ConcurrentHashMap<V>>` (line 1018); `ONE-OBJECT.md` records the amendment that removes the first and gives the second the map itself |

The case `share-pos-map-release-reserve-read-handle` instantiates a generic host
function at two types and is the manifest's own witness for HOST-3's generic
case; `host3-pos-generic-host-function-instance` in
`tests/conformance/next/cases/` is its smaller accept side that the draft's
compiler judges today.

```
{"id": "gram10-neg-enum-multi-field-clause", "target": {"kind": "accept"}, "rules": ["GRAM-2", "REL-1"], "class": "relation-shape-widened", "why": "Section 6 class: reject to accept, a contract shape the old rules could not write. The case writes a route of two field binders, `ensures when result is Pair(first: a, second: b): ...`, which the old grammar refused as `when` binding one field; REL-1's result_route binds one or more fieldbinds, and REL-5 condition 3 admits distinct declared fields of one variant each bound to a fresh name, so the program is accepted. The name keeps its old `neg`."}
{"id": "share-pos-map-release-reserve-read-handle", "target": {"kind": "run", "exit": 42}, "rules": ["PRE-2", "HOST-3", "FN-2", "EFF-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2, HOST-3: the host module declarations, and a generic host function called through its declared boundary alone; EFF-2 -> EFF-2 (the part holding EFF-2's first sentence; its own item may refine it)."}
```
