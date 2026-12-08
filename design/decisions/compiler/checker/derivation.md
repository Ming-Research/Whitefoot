# Derivation

The new checker's one derivation over the state's values: the obligations it judges beside the active checker, the bounds it records at joins, the join choices it probes, and its shortcut.

### decision new-derivation-runs-beside-the-active-checker
The new derivation answers the fact sources' records, call requirements included, beside the active checker, deciding them under the draft's rules; its local invariants and overlaps run in tests.
- replaced: The derivation judging only in the compiler's tests, through a stand-in for the fact sources, was on main; the owner changed it, because the ledger could guard only verdicts the draft's front end gives.
- rejected: an agent proposed merging the derivation only after its fact sources, then comparing every obligation and writing the verdict ledger's entries case by case; the owner rejected it, because the derivation and the four blocks that wait for it would wait for the fact sources too.

### decision join-bounds-keep-the-drafted-input-check-and-offers
The new derivation's join bounds follow the draft's STATE-4 in leaving out an input whose whole problem is contradictory and in offering again a state form at its fact's constant.
- rejected: an agent proposed amending STATE-4 first, so that the theory step alone leaves an input out; the owner rejected it, because the derivation would wait, and offered forms would still grow one chain's work cubically (data: `research/investigations/one-derivation-on-values/RESULTS.md`).

### decision join-arm-forms-skip-facts-every-input-holds
The new derivation's join takes no arm form from a fact every input holds, which the state's join keeps with no condition, and takes one from every other comparison an input states over fork values.
- rejected: an agent proposed arm forms from every comparison an input states, as STATE-4 reads, with faster growth allowed; the owner rejected it, because q-guarded's solver calls grew 5.1 times per doubling, past the 5 allowed (data: `research/investigations/one-derivation-on-values/RESULTS.md`).

### decision the-derivation-first-decides-what-connects-to-the-goal
The new derivation first runs its own decision on the given literals connected to the goal, within the ceilings, and answers only proved from it; a setting turns it off.
- rejected: an agent proposed porting ENT-6's AUTO and MSR-4's steps to values as written; the owner rejected it, because a second linear prover proves part of what the theory step does, with twice the code and one more Lean ground (data: `research/investigations/derivation-shortcuts/RESULTS.md`).

### decision near-values-only-grow
A join's choice is near through values that only grow along a branch, compared by name, in the draft's DER-1 step 4, its Lean model and the new derivation's search alike.
- replaced: near through the items still open in the branch, in the draft and its model, was on main; the owner changed it, because a value stopped being near once its item was split or decided, so the outcome depended on the order (data: `research/investigations/spec-redesign/DER-1-ORDER.md`).
- replaced: comparing a value by the theory step's solutions, in the model, was on main; the owner changed it, because a parameter numbered as an unnamed value made the outcome depend on the theory step's order (data: `research/investigations/spec-redesign/DER-1-ORDER.md`).
- rejected: an agent proposed probing every undecided join in every round; the owner rejected it, because probes on join chains are inferred to grow 8 times per doubling, past the 5 allowed (data: `research/investigations/spec-redesign/DER-1-ORDER.md`).
- rejected: an agent proposed counting every pair of reads; the owner rejected it, because a join whose inputs' facts name two reads held apart would be near whatever the obligation is about, and no measurement ran that rule (data: `research/investigations/spec-redesign/DER-1-ORDER.md`).
