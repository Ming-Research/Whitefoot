# Derivation

The new checker's one derivation over the state's values: the obligations it judges beside the active checker, the bounds it records at joins, and its shortcut.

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
