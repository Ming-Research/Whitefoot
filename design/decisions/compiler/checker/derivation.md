# Derivation

The new checker's one derivation over the state's values: the obligations it judges beside the active checker, and the bounds it records at joins.

### decision new-derivation-judges-what-needs-no-fact-source
The new derivation runs only in the compiler's tests, judging local invariants and postconditions at returns beside the active checker; call requirements are not posed.
- rejected: an agent proposed merging the derivation only after its fact sources, then comparing every obligation and writing the verdict ledger's entries case by case; the owner rejected it, because the derivation and the four blocks that wait for it would wait for the fact sources too.

### decision join-bounds-keep-the-drafted-input-check-and-offers
The new derivation's join bounds follow the draft's STATE-4 in leaving out an input whose whole problem is contradictory and in offering again a state form at its fact's constant.
- rejected: an agent proposed amending STATE-4 first, so that the theory step alone leaves an input out; the owner rejected it, because the derivation would wait, and offered forms would still grow one chain's work cubically (data: `research/investigations/one-derivation-on-values/RESULTS.md`).

### decision join-arm-forms-skip-facts-every-input-holds
The new derivation's join takes no arm form from a fact every input holds, which the state's join keeps with no condition, and takes one from every other comparison an input states over fork values.
- rejected: an agent proposed arm forms from every comparison an input states, as STATE-4 reads, with faster growth allowed; the owner rejected it, because q-guarded's solver calls grew 5.1 times per doubling, past the 5 allowed (data: `research/investigations/one-derivation-on-values/RESULTS.md`).
