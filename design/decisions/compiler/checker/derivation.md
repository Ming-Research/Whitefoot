# Derivation

The new checker's one derivation over the state's values: the obligations it judges beside the active checker, and the bounds it records at joins.

### decision new-derivation-judges-what-needs-no-fact-source
The new derivation runs only in the compiler's tests, judging local invariants and postconditions at returns beside the active checker; call requirements are not posed.
- rejected: an agent proposed merging the derivation only after its fact sources, then comparing every obligation and writing the verdict ledger's entries case by case; the owner rejected it, because the derivation and the four blocks that wait for it would wait for the fact sources too.

### decision join-bounds-follow-the-drafted-rule
The new derivation's join bounds follow the draft's STATE-4 as written: an input whose whole problem is contradictory is left out, and a state form at its fact's constant is offered again.
- rejected: an agent proposed amending STATE-4 first, so that the theory step alone leaves an input out; the owner rejected it, because the derivation would wait, and offered forms would still grow one chain's work cubically (data: `research/investigations/one-derivation-on-values/RESULTS.md`).
