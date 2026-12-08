# Derivation

The new checker's one derivation over the state's values: the obligations it judges beside the active checker, and the bounds it records at joins.

### decision new-derivation-judges-what-needs-no-fact-source
The new derivation runs only in the compiler's tests, judging local invariants and postconditions at returns beside the active checker; call requirements are not posed.
- rejected: an agent proposed merging the derivation only after its fact sources, then comparing every obligation and writing the verdict ledger's entries case by case; the owner rejected it, because the derivation and the four blocks that wait for it would wait for the fact sources too.

### decision join-bounds-check-inputs-by-the-basis-and-carry-by-margin
The new derivation's join leaves out an input its basis refutes, reads another join's bound without following it, and carries a state form its margin keeps to joins it dominates.
- replaced: leaving out an input whose whole problem is contradictory was on main; the owner changed it, because q-flagchain's and q-steps' literals then grew 7.51 to 7.88 times per doubling, and the basis alone brings both under 5 times (data: `research/investigations/join-carry-cost/RESULTS.md`).
- replaced: connecting a form's facts by their full closure, through other joins' bounds, was on main; the owner changed it, because the owner's answer on a join's reach reads only the facts near the form, and the closure read the whole chain behind it.
- replaced: offering a state form again at its constant at each join was on main; the owner changed it, because forms saying only that a value moved one way reached every later join, and q-guarded's literals grew 11.4 times per doubling (data: `research/investigations/join-carry-cost/RESULTS.md`).
- rejected: an agent proposed giving no state form from any join's bound; the owner rejected it, because q_tie_k4, a program the owner's join remedies must prove, is then open (data: `research/investigations/join-carry-cost/RESULTS.md`).
- rejected: an agent proposed carrying no form its margin keeps, neither bounded nor carried; the owner rejected it, because a harmless branch before two paired updates would then turn an accepted program into a rejected one.
- rejected: an agent proposed leaving unrecorded a state form's bound at its constant plus its margin; the owner rejected it, because q_reread_k2 and q_reread_two_k2, which the draft proves, are then open (data: `research/investigations/join-carry-cost/RESULTS.md`).

### decision join-arm-forms-skip-facts-the-fork-holds
The new derivation's join takes an arm form from each comparison over fork values that a remaining input states and the fork's state does not hold.
- replaced: taking no arm form from a fact every input holds was on main; the owner changed it, because the draft words the owner's choice as a fact the fork's state lacks, so a comparison each input newly states gives the tighter bound its inputs derive.
- rejected: an agent proposed arm forms from every comparison an input states, as STATE-4 read, with faster growth allowed; the owner rejected it, because q-guarded's solver calls grew 5.1 times per doubling, past the 5 allowed (data: `research/investigations/one-derivation-on-values/RESULTS.md`).
