# Derivation

The new checker's one derivation over the state's values: the obligations it judges beside the active checker, the bounds it records at joins, and its shortcut.

### decision new-derivation-runs-beside-the-active-checker
The new derivation runs only in the compiler's tests beside the active checker, judging local invariants, postconditions at returns, the fact sources' records and the permission's overlaps.
- rejected: an agent proposed merging the derivation only after its fact sources, then comparing every obligation and writing the verdict ledger's entries case by case; the owner rejected it, because the derivation and the four blocks that wait for it would wait for the fact sources too.

### decision join-bounds-check-inputs-by-the-basis-and-carry-by-margin
The new derivation's join leaves out inputs its basis refutes, reads other joins' bounds without following them, and carries kept state forms, recording those naming only its joined values.
- replaced: leaving out an input whose whole problem is contradictory was on main; the owner changed it, because q-flagchain's and q-steps' literals then grew 7.51 to 7.88 times per doubling, and the basis alone brings both under 5 times (data: `research/investigations/join-carry-cost/RESULTS.md`).
- replaced: connecting a form's facts by their full closure, through other joins' bounds, was on main; the owner changed it, because the owner's answer on a join's reach reads only the facts near the form, and the closure read the whole chain behind it.
- replaced: offering a state form again at its constant at each join was on main; the owner changed it, because forms saying only that a value moved one way reached every later join, and q-guarded's literals grew 11.4 times per doubling (data: `research/investigations/join-carry-cost/RESULTS.md`).
- rejected: an agent proposed giving no state form from any join's bound; the owner rejected it, because q_tie_k4, a program the owner's join remedies must prove, is then open (data: `research/investigations/join-carry-cost/RESULTS.md`).
- rejected: an agent proposed carrying no form its margin keeps, neither bounded nor carried; the owner rejected it, because a harmless branch before two paired updates would then turn an accepted program into a rejected one.
- rejected: an agent proposed leaving unrecorded a state form's bound at its constant plus its margin; the owner rejected it, because q_reread_k2 and q_reread_two_k2, which the draft proves, are then open (data: `research/investigations/join-carry-cost/RESULTS.md`).
- rejected: an agent proposed leaving every state form its margin keeps unrecorded; the owner rejected it, because q_reread_kept_k2 and q_reread_kept_two_k2, which the draft proves, are then open (data: `research/investigations/join-carry-cost/RESULTS.md`).
- rejected: an agent proposed recording every state form its margin keeps; the owner rejected it, because q-guarded-goals' literals then grew 5.04 and 5.69 times per doubling, past the 5, though q_reread_far_k3 is open without it (data: `research/investigations/join-carry-cost/RESULTS.md`).

### decision join-arm-forms-skip-facts-the-fork-holds
The new derivation's join takes an arm form from each comparison over fork values that a remaining input states and the fork's state does not hold.
- replaced: taking no arm form from a fact every input holds was on main; the owner changed it, because the draft words the owner's choice as a fact the fork's state lacks, so a comparison each input newly states gives the tighter bound its inputs derive.
- rejected: an agent proposed arm forms from every comparison an input states, as STATE-4 read, with faster growth allowed; the owner rejected it, because q-guarded's solver calls grew 5.1 times per doubling, past the 5 allowed (data: `research/investigations/one-derivation-on-values/RESULTS.md`).

### decision the-derivation-first-decides-what-connects-to-the-goal
The new derivation first runs its own decision on the given literals connected to the goal, within the ceilings, and answers only proved from it; a setting turns it off.
- rejected: an agent proposed porting ENT-6's AUTO and MSR-4's steps to values as written; the owner rejected it, because a second linear prover proves part of what the theory step does, with twice the code and one more Lean ground (data: `research/investigations/derivation-shortcuts/RESULTS.md`).
