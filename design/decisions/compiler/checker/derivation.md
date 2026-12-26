# Derivation

The new checker's one derivation over the state's values: the obligations it judges beside the active checker, the bounds it records at joins, the join choices it probes, and its shortcut.

### decision new-derivation-runs-beside-the-active-checker
The new derivation answers the fact sources' records, conditions, invariants, certificates and separations, beside the active checker, deciding some under the draft's rules; overlaps run in tests.
- replaced: judging certificates on the stand-in's facts in the compiler's tests was on main; the architect changed it for the owner, because the stand-in held no range facts, so a named step's instance could not be judged and the comparison would not show the new checker's verdict.
- replaced: The derivation judging only in the compiler's tests, through a stand-in for the fact sources, was on main; the owner changed it, because the ledger could guard only verdicts the draft's front end gives.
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

### decision join-state-forms-read-only-unconditional-comparisons
A join takes state forms only from comparisons its fork's facts state under no condition on a join, route or "when G:", in the draft's STATE-4, its Lean model and the new derivation alike.
- rejected: an agent proposed also using facts under such a condition, each bound recorded under it; the overseer rejected it for the owner, because rule and checker would need a bound with conditions, more of them at each join, and the checking cost would have to be measured again.

### decision a-measure-s-bound-gives-no-state-form
What a measure's cell states of it where it is read gives a later join every form but a state form, in the draft's STATE-4, its Lean model and the new derivation alike.
- rejected: an agent proposed giving no form at all from it; the overseer rejected it for the owner, because programs that set one field to a length and another to its capacity, accepted before, would then need an invariant.
- replaced: giving state forms from it too, in the draft and its Lean model, was on main; the overseer changed it for the owner, because in the new derivation two chains' work then grew up to 7.4 times per doubling, past the 5 allowed (data: `research/investigations/join-carry-cost/RESULTS.md`).

### decision each-place-that-held-a-value-keeps-its-relations
A join keeps a fork value's relations for each place that held it, their other old values replaced by the first place or kept, in the draft's STATE-4, its Lean model and the new derivation alike.
- replaced: keeping them for the first place that held the value alone was on main; the owner changed it, because `b < n` was refused where `a` and `b` both held `x`, and swapping their declarations refused `a` instead (data: `research/investigations/downstream-gaps/README.md`).
- rejected: an agent proposed letting any two old values of a relation take any of their places together; the owner rejected it, because the checking work grew 6.17 times per doubling, past the 5 allowed (data: `research/investigations/downstream-gaps/README.md`).

### decision a-checked-result-gets-no-bound-at-a-join
Where every input passes one checked result, the draft's STATE-4 records no bound of what its `Ok` holds, so a program matches the result in each arm that knows more.
- rejected: an agent proposed bounding what `Ok` holds by the greatest bound of the inputs; the owner rejected it, because joins would get one more case and more bounds to work out, and a `match` in each arm is accepted by both rule sets.

### decision joins-bound-the-parts-of-a-value
A join bounds the first 512 integers and lengths in a value, its fields, `Box` contents and a payload, by constants, values no join made and other parts of it; a plain integer gets no such relation.
- replaced: bounding no integer in a payload or field was on main; the owner changed it, because a payload's bound was lost over two joins and a product of two fields after one, so programs accepted today would be refused after the switch.
- rejected: an agent proposed bounding payload integers alone, by constants; the owner rejected it, because products of struct fields after one join and `at < count` after two would be refused after the switch.
- rejected: an agent proposed bounding payload and field integers by constants alone; the owner rejected it, because `at < count` after two joins would be refused after the switch.
- rejected: an agent proposed leaving out relations between two parts of one value; the overseer rejected it for the owner, because a type's invariant such as `low <= high` would be lost over two joins, for under 0.02% more work (data: `research/investigations/payload-bounds-at-joins/RESULTS.md`).
- rejected: an agent proposed bounding no payload length, `Box` integer or length by another value; the overseer rejected it for the owner, because programs accepted today would be refused, for at most 0.9% more time (data: `research/investigations/payload-bounds-at-joins/RESULTS.md`).
- rejected: an agent proposed bounds by values that earlier joins made; the owner rejected it, because work grew 6.04 times per doubling, past the 5 allowed (data: `research/investigations/payload-bounds-at-joins/RESULTS.md`).
- rejected: an agent proposed bounding, with no ceiling, only the integers and lengths the function reads later; the overseer rejected it for the owner, because what a join records would depend on the code after it, a computation that the rules, the checker and the Lean model would each need.
- rejected: an agent proposed bounding every integer and length, with no ceiling; the overseer rejected it for the owner, because the bounds double with each level of nested structs, and past 4,096 every later proof is refused (data: `research/investigations/payload-bounds-at-joins/RESULTS.md`).
- rejected: an agent proposed always bounding the length of a range the arms choose; the architect rejected it for the owner, because no surveyed program is refused for it, one written invariant gives the bound, and each such join would prove more bounds.

### decision joins-bound-the-length-of-a-joined-reference
A join bounds the length of a joined run reference as it bounds any other length, in the draft's STATE-4, the new derivation and the Lean state model.
- rejected: an agent proposed excepting such a length in the draft; the overseer rejected it for the owner, because the rule would gain an exception and proofs over two such lengths would be refused (data: `research/investigations/spec-redesign/written-gaps-1974/README.md`).

### decision a-row-asks-the-theory-step-whether-its-point-is-contradictory
Only an operation row asks whether its point is contradictory before it publishes, by the theory step with no split; no verdict asks whether a proved goal's state is.
- replaced: asking the whole state for a contradiction before each source publishes and at each proved goal was on main; the owner changed it, because q-guarded-goals' and q-steps' literals grew 7.35 to 7.73 times per doubling (data: `research/investigations/one-derivation-on-values/RESULTS.md`).
- rejected: an agent proposed keeping OP-17's row asking the whole state for a contradiction; the owner rejected it, because q-guarded-goals' and q-steps' literals still grew 6.61 to 7.39 times per doubling, past the 5 allowed (data: `research/investigations/one-derivation-on-values/RESULTS.md`).

### decision the-derivation-first-decides-what-connects-to-the-goal
The new derivation first runs its own decision on the given literals connected to the goal, within the ceilings, and answers only proved from it; a setting turns it off.
- rejected: an agent proposed porting ENT-6's AUTO and MSR-4's steps to values as written; the owner rejected it, because a second linear prover proves part of what the theory step does, with twice the code and one more Lean ground (data: `research/investigations/derivation-shortcuts/RESULTS.md`).
- rejected: an agent proposed a difference closure before the shortcut, if it could save 1% of a build; the architect rejected it for the owner, because on Firn, Halo and Snowghost it could save at most 0.84% (data: `research/investigations/derivation-shortcuts/DOWNSTREAM.md`).

### decision an-exclusion-and-its-negation-contradict
The theory step finds an exclusion and the negation of the same exclusion contradictory, in the draft's DER-1 step 3, its Lean model and the new derivation alike.
- replaced: the draft not finding the two contradictory was on main; the overseer changed it for the owner, because following it would add a special case to the checker and the Lean model, which took a known inclusion as holding, and would change no program's verdict.

### decision join-choices-are-probed-never-split
A join's choice is probed and never split into cases, in the draft's DER-1 step 4, its Lean model and the new derivation alike.
- rejected: an agent proposed trying a join's cases nested up to k levels like other open items; the architect rejected it for the owner, because the draft's rule and Lean proof would change and the checking work would grow.

### decision a-join-has-one-choice
A join has one choice, whose cases each give all of its joined values their values on one input, in the draft's DER-1, its Lean model and the new derivation alike.
- replaced: a choice for each joined value, in the Lean model, was on main; the overseer changed it for the owner, because a sum over two values of one three-way join, which the checker proves, stayed open in the model (data: `research/investigations/spec-redesign/written-gaps-1974/README.md`).

### decision near-values-only-grow
A join's choice is near through values that only grow along a branch, compared by name, in the draft's DER-1 step 4, its Lean model and the new derivation's search alike.
- replaced: near through the items still open in the branch, in the draft and its model, was on main; the owner changed it, because a value stopped being near once its item was split or decided, so the outcome depended on the order (data: `research/investigations/spec-redesign/DER-1-ORDER.md`).
- replaced: comparing a value by the theory step's solutions, in the model, was on main; the owner changed it, because a parameter numbered as an unnamed value made the outcome depend on the theory step's order (data: `research/investigations/spec-redesign/DER-1-ORDER.md`).
- rejected: an agent proposed probing every undecided join in every round; the owner rejected it, because probes on join chains are inferred to grow 8 times per doubling, past the 5 allowed (data: `research/investigations/spec-redesign/DER-1-ORDER.md`).
- rejected: an agent proposed counting every pair of reads; the owner rejected it, because a join whose inputs' facts name two reads held apart would be near whatever the obligation is about, and no measurement ran that rule (data: `research/investigations/spec-redesign/DER-1-ORDER.md`).

### decision computed-truth-values-are-tried-like-written-ones
The new derivation tries the cases of a truth value the program computed to the depth of decision cases-are-tried-two-deep, like those of a combination a contract writes.
- replaced: splitting such a value into every case until each branch closed was on main; the overseer changed it for the owner, because each further undecided `Bool` about doubled the branches (data: `research/investigations/bounded-case-trials/README.md`).
- rejected: an agent proposed splitting no case of a computed truth value, taking one only where the known facts leave one; the owner rejected it, because programs the draft accepts would be rejected, and a contract's own conditions would still have the growth that rule avoids.
