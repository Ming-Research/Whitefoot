# Soundness proof

The machine-checked evidence that the specification's rules are sound: the Lean model of the rules, its proofs and the check that keeps them in step with the specification.

### decision soundness-is-proved-over-a-faithful-lean-model
The specification's soundness is evidenced by Lean 4 proofs over an executable model in `proof/` that formalizes the covered rules' own sentences, for the constructs modeled so far and for any host.
- rejected: an agent proposed proving an idealized core calculus in Rocq with Iris, in the manner of RustBelt; the owner rejected it, because the proof would hold of the calculus, while the defects found so far lived in rule details the calculus leaves out.
- rejected: an agent proposed a faithful model in Isabelle/HOL; the owner rejected it, because the model would run the conformance cases only through code generated in another language, and agents write Isabelle far less well than Lean.
- rejected: an agent proposed an executable model tested with no proof, as the end state; the owner rejected it, because testing finds counterexamples but cannot show there are none.

### decision soundness-proof-is-checked-in-the-same-work
`proof.yml` gates each change to the specification, its draft or the models: every covered rule line is marked or listed with its hash, and every theorem uses only Lean's three standard axioms.
- rejected: an agent proposed bringing the model and proofs up to date before each release; the owner rejected it, because a defect admitted by a changed rule would reach downstream pins before the proof saw it, and the catch-up is a separate cadence of its own.
- rejected: an agent proposed bringing the model and proofs up to date from time to time; the owner rejected it, because every formal model in the specification-representation study's precedents that was kept on its own cadence drifted and then froze.

### decision the-host-layer-is-modeled-once
The model of `spec/next/` models the host call layer once; appendix B's host declarations and the outcomes and histories it permits are outside, a parameter of each theorem that depends on them.
- rejected: an agent proposed each host function's permitted outcomes as Lean predicates over an abstract host world; the owner rejected it, because it restates POSIX and Windows behaviour in several thousand lines that help no safety theorem, and every host function change would change Lean.
- rejected: an agent proposed the host declarations hand-copied into Lean as instance data; the owner rejected it, because the copy duplicates the appendix's interface text, drift shows only through line hashes, and the grammar part reads the same text.

### decision the-machine-overlaps-one-code
The Lean model's machine runs one code at an overlap site, overlapping it or not by the implementation's choice, and counts each member's inputs and identities by member.
- replaced: overlap written in the code, members naming their own copies of accumulated cells and counted by the strand that ran them, was on main; the owner changed it, because a permission's statement would then compare two codes through a transformation the proofs must also prove.

### decision lean-parts-read-unmodeled-chapters-through-an-interface
The Lean model's relation part reads the machine's values and places, and merged parts' definitions over them, directly, and the rest of other chapters through one interface their parts instantiate.
- rejected: an agent proposed writing the relation part only after the parts for types, ownership, the operation table and calls merge, on their definitions; the owner rejected it, because the relation part, and with it the switch that needs every part's model and statements, would wait behind them.

### decision draft-lines-before-a-rule-form-a-lead-block
The draft's coverage list counts the lines under a heading before its first rule as a block of its own, except a chapter's or an appendix's opening ownership sentence.
- rejected: an agent proposed cutting only appendix B's row of the type property table into a block of its own by its heading; the owner rejected it, because chapter 12's normative paragraph would stay in no block, and the next sentence written outside a rule would again go unseen.
- rejected: an agent proposed moving those sentences into the neighbouring rules, appendix B's row into PRE-2 and chapter 12's paragraph into PAR-1; the owner rejected it, because it edits two chapters that other works own, and the moved sentences would not belong to those rules' judgments.

### decision machine-records-what-ownership-reads
The draft's machine carries each release's type walk, holds a range reference as its base place and its element places in order, and records reference bindings and scope ends in its trace.
- rejected: an agent proposed leaving the machine unchanged and stating part L4's theorems over a record kept beside it; the owner rejected it, because the machine would still release in the wrong order and hold no range reference, and reference validity could not be computed from its runs.
