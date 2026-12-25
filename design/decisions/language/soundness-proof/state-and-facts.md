# State and facts

The model of the checker's state and facts and its proofs (part L8): arrivals, joins, loop headers, calls and what each reads.

### decision l8-truth-operands-and-binder-names-are-checked-at-formation
L8's act formation asks the truth type of each truth row operand, as a well-formed state does, and that a counted binder and its upper endpoint have no named constant's name.
- rejected: an agent proposed leaving formation as it was and not expanding an operand of another type in `State.statedBy`; the architect rejected it for the owner, because the model would accept rows the specification does not allow and each proof and instance reading `statedBy` would be rechecked.
- rejected: an agent proposed taking the binder's condition as a premise of `EdgeActsCovered`; the architect rejected it for the owner, because every use of the statement, the final composition included, would have to prove it.

### decision l8-header-condition-is-checked-at-formation
A loop header whose counted binder has a known formal's referent root is refused by L8's formation check `HeaderInfo.formedIn`.
- rejected: an agent proposed taking the condition as a premise of `TransfersExtend`; the architect rejected it for the owner, because every piece that uses the theorem would have to prove it, and the header's statement would be reopened.

### decision lean-join-premises-are-asked-at-the-join
The Lean model's join formation asks more than well-formed inputs: no bound's id or entry version's name taken, `u64` measures, no whole content of a projected root, no alias among the fork's nodes.
- rejected: an agent proposed putting the conditions on inputs in the state's well-formedness, which every transfer must keep; the architect rejected it for the owner, because asked at the join they leave the other pieces nothing to prove again.
- rejected: an agent proposed taking the fork's condition as a premise of `TransfersExtend`; the architect rejected it for the owner, because every piece that uses the theorem would have to prove it, and a merged piece's statement and proof would be reopened.

### decision l8-transfers-extend-covers-the-headers-intermediate-states
L8's `TransfersExtend` gives a loop header's intermediate states `headerSummaries` and `headerValues` well formed, each extending the one before, as it does the final `header`.
- rejected: an agent proposed that the header's piece prove those two states well formed itself, the shared statement unchanged; the architect rejected it for the owner, because it repeats the transfer piece's work on the header, an estimated several hundred lines.

### decision l8-unwritten-kept-keeps-agreement-with-earlier-contents
L8's `UnwrittenKept` compares each iteration with the one before, keeps agreement with every earlier content, and lets only a whole-root write or a summary empty or fill a root.
- rejected: an agent proposed comparing each iteration with the arrival on entering the loop; the architect rejected it for the owner, because the symbolic run would have to record each loop's entering arrival, changing its structure, the composition and the instances that use it.
- rejected: an agent proposed keeping the comparison under a condition that the loop keep the parts above each written place and each array's length; the architect rejected it for the owner, because composing overlays across iterations is unmeasured work guessed at over a thousand lines.
- rejected: an agent proposed counting a written root that a loop may empty as written whole in STATE-5's header; the architect rejected it for the owner, because it revises the specification, the compiler and the model and gives the header fewer facts with no correct program newly accepted.

### decision l8-call-reads-are-corrected-in-the-model
The Lean state reads a call's type invariants as postconditions over the result or referent, and takes no version's value for a returned read where that version may not hold it.
- rejected: an agent proposed only adding premises that leave the failing cases out of the statement; the owner rejected it, because a call that writes a range whose element type has an invariant would stay unproved, and the later correction would redo every proof resting on it.

### decision l8-header-and-call-inputs-equal-the-store
After a loop's header and after a call, the Lean state's own inputs equal what the store holds of each root, the parts no observation reads included.
- rejected: a reviewer agent proposed that a call's version take newly shown parts from the returned store, sparing the premise `shownAlike`; the architect rejected it for the owner, because STATE-3 reads the old version apart from the written place, and versions would need formals' observations.

### decision l8-entry-takes-its-reads-as-a-premise
Part L8's entry arrival takes as a premise that the reads of the entry's clauses are available in the entry frame, as local invariants and call returns do.
- rejected: an agent proposed bounding a passed range's element count in the shared definition of a typed capture; the architect rejected it for the owner, because every L8 piece reads it, so merged and running proofs could change, and the entry's other reads would still need a proof.

### decision l8-exit-takes-typed-parameter-contents-as-a-premise
Part L8's `ExitDerivedGivesReturn` takes as a premise that each parameter's content at entry is a value of the parameter's type.
- rejected: an agent proposed that `CoversUnder`, the shared coverage of an arrival, guarantee it; the architect rejected it for the owner, because every block uses that definition and merged proofs would have to change with it.

### decision lean-arrivals-are-read-in-one-pass-from-the-start
Part L8 reads arrivals in one pass from the start, placing a parameter's referent where its reference pointed at the activation's entry, an atomic state where its binding pointed at the block's entry.
- rejected: an agent proposed keeping `arrivalsOf` and placing referent roots by a second reading proved equal to it; the architect rejected it for the owner, because `arrivalsOf` would keep the shared state's wrong place, and the second reading and a walk's equality lemma cost hundreds of lines.
- replaced: placing an atomic statement's state where its binding points at each arrival was on main; the architect changed it for the owner, because an assignment to the binding inside the block moved the state's place.

### decision lean-arrivals-list-the-values-their-edges-make
Each arrival of the Lean model's symbolic code lists its edge's values: a call's writes by reference, a run by name and state, a header's summaries by header and incoming state, others by root.
- replaced: the run fixture reading a loop header's values of its own from the header itself was on main; the architect changed it for the owner, because the symbolic code then gives them in one place, which the fixtures and part 4's proof read alike.
- rejected: an agent proposed leaving arrivals unchanged, the fixtures and part 4 each finding from the state the binding each such value is in; the architect rejected it for the owner, because the inference would be written twice and could disagree, and part 4 would compute it in the kernel too.
- rejected: an agent proposed listing a formed run by the root that holds it, as other values are; the architect rejected it for the owner, because the run would be read back from its binding and compared with itself, so a wrong capture would pass.

### decision lean-state-headers-save-a-rebound-reference
At a loop's header part L8 keeps a rebound run, or a place known only by a prefix, as the iteration's saved reference; it names no endpoint of its own.
- replaced: giving a rebound run's endpoints and parent opaque identities was on main; the architect changed it for the owner, because a prefix would still need the saved reference, two representations would need two proofs, and no fact names an endpoint.

### decision lean-state-writes-of-a-variant-keep-the-others
In the Lean state model, a loop's write through one variant of an enum leaves what is read through another variant unchanged.
- rejected: an agent proposed taking the other variant's whole payload as unknown; the owner rejected it, because correct programs would stay refused and need a second run-time check after the loop.

### decision lean-programs-with-an-unformed-step-are-not-accepted
The Lean model accepts a program only when every step of its symbolic code is formed, so its theorems say nothing of a program with a step its definitions cannot express.
- replaced: a premise of the safety proofs that every step is formed was on main; the architect changed it for the owner, because acceptance already asks that no point or call is missing, and a gap in the model then only refuses more programs.

### decision lean-constructions-name-their-fields-values
The Lean state model records a construction with fields as a value of its own kind, naming its variant and the value written for each field.
- rejected: an agent proposed giving the result as a value of unknown origin with its type alone; the architect rejected it for the owner, because the fields' values are lost and proofs about programs that read them would need the record later.
- rejected: an agent proposed recording it as an operation over its fields; the architect rejected it for the owner, because the draft's operation table has no such row, so the model would invent one and still need a rule of its own to read a field.
