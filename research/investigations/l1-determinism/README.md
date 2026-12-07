# Determinism of the machine of chapter 2: what part L1 can prove

Item 503 proves the statements of part L1 of the Lean model
(`proof/Whitefoot/Statements.lean`). Six are open at eb2fa8316. This record
holds what was asked of the largest, `InputsDetermineContexts`, the sentence
of EXEC-7 line 3 in `spec/next/kernel-spec.md`, before any proof was written:
whether it is true as stated, which statement is, and how its proof divides.
It is a research record; it is deleted with `spec/next/` at the switch.

## Questions, and what would answer each either way

Written before the first check of the Lean files beside this one.

1. **Is the statement true as written?** The statement takes race freedom
   only of the two traces compared, and one trusted base. Two readings of the
   code say it is false: a step that is stuck in one interleaving leaves no
   event, and exhaustion is tested against every strand's step count.
   - Comparison: for each reading, one script and two schedules under one
     `Env` (`Counterexamples.lean`, sections 1 and 2). Both end in machines
     that are final, whose orders cover them and whose traces have no race.
   - The reading is confirmed when the two machines' observable behavior
     differs, and rejected when any `#guard` of its section fails: then the
     script does not meet the statement's premises or the machine gives one
     behavior.
2. **Is race freedom and stuck freedom under the given inputs enough?** A
   corrected statement could ask that no execution under the same `Env` has a
   race or a stuck strand.
   - Comparison: section 3, a script whose inputs name, in the order of shared
     effects, a strand that takes none. The premise is checked over every
     interleaving the inputs allow (`safe`).
   - Not enough when the section's guards hold: two final machines differ
     while `safe` holds under the inputs and fails once every order is
     allowed. Enough, as far as this script shows, when a guard fails.
3. **Is race freedom and stuck freedom over all orders enough for the machine
   as it is?** A call, a start and an overlapped run bind parameters with no
   access, and a return and a join remove an activation's bindings with none,
   so the trace records neither.
   - Comparison: section 4, a script in which a context reads a binding that
     a start binds. `safe` is checked with every order allowed.
   - Not enough when the section's guards hold: the context reads 1 in one
     execution and 7 in the other while `safe` holds. Then the machine needs a
     change before the statement can be proved. Enough, as far as this script
     shows, when a guard fails.
4. **What does the proof cost?** The proof planned is: two steps of different
   strands that the inputs both allow can be taken in either order (a local
   property of the machine), and from that alone two executions agree
   (`Confluence.lean`, which knows nothing of the machine).
   - `Confluence.lean` is the second half, written whole. It answers whether
     the argument goes through with an equivalence of machines in place of
     equality, and what it costs in lines and in rounds of checking.
   - `Shape.lean` proves two of the small statements, `StopsPartition` and
     `AllocationTotal`, from one lemma on the shape of a step. It gauges what
     a case split over the machine's step function costs.
   - Each file is checked by the pinned Lean against the built library. A
     trial counts when the file checks with no `sorry`; the record gives its
     lines and the number of checks it took.

## Results

To be filled from the checks.
