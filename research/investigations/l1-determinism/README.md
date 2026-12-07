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
     `Env` (`Scripts.lean`, sections 1 and 2). Both end in machines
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

Written after the checks of questions 1 to 4, before the checks of 5 and 6.

5. **Does a step that makes no access and takes no place in an order commute
   with the others?** A share and the begin of an atomic statement give an
   object a further handle with no access, and the end of an object's last
   handle owes its end of life. Reading says that beside the end of the last
   handle the two orders give two states, and that the stuck strand that shows
   the code unsafe comes a step later, after the end of life.
   - Comparison: section 6, at the state where one strand is about to end the
     last handle and another to share the object.
   - The reading is confirmed when the section's guards hold on the machine of
     af4e959b7, and rejected when one fails. If confirmed, the proof of the
     local property would have to look two steps ahead; the change tried is
     that a share and the begin of an atomic statement are defined only for an
     object that has a handle that has not ended, after which the share must
     be stuck at the step after the end of the handle.
6. **Does the argument go through for executions that an end cuts short?**
   `finalsAgree` of `Confluence.lean` compares executions that stop where no
   strand has a step. An end of the execution leaves the other strands with
   steps they never take.
   - Comparison: `executionsAgree`, the same file's second part, from a list
     of properties of the steps that end an execution (`Ending`).
   - The trial counts when the file checks with no `sorry`; the fields of
     `Commuting` and `Ending` are then the lemmas on the machine that the
     proof divides into.

## Results

Each result names the commit whose check gave it; the temporary workflow
`tmp-l1-research` checked each file with the Lean that `proof/lean-toolchain`
pins, against the library built at that commit.

1. **The statement is false as written.** At 7208ddf56, on the machine of
   eb2fa8316, every guard of sections 1 and 2 held. In section 1 one execution
   ends with status 4 and the other never ends, a strand of it stuck at a read
   of a place the other strand consumed first; in section 2 one ends with
   status 3 and the other stops for exhaustion. In each, both machines are
   final, their orders cover them, and neither trace has a race.
2. **Safety under the given inputs is not enough.** Every guard of section 3
   held at 7208ddf56: two final machines differ, no execution under the inputs
   has a stuck strand or a race, and with every order allowed one has a race.
   The premise has to be taken over every order.
3. **Safety over all orders was not enough for the machine of eb2fa8316.** The
   guards of section 4 as first written held at 7208ddf56 and 801213402: a
   context read 1 in one execution and 7 in the other, and no interleaving had
   a stuck strand or a race. af4e959b7 changes the machine: a binding exists
   from the step that begins its activation to the step that ends it, and an
   access of a place whose root does not exist is not defined. On it the
   section's root context is stuck at its first step, the script that reads a
   parameter after its start (`boundThenRead`) gives one behavior, and the
   stages of `proof.yml`'s job pass: 47 of 47 run cases end with their
   expected exit status and 43 of 43 accept cases reach no stuck stop.
4. **The local properties hold on the fixture scripts** (section 5, at
   af4e959b7). For each script, under the orders of the interpreter's
   execution and over every interleaving they allow, the final machines agree
   and, at every state, two steps of different strands commute and a step that
   ends the execution stays the same step after another strand's step.

   | script | states | pairs of steps compared | final states |
   |---|---|---|---|
   | `twoClaims` | 16 | 8 | 1 |
   | `reduction` | 14 | 8 | 1 |
   | `frozenLastHandle` | 25 | 20 | 1 |
   | `closeDuringStatement` | 18 | 6 | 1 |
   | `twoHandlesInOne` | 23 | 14 | 1 |
   | `endCutsShort` | 3 | 0 | 1 |
   | `Orders.twoStatements` | 28 | 18 | 1 |
   | `boundThenRead` | 11 | 4 | 4 |

   The four final states of `boundThenRead` differ in how far the contexts
   had got when the end cut them short, and agree as the statement asks. The
   controls fail as they should: the final machines of section 1's script
   differ, and `racing` and `racingEnd` do not commute. Eight scripts are a
   test of the properties, not their proof.
5. **The checks detect a wrong outcome and a wrong proof.** At 801213402 two
   files held a guard on an outcome the machine does not give and a proof of a
   property that does not hold; both failed their checks, and af4e959b7
   removed them.
6. **Cost of the trials.** The first part of `Confluence.lean` (192 lines,
   through `finalsAgree`) and `Shape.lean` (96 lines, `StopsPartition` and
   `AllocationTotal` from one lemma on the shape of a step) each checked at
   the first check, at 7208ddf56, in about a second.

7. **A share did not commute with the end of a last handle.** On the machine
   of f33222b66 the guards of section 6 as first written held: where one
   strand is about to end an object's last handle and another to share the
   object, both steps are allowed, no strand is stuck there or after the end
   of the handle, the two orders give two states, and the share is stuck only
   after the end of life, a step later. 53a1a381e changes the machine: a share
   and the begin of an atomic statement are defined only for an object that
   has a handle that has not ended. On it the share is stuck at the step
   after the end of the handle, and the stages of `proof.yml`'s job pass as
   in result 3.

Question 6: to be filled from its check. The first check of
`executionsAgree`, at f33222b66, failed on the names of two variables in its
last proof; the lemmas before it checked.
