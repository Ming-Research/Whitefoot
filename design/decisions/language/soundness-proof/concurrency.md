# Concurrency

The model's strands, fairness and overlapped execution, and the proofs that compare an overlapped run with the one in order (part L12).

### decision source-starts-pass-only-values
The Lean proof that starts pass only values covers all code with overlap sites from a source, since the starting row is undefined if an argument evaluates to a reference.
- rejected: an agent proposed proving the premise only for programs without `spawn`; the architect rejected it for the owner, because programs with both starts and overlap sites would need an extra premise until the model checks argument types.

### decision the-machine-overlaps-one-code
The Lean model's machine runs one code at an overlap site, overlapping it or not by the implementation's choice, and counts each member's inputs and identities by member.
- replaced: overlap written in the code, members naming their own copies of accumulated cells and counted by the strand that ran them, was on main; the owner changed it, because a permission's statement would then compare two codes through a transformation the proofs must also prove.

### decision lean-model-states-starvation-freedom-apart-from-weak-fairness
The Lean model keeps `Fair` as weak fairness and states `StarvationFree` apart, the conditional rest of WAIT-2's promise for begun statements; a theorem that needs the promise takes both.
- rejected: an agent proposed correcting `Fair` to WAIT-2's whole promise; the owner rejected it, because conclusions that hold under wider schedules should stand on their own, and the rest should show that they depend on starvation freedom.

### decision lean-result-comparisons-take-facts-of-every-smaller-choice
L12's statements that overlap keeps the in-order result take the members' facts of every execution taking no more sites, in any order; race freedom takes only the execution at hand.
- rejected: an agent proposed asking the facts of the execution at hand alone and proving that they survive reordering; the architect rejected it for the owner, because moving a member's whole run alone to another start would take thousands more lines, by a guess, and delay the reordering proof.

### decision lean-machines-are-compared-by-one-relation-without-scope-end-order
Parts L1 and L12 compare two machines by one relation, `Machine.Alike`, under which the roots a scope's end names may come in any order; L1 adds an equal external history.
- replaced: events compared exactly in part L1, with a relation of its own, was on main; the architect changed it for the owner, because the order of a scope's ended bindings has no meaning in the specification and no program sees it.
- rejected: an agent proposed that the machine sort the roots before it records a scope's end; the architect rejected it for the owner, because the machine would record an order the specification does not have.
- rejected: an agent proposed that the machine keep all its lists in one fixed order; the architect rejected it for the owner, because about 48,000 lines of proofs built on the machine would be redone.

### decision lean-result-comparisons-assume-no-stuck-strand
L12's statements that overlap keeps the in-order result assume that no strand is stuck in any execution they compare, which the safety theorem concludes.
- rejected: an agent proposed asking only that a member's copy hold nothing or what its cell can hold; the architect rejected it for the owner, because the typing proof would get a new obligation and it might exclude legitimate programs.

### decision lean-serial-comparison-removes-one-nesting-level-at-a-time
L12 compares a serial overlapped execution with the in-order one through choices that each overlap one level of nesting less.
- rejected: an agent proposed relating every overlapped site to none at once, the facts asked only of the same choice; the architect rejected it for the owner, because the relation would follow a chain of nested starters, five parts would handle nesting and an error would be likelier.

### decision simulation-frees-the-end-order-of-frozen-and-word-handles
In L12's rearrangement a frozen or word object's handles end in any order and machines compare after its cleanup, whoever did it; a shared object's keep their order but for members' exchanges.
- replaced: keeping the order in which each object's handles end was on main; the architect changed it for the owner, because the member that cleans an object up when overlapped need not be the one that does in order.
- rejected: an agent proposed making an object's cleanup a machine step of its own instead of the last holder's; the architect rejected it for the owner, because the machine's match to the specification and the merged frame, counting and determinism proofs would be partly redone.

### decision taken-member-steps-defined-is-open-beside-the-amended-permission
`TakenMemberStepsDefined` takes `ObligationsSound` in `MemberFacts` and is open, while the compiler already refuses the overlaps the amended PAR-1 and PAR-2 refuse.
- rejected: an agent proposed proving the frame statements in the change that amends the overlap permission, so that it is proved there; the owner rejected it, because the frame blocks would join that change, one waiting for the model of calls and effects, and the compiler fix would wait too.
- rejected: an agent proposed holding the amendment until a block proves the statement; the owner rejected it, because the compiler fix would wait for a large new proof while builds with `--par` could still read out of bounds or race.

### decision nested-joins-require-the-returned-copies
Before a nested join, targets stay live with unchanged contents and access rights. Each copy lookup matches the child's isolated return even if the child's first activation has ended.
- replaced: requiring every child's first activation to remain live until the join was on main; the architect changed it for the owner, because a tail transfer can end it before a defined join (data: `research/investigations/spec-redesign/LEAN-L12-PROOF.md`).
- rejected: an agent proposed keeping each child's first activation until the join in the Lean machine; the architect rejected it for the owner, because this would delay cleanup on a tail transfer and require rechecking the release rules.

### decision replay-queues-compare-through-the-copys-target
The one-child replay compares the two release queues with each release place of the child mapped from its copy to the target it stands for; the cleanup statement pairs queue heads by the same map.
- rejected: an agent proposed a `MemberFacts` premise that a member releases no place under an accumulated cell; the architect rejected it for the owner, because the language layer would have to prove it later and many merged proofs share that premise structure.
- rejected: an agent proposed queuing the place as the code writes it and redirecting it when the release runs; the architect rejected it for the owner, because the machine and many merged proofs would change, and it would conflict with two works changing the machine.

### decision replay-takes-held-objects-live-as-an-open-statement
The one-child replay's control step takes as a premise a statement its composition uses as a proved theorem: a member run alone from its actual launch keeps live each object its reach holds.
- rejected: an agent proposed proving that liveness inside the replay's control proof; the architect rejected it for the owner, because it would add over a thousand lines to that work and still rest on open premises.
- rejected: an agent proposed counting each release of a held object's whole state as replayed whatever its liveness; the architect rejected it for the owner, because it would only move the gap to the cleanup statement.

### decision solo-prefixes-keep-handles-live-and-counted
`MemberFacts` requires stored-handle liveness and live-object counts at every solo prefix from an actual member birth, and the one-child replay keeps its full storage conclusion.
- rejected: an agent proposed comparing frozen roots in `JoinReplayed.other` by lifetime, as `MemberRetained` does; the architect rejected it for the owner, because the fresh-object argument needs solo counts anyway, liveness rests on the same ownership fact, and the ordered replay's input changes.

### decision one-child-replay-keeps-unwritten-observations
The one-child replay keeps, at the cut and on the starter's stack, the observation of each ordinary place under no target that the child's run alone neither writes at or above nor begins or ends.
- rejected: an agent proposed restating the replay's agreement at places the child's run leaves unwritten as an agreement of observations; the architect rejected it for the owner, because the replay proofs in progress target those clauses and would redo more than one added clause needs.
- rejected: an agent proposed a statement of its own, in an item of its own, that the stack's writes follow the child's run alone; the architect rejected it for the owner, because the same proof would only move to that item, with one more interface to keep.
- rejected: an agent proposed merging the machine's correction and changed statements first, the storage comparison to be proved later; the architect rejected it for the owner, because the comparison would not be proved when asked for, and the replay's gap would still have to be closed.

### decision child-run-facts-are-stated-in-child-sources
ChildSources states each fact of a child's isolated run that the launch, sibling and storage proofs read, such as where an access lies and that each event is the child's; they track no events.
- rejected: an agent proposed proving in the launch part that every event of the child's isolated run has its origin under the child; the architect rejected it for the owner, because it redoes the step analysis with event origins, hundreds of lines, and repeats the sources part's event tracking.
- rejected: an agent proposed that the storage comparison after a nested join prove the cover of the child's accesses itself, by a walk over every kind of step; the architect rejected it for the owner, because the proof of where the child's accesses lie walks the same steps.
- rejected: an agent proposed a statement of its own for that cover, proved in an item of its own; the architect rejected it for the owner, because it adds an item and an interface for what that same walk gives.

### decision older-frozen-inputs-at-a-cut-need-a-live-replay-machine
A later child's input at an older frozen value is compared at a cut only where the starter, running the child's frames from the cut, reaches a machine where that object lives.
- rejected: an agent proposed keeping the statements and proving liveness at the cut apart by tracing each handle through the child's run; the architect rejected it for the owner, because that adds 1500 to 2500 lines, may need a premise on initial cell values and delays the object comparison.

### decision members-compare-words-by-lifetime
A taken member's comparison checks a word wherever neither execution has recorded its object dead, as for a frozen value, and one child's replay hands on each word not born in the child.
- replaced: comparing a word only while private to the member and live alone was on main; the architect changed it for the owner, because it cannot be carried from a join back to the pause without the starter's history (data: `research/investigations/spec-redesign/LEAN-L12-PROOF.md`).
- rejected: an agent proposed keeping it and proving the starter's history and the children's handle counts inside the words block; the architect rejected it for the owner, because it needs the unproved ordinary-step statements, several thousand lines, and repeats other blocks' work.

### decision member-transfers-keep-the-launch
The ordinary and join statements keep the member's launch through steps and nested joins, and the prefix family assigns each child the launch its starter saved.
- replaced: allowing the successor to choose a launch anew was on main; the architect changed it for the owner, because paths to one machine can have different launches (data: `research/investigations/spec-redesign/LEAN-L12-PROOF.md`).
- rejected: an agent proposed proving a separate replay from the required launch; the architect rejected it for the owner, because replay would revisit locality, outside steps, releases and nested joins throughout the isolated execution.

### decision the-isolated-member-run-ignores-host-termination
The Lean model's isolated run of a member (`Env.solo`) does not stop at the host's termination, whose count of host effects includes those of strands that take no step in it.
- rejected: an agent proposed keeping the termination there and also protecting the places of an isolated step that is defined but not in turn; the architect rejected it for the owner, because that shared statement would change and the merged proofs of access sources and object places be redone.

### decision a-guard-waits-while-its-whole-cells-are-unwritten
The Lean statement that a waiting guard changes only by writes assumes that the step writes no part of a one-word cell the guard has read.
- replaced: assuming only that the step's writes overlap no place the guard read was on main; the architect changed it for the owner, because the draft's text is right, a real one-word cell has one word, and the counterexample arises only in the model.
- rejected: an agent proposed counting claims for each part of a cell in the Lean machine; the architect rejected it for the owner, because the model would grow for a case the language does not have and finished proofs would change.

### decision l12-race-statements-take-that-no-step-names-a-copy
An execution's faithfulness in the Lean model includes that no step names a member's copy of a cell, and the race statements of part L12 rest on it.
- rejected: an agent proposed asking only that a site's listed cells are no copies; the architect rejected it for the owner, because it saves almost nothing of what is proved in the end.
