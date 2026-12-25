# Release and handles

Part L4's statements that owners are released and handles counted, and what they take.

### decision l4-terminal-clause-counts-handles-left-in-states
At the entry's return with a handle-free status, L4's release statement says the handles given are those ended and those left in the states of shared objects not released.
- replaced: requiring that every handle has ended was on main; the overseer changed it for the owner, because an accepted program can store an object's handle in its own state, where it never ends, and the count still shows that only such cycles leak.
- rejected: an agent proposed promising full release only for programs with no cycle at the end; the overseer rejected it for the owner, because one cycle would leave a program with no promise at all, not even for its other handles.
- rejected: an agent proposed forbidding droppable shared types that can hold their own handle; the overseer rejected it for the owner, because shared lists and graphs accepted today would be refused, with a separate change to the specification and its verdicts.

### decision l4-remaining-owner-keeps-its-type
Part L4 records a field move's remaining owner last with its original type, and `NodropNeverReleased` requires drop for every other release and excludes declared `nodrop` for all releases.
- rejected: an agent proposed recording the end of the remaining owner separately from releases; the architect rejected it for the owner, because keeping one record preserves release order and the proof interfaces while still excluding every declared `nodrop` type.

### decision l4-release-premises-belong-to-the-release-statement
Outside `RealizesProgram`, release, counts, `HandleStopsExcluded`, `ReleaseStopsExcluded` and `OwnershipStepsProgress` take L2's row and walk facts; counts and handles take no `programReleasesOwners`.
- rejected: an agent proposed putting them in the realization relation every block shares, with the graph facts as rejections of the checker; the owner rejected it, because the blocks proving in parallel would have to change, and changing the checker changes the specification.
- rejected: an agent proposed dropping the clauses that every handle has ended at the end and no owner is left at a return, keeping "at most once"; the owner rejected it, because the statement would no longer promise that nothing leaks.
- rejected: an agent proposed putting the fixes for a walk missing a handle, a tail call without its transfer and a scope exit listing a temporary in the shared program form; the owner rejected it, because only this statement uses them and the blocks in progress would take a premise for nothing.
- rejected: an agent proposed deriving the count from a combined release theorem; the architect rejected it for the owner, because concurrency would need the return, tail call and scope premises and the combined theorem would have to dispense with its race freedom premise.
- rejected: an agent proposed adding the row and exit walk facts to `RealizesProgram`; the architect rejected it for the owner, because parallel proofs unrelated to handle counting would also have to accommodate both premises.

### decision l4-edge-release-inputs-are-local
Only `ReleaseFixedPerEdge`, its clauses, `ReleaseStopsExcluded` and `OwnershipStepsProgress` take `EdgeInputs`: distinct exit names and covered fields, cleanup before reuse, moves keeping other parts.
- rejected: an agent proposed giving every run statement these facts in the shared premises; the architect rejected it for the owner, because all blocks would have to adjust and recheck their proofs even where they use none of these facts.
- replaced: having no destination on a self-tail call among `EdgeInputs` alone was on main; the architect changed it for the owner, because the event-by-event shape is false without it, and one shared check states the fact once.
- rejected: an agent proposed making it a premise of the event-by-event shape alone; the architect rejected it for the owner, because every theorem using the shape would carry the premise and the fact would be stated twice.

### decision l4-release-stops-extend-the-run-inductions-there-are
The run facts part L4's release stops need are parts of the inductions that count handles, follow joins, track frames and fit open states.
- rejected: an agent proposed inductions of their own, leaving the merged proofs as they were; the architect rejected it for the owner, because each change of a machine step would edit about four more case splits and the parts on rows and handles would need a bridge to the same facts.

### decision l4-releases-before-reusing-a-field-owner
Part L4's graph keeps a field move's owner free of whole writes until the row's releases finish, carrying a rebuilding assignment's result in a fresh binding to the next row.
- rejected: an agent proposed moving the remainder to a temporary in the same row; the architect rejected it for the owner, because field moves need extra accesses and handle checks must recognize partial values (data: `research/investigations/spec-redesign/LEAN-L4.md`).

### decision l4-checks-release-temporary-types-at-node-formation
Part L4's program form checks the type of an old value displaced after the right side; event typing checks the types of fields covered by a consuming arm or destructuring.
- rejected: an agent proposed checking only temporary writes that actually carry release work during execution; the architect rejected it for the owner, because this would track each write and could leave the graph without the type needed to derive its release.
