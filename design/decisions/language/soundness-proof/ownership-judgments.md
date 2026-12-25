# Ownership judgments

What the model of ownership, references and effects (part L4) judges at a place or a call: validity, overlap, effect rows, measures.

### decision reference-parameters-apart-by-the-enclosing-row
The Lean model's chapter 9 judgments take paths under two reference parameters as apart where the enclosing row or requirements cover both, one by a write; the trusted base keeps the entry's apart.
- rejected: an agent proposed keeping L4's judgment that any two reference parameters overlap until the draft states the rule; the architect rejected it for the owner, because the model would refuse every call passing two reference parameters to a helper that writes both, against the verdict table.

### decision l4-checks-re-slice-bounds-at-formation
L4 checks each re-slice against the elements available at formation after earlier bindings in the node, even if a later binding replaces its result.
- rejected: an agent proposed requiring the upper bound at formation only as a premise of the length theorem; the architect rejected it for the owner, because the shared check would still admit a truncated slice and each use of the theorem would need a separate proof of the bound.

### decision l4-static-lists-hold-one-read-of-a-key
L4's static access list holds one read of a map key's bytes, by which effect rows are judged; realization widens it to one read for each byte of the key's value.
- rejected: an agent proposed letting the static list depend on the key's length at run time, one entry a byte; the architect rejected it for the owner, because the list could no longer be made from the source alone and the check of effect rows would need a new design.
- rejected: an agent proposed one read of the whole key in the machine and one entry in the list; the architect rejected it for the owner, because the machine would no longer read the bytes one by one as the specification says, and the proved map parts would be redone.
- rejected: an agent proposed leaving the list as it was and skipping key reads in the comparison; the architect rejected it for the owner, because a row that omits the key's read would still pass and the effect and ownership proofs waiting for the list would have no ground.

### decision l4-checks-resolution-at-effect-attribution
Part L4's Lean model checks that the path or cover anchor has no referent step left when attributing an access to an effect row.
- rejected: an agent proposed checking every written place when forming the program instead; the architect rejected it for the owner, because catching undeclared names there would also require proving that resolution survives rebinding, joins, loops and calls.

### decision l4-row-cover-refuses-writes-of-named-constants
L4's row cover refuses each write, consumption, update target and substituted writes entry rooted at a named constant, as CONST-2 and SET-1 state.
- rejected: an agent proposed proving constant-rooted destinations in the call and return proofs; the architect rejected it for the owner, because that proves cases of programs the specification refuses, and their return still writes undefined.

### decision l4-header-summaries-keep-what-backedges-add
The Lean model's loop-header summary of part L4 holds only what the header's backedges add and only grows; a head reads what enters it anew in each round of the summaries.
- rejected: an agent proposed settling a loop anew from its seed when an earlier or enclosing loop's summary changes; the architect rejected it for the owner, because round counts multiply and grow exponentially with nesting depth, against decision checking-work-never-grows-exponentially.

### decision l4-calls-protect-the-update-destination
L4's shared call checks compare a copied target with each substituted write and match the first read, value and destination, with separation required from entry through the wait.
- rejected: an agent proposed taking separation and agreement on the selected place as premises of the waiting proofs alone; the architect rejected it for the owner, because shared checks would still admit both counterexamples and joining the proofs could require redoing the call proof.

### decision header-summary-naming-a-dead-local-invalidates
The draft's REF-1, and the Lean checker with it, hold a reference invalid at a loop header where its settled summary has a location rooted at a local binding not live there.
- rejected: an agent proposed binding a refused formation's reference to its intended place, marked invalid, with one variant question for a path and a cover; the architect rejected it for the owner, because passes still differ otherwise, so the header fact still needs the analysis proved monotone.
- rejected: an agent proposed building the header summary from the last pass's contributions only; the architect rejected it for the owner, because the summary would no longer only grow, the draft's argument that the analysis completes would be rewritten, and the analysis might not stop.

### decision l4-call-bindings-are-checked-in-the-shared-premises
Part L4 checks reference arguments at the call for referent steps, storage and element types, layout through no primitive or handle, bounds, new variants, and exact targets with range bases and order.
- rejected: an agent proposed extra premises on the call proof alone until composition; the architect rejected it for the owner, because other blocks would still admit overwritten parameters and changed ranges, and composition would require changing and checking the call proof's interface again.
- rejected: an agent proposed deferring shared checks of storage types and argument bounds by assuming them in the call proof; the architect rejected it for the owner, because other blocks would still admit vacant slots and composition would need to redo the checks.
- rejected: an agent proposed assuming correct referent steps in the call proof alone; the architect rejected it for the owner, because other blocks could still pass nonexistent fields and composition would have to change and recheck the call proof's interface.
- rejected: an agent proposed assuming the active variant in the call proof alone; the architect rejected it for the owner, because other blocks could still select a field of the old variant and composition would have to change and recheck the proof's interface.
- rejected: an agent proposed requiring consistent field lists throughout the type table; the architect rejected it for the owner, because checking layout at calls suffices and a global requirement would change parallel proofs and fixtures.
- rejected: an agent proposed requiring an element type for every range origin throughout the type table; the architect rejected it for the owner, because checking each selection at calls covers empty ranges too and avoids changing the shared type assumptions of parallel proofs.
- rejected: an agent proposed proving that a row keeps the variant and slot a reference argument's target selects; the architect rejected it for the owner, because that adds an open statement of unknown size to keep a check admitting places no program names.
- rejected: an agent proposed refusing steps from a primitive or handle in the shared static step typing; the architect rejected it for the owner, because it changes place typing that many merged proofs and the sealing model read, and no other proof needs it.

### decision l4-updates-check-the-destination-at-the-call
L4 checks an update target's field layout and newly selected variants and requires the saved destination to be the single place selected at the call, whether the first argument is copied or moved.
- rejected: an agent proposed assuming the destination equality only in the return proof until composition; the architect rejected it for the owner, because other blocks would still admit a redirected write and composition would need a changed proof interface.
- rejected: an agent proposed imposing a field layout law on the whole type table; the architect rejected it for the owner, because checking update targets at calls avoids a new shared law for parallel proofs and fixtures.
- rejected: an agent proposed assuming the active variant only in the return proof; the architect rejected it for the owner, because other blocks could still write back to a field of a different type and composition would have to change and recheck the return proof's interface.

### decision l4-call-measures-use-the-storage-layout
L4's call typing checks measure arguments against the storage layout, apart from the judgment of writes, and leaves declarations of individual fields to source typing.
- rejected: an agent proposed adding each type's declared measure fields to the shared type cells; the architect rejected it for the owner, because the layout suffices for the call proof and a larger interface would change the parallel proofs and their fixtures.

### decision l4-exchange-keeps-its-second-operand-by-a-premise
L4's argument premise requires every possible pair of an exchange's targets equal or disjoint, as OP-11 does, and the proof derives that the first write keeps the second operand's reference.
- replaced: requiring only that the first write leave valid the reference the second operand goes through was on main; the architect changed it for the owner, because it refused lawful exchanges of separate places and admitted one whose first target lies inside the second.
- rejected: an agent proposed keeping that premise beside the check of every pair; the architect rejected it for the owner, because lawful exchanges of two parameters' separate places would stay refused and outside the safety proof, though almost no proof was left to write.
- rejected: an agent proposed proving the exchange in an item of its own, its selection an open statement until then; the architect rejected it for the owner, because the case is a few hundred lines and the validity proof would get only an implication.
- rejected: an agent proposed refusing such an exchange in the checker's own exchange step; the architect rejected it for the owner, because the checker would judge a rule of another part and every proof by cases on its exchange step would change.

### decision l4-row-paths-select-held-storage
L4 compares the storage each effect path selects, so a captured length selects no place and a write through another parameter must still miss strict ancestors of the range's elements.
- replaced: Appending row steps to every target was on main; the architect changed it for the owner, because a captured length then overlapped a write to an element (data: `research/investigations/spec-redesign/LEAN-L4.md`).
- rejected: an agent proposed requiring every effect path to select storage; the architect rejected it for the owner, because that excludes reading a captured length even when the write targets an independent binding.
- rejected: an agent proposed a separate storage location for each captured length; the architect rejected it for the owner, because that extends the common model of places, overlap and validity and changes the parallel proofs.

### decision l4-overlap-judgment-overlaps-unformed-places
Part L4's overlap judgment overlaps places a resolution never forms: a referent step across roots, a measure at the slots' word, and slot steps of mixed types or of a non-injective cell.
- rejected: an agent proposed keeping the judgment and giving its soundness statements a premise that their places hold no such step; the owner rejected it, because every block applying them would have to prove it of the places the checker compares, a proof no block had in scope.

### decision l4-cover-prefix-tests-check-both-starting-shapes
For covers of one target, L4 rules out ancestry by depth only if logical levels and machine depths from a place or captured elements all exclude it and neither suffix has a referent step.
- rejected: an agent proposed requiring compatible layouts, resolved suffixes and restrictions on consumption and release comparisons as premises; the architect rejected it for the owner, because part 5c4 lacks those premises and its statement and callers would have to change.

### decision l4-apart-answers-require-the-covering-comparison
For two reference parameters L4 checks each positive apart answer against the covering entries the caller compared, one written, and checks their actual selections apart at node entry.
- rejected: an agent proposed checking boundary dependencies only for filled and last slots; the architect rejected it for the owner, because each other use would still need to rule out answers without a caller comparison.

### decision l4-apart-answers-speak-of-a-range-base
Part L4's `.apart` answer means that the places two paths select do not overlap and that neither side's place covers the base of a range the other selects, an empty range's too.
- rejected: an agent proposed keeping the meaning, asking the answer only of parameter pairs the row lists, and an invariant conjunct that no place a parameter may write covers another's range base; the architect rejected it for the owner, because every merged block would prove the conjunct kept.

### decision lean-model-forms-pages-and-segments-only-over-their-storage
The Lean model forms a page reference only over paged storage, and a segment index or `all` only over a run of segments (`TypeCells.segmented`), as REF-4 states.
- rejected: an agent proposed leaving formation as it was and requiring an injective slot map of every type with elements; the owner rejected it, because the concurrent hash map's entries view is not injective, so that premise could likely not be proved.

### decision l4-references-to-measures-are-only-read
Part L4 judges by TYPE-2 that no write may reach a measure, and its invariants let a reference select a descriptor word where its location may name one.
- replaced: leaving every reference to a measure out of the model by the premise `measuresKept` was on main; the architect changed it for the owner, because the specification accepts such references where they are only read, so the safety proof must cover them.
- rejected: an agent proposed refusing only the writes and naming read-only references to measures as a limit; the architect rejected it for the owner, because it leaves the gap for later.
- rejected: an agent proposed a statement of its own, with an induction over every step, that no write lands on a descriptor word; the architect rejected it for the owner, because it repeats each block's proofs by kind of step, a form the owner refused for the release block.
