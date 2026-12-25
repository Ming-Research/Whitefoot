# Ownership invariants

What part L4 proves holds along a run: its frame invariants, inductions and row statements.

### decision l4-root-and-state-origin-inductions-share-one-skeleton
Part L4's run inductions of root tracking and of state origins share one step-by-step case split over a fact of a frame and the frames below it, each an instance with its own obligations.
- rejected: an agent proposed a copy of the case split for state origins; the architect rejected it for the owner, because the same ~500-line split would be kept twice and every change of a machine step would edit both.

### decision l4-exit-history-bounds-reference-roots
Part L4's exit history admits constants, shared state and bindings on the same strand up to the current activation, with a strict bound for entry copies and prepared arguments.
- rejected: an agent proposed also relating every valid state reference to an unfinished atomic statement; the architect rejected it for the owner, because this would add tracking through calls and widen the interface of the parallel exit proofs.

### decision call-aliasing-covers-by-the-selection-at-the-call
Part L4's `CallAliasing` covers each write during a call by a place its written paths select in the store its calling row left, the call's duration measured by depth.
- replaced: selecting the call's written paths again in the store before each write was on main; the overseer changed it for the owner, because EFF-5 fixes their indices at the call, and no fact about descriptor words is then needed (data: `research/investigations/spec-redesign/LEAN-L4.md`).

### decision captured-symbols-are-kept-by-a-premise
The Lean model's run statements take as a premise that a step keeps the symbols valid references and waiting frames name, and gives a loop head's identities values selecting what rebound ones hold.
- rejected: an agent proposed that the machine record each captured value in its trace and the valuation be read from it; the owner rejected it, because the machine and its record change, every block's proofs follow, and a symbol read again still needs a rule.
- rejected: an agent proposed that the checker end a reference when the binding its index was read from is written; the owner rejected it, because REF-1 keeps the reference, and a loop that advances an index while holding a reference would be refused.
- rejected: an agent proposed stating each identity's value, the selector's at its position in the place the edge delivers; the architect rejected it for the owner, because it names the state left and the edge taken, and it implies the premise taken, so no theorem gains from it.
- rejected: an agent proposed no premise for those identities and a valuation that exists inside the frame invariant; the architect rejected it for the owner, because the invariant's shape and every merged and running block's proofs would change, as against a recorded valuation.

### decision lean-header-identities-are-keyed-by-the-path-to-the-selector
Part L4 of the Lean model keys a loop head's identity of a rebound offset by loop, variable, root, step kinds down to its selector and endpoint: one identity per position across alternatives.
- rejected: an agent proposed keying it by the alternative's ordinal among the variable's paths and a count of the captured values along it; the owner rejected it, because REF-1 names no such ordinal or order, and a verdict would turn on the order of the alternatives.

### decision l4-no-hole-observed-covers-every-read
Part L4's `NoHoleObserved` speaks of every place a node reads, through a reference variable or from a named constant too, by the frame invariant's `heldFits` and the premise `constantsHeld`.
- rejected: an agent proposed stating it of live own-mode bindings and reached parameters' targets only, leaving reads through a reference variable to a statement of its own; the owner rejected it, because the full statement is proved in one block, at the cost of three blocks proving the fit kept.
- rejected: an agent proposed no premise on named constants, the statement leaving reads from a constant out; the owner rejected it, because that leaves a gap in WIN-1's line 3, and the premise is a small fact for another part to prove.
- rejected: an agent proposed a premise that no program forms or passes a reference to a named constant until the machine's start binds the constants; the owner rejected it, because every statement would leave such programs out, and blocks D, E and F would add the constant's case later.

### decision l4-row-end-shape-takes-the-open-state-type-as-a-statement
Part L4's `RowHeldFit` proof takes `OpenStateRootTyped`, the stack's type of the open statement's state at a row's end, as a premise that a run invariant over statement bindings proves.
- rejected: an agent proposed proving in the same item, over the whole run, that each statement binding naming an object's state has the object's creation type; the architect rejected it for the owner, because an induction over begins, calls, returns and scope exits would multiply its size.
- rejected: an agent proposed leaving `RowHeldFit` unproved and reporting the open state's case as a gap; the architect rejected it for the owner, because block D's composition would lack that part until the gap was settled.
- rejected: an agent proposed proving here its two row-local lemmas, the open binder valid on entry and the activation's statement records kept over the row; the architect rejected it for the owner, because the item would grow by a few hundred lines and merge later, while block D waits.
- rejected: an agent proposed changing the checker so that a statement's binding stays valid under writes through other parameters, then proving the validity; the architect rejected it for the owner, because it changes REF-2's judgment, a specification change, and is no work of this proof.
- rejected: an agent proposed proving the type in the same item by adding the statement bindings' types to the shared frame invariant; the architect rejected it for the owner, because it is large, changes several merged blocks, and was not researched.

### decision l4-induction-carries-the-agreed-run
L4's induction hands each step the agreement at every earlier machine, from which one separate induction proves an open state's shape on entry; result places of waiting frames stay in the invariant.
- replaced: `OpenStateShapedOnEntry` as an open statement, a row knowing the agreement at its own machine alone, was on main; the architect changed it for the owner, because a callee may have written the state at an earlier step, whose agreement the proof needs.
- rejected: an agent proposed the open state's shape as a third conclusion of the induction beside the two invariants; the architect rejected it for the owner, because the induction would prove one more fact, and each later fact of that kind would change the shared interface again.
- rejected: an agent proposed putting the open state's shape into the definition of one of the two invariants; the architect rejected it for the owner, because every proof keeping that invariant would show one more part, merged ones that do not concern shared state included.
- rejected: an agent proposed requiring that accepted programs keep a valid reference to an open state throughout its statement; the architect rejected it for the owner, because it changes which program forms the model admits, and a fixture shows accepted programs that do not meet it.
- rejected: an agent proposed that realization also check that state's shape when each node starts, as it does when one ends; the architect rejected it for the owner, because it is one more trusted assumption about the implementation, to be proved of compiled code later.
- rejected: an agent proposed the induction over the whole run in the same item; the architect rejected it for the owner, because it must cover calls, returns and waiting callers, about doubles the item by a guess, and delays the proof that waits for it.

### decision l4-frame-invariant-says-only-live-bindings-own
Part L4's frame invariant says a frame holds a value whose release does work only in a live own-mode binding, an argument temporary or a place owed a release, and none where a control writes later.
- rejected: an agent proposed an invariant of the release block's own, proved for each kind of step, leaving the shared invariant unchanged; the owner rejected it, because that block would redo the three frame blocks' case proofs for one fact, a second similar structure to maintain.

### decision l4-invariant-types-what-references-select
L4's frame invariant holds, beside `heldFits`, that a reference selects a place of its root's typing, through no primitive or handle, a descriptor word its location may name, or a constant's place.
- rejected: an agent proposed that conjunct in place of `heldFits` and of the fit of reached parameters' entry targets, which follow from it; the owner rejected it, because `heldFits`'s merged definition and proofs would be redone, and the derivation is unverified once part of the root is moved out.
- rejected: an agent proposed a frame invariant conjunct typing each reached entry target by its physical address; the architect rejected it for the owner, because every block keeping the invariant, merged ones too, would prove a second typing kept.
- rejected: an agent proposed recording each update destination's physical address in the waiting frame; the architect rejected it for the owner, because the waiting proofs would keep one more fact and a destination under another pending copy target stays unproved.

### decision l4-creation-keeps-waiting-frames-by-a-statement-of-its-own
Part L4's `CreateStepAgrees` takes `CreateKeepsSuspended` as a premise for the waiting frames after both creation writes, separate from the row's preservation obligation.
- rejected: an agent proposed that the creation's item prove the waiting frames' part itself, adding two clauses to the shared frame invariant; the architect rejected it for the owner, because every block keeping the invariant would prove them, and the waiting frames' item likely needs them too.

### decision l4-waiting-frames-hold-what-the-frame-above-writes
Part L4 holds that a frame above writes in a waiting frame's live bindings, an object it has open, or under its `writes`; only writes at non-primitive types must spare its valid references.
- rejected: an agent proposed a separate run fact that tracks each reference's place in a shared object; the architect rejected it for the owner, because the existing proofs of where references into states come from would be redone for places, an estimated 500 lines or more.
- replaced: keeping the waiting frame's references apart from every write above was on main; the architect changed it for the owner, because a primitive write keeps references yet can select a place above another variant's payload.
- rejected: an agent proposed that a row's places follow the enum's current variant; the architect rejected it for the owner, because the places would change as the enum is written and every proof keeping the invariant would handle that.
- rejected: an agent proposed a premise that a call's written payload paths belong to the enum's current variant; the architect rejected it for the owner, because the soundness theorem would leave out programs the language accepts.
- replaced: a clause that every target the frame above was passed lies under a place the waiting frame's arguments select in the current store was on main; the owner changed it, because it was false of a parameter the row does not reach, and gave none of the facts the waiting frames' proofs need.
- rejected: an agent proposed that clause limited to the parameters the row reaches; the owner rejected it, because each use would select the arguments again in the written store, and it gives neither cover under the call's written paths nor protection or liveness.
- rejected: an agent proposed a separate waiting-frame conjunct that no writes entry place of a frame is rooted at a constant; the owner rejected it, because it is the same induction and every block keeping the waiting frames would prove one more conjunct.

### decision l4-frame-invariant-holds-entry-targets-outside-and-range-slots-distinct
Part L4's frame invariant says what entry bindings and argument temporaries pass, and a passed range's base, lie outside the activation, and each range holds distinct slots (`heldWellFormed`).
- rejected: an agent proposed that the overlap block prove where entry targets and range elements lie by its own induction over every kind of step, with only distinctness in the invariant; the owner rejected it, because that repeats the joining item's reasoning, and the invariant still changes.
- rejected: an agent proposed leaving temporaries and bases out of this, and rows on other parameters out of the program form, for the step item's own induction over each step kind; the architect rejected it for the owner, because it repeats the joining item's reasoning, an estimated 500 more lines.

### decision l4-waiting-frames-keep-result-places-ready
L4's waiting frames keep valid references out of pending destinations' interiors and check each destination of the frame just above for result type and, for a slot, current window membership.
- rejected: an agent proposed giving each return agreement at all earlier machines and proving preservation through the call; the architect rejected it for the owner, because a return would need induction over the intervening steps and other steps might need the same history.
- rejected: an agent proposed leaving two return cases as hypotheses; the architect rejected it for the owner, because writes through update targets and writes to bindings with references would still need an invariant and a separate proof.
- rejected: an agent proposed proving slot membership separately from call to return; the architect rejected it for the owner, because the return and the final composition would need another premise and a separate proof over the intervening steps.

### decision l4-valid-roots-include-event-prefixes
L4 states root liveness after every event prefix, and typed calls use the existing live-target proof at the prefix before the call.
- replaced: Stating root liveness only at node entry and exit was on main; the architect changed it for the owner, because an earlier event can introduce a reference that the call invalidates.
- rejected: an agent proposed using liveness at exit and proving survival and the result binding case separately; the architect rejected it for the owner, because both arguments would add work to the call proof and survival was uncertain.
- rejected: an agent proposed proving prefix liveness again for calls; the architect rejected it for the owner, because the same event induction would have to be kept up to date in two places.

### decision l4-calls-share-boundary-witnesses
L4's call comparison takes the common target witnesses at event boundaries from the row induction and compares both arguments under one map before the call's accesses.
- rejected: an agent proposed proving the boundary witnesses again for calls; the architect rejected it for the owner, because that repeats the induction over the node and both proofs would need to change with the model.

### decision l4-row-statements-hold-up-to-event-boundaries
L4's row statements take holders valid up to a later event boundary; one boundary statement gives each a typed selection with filled slots and keeps entry targets' slots filled from the row's start.
- rejected: an agent proposed that the call proof derive the boundary facts itself; the architect rejected it for the owner, because it would redo the row-end proof's step-by-step derivation, the slots staying in range above all, and both would need upkeep as the model changes.
- rejected: an agent proposed keeping the row statements and having the boundary witnesses also give existence, slot range and value fit; the architect rejected it for the owner, because that repeats the merged proof that facts hold after an access and mixes target identity with value fit.

### decision l4-statement-objects-live-up-to-each-machine
L4's facts at a machine take from the machines passed up to it that objects atomic statements hold or have begun on live [SHARE-2]; one induction with the count of handles proves it.
- rejected: an agent proposed a premise that no strand owes such an object's end of life or root release; the architect rejected it for the owner, because it reads the machine's pending work, matches no sentence of the specification, and its proof needs that a root release follows the end of life.
- rejected: an agent proposed that the machine refuse any end taking a statement's last handle; the architect rejected it for the owner, because the machine and its step and replay proofs would change, and the check would block normal completion, which ends that handle before clearing the holding.
- replaced: a conjunct of the realization that these objects live at every machine an execution reaches was on main; the architect changed it for the owner, because it asked for later machines before the next step was proved, so the count and this fact could not be proved in one induction.

### decision l4-part-five-proves-an-access-keeps-what-selections-read
Part L4's `RowAccess.Keeps` says an access writes neither the holder's binding, a place its selection reads, nor a descriptor word of a slot a cover selects; part 5 proves it, part 6 reads stores.
- rejected: an agent proposed that part 6 prove that clause from the checker's judgment, part 5's conclusion left as it was; the architect rejected it for the owner, because the merged skeleton would first follow every reference valid so far, and parts 4 and 5 would be restated with it.

### decision l4-target-identities-are-a-second-invariant
Part L4's second invariant, with step obligations of its own, maps each frame's target identities, anew at loop heads, and checks what argument temporaries hold, a range's base and key sets included.
- rejected: an agent proposed adding the fact and its map to the frame invariant's meaning; the owner rejected it, because the conclusions of the merged start, goto and creation blocks and of the scope exit, call and waiting frame blocks in progress would change, the calls' 6,000 lines included.
- rejected: an agent proposed a separate fact for the temporaries' types, by its own induction; the architect rejected it for the owner, because every kind of step is split again, a change of the machine's steps then changes both, and the last such induction took about 1,000 lines.

### decision l4-shared-targets-use-declared-storage-types
L4 keeps the machine's values and checks the same witness from declared roots at the selected place or range base and the storage bases along both the known path and the mapped suffix.
- rejected: an agent proposed tagging storage in the machine's values; the architect rejected it for the owner, because construction, reads, writes, equality, release and their proofs would all change, and a new payload selection would still need its variant checked.

### decision row-edit-takes-the-access-selection-as-a-premise
L4's `RowEditShares` takes the selection of the access's own location in the store before the access as a premise, which the node induction supplies access by access within an event.
- rejected: an agent proposed proving that selection inside `RowEditShares` by induction on the access's place in its event; the owner rejected it, because the statement receives the correspondence facts of one access only and cannot prove facts about earlier accesses.

### decision row-edit-takes-the-root-types-after-an-access-as-a-premise
L4's `RowEditShares` takes equal stack root types for edits and derives atomic binder protection from each access; the node induction handles the binder write at atomic begin.
- rejected: an agent proposed deriving root type equality inside `RowEditShares` from `FramesDistinct`; the architect rejected it for the owner, because proving it needs a new invariant about atomic binders before begin and in other frames, and that invariant needs its own item.
- rejected: an agent proposed concluding the witness under the root types before the access; the architect rejected it for the owner, because the next access starts from the root types after it, so the induction would transport them itself and the premise states the same obligation at the statement.

### decision l4-last-binding-takes-formed-places-as-a-premise
L4's `RowLastBinding` is proved from `RowSharingInduction` and `RowFormedPlacesPresent`, through `rowLastBinding_at`, which reads that statement at the one access.
- rejected: an agent proposed proving in the same item, by induction over every kind of access, that a row keeps the part counts of its local owners; the architect rejected it for the owner, because it overlaps the proof of `RowHeldFit` and is estimated at several thousand lines.
- rejected: an agent proposed proving existence only for field and payload targets and leaving slot targets open; the architect rejected it for the owner, because `RowLastBinding` would stay unproved for the slot references of most real code, and the result could not be composed with the rest.

### decision l4-occupancy-at-a-binding-follows-the-boundary-clause
L4 proves a binding leaves its selected slots filled if valid references' and reached parameters' qualifying slots are filled at its event's start, and `RowBindingOccupied` if so at every boundary.
- rejected: an agent proposed proving the same step but writing every valid reference's event-start occupancy into `RowBindingOccupied` itself; the architect rejected it for the owner, because the statement would be weaker than its name says and its other users would read it changed.
- rejected: an agent proposed carrying occupancy from the row's entry through every access here; the architect rejected it for the owner, because it must wait for the boundary statement's survival conditions to be relaxed, repeats most of its induction, and needs a premise on the open atomic state.
