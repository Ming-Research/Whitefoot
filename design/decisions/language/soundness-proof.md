# Soundness proof

The machine-checked evidence that the specification's rules are sound: the Lean model of the rules, its proofs and the check that keeps them in step with the specification; how proof work is divided into items is in the research records, not here.

### decision soundness-is-proved-over-a-faithful-lean-model
The specification's soundness is evidenced by Lean 4 proofs over an executable model in `proof/` that formalizes the covered rules' own sentences, for the constructs modeled so far and for any host.
- rejected: an agent proposed proving an idealized core calculus in Rocq with Iris, in the manner of RustBelt; the owner rejected it, because the proof would hold of the calculus, while the defects found so far lived in rule details the calculus leaves out.
- rejected: an agent proposed a faithful model in Isabelle/HOL; the owner rejected it, because the model would run the conformance cases only through code generated in another language, and agents write Isabelle far less well than Lean.
- rejected: an agent proposed an executable model tested with no proof, as the end state; the owner rejected it, because testing finds counterexamples but cannot show there are none.

### decision lean-records-joins-in-edge-order
Lean uses one ordered list of join inputs and invariant reads per machine edge for symbolic states and arrival records. Each read sees only choices made so far.
- rejected: an agent proposed adding machine points at intermediate joins; the architect rejected it for the owner, because extra steps would require new proofs about scope exits and concurrent scheduling.

### decision soundness-proof-is-checked-in-the-same-work
`proof.yml` gates each change to the specification or its model: every covered rule line is marked or listed with its hash, and every theorem uses only Lean's three standard axioms.
- rejected: an agent proposed bringing the model and proofs up to date before each release; the owner rejected it, because a defect admitted by a changed rule would reach downstream pins before the proof saw it, and the catch-up is a separate cadence of its own.
- rejected: an agent proposed bringing the model and proofs up to date from time to time; the owner rejected it, because every formal model in the specification-representation study's precedents that was kept on its own cadence drifted and then froze.

### decision open-lean-statements-have-files-of-their-own
`lake exe theorems` derives which statements of the model are proved from the built library, and each open statement has a file of its own under `proof/Whitefoot/open/`.
- replaced: One table listing every statement as proved or open was on main; the architect changed it for the owner, because works that each proved their own statements conflicted on it at merge (data: `research/investigations/merge-conflicts/README.md`).
- rejected: an agent proposed keeping the table sorted by name with a blank line between entries; the architect rejected it for the owner, because progress would stay readable in the repository, but 5 of 60 replayed conflicts would remain (data: `research/investigations/merge-conflicts/README.md`).

### decision lean-models-and-fixtures-share-a-precompiled-library
The model and its fixtures share one precompiled Lean library, and each has a root that lists every module.
- replaced: A separate Lake library for each model and for the fixtures was on main; the architect changed it for the owner, because even with direct imports, a draft definition edit rebuilt unrelated fixtures (data: `research/investigations/test-economy/lean-rebuilds.md`).

### decision lean-model-files-are-lean-modules
Every file of the Lean model is a Lean module with its definitions exposed, so what imports it does not depend on its proofs; the fixtures are ordinary files.
- replaced: Keeping model files outside Lean's module system was on main; the owner changed it, because a change inside one proof rebuilt every file that imports it, 748 s against 21 s (data: `research/investigations/test-economy/lean-rebuilds.md`).

### decision the-host-layer-is-modeled-once
The model has one host call layer; appendix B's host functions and the outcomes and histories it permits are outside, a parameter of each theorem that depends on them.
- rejected: an agent proposed each host function's permitted outcomes as Lean predicates over an abstract host world; the architect rejected it for the owner, because thousands of lines restating POSIX and Windows behaviour would aid no safety theorem and need edits for every host function change.
- rejected: an agent proposed the host declarations hand-copied into Lean as instance data; the architect rejected it for the owner, because the copy duplicates the appendix's interface text, drift shows only through line hashes, and the grammar part reads the same text.

### decision lean-model-runs-cancellation-from-bodies
The Lean model links `std::time`'s eight cancellation functions with a program from appendix B's bodies and runs them with the machine steps every shared object has.
- rejected: an agent proposed machine steps by which the host makes, shares and ends handles; the owner rejected it, because every proof that splits on a step would grow, and making or ending a cancellation handle would become observable.
- rejected: an agent proposed running them as ordinary functions while the draft calls them host calls; the owner rejected it, because the proofs would speak of something other than the draft's text.

### decision reference-parameters-apart-by-the-enclosing-row
The Lean model's chapter 9 judgments take paths under two reference parameters as apart where the enclosing row or contract covers both, one by a write; the trusted base keeps the entry's apart.
- rejected: an agent proposed keeping L4's judgment that any two reference parameters overlap until the draft states the rule; the architect rejected it for the owner, because the model would refuse every call passing two reference parameters to a helper that writes both, against the verdict table.

### decision syntax-attribution-is-outside-the-lean-model
The Lean model leaves out which rule, place, expected terminals and first defect a lexical or grammar rejection reports, and compares such a case by the class of the judgment that fails.
- rejected: an agent proposed modeling the syntax-error attribution of the lexical and grammar chapters and comparing each rejecting case's cited rule and place; the owner rejected it, because it grows that part by a third and its proof must face it, while attribution changes no verdict or run.

### decision construct-rows-run-on-the-lean-machine
The construct table's rows run on the model's machine, with operation values, callee resolution, releases and field steps as parameters that later parts of the model give.
- rejected: an agent proposed describing each row as data alone (accesses, control, obligations) until the parts that give operation values and releases exist; the owner rejected it, because the rows would have no evidence from running, and the older parser's provisional rows would stay longer.

### decision source-starts-pass-only-values
The Lean proof that starts pass only values covers all code with overlap sites from a source, since the starting row is undefined if an argument evaluates to a reference.
- rejected: an agent proposed proving the premise only for programs without `spawn`; the architect rejected it for the owner, because programs with both starts and overlap sites would need an extra premise until the model checks argument types.

### decision the-machine-lists-states-beside-a-statements-target
The Lean machine's atomic header lists the objects a statement names beside its target; the statement holds all of them and writes only the target's state.
- rejected: an agent proposed one list of all the objects in place of the target; the architect rejected it for the owner, because dozens of Lean works under way would all have to change (data: `research/investigations/spec-redesign/LEAN-L12/1980.md`).
- rejected: an agent proposed a second field of the strand for the objects held beside; the architect rejected it for the owner, because a clause left out there raises no Lean error and the theorem then says nothing of a cancellation (data: `research/investigations/spec-redesign/LEAN-L12/1980.md`).

### decision chapter-seven-keeps-an-atomic-target-apart-from-the-states-beside
Chapter 7's event of an atomic begin names its target and handle, and a header holds the guard's places and the bindings of the states beside the target.
- rejected: an agent proposed a fourth argument of the event for the states beside; the architect rejected it for the owner, because every place that writes the event's three arguments would change, the guard read there or not (data: `research/investigations/spec-redesign/LEAN-L4/2125.md`).
- rejected: an agent proposed an event for each state beside; the architect rejected it for the owner, because every proof by cases on events gets one more and the rule that a begin stands alone in its node would change.
- rejected: an agent proposed one list of all the states with no target; the architect rejected it for the owner, because the machine keeps its target apart, so each proof, those about one object included, would first find it in the list.

### decision the-machine-overlaps-one-code
The Lean model's machine runs one code at an overlap site, overlapping it or not by the implementation's choice, and counts each member's inputs and identities by member.
- replaced: overlap written in the code, members naming their own copies of accumulated cells and counted by the strand that ran them, was on main; the owner changed it, because a permission's statement would then compare two codes through a transformation the proofs must also prove.

### decision lean-model-states-starvation-freedom-apart-from-weak-fairness
The Lean model keeps `Fair` as weak fairness and states `StarvationFree` apart, the conditional rest of WAIT-2's promise for begun statements; a theorem that needs the promise takes both.
- rejected: an agent proposed correcting `Fair` to WAIT-2's whole promise; the owner rejected it, because conclusions that hold under wider schedules should stand on their own, and the rest should show that they depend on starvation freedom.

### decision lean-parts-read-unmodeled-chapters-through-an-interface
The Lean model's relation part reads the machine's values and places, and merged parts' definitions over them, directly, and the rest of other chapters through one interface their parts instantiate.
- rejected: an agent proposed writing the relation part only after the parts for types, ownership, the operation table and calls merge, on their definitions; the owner rejected it, because the relation part, and with it the switch that needs every part's model and statements, would wait behind them.

### decision lean-parts-read-one-record-view
Lean parts read a program through part L13's one record view, typed by chapter 6; the construct rows and the parts read at their points read the parse tree's `Source` until they move to it together.
- rejected: an agent proposed adding starts and atomic statements to the record view before chapter 12's views read it; the architect rejected it for the owner, because the first concurrent program's statement, proof and probes would wait for that projection.
- rejected: an agent proposed a record view of chapter 6's own beside part L13's; the owner rejected it, because a declaration's fields, readonly marks and generic lists would be written twice and could disagree, the grammar part would project twice, and L13's typed data would stay hand-written.

### decision l8-truth-operands-and-binder-names-are-checked-at-formation
L8's act formation asks the truth type of each truth row operand, as a well-formed state does, and that a counted binder and its upper endpoint have no named constant's name.
- rejected: an agent proposed leaving formation as it was and not expanding an operand of another type in `State.statedBy`; the architect rejected it for the owner, because the model would accept rows the specification does not allow and each proof and instance reading `statedBy` would be rechecked.
- rejected: an agent proposed taking the binder's condition as a premise of `EdgeActsCovered`; the architect rejected it for the owner, because every use of the statement, the final composition included, would have to prove it.

### decision l8-header-condition-is-checked-at-formation
A loop header whose counted binder has a known formal's referent root is refused by L8's formation check `HeaderInfo.formedIn`.
- rejected: an agent proposed taking the condition as a premise of `TransfersExtend`; the architect rejected it for the owner, because every piece that uses the theorem would have to prove it, and the header's statement would be reopened.

### decision lean-header-formation-checks-that-listed-parts-are-declared
The Lean model checks at formation that each part of a parameter's referent a loop header lists, short of the whole, is at or below a place the function declares to write.
- rejected: an agent proposed proving it from the source instead; the architect rejected it for the owner, because the proof would wait for the reading of the source and give no stronger conclusion.

### decision lean-join-premises-are-asked-at-the-join
The Lean model's join formation asks more of its inputs than that they are well formed, such as free bound and entry version names, `u64` measures, and no alias in the fork.
- rejected: an agent proposed putting the conditions on inputs in the state's well-formedness, which every transfer must keep; the architect rejected it for the owner, because asked at the join they leave the other pieces nothing to prove again.
- rejected: an agent proposed taking the fork's condition as a premise of `TransfersExtend`; the architect rejected it for the owner, because every piece that uses the theorem would have to prove it, and a merged piece's statement and proof would be reopened.

### decision lean-formation-asks-for-the-roots-a-transfer-keeps
The Lean model's formation asks that each input of a join has every root of the join's state, and that the state entering a counted loop has the binder's root.
- rejected: an agent proposed proving instead that each point's state has exactly the roots in scope there; the architect rejected it for the owner, because it needs a proof for the edges of every kind of statement, an estimated 500 lines or more.

### decision l8-transfers-extend-covers-the-headers-intermediate-states
L8's `TransfersExtend` gives a loop header's intermediate states `headerSummaries` and `headerValues` well formed, each extending the one before, as it does the final `header`.
- rejected: an agent proposed that the header's piece prove those two states well formed itself, the shared statement unchanged; the architect rejected it for the owner, because it repeats the transfer piece's work on the header, an estimated several hundred lines.

### decision l8-unwritten-kept-asks-no-contents
L8's `UnwrittenKept` says of an iteration which places stay and which roots still hold a value; that unlisted contents agree follows from the header's check of its list of writes.
- replaced: keeping agreement with all earlier contents was on main; the architect changed it for the owner, because an iteration that appends an element to a window does not meet it.
- rejected: an agent proposed comparing the contents with those on entering the loop alone; the architect rejected it for the owner, because it leaves a premise that can be derived and that every later proof would have to supply.
- rejected: an agent proposed keeping agreement with all earlier contents of the right type; the architect rejected it for the owner, because it needs unmeasured further proofs whose results nothing later uses.
- rejected: an agent proposed comparing each iteration with the arrival on entering the loop; the architect rejected it for the owner, because the symbolic run would have to record each loop's entering arrival, changing its structure, the composition and the instances that use it.
- rejected: an agent proposed keeping the comparison under a condition that the loop keep the parts above each written place and each array's length; the architect rejected it for the owner, because composing overlays across iterations is unmeasured work guessed at over a thousand lines.
- rejected: an agent proposed counting a written root that a loop may empty as written whole in STATE-5's header; the architect rejected it for the owner, because it revises the specification, the compiler and the model and gives the header fewer facts with no correct program newly accepted.

### decision l8-call-reads-are-corrected-in-the-model
The Lean state reads a call's type invariants as postconditions over the result or referent, and takes no version's value for a returned read where that version may not hold it.
- rejected: an agent proposed only adding premises that leave the failing cases out of the statement; the owner rejected it, because a call that writes a range whose element type has an invariant would stay unproved, and the later correction would redo every proof resting on it.

### decision lean-forwarded-measures-share-the-direct-read
A forwarded protected measure in Lean shares the atom and scalar of the direct read on the same version and path when every arm has them, and the actual observation supplies its type evidence.
- rejected: an agent proposed linking separate measure reads by added derivation equalities; the architect rejected it for the owner, because the equalities would use up the derivation's allowance.

### decision lean-forwarded-measures-check-each-observation
Lean defines each protected contract measure only where the observed and selected readings give one number, an entry read selecting the version before the call's writes and an exit read the one after.
- rejected: an agent proposed a condition on the whole symbolic state that active observations agree with their versions; the architect rejected it for the owner, because every state change, join and derivation proof would carry it, and it could constrain arms not taken.

### decision l8-lookups-take-only-whether-a-length-admits-the-index
A Lean call comparison takes of the length an element or a segment is looked up by only whether it admits the index, and leaves out no accepted call for a length.
- replaced: a limit that left out rows naming a window part, page or segment, or an element beside another written measure, was on main; the owner changed it, because refusing at the declaration entries no function performs gives the limit from acceptance, with the states' versions kept.
- replaced: comparing the length as a word of an element's lookup, with a limit leaving those calls out, was on main; the architect changed it for the owner, because the specification holds a length and an element apart and accepts such calls [WIN-2].

### decision l8-a-called-functions-window-parts-are-every-slot-it-reaches
In the Lean state a call that runs a body reads its row's `last` as every filled slot and `next` as every free one, as the caller's row that covers it; an operation table row's part is one slot.
- rejected: an agent proposed widening the two parts in chapters 7 and 9 as well; the architect rejected it for the owner, because those chapters judge each access at the length it is made at, which is right, and would lose exact answers and need merged proofs redone.

### decision l8-header-and-call-inputs-equal-the-store
After a loop's header and after a call, the Lean state's own inputs equal what the store holds of each root, the parts no observation reads included.
- rejected: a reviewer agent proposed that a call's version take newly shown parts from the returned store, sparing the premise `shownAlike`; the architect rejected it for the owner, because STATE-3 reads the old version apart from the written place, and versions would need formals' observations.

### decision l8-entry-takes-its-reads-as-a-premise
Part L8's entry arrival takes as a premise that the reads of the entry's clauses are available in the entry frame, as local invariants and call returns do.
- rejected: an agent proposed bounding a passed range's element count in the shared definition of a typed capture; the architect rejected it for the owner, because every L8 piece reads it, so merged and running proofs could change, and the entry's other reads would still need a proof.

### decision l8-exit-takes-typed-parameter-contents-as-a-premise
Part L8's `ExitDerivedGivesReturn` takes as a premise that each parameter's content at entry is a value of the parameter's type.
- rejected: an agent proposed that `CoversUnder`, the shared coverage of an arrival, guarantee it; the architect rejected it for the owner, because every block uses that definition and merged proofs would have to change with it.

### decision l5-statements-reading-prelude-enums-speak-of-a-programs-inventory
Part L5's statements that read prelude enums' values, `AccumulationIdentityBool`, `AccumulationIdentityLaws` and `ResultsInResultType`, speak of a program's inventory (`Inventory.of`), as L3's do.
- rejected: an agent proposed keeping every inventory with a premise that it declares `Bool` as the prelude does; the owner rejected it, because it needs a new definition that every proof reading the two statements carries, for a generality no program uses.
- rejected: an agent proposed keeping `ResultsInResultType` over every inventory with a premise that it holds the prelude's declarations; the owner rejected it, because no other statement of the model takes a premise of that form.
- rejected: an agent proposed rows that give a `Bool` or a `Result` admitting their operand types only at an inventory that declares it; the owner rejected it, because it changes the model's selection of rows, while the specification's prelude is always there.

### decision l5-window-facts-speak-of-admitted-applications-and-layouts-that-read-back
Part L5's `WindowRowFactsSound` speaks of an application its row's Operand types cell admits, under any layout that gives a head exactly to a ring and reads back each window it stores.
- rejected: an agent proposed adding only the premise that the row admits the application, and stating it of the machine's layout alone; the owner rejected it, because the rows and the statements about them take any layout, and the machine's layout's round trip has to be proved either way.

### decision lean-source-typing-requires-source-records
`ModulesPass` needs raw verdicts, recorded interfaces, unfilled typing, own-file qualified uses, full token streams, parts and name classes by kind, const names not foreign keys, IDENT module paths.
- rejected: an agent proposed proving the syntax projection before stating the module result on its output; the architect rejected it for the owner, because every typing proof that reads the result would wait for the projection across chapters.
- rejected: an agent proposed computing const slots by declaration kind instead; the architect rejected it for the owner, because it changes chapter 6's own definitions, every merged proof that reads const slots would need rechecking, and the grammar fact would be hidden in a computation.
- rejected: an agent proposed the record parts premise for functions only; the architect rejected it for the owner, because the same gap would stay in structs, interfaces and the other forms, whose fields and members the value type and const source proofs read.
- rejected: an agent proposed deriving the exclusion from the argument-kind check, with no name-class premise; the architect rejected it for the owner, because the premise is a cheap local exclusion on programs the grammar admits, while the derivation costs about 500 more lines.

### decision lean-source-format-composes-from-items
The Lean source format proof composes item readers' local obligations over derived files separately from the readers and their integration with execution and conformance.
- rejected: an agent proposed leaving the conversion to the full conformance work and proving its format afterwards; the architect rejected it for the owner, because a missing field found during the proof could force changes to the conversion and the chapters already using it.
- rejected: an agent proposed implementing the shared representation, all readers and the proof together; the architect rejected it for the owner, because every part would wait for the slowest proof and one review would span several chapters.

### decision lean-instance-names-are-computed-from-the-instance
In the Lean model an instance's name in the source the machine runs is computed from its function and actuals, and distinct instances are proved to have distinct names; the entry's instance is `main`.
- rejected: an agent proposed numbering the instances by their place among those the program reaches; the architect rejected it for the owner, because parts that number them separately could disagree.

### decision lean-generic-functions-are-judged-at-instances
In the Lean model chapters 7, 9 and 11 judge a generic function at its concrete instances alone, and a program that has one not judged as written still gets a verdict.
- rejected: an agent proposed giving no verdict to a program with a generic function that is not judged as written; the architect rejected it for the owner, because no program that uses a library module with a generic function would then get one.

### decision lean-instance-sources-write-a-copying-move-as-a-read
When generating an instance, the Lean model removes `move` where the concrete type has copy and leaves the original generic body unchanged.
- rejected: an agent proposed keeping the `move` and having the rows, states and ownership bodies each ask whether it copies; the architect rejected it for the owner, because one judgment when the instance is generated leaves no place where they could disagree.

### decision lean-group-arguments-beside-names-are-kept-apart
The Lean record view keeps a group introduction's arguments that are not one name or literal apart from its binder names, each with its position, and FN-3's check refuses an introduction that has any.
- rejected: an agent proposed replacing the binder names with the full written arguments; the architect rejected it for the owner, because the merged proofs that read the names would have to be proved again.

### decision lean-type-checks-erase-typing-results
Chapter 6 erases derived calls, types and access uses before judging each module, while chapter 5 checks access on the typed records.
- rejected: an agent proposed proving each lookup, typing operation and check independent of the added results; the architect rejected it for the owner, because avoiding a pass over the records would require maintaining those proofs through every change to the readers.

### decision lean-fn6-reports-share-argument-children
Only the Lean model's FN-6 report prints the changed argument as a table with one row per distinct subterm and an ordered reference for each child position.
- rejected: an agent proposed changing the default printing of every generic argument in Lean; the architect rejected it for the owner, because unrelated diagnostics and debugging output would change too.

### decision lean-fn6-keeps-supplying-occurrences
The Lean model's FN-6 graph keeps both the enclosing use and the supplying type or call on each dependency, with distinct sites for equal types written in different places.
- rejected: an agent proposed looking up supplying types only when reporting an error; the architect rejected it for the owner, because the graph would lose separate occurrences and reporting would have to recover them and prove the correspondence again.

### decision lean-prelude-classes-follow-the-declarations
L3 checks advertised prelude types against fixed declarations and Run, gives advertised values no class, and admits extra classes only for constructors and built-in bounds, variants of fixed enums.
- rejected: an agent proposed requiring evidence that the toolchain's prelude classes agree with the language declarations; the architect rejected it for the owner, because each user of the module theorem would carry that premise through to the safety proof.

### decision lean-declaration-text-preserves-identity
Lean collects each module once, recognizes host types by their full standard library identity and keeps package, module and name boundaries in the text used to read back declarations.
- rejected: an agent proposed reading structured identities directly and dropping text uniqueness; the architect rejected it for the owner, because that changes shared interfaces and proofs and leaves other readers of declaration text to distinguish declarations separately.

### decision l3-scope-uses-original-module-reports
L3's module verdict proof supplies the scope proof with the original program's TYPE-9 placement reports.
- rejected: an agent proposed proving the transfer of placement reports in the scope work; the architect rejected it for the owner, because that would repeat the module selection proof.

### decision l3-scope-takes-raw-exchange-operand-types
L3's argument expansion proof supplies the scope proof with the types of raw exchange operands from the written callback paths and the module verdicts.
- rejected: an agent proposed proving in the scope work that raw exchange arguments correspond to their expanded arguments; the architect rejected it for the owner, because that correspondence belongs to the argument expansion proofs and would add an estimated 600 to 1200 lines here.

### decision const-application-expansions-take-non-nominal-heads-as-a-statement
L3's const application proof takes expansion of the items on a non-nominal type head as a shared statement, proved with the expansion of written arguments.
- rejected: an agent proposed a separate item for non-nominal heads; the architect rejected it for the owner, because both items would have to relate chapter 6's executable expansion to the model's expansion judgment.
- rejected: an agent proposed proving this case in the const application proof; the architect rejected it for the owner, because that would roughly double the proof and duplicate work on written arguments and reports.

### decision l3-root-fields-take-traced-consts
L3's proof that layout descendants of a concrete root stay concrete uses the shared statement `ConstsTraced` to locate the sources of const arguments in written field types.
- rejected: an agent proposed proving the sources of field consts in the field proof itself; the architect rejected it for the owner, because it would duplicate the work on nested applications, forwarded interfaces and bindings in the proof of `ConstsTraced`.
- rejected: an agent proposed a separate open statement for field consts; the architect rejected it for the owner, because it would state the same fact twice and the field proof would have to switch to `ConstsTraced` later.

### decision lean-entry-walks-report-unfinished
The Lean model passes fuel separately to entry walks, and both `check` and `composes` return `unfinished` without a verdict when a required walk does not finish.
- rejected: an agent proposed well-founded walks under a structural bound from chapter 6, proved never to cut a walk after module checks pass; the architect rejected it for the owner, because chapter 6 would also state a rank bound and each of three walks would need a bound and a termination proof.

### decision lean-release-search-uses-finite-owned-parts
L3 decides release work on substituted types and guarantees termination for applied types in regular inventories, with no termination promise for unchecked recursive growth.
- rejected: an agent proposed computing a structural bound that also ends the search on invalid declarations; the architect rejected it for the owner, because the callers need only the finite closure of owned parts and computing a bound would need a further proof.

### decision l3-typing-reads-operation-results-from-the-table
L3's typing takes an operation's result from the operation table at the program's inventory, and no L3 statement has a premise about operation results or prelude signatures.
- rejected: an agent proposed proving completion for arbitrary external type results; the architect rejected it for the owner, because missing arguments and unbound parameters would require a separate finiteness and readback proof.

### decision const-argument-sources-take-local-premises
L3 proves const reports even for incomplete records, traces sources under complete expansion and local group and binding conditions, and verifies receivers when head lookups agree.
- rejected: an agent proposed requiring complete expansion, valid groups, acyclic binding paths and lookup agreement throughout the program for every guarantee; the architect rejected it for the owner, because a missing argument elsewhere would block even the lookup failure guarantee.

### decision const-application-sources-are-proved-separately
L3 gives the instance and written evaluation proofs one statement about open and closed const applications, composed from statements about expansion, source positions and receiving declarations.
- rejected: an agent proposed adding these facts to the binding and application proof; the architect rejected it for the owner, because that proof would also have to establish lookup agreement and the kind of each receiving parameter.
- rejected: an agent proposed proving the declaration facts together with the instance checks; the architect rejected it for the owner, because those proofs can proceed in parallel through one shared statement.
- rejected: an agent proposed delivering the model corrections and all three proofs together; the architect rejected it for the owner, because other proofs would wait for the corrections and one review would cover all the proofs.
- replaced: a statement about symbolic const applications only was on main; the architect changed it for the owner, because the written evaluation of closed arguments needs the same facts at their applications, which the proofs read without closedness.
- rejected: an agent proposed a separate statement for closed arguments; the architect rejected it for the owner, because a new item would prove the same three facts again for another kind of argument.

### decision lean-unresolved-constructors-keep-their-children
L3 reads a complete constant construction whose head or arguments fail as an unevaluable value with its field names and children.
- rejected: an agent proposed recording failed constructions and their dependencies separately; the architect rejected it for the owner, because the module check would have to join those records and prove that they correspond to every nested occurrence.

### decision l3-layout-search-accounts-for-excluded-fields
For a reachable layout cycle L3 requires a report or, only outside `Regular`, an excluded reachable field with a potentially growing argument and a dependency path back to its owner.
- rejected: an agent proposed requiring completeness only for well-formed source records with valid generic recursion; the architect rejected it for the owner, because a missed cycle on incomplete records would need no explanation and every consumer would first have to establish source formation.

### decision l3-layout-reports-keep-the-whole-cycle
L3 checks the specification's full ordered layout cycle even when its length grows exponentially, leaving structural limits on expansion and the cost proof to the work on generics.
- rejected: an agent proposed waiting for structural limits before correcting the layout model; the architect rejected it for the owner, because that would delay the fixes for missed cycles and wrong sites and the proofs will still apply to programs within those limits.

### decision l3-module-checks-share-a-restricted-input
L3's module checks share an input that limits record reads to the module and reachable interfaces, and a separate proof recovers the original program's reports on success.
- rejected: an agent proposed passing the whole program to each check and proving its independence from other modules' bodies separately; the architect rejected it for the owner, because every new or changed read would need that proof even for malformed inputs.

### decision l3-lookups-place-the-found-module
L3's lookup proof shows that a covered lookup in a retained scope finds a declaration only of the target module or a request, and the typing proof reads it from `Lookups`.
- rejected: an agent proposed proving in the typing work that the requests cover the dependency closure and the bundle's selection; the architect rejected it for the owner, because it would repeat the lookup proof's reasoning, an estimated 600 to 1,000 lines.

### decision l3-restricted-lookups-state-their-targets
L3's restricted-input lookup statement also states that retained lookups reach retained declarations and that group paths resolve alike, which the lookup proof proves.
- rejected: an agent proposed proving them in the expansion proof; the architect rejected it for the owner, because the facts are then derived once and the expansion proof need not wait for the lookup proof.

### decision l3-argument-kinds-and-scope-take-complete-records
L3's function argument kinds and all argument scope conclusions take the program's complete records, from which they read that no binding declares a generic.
- replaced: a local premise that only the bindings an argument's tokens select declare no generic was on main; the architect changed it for the owner, because it missed a binding entered through another entry's member name and kept a description of entry paths beside the expansion rules.
- rejected: an agent proposed keeping the local premise and adding the member-name route; the architect rejected it for the owner, because a later route of the expansion could be missed again and relating expansion nodes to written tokens would add several hundred lines.
- rejected: an agent proposed relating expanded function nodes to written tokens without the record shape; the architect rejected it for the owner, because it adds several hundred to over a thousand lines with no known counterexample and may fail on some malformed record.

### decision l3-argument-kinds-take-construction-headers-as-a-statement
L3 proves, from TYPE-5's rejection of an undeclared variant and the listed interface records, that every construction a passing declaration makes names an identity with a header.
- rejected: an agent proposed rejecting such a callee in the model's argument checks with a rule and condition of its own; the architect rejected it for the owner, because the model would decide language behavior without the specification, and the construction report proof would grow.
- rejected: an agent proposed a local premise that the constructed type has a header, supplied by four merged consumers; the architect rejected it for the owner, because four merged proofs would change and the scope type proof could not supply it before the draft gives the rule.
- replaced: Taking this fact as an open statement was on main; the owner changed it, because the draft now rejects a construction whose type declares no such variant, as the compiler does, and the statement can be proved.

### decision lean-types-and-keys-hold-function-arguments
The Lean model's nominal types hold type, const and function arguments in three lists, and type equality, substitution and instance keys compare all three.
- replaced: types without function arguments, with L3's key and nominal checks ignoring those in nominal arguments, was on main; the architect changed it for the owner, because the model accepted a table built with one hash function where another's was required, which the specification refuses.
- rejected: an agent proposed one list of all three kinds in written order; the architect rejected it for the owner, because every definition and proof that takes a type or const argument by position would be rewritten, the operator and property table proofs among them, with no gain for checking.

### decision lean-instance-identity-assumes-nominal-argument-order
L3's key stores a nominal argument's types, consts and functions separately, so its identity law assumes matching kind order inside nominal arguments of the same declaration and retained length.
- rejected: an agent proposed storing the kind order in the key; the architect rejected it for the owner, because distinguishing orders FN-2 already refuses would change the type representation and its readers and require their proofs to be checked again.

### decision lean-reachable-instance-keys-agree-across-views
Every L3 view assigns each reachable instance the model's concrete key, so the same full request can be traced to the same closure row in every view.
- rejected: an agent proposed tracing requests only in the view used to recover the closure rows; the architect rejected it for the owner, because another view could assign the request to another row and the report proof would lose its guarantee about the requester.

### decision lean-model-forms-the-standard-librarys-graph
The Lean model's bound unit forms the standard library's graph, as it forms every package's, once a program selects a module of it, after the program's own graph.
- rejected: an agent proposed keeping the model and taking ordered standard library rows as a premise of the statements and of `Regular`; the architect rejected it for the owner, because the safety theorem would assume a fact of the toolchain's library and the model would disagree with MOD-10.

### decision the-lean-model-proves-call-target-selection
The Lean model selects a bundle's standard library modules by resolving its written paths in their roles and proves `CallTargetsSelected` for L3.
- replaced: taking `CallTargetsSelected` as a premise of `InstancesFinite` was on main; the architect changed it for the owner, because the safety theorem needs a proof that selection covers written uses and the types of constants they read.
- rejected: an agent proposed correcting bundle selection while splitting the instance finiteness proof; the architect rejected it for the owner, because moving typing helpers into the modules part and changing its model and fixtures would delay the split.

### decision l4-root-and-state-origin-inductions-share-one-skeleton
Part L4's run inductions of root tracking and of state origins share one step-by-step case split over a fact of a frame and the frames below it, each an instance with its own obligations.
- rejected: an agent proposed a copy of the case split for state origins; the architect rejected it for the owner, because the same ~500-line split would be kept twice and every change of a machine step would edit both.

### decision l4-atomic-backedges-reach-labelled-heads
In an L4 body with an atomic begin or end, every backedge from a node labelled by the forward pass reaches a labelled head whose input equals the source's output.
- rejected: an agent proposed propagating atomic labels over all edges to a fixed point; the architect rejected it for the owner, because keeping more irregular graphs would require another propagation procedure, a termination proof and changes to the proofs that use the labels.

### decision l4-exit-history-bounds-reference-roots
L4's exit history admits constants, shared state, registered frozen roots and bindings on the same strand up to the current activation, strictly older for entry copies.
- replaced: A bound limited to constants, shared state and bindings was on main; the architect changed it for the owner, because a row may overwrite a reference before it ends, so its frozen targets, empty bases and selecting keys need registration at formation.
- rejected: an agent proposed also relating every valid state reference to an unfinished atomic statement; the architect rejected it for the owner, because this would add tracking through calls and widen the interface of the parallel exit proofs.

### decision call-aliasing-covers-by-the-selection-at-the-call
Part L4's `CallAliasing` covers each write during a call by a place its written paths select in the store its calling row left, the call's duration measured by depth.
- replaced: selecting the call's written paths again in the store before each write was on main; the overseer changed it for the owner, because EFF-5 fixes their indices at the call, and no fact about descriptor words is then needed (data: `research/investigations/spec-redesign/LEAN-L4.md`).

### decision l4-terminal-clause-counts-handles-left-in-states
At entry return with a handle-free status, L4 counts handles given as those ended plus those left in the entry caller's storage and in the states or values of surviving objects.
- replaced: requiring that every handle has ended was on main; the overseer changed it for the owner, because an accepted program can store an object's handle in its own state, where it never ends, and the count still shows that only such cycles leak.
- rejected: an agent proposed promising full release only for programs with no cycle at the end; the overseer rejected it for the owner, because one cycle would leave a program with no promise at all, not even for its other handles.
- rejected: an agent proposed forbidding droppable shared types that can hold their own handle; the overseer rejected it for the owner, because shared lists and graphs accepted today would be refused, with a separate change to the specification and its verdicts.

### decision l4-assignments-release-the-old-value-of-every-type
In the Lean model, an assignment over a held value reads it, writes the new one and releases the old, by one rule for all types, but a member's constant accumulation of a cell only writes.
- rejected: an agent proposed that the realization relation neither read nor release an old value with copy; the architect rejected it for the owner, because the relation would split by type and many merged ownership proofs would be redone, for fewer steps in the model.
- replaced: one rule for every assignment, a member's marks included, was on main; the architect changed it for the owner, because a member's copy starts unwritten, so there is no old value to read, and releasing an integer or a `Bool` does nothing.
- rejected: an agent proposed changing the machine so that only an overlapped member's row differs; the architect rejected it for the owner, because it goes beyond this change and the proofs of other parts rest on the machine.

### decision l4-first-concurrent-instance-is-the-generated-code
Part L4's first concurrent case of realization is the code the construct table generates for `tests/programs/bound_context_block_end.wf`, judged against chapter 7 bodies written by hand.
- replaced: a hand transcription of the case run through the fixtures' lowering was on main; the architect changed it for the owner, because the proof of the generated code says the same of the code itself, and the old check cost about 124 s and a second text to maintain.
- rejected: an agent proposed keeping the transcription's check beside the new proof; the architect rejected it for the owner, because it nearly duplicates that proof, though an independent text might show an error in the other.

### decision l4-first-case-walk-is-checked-by-the-kernel-in-subtrees
The kernel checks the first case's one walk, for safety, progress and realization, as its top and subtree theorems joined by a generic lemma, so the realization theorem has no premise.
- rejected: an agent proposed checking the walk only by native evaluation and stating the theorem on the walk's truth; the architect rejected it for the owner, because the item's "proved" would not be reached and an item of its own would have to supply it.
- rejected: an agent proposed first proving the environment and race checks once to cut the cost per machine, then choosing again; the architect rejected it for the owner, because it takes one or two more rounds and new generic lemmas, its result is uncertain, and failing returns to the others.

### decision l4-checks-re-slice-bounds-at-formation
L4 checks each re-slice against the elements available at formation after earlier bindings in the node, even if a later binding replaces its result.
- rejected: an agent proposed requiring the upper bound at formation only as a premise of the length theorem; the architect rejected it for the owner, because the shared check would still admit a truncated slice and each use of the theorem would need a separate proof of the bound.

### decision l4-realization-judges-each-access-in-the-store-before-it
L4 judges each access in the store earlier accesses leave, keeping the initial parameter target, and pairs each completed explicit frozen crossing's handle result with the object selected there.
- rejected: an agent proposed a program-form premise excluding nodes whose accesses read a binding or measure an earlier event of the node writes; the architect rejected it for the owner, because the theorems would leave such nodes out, and a construct row making them would bring the gap back.

### decision row-cover-is-judged-at-each-access
Before each access the Lean model checks effect cover including resolution reads of head, capacity, segment boundaries and each explicit frozen crossing's handle under the operand's read entry.
- rejected: an agent proposed a condition that no later event of a node depends on a length an earlier one changed; the architect rejected it for the owner, because it is the smaller change but leaves programs with several operations in one step out of the proof.
- rejected: an agent proposed that effect rows name `reads(r.head)` for an element of a ring; the architect rejected it for the owner, because every function that reads a ring's element would write one more entry, which shows how the ring is stored.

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

### decision l4-event-places-include-source-operands-in-order
L4 lists source uses in order by one operation for initialization, assignment, return and share, checking slot bases and storage tags on every listed path and using offsets within selected ranges.
- rejected: an agent proposed combining all events' value operands with their other places; the architect rejected it for the owner, because this would reconstruct the interleaving of value and reference arguments and require rechecking the order for other events.

### decision l4-reads-an-offset-at-its-selector
L4 reads each offset from its unique source at the selector in evaluation order. Dependencies are acyclic. Captured offsets and saved update destinations are evaluated only once.
- rejected: an agent proposed inserting reads by access number; the architect rejected it for the owner, because a preceding range length or map key can shift that number differently in the static list and on the machine (data: `research/investigations/spec-redesign/LEAN-L4/2145.md`).
- replaced: listing a separate read before the event was on main; the architect changed it for the owner, because that reads an index before its base and misses invalidation by a preceding argument [REF-2].

### decision l4-static-lists-hold-one-read-of-a-key
L4's static access list holds one read of a map key's bytes, by which effect rows are judged; realization widens it to one read for each byte of the key's value.
- rejected: an agent proposed letting the static list depend on the key's length at run time, one entry a byte; the architect rejected it for the owner, because the list could no longer be made from the source alone and the check of effect rows would need a new design.
- rejected: an agent proposed one read of the whole key in the machine and one entry in the list; the architect rejected it for the owner, because the machine would no longer read the bytes one by one as the specification says, and the proved map parts would be redone.
- rejected: an agent proposed leaving the list as it was and skipping key reads in the comparison; the architect rejected it for the owner, because a row that omits the key's read would still pass and the effect and ownership proofs waiting for the list would have no ground.

### decision l4-range-lengths-are-counted-from-the-reference
L4's realization lists no read for a range reference's length and counts it from the reference read; the static list, by which effect rows are judged, keeps the read.
- rejected: an agent proposed a table of numbers in every storage whose place n holds a length n; the architect rejected it for the owner, because arrays, windows, segments and pages would all change with their proofs, and the machine would make a read the draft does not have.
- rejected: an agent proposed an operand form of its own for a range's length; the architect rejected it for the owner, because every ownership rule and its proof, later ones included, would need one more case.

### decision l4-checks-resolution-at-effect-attribution
Part L4's Lean model checks that the path or cover anchor has no referent step left when attributing an access to an effect row.
- rejected: an agent proposed checking every written place when forming the program instead; the architect rejected it for the owner, because catching undeclared names there would also require proving that resolution survives rebinding, joins, loops and calls.

### decision l4-row-cover-refuses-writes-of-named-constants
L4's row cover refuses each write, consumption, update target and substituted writes entry rooted at a named constant, as CONST-2 and SET-1 state.
- rejected: an agent proposed proving constant-rooted destinations in the call and return proofs; the architect rejected it for the owner, because that proves cases of programs the specification refuses, and their return still writes undefined.

### decision l4-formation-roots-are-judged-as-slot-path-roots
Part L4's shared realization premise `evTyped` judges a reference formation's root as a slot path's (`slotRootTyped`), so a direct entry target needs a parameter the row reaches.
- rejected: an agent proposed it as a program premise of `RowHeldFit` and `RowEventsAgree` only, as release takes its premises; the architect rejected it for the owner, because main's handle count and release proofs read `RowEventsAgree` and would take and pass on the premise.

### decision l4-separates-entry-state-from-local-statements
At both ends of a realized row, no atomic binding of this activation names the whole state of an object any of its reference parameters' input target or range base names.
- rejected: an agent proposed requiring an empty holding list at every begin; the architect rejected it for the owner, because using it at later nodes needs a proof relating saved references and stored bindings to continuous holding across calls, transfers and scope exits.

### decision l4-row-end-shape-takes-the-open-state-type-as-a-statement
Part L4's `RowHeldFit` proof takes `OpenStateRootTyped`, the stack's type of the open statement's state at a row's end, as a premise that a run invariant over statement bindings proves.
- rejected: an agent proposed proving in the same item, over the whole run, that each statement binding naming an object's state has the object's creation type; the architect rejected it for the owner, because an induction over begins, calls, returns and scope exits would multiply its size.
- rejected: an agent proposed leaving `RowHeldFit` unproved and reporting the open state's case as a gap; the architect rejected it for the owner, because block D's composition would lack that part until the gap was settled.
- rejected: an agent proposed proving here its two row-local lemmas, the open binder valid on entry and the activation's statement records kept over the row; the architect rejected it for the owner, because the item would grow by a few hundred lines and merge later, while block D waits.
- rejected: an agent proposed changing the checker so that a statement's binding stays valid under writes through other parameters, then proving the validity; the architect rejected it for the owner, because it changes REF-2's judgment, a specification change, and is no work of this proof.
- rejected: an agent proposed proving the type in the same item by adding the statement bindings' types to the shared frame invariant; the architect rejected it for the owner, because it is large, changes several merged blocks, and was not researched.

### decision l4-induction-carries-the-agreed-run
L4's one induction over a run hands each step both invariants at every earlier machine and carries the shape of open states as a third conclusion; waiting frames' result places stay in the invariant.
- replaced: `OpenStateShapedOnEntry` as an open statement, a row knowing the agreement at its own machine alone, was on main; the architect changed it for the owner, because a callee may have written the state at an earlier step, whose agreement the proof needs.
- replaced: a separate induction after the main one, proving that shape, was on main; the architect changed it for the owner, because a host call that does not wait writes the state in its own step, and the row facts that write needs already read the shape, so the proof would be circular.
- rejected: an agent proposed restating the row theorems under the assumption that the state is shaped, to keep the separate induction; the architect rejected it for the owner, because it changes about ten thousand lines by a rough count and conflicts with proofs in progress.
- rejected: an agent proposed two structures of a run, one with the shape and one without, the first proved by a separate induction; the architect rejected it for the owner, because the main induction would still take one more premise.
- rejected: an agent proposed putting the open state's shape into the definition of one of the two invariants; the architect rejected it for the owner, because every proof keeping that invariant would show one more part, merged ones that do not concern shared state included.
- rejected: an agent proposed requiring that accepted programs keep a valid reference to an open state throughout its statement; the architect rejected it for the owner, because it changes which program forms the model admits, and a fixture shows accepted programs that do not meet it.
- rejected: an agent proposed that realization also check that state's shape when each node starts, as it does when one ends; the architect rejected it for the owner, because it is one more trusted assumption about the implementation, to be proved of compiled code later.
- rejected: an agent proposed the induction over the whole run in the same item; the architect rejected it for the owner, because it must cover calls, returns and waiting callers, about doubles the item by a guess, and delays the proof that waits for it.

### decision l4-header-summaries-keep-what-backedges-add
The Lean model's loop-header summary of part L4 holds only what the header's backedges add and only grows; a head reads what enters it anew in each round of the summaries.
- rejected: an agent proposed settling a loop anew from its seed when an earlier or enclosing loop's summary changes; the architect rejected it for the owner, because round counts multiply and grow exponentially with nesting depth, against decision checking-work-never-grows-exponentially.

### decision lean-result-comparisons-take-facts-of-every-smaller-choice
L12's statements that overlap keeps the in-order result take the members' facts of every execution taking no more sites, in any order; race freedom takes only the execution at hand.
- rejected: an agent proposed asking the facts of the execution at hand alone and proving that they survive reordering; the architect rejected it for the owner, because moving a member's whole run alone to another start would take thousands more lines, by a guess, and delay the reordering proof.

### decision lean-machines-are-compared-by-one-relation-without-scope-end-order
Parts L1 and L12 compare two machines by one relation, `Machine.Alike`, which leaves window records out and takes the roots a scope's end names in any order; L1 adds an equal external history.
- replaced: events compared exactly in part L1, with a relation of its own, was on main; the architect changed it for the owner, because the order of a scope's ended bindings has no meaning in the specification and no program sees it.
- rejected: an agent proposed that the machine sort the roots before it records a scope's end; the architect rejected it for the owner, because the machine would record an order the specification does not have.
- rejected: an agent proposed counting what a window record reads among what decides whether two steps are independent; the architect rejected it for the owner, because the record would add a scheduling edge and fewer steps could be exchanged.
- rejected: an agent proposed that the machine keep all its lists in one fixed order; the architect rejected it for the owner, because about 48,000 lines of proofs built on the machine would be redone.

### decision determinism-takes-what-strands-may-touch-as-premises
The Lean theorem that equal inputs give equal behavior takes as premises what accepted code keeps, such as that a guard reads no one-word cell and that a start passes only values.
- rejected: an agent proposed that the machine stop at such code and lose guards that read one-word cells; the architect rejected it for the owner, because about 50 proof files and the concurrency proofs under way would be redone.
- rejected: an agent proposed comparing neither scope ends nor how often a guard reads; the architect rejected it for the owner, because the theorem would say less.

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

### decision member-runs-end-no-atomic-statement
`MemberSite.Contributions`, a premise of L12's comparisons with the in-order result, says that a member run alone from any lawful copies ends no atomic statement.
- rejected: an agent proposed making the end of an atomic statement undefined in the Lean machine for a strand that holds none; the architect rejected it for the owner, because the interpreter and many merged proofs would change and the machine be checked against the specification again.

### decision member-runs-create-objects-with-one-walk
`MemberSite.Contributions`, a premise of L12's comparisons with the in-order result, says that a member run alone from any two lawful copies creates each object with the same release order.
- rejected: an agent proposed asking only that the orders agree on the value the object holds; the architect rejected it for the owner, because the relation the seven parts share would change, their merged proofs be checked again, and that agreement might need a premise of its own.

### decision a-guard-waits-while-its-whole-cells-are-unwritten
The Lean statement that a waiting guard changes only by writes assumes that the step writes no part of a one-word cell the guard has read.
- replaced: assuming only that the step's writes overlap no place the guard read was on main; the architect changed it for the owner, because the draft's text is right, a real one-word cell has one word, and the counterexample arises only in the model.
- rejected: an agent proposed counting claims for each part of a cell in the Lean machine; the architect rejected it for the owner, because the model would grow for a case the language does not have and finished proofs would change.

### decision second-whole-program-is-a-written-subscript-program
The Lean model's second whole program is `op4-pos-subscript-bound-by-caller-requirement`, whose subscript through a reference needs the callee's requirement.
- rejected: an agent proposed `tests/programs/ipv4_checksum.wf`; the architect rejected it for the owner, because the model stops at its first statement and needs constants, ranges and two window functions (data: `research/investigations/places-and-progress/SECOND-CASE.md`).
- rejected: an agent proposed `tests/programs/heap_run.wf`; the architect rejected it for the owner, because the model stops at its first statement and needs two library functions, fields and lengths (data: `research/investigations/places-and-progress/SECOND-CASE.md`).

### decision second-whole-program-proof-has-four-parts
Statements join the second program's four parts, the case and interfaces, acceptance, the rows' run and, after a separate array layout repair, ownership of the lowered transcription.
- rejected: an agent proposed proving ownership on the construct table's code; the architect rejected it for the owner, because that code realizes no program yet and ownership would wait for its repair (data: `research/investigations/places-and-progress/SECOND-CASE.md`).
- rejected: an agent proposed one item doing all four parts in order; the architect rejected it for the owner, because the statements and interfaces would reach main only with every proof, delaying the work that uses them.
- rejected: an agent proposed unifying the array layouts in the item introducing the statements; the architect rejected it for the owner, because the changes would overlap proofs in progress and delay both interfaces.

### decision first-concurrent-case-covers-every-ready-strand
The first concurrent case reads symbolic code from the source and states coverage for every ready strand at every machine of every execution, with coverage of arrivals as a consequence.
- replaced: `FirstCaseFactsWith`, requiring `Describes` for a given symbolic code, was on main; the overseer changed it for the owner, because one strand's symbolic steps alone do not account for another's writes to the store (data: `research/investigations/places-and-progress/FIRST-CASE-PROOF.md`).
- rejected: an agent proposed extending symbolic execution with steps by other strands and using the general statement for the case; the overseer rejected it for the owner, because this would change the shared statements of part L8 and require its unfinished proofs.

### decision lean-facts-closure-keeps-arrivals-with-the-machine
The Lean facts closure groups machines with step counts, arrivals, witnesses and a digest of which references are valid, then checks each normalized machine and outgoing edge once, in six parts.
- rejected: an agent proposed splitting the checks by initial scheduling choices; the architect rejected it for the owner, because this keeps the cost of checking repeated states and would require larger build budgets (data: `research/investigations/places-and-progress/FIRST-CASE-PROOF.md`).

### decision first-concurrent-case-uses-the-merge-build-for-limits
The first case's two facts closures require a passing fast proof check, at most 4 GiB per proof process and a formal merge build within its time budget and memory limit.
- rejected: an agent proposed delaying composition over fast build time and summed memory growth; the architect rejected it for the owner, because the baseline was over budget and both runs fit in memory (data: `research/investigations/places-and-progress/FIRST-CASE-PROOF.md`).

### decision first-overlap-case-is-a-program-of-two-calls
The Lean model's first case of automatic overlap is `par1-pos-two-calls-write-two-bindings`, two adjacent calls each writing a local binding through a reference.
- rejected: an agent proposed the corpus's PAR-1 case whose two calls write ranges of an array; the architect rejected it for the owner, because the model cannot yet form a range from a source, two library calls and a requirement would be stand-ins, and the work would wait for other parts.

### decision first-overlap-case-speaks-of-its-call-site
The first overlap case's statements speak of the choice at the site of its two calls; the site its source also gives, of its two opening `let` statements, is outside them.
- rejected: an agent proposed making the second `let` read the first binding, so that the compiler permits only the pair of calls; the architect rejected it for the owner, because the probes' results would no longer hold and the work would wait for another round of CI.
- rejected: an agent proposed first letting a declaration or an assignment be a member of a site; the architect rejected it for the owner, because it is a new mechanism of unknown size that the two trees' proofs might follow, and the case and its later parts would wait for it.

### decision first-overlap-case-general-statements-have-three-parts
The check of the two trees' general statements on the first overlap case has three parts: deciders and tables, per-machine premises, and premises over every point.
- rejected: an agent proposed one item doing the three parts in order; the architect rejected it for the owner, because the table for the re-cut would wait for over a thousand lines of proof, one review would check all three, and a blocked part would hold the others.
- rejected: an agent proposed only the deciders and the tables, with the premises left to native runs; the architect rejected it for the owner, because the forms only approximate their propositions, so the premises would not be shown satisfiable, and proving them would need another item.

### decision lean-proofs-use-merged-results-as-they-are
A proof in the model may use a merged lemma or theorem as it is; only a statement not yet proved has to be taken as a premise.
- replaced: Reading another L12 statement only as a premise, a proved one included, was on main; the architect changed it for the owner, because a proved statement left as a premise has to be passed on by every user and by the final composition.
- replaced: Reading every other L9 statement only as a premise, merged or not, was on main; the owner changed it, because a proof written after those it reads have merged proves its statements outright, with no new shared statement and the least code.
- replaced: Reading another L3 statement only as a premise was on main; the architect changed it for the owner, because using merged lemmas avoids rewriting 500 to 600 lines of congruence proofs and proves a statement outright.

### decision l3-table-source-facts-are-stated-apart
L3's facts about the sources of module tables are a statement of their own, apart from the expansion statement.
- rejected: an agent proposed stating the field parameter bound and elaboration provenance as new clauses of the expansion statement; the architect rejected it for the owner, because it adds those obligations to the expansion part's proof while that part is in progress.

### decision lines-before-a-rule-form-a-lead-block
The coverage list counts the lines under a heading before its first rule as a block of its own, except a chapter's or an appendix's opening ownership sentence.
- rejected: an agent proposed cutting only appendix B's row of the type property table into a block of its own by its heading; the owner rejected it, because chapter 12's normative paragraph would stay in no block, and the next sentence written outside a rule would again go unseen.
- rejected: an agent proposed moving those sentences into the neighbouring rules, appendix B's row into PRE-2 and chapter 12's paragraph into PAR-1; the owner rejected it, because it edits two chapters that other works own, and the moved sentences would not belong to those rules' judgments.

### decision machine-records-what-ownership-reads
The model's machine carries each release's type walk, holds a range reference as its base place and its element places in order, and records reference bindings and scope ends in its trace.
- rejected: an agent proposed leaving the machine unchanged and stating part L4's theorems over a record kept beside it; the owner rejected it, because the machine would still release in the wrong order and hold no range reference, and reference validity could not be computed from its runs.

### decision lean-window-changes-return-one-caller-at-a-time
Lean records actual accesses and the direct window caller, carries pending window changes with each call and checks the waiting caller's selections against the final changes on return.
- rejected: an agent proposed tracking pending removals and replacements on each waiting reference; the architect rejected it for the owner, because copies, nested calls and replay would all have to preserve that intermediate state.

### decision lean-positional-runs-keep-their-start
A positional run in Lean keeps its start in the original storage, adding the lower offset on each slice, so even an empty run has an end to check after a split or return.
- rejected: an agent proposed checking empty bounds only in the static judgment; the architect rejected it for the owner, because the trace could not distinguish empty runs on opposite sides of a split (data: `research/investigations/spec-redesign/S5-PREMISES/2094.md`).

### decision lean-map-entries-have-stable-sparse-places
Each byte sequence has a stable place in the Lean machine's sparse map, read as `None` without a write until set, so growth keeps references and nested maps use ordinary release.
- rejected: an agent proposed a separate layer translating logical places to dense slots; the architect rejected it for the owner, because lookup, growth, reference transfer and release would each require a proof that the two layers agree.

### decision lean-members-hold-one-sparse-copy-of-an-array
Each member that accumulates elements of an array has one sparse copy in the Lean machine, where an element without a contribution reads as the identity, and the join combines only the others.
- rejected: an agent proposed a copy for each element, made when a member first uses it; the architect rejected it for the owner, because a read could then change the store, and the many proofs that rest on reads leaving it unchanged would have to be done again.
- rejected: an agent proposed leaving the machine as it was, listing only places known at the launch; the architect rejected it for the owner, because loops that choose their elements as they run, such as a histogram, would never have a proof of parallel safety.

### decision lean-references-carry-their-selecting-key-sets
Lean aliases and calls preserve ordered selectors, recording inherited dependencies before the outer handle and each selecting key set after its own dependencies, even for empty selections.
- replaced: recording only selecting key sets was on main; the architect changed it for the owner, because replacing the handle a reference crossed can end it while another handle still leads to the same value.
- rejected: an agent proposed tracking dependencies in a separate table; the architect rejected it for the owner, because every transfer, rebinding and scope exit would need to update the table and preserve its agreement with the references.

### decision lean-key-set-selection-is-an-act-of-its-own
In the Lean model one symbolic act of its own selects a map's entries by a key set, from a reference to the map and a reference to the set.
- rejected: an agent proposed extending the two acts that form a run between integer endpoints to take a key set too; the architect rejected it for the owner, because the key set rules would be written twice and the proofs about endpoints redone.

### decision update-target-is-marked-on-the-access
An update's take is marked on its access, which realization matches to the destination and first argument; the trace reads it as a write, the later arguments' analysis as a consumption.
- rejected: an agent proposed a separate execution event for the take and its destination; the architect rejected it for the owner, because every proof by cases on events would gain a branch and the common logic of a consumption would need reorganizing.
- replaced: judging the update's later arguments as after a write was on main; the architect changed it for the owner, because the analysis then held a reference to the taken target valid where the specification and both checkers refuse it.

### decision l4-calls-protect-the-update-destination
L4's shared call checks compare a copied target with each substituted write and match the first read, value and destination, with separation required from entry through the wait.
- rejected: an agent proposed taking separation and agreement on the selected place as premises of the waiting proofs alone; the architect rejected it for the owner, because shared checks would still admit both counterexamples and joining the proofs could require redoing the call proof.

### decision l4-self-tail-calls-are-one-node-ending-in-the-transfer
Part L4 gives a self-tail call and the scope exit after it one node with no successor, whose step ends in the machine's transfer to a new activation of the function.
- replaced: two nodes and a jump within one activation, the arguments carried by temporaries, was on main; the architect changed it for the owner, because the machine never runs that form and the theorems said nothing of a program whose code has a self-tail call.
- rejected: an agent proposed accepting both forms; the architect rejected it for the owner, because every statement and proof about self-tail calls would be kept twice for a form no code has.

### decision l4-remaining-owner-keeps-its-type
Part L4 records a field move's remaining owner last with its original type, and `NodropNeverReleased` requires drop for every other release and excludes declared `nodrop` for all releases.
- rejected: an agent proposed recording the end of the remaining owner separately from releases; the architect rejected it for the owner, because keeping one record preserves release order and the proof interfaces while still excluding every declared `nodrop` type.

### decision l4-release-premises-belong-to-the-release-statement
Outside `RealizesProgram`, release, count and stop statements take L2's row and walk facts and handle-free host values; with `programReleasesOwners`, that copies left at a return own nothing.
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

### decision l4-attempts-are-compared-in-a-premise-of-their-own
Beside `RealizesProgram`, `RowsAttemptTheirNode` says that each access a row attempts, completed or stuck, is its node's next, and never that the access is defined.
- rejected: an agent proposed the comparison of stuck rows alone; the architect rejected it for the owner, because one too strict for correct code would show only in the construct table's proof, and later proofs would treat completed and stuck rows apart.
- rejected: an agent proposed putting the comparison into the realization relation; the architect rejected it for the owner, because every theorem and instance using the relation would be rechecked and parallel proofs changed, most of which do not need it.

### decision l4-direct-borrows-are-compared-with-their-node
Only in frames reading their own activation does `BorrowsFollowTheirNode` match each direct borrow of a call or update to its node by position, without requiring the place to exist.
- rejected: an agent proposed a premise on the program text alone, matching the node's operands with the source's places; the architect rejected it for the owner, because the places' correspondence would have to be written and both sides' subscripts proved equal when run.
- rejected: an agent proposed no premise, leaving the statement that a borrow's target exists open; the architect rejected it for the owner, because the statement could not be proved and the groups of statements that take it could not be finished.

### decision l4-release-stops-extend-the-run-inductions-there-are
The run facts part L4's release stops need are parts of the inductions that count handles and keep their objects' creation types, follow joins, track frames and fit open states.
- rejected: an agent proposed inductions of their own, leaving the merged proofs as they were; the architect rejected it for the owner, because each change of a machine step would edit about four more case splits and the parts on rows and handles would need a bridge to the same facts.

### decision l4-handle-types-are-a-row-premise-of-their-own
Beside `RealizesProgram`, `RowsKeepHandleTypes` traces handed-on handles and each completed access's typed frozen handles to the same object and type at entry or in newly opened state.
- replaced: checking only what the row handed on was on main; the architect changed it for the owner, because an intermediate write can introduce a mistyped handle even when the next access stops the row.
- rejected: an agent proposed adding the comparison to the realization relation; the architect rejected it for the owner, because merged definitions and proofs would change and collide with the works changing the same definition.

### decision l4-frame-invariant-says-only-live-bindings-own
Part L4's frame invariant says a frame holds a value whose release does work only in a live own-mode binding or a place owed a release, and none where a control writes later.
- rejected: an agent proposed an invariant of the release block's own, proved for each kind of step, leaving the shared invariant unchanged; the owner rejected it, because that block would redo the three frame blocks' case proofs for one fact, a second similar structure to maintain.

### decision l4-invariant-types-what-references-select
Beside `heldFits`, L4 types each valid selection at its root, including constants and permitted descriptor words, restarting at a frozen root with the content type of the supporting handle.
- rejected: an agent proposed that conjunct in place of `heldFits` and of the fit of reached parameters' entry targets, which follow from it; the owner rejected it, because `heldFits`'s merged definition and proofs would be redone, and the derivation is unverified once part of the root is moved out.
- rejected: an agent proposed a frame invariant conjunct typing each reached entry target by its physical address; the architect rejected it for the owner, because every block keeping the invariant, merged ones too, would prove a second typing kept.
- rejected: an agent proposed recording each update destination's physical address in the waiting frame; the architect rejected it for the owner, because the waiting proofs would keep one more fact and a destination under another pending copy target stays unproved.

### decision l4-fit-judges-the-exact-type
Chapter 7's fit judges that a value is of its exact type, its scalars, flags, tags, window words and segment boundaries included, and chapters 8 and 9 read the same judgment.
- replaced: a fit that asked of a scalar only that its type be primitive was on main; the architect changed it for the owner, because machine steps stop on a width or a sign the fit did not tell apart.
- replaced: a fit that left a value's allocation flag, tag, head, constant capacity and segment boundaries unjudged was on main; the architect changed it for the owner, because chapter 8's judgment asks them and a second premise had to say them of what a call's references name.
- rejected: an agent proposed a second invariant for exact types beside the shape; the architect rejected it for the owner, because the merged proofs that each step keeps the shape would be done again for it.

### decision l4-frozen-fit-follows-every-typed-handle
L4 requires exact fit at every typed frozen handle, including each nested path to the same object, at ordered machines and successful row cuts. Actual overlap and later joins need separate evidence.
- rejected: an agent proposed deriving fit after overlap from the same row checks; the architect rejected it for the owner, because a member can install an object after its row without those checks comparing its creation control (data: `research/investigations/spec-redesign/LEAN-L4/2121.md`).

### decision lean-source-rows-are-typed-by-a-walk-over-types
Whether a source's rows are typed is judged by a walk that follows the machine's order of reads over the types alone, beside the acceptance judgment.
- rejected: an agent proposed adding the missing requirements to the fact chapter's type table; the architect rejected it for the owner, because the order of a row's reads would still have to be written apart and the finished composition proved again.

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

### decision l4-structural-writes-lie-under-structural-entries
Part L4's premise `rowsCover` asks that a written path of a non-primitive declared type lie, wherever it resolves, under a `writes` entry of a non-primitive type.
- rejected: an agent proposed checking only the layout of a call's written paths and proving that a reference's targets have its declared type; the architect rejected it for the owner, because that needs a new induction of unknown size, delaying every proof of the waiting frames.

### decision l4-program-form-closes-scopes-and-lands-results-on-empty-places
L4's program form: scopes agree at joins, updates move or copy their target, other results land on dead or primitive places, joins, atomic begins and ends stand alone, rows name ref params.
- replaced: allowing an update to overwrite a value it does not move only where its type is primitive was on main; the architect changed it for the owner, because the draft allows it for every type with copy, and the theorems said nothing of a program updating such a value.
- rejected: an agent proposed allowing other operations before a transfer in its node and checking the old parameter targets just before handoff; the architect rejected it for the owner, because this adds an intermediate store check and a preservation proof that the modeled transfers do not need.
- rejected: an agent proposed having the checker reject such graphs, extending the draft's rule that liveness agrees at a join; the owner rejected it, because it changes the specification and the checker while no real source program can write these graphs.
- rejected: an agent proposed moving the release statement's tail-call premise here in place of the transfer's clause; the architect rejected it for the owner, because it admits a function with no parameter releasing a value in its transfer's node, and the release block would move its premise.

### decision l4-releases-before-reusing-a-field-owner
Part L4's graph keeps a field move's owner free of whole writes until the row's releases finish, carrying a rebuilding assignment's result in a fresh binding to the next row.
- rejected: an agent proposed moving the remainder to a temporary in the same row; the architect rejected it for the owner, because field moves need extra accesses and handle checks must recognize partial values (data: `research/investigations/spec-redesign/LEAN-L4.md`).

### decision l4-atomic-entry-excludes-live-state-references
L4 proves from which functions wait that a strand beginning an atomic statement holds no object, so no frame of the strand has a usable reference into state and no reference parameter names one there.
- rejected: an agent proposed tracking each handle's origin and state type through the run; the architect rejected it for the owner, because that must cover moves, aggregates and calls and still permits nested statements with matching declarations.
- rejected: an agent proposed checking only the frame that begins and giving the statement that waiting frames keep agreement its own premise; the architect rejected it for the owner, because that statement is false under the shared premises and every proof reading it would pass the premise on.

### decision l4-atomic-entry-requires-a-binding-record
Part L4 checks that every atomic begin records the binding of its state reference, even on reentry with the same target.
- rejected: an agent proposed forbidding claims at the atomic binding and deriving the record from the write; the architect rejected it for the owner, because the proof would also have to trace the write to its destination and show that it records a binding.

### decision l4-a-decision-cells-word-is-read-by-an-event-of-its-own
Chapter 7's Lean model describes a read or a claim of a decision cell's word as an event that names the cell's handle, and no path reaches the word.
- rejected: an agent proposed a path that goes through the handle into the word; the architect rejected it for the owner, because several handles may name one cell and any may claim it, so places that do not overlap would no longer be apart.

### decision l4-shared-state-evidence-is-a-fact-of-machines-passed
L4 takes a begin's agreement with the creation and the state's fit at guards, row ends and a close's delivery as facts of the machines passed, but for a consumed update destination.
- replaced: a premise of the realization over every machine an execution reaches was on main; the architect changed it for the owner, because proving it step by step would then assume later machines.
- rejected: an agent proposed proving preservation through creation, calls, moves, edits and handback before the binding proofs; the architect rejected it for the owner, because those proofs can proceed with explicit premises that each instance checks while the general derivation remains separate.

### decision l4-a-close-writes-none-until-the-state-arrives
In the Lean model a close first writes a whole `None` at its result, and the end of the object's life replaces it with `Some` of the state if the closed handle was the last.
- replaced: a `Some` whose payload stayed empty until the end of life filled it was on main; the architect changed it for the owner, because the result's place then always holds a normal value and later proofs need no exception, at the cost of changing some merged concurrency proofs.
- rejected: an agent proposed that the ownership invariant tolerate an empty part in a close's result; the architect rejected it for the owner, because every proof about a step added later would have to provide for that one exception.

### decision l4-checks-release-temporary-types-at-node-formation
Part L4's program form checks the type of an old value displaced after the right side; event typing checks the types of fields covered by a consuming arm or destructuring.
- rejected: an agent proposed checking only temporary writes that actually carry release work during execution; the architect rejected it for the owner, because this would track each write and could leave the graph without the type needed to derive its release.

### decision l4-event-typing-types-written-values
L4's event typing types what an initialization, assignment or share writes; realization checks that every write leaves the value its event gives it, by one table that lists every event.
- rejected: an agent proposed that realization check live bindings' and reached entry targets' fit at each event boundary, as at the row's end; the architect rejected it for the owner, because the fact would await the derivation from translation, and merged instances would face a new check.
- rejected: an agent proposed dropping the event typing and having realization check that each such write fits its destination's declared type; the architect rejected it for the owner, because the fact would await the derivation from translation and merged instances would face a new check.
- rejected: an agent proposed dropping the event typing and taking as a premise that the code writes values of the declared types, for translation to prove; the architect rejected it for the owner, because every ownership theorem would carry one more trusted assumption until then.
- rejected: an agent proposed leaving values other events write unchecked and taking as a premise of the event-by-event shape that each write fits its destination; the architect rejected it for the owner, because every theorem using it would carry a premise someone still has to prove.
- rejected: an agent proposed realization check the shape at every event boundary once exchanges, takes and destructurings were found unchecked; the architect rejected it for the owner, because the conclusion would become an assumption and the evidence weaker.

### decision l4-checks-primitive-destinations-before-overwrite
Where a primitive type, or copy at an update's target, lets a result overwrite a value, L4 checks at the row's end that the value there fits its type and that a copied target's owns nothing.
- rejected: an agent proposed checking the shape of every intermediate write in the row; the architect rejected it for the owner, because every write would need type information and the machine records and their proofs would change more widely.

### decision l4-program-form-limits-referent-steps-at-bindings
L4's program form requires projections from a reference variable to start with a referent step and allows no other referent step in a path binding a reference.
- rejected: an agent proposed checking every resolved local target of a write to existing storage for ownership and liveness; the architect rejected it for the owner, because that adds a graph premise and misses malformed projections never used for writes.
- rejected: an agent proposed requiring the location witnessing frame agreement to have no referent step in its known path; the architect rejected it for the owner, because that changes the shared invariant and requires checking again which runs meet its premises.

### decision header-summary-naming-a-dead-local-invalidates
REF-1, and the Lean checker with it, hold a reference invalid at a loop header where its settled summary has a location rooted at a local binding not live there.
- rejected: an agent proposed binding a refused formation's reference to its intended place, marked invalid, with one variant question for a path and a cover; the architect rejected it for the owner, because passes still differ otherwise, so the header fact still needs the analysis proved monotone.
- rejected: an agent proposed building the header summary from the last pass's contributions only; the architect rejected it for the owner, because the summary would no longer only grow, the draft's argument that the analysis completes would be rewritten, and the analysis might not stop.

### decision l4-frame-invariant-holds-entry-targets-outside-and-range-slots-distinct
Part L4's frame invariant says what entry bindings hold, and a passed range's base, lie outside the activation, and each range holds distinct slots (`heldWellFormed`).
- rejected: an agent proposed that the overlap block prove where entry targets and range elements lie by its own induction over every kind of step, with only distinctness in the invariant; the owner rejected it, because that repeats the joining item's reasoning, and the invariant still changes.
- rejected: an agent proposed leaving temporaries and bases out of this, and rows on other parameters out of the program form, for the step item's own induction over each step kind; the architect rejected it for the owner, because it repeats the joining item's reasoning, an estimated 500 more lines.

### decision l4-cell-lawfulness-is-a-realization-premise
L4 requires distinct parameters and L3's `LawfulCells`: slot maps bounded and injective below capacity, ordered fixed extents, unsegmented windows, primitive words, no primitive handle.
- rejected: an agent proposed excluding segment steps in cover suffixes; the architect rejected it for the owner, because this also excludes a call whose segment stays fixed across both writes (data: `research/investigations/spec-redesign/LEAN-L4.md`).
- rejected: an agent proposed checking the slot bound in the fit of each stored value; the architect rejected it for the owner, because that traverses the logical offsets of every window again and changes every proof of fit.
- rejected: an agent proposed keeping both the type table's proof and the check on each value; the architect rejected it for the owner, because the extra traversal repeats the bound that calls and reads already share.
- rejected: an agent proposed a premise on each statement that reads the cells: the step, call and transfer obligations, the frame invariant and the theorem joining them; the owner rejected it, because about ten statements and a proved theorem would change, and each block writing beside them.
- rejected: an agent proposed requiring distinct parameter bindings and disjoint primitive and handle types only for release and counting; the architect rejected it for the owner, because the shared premises let all proofs use both facts and the declaration and type tables establish each once.
- rejected: an agent proposed assuming distinct segment extents in the call proof alone until composition; the architect rejected it for the owner, because other blocks would still admit overlapping segments and composition would require changing and checking the call proof's interface again.
- rejected: an agent proposed recording segment boundaries in the Lean model so that increasing boundaries keep segments apart; the architect rejected it for the owner, because that rewrites the shared segment description and other blocks' proofs and fixtures, and delays the call proofs.

### decision l4-call-bindings-are-checked-in-the-shared-premises
L4 checks argument steps, storage and element types, bounds, new variants, exact ordered targets, bases and selectors, and layout stopping at primitives and restarting only at frozen crossings.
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

### decision l4-call-measures-use-the-storage-layout
L4's call typing checks measure arguments against the storage layout, apart from the judgment of writes, and leaves declarations of individual fields to source typing.
- rejected: an agent proposed adding each type's declared measure fields to the shared type cells; the architect rejected it for the owner, because the layout suffices for the call proof and a larger interface would change the parallel proofs and their fixtures.

### decision l4-exchange-keeps-its-second-operand-by-a-premise
L4's argument premise requires every possible pair of an exchange's targets equal or disjoint, as OP-11 does, and the proof derives that the first write keeps the second operand's reference.
- replaced: requiring only that the first write leave valid the reference the second operand goes through was on main; the architect changed it for the owner, because it refused lawful exchanges of separate places and admitted one whose first target lies inside the second.
- rejected: an agent proposed keeping that premise beside the check of every pair; the architect rejected it for the owner, because lawful exchanges of two parameters' separate places would stay refused and outside the safety proof, though almost no proof was left to write.
- rejected: an agent proposed proving the exchange in an item of its own, its selection an open statement until then; the architect rejected it for the owner, because the case is a few hundred lines and the validity proof would get only an implication.
- rejected: an agent proposed refusing such an exchange in the checker's own exchange step; the architect rejected it for the owner, because the checker would judge a rule of another part and every proof by cases on its exchange step would change.

### decision l4-statement-objects-live-up-to-each-machine
L4's facts at a machine take from the machines passed up to it that objects atomic statements hold or have begun on live [SHARE-2]; one induction with the count of handles proves it.
- rejected: an agent proposed a premise that no strand owes such an object's end of life or root release; the architect rejected it for the owner, because it reads the machine's pending work, matches no sentence of the specification, and its proof needs that a root release follows the end of life.
- rejected: an agent proposed that the machine refuse any end taking a statement's last handle; the architect rejected it for the owner, because the machine and its step and replay proofs would change, and the check would block normal completion, which ends that handle before clearing the holding.
- replaced: a conjunct of the realization that these objects live at every machine an execution reaches was on main; the architect changed it for the owner, because it asked for later machines before the next step was proved, so the count and this fact could not be proved in one induction.

### decision l4-row-paths-select-held-storage
L4 compares the storage each effect path selects, so an ordinary range's length selects no place and a write through another parameter must still miss strict ancestors of the range's elements.
- replaced: Appending row steps to every target was on main; the architect changed it for the owner, because a captured length then overlapped a write to an element (data: `research/investigations/spec-redesign/LEAN-L4.md`).
- rejected: an agent proposed requiring every effect path to select storage; the architect rejected it for the owner, because that excludes reading a captured length even when the write targets an independent binding.
- rejected: an agent proposed a separate storage location for each captured length; the architect rejected it for the owner, because that extends the common model of places, overlap and validity and changes the parallel proofs.
- replaced: leaving the length of selected map entries without a place as well was on main; the architect changed it for the owner, because programs the draft accepts would stay outside the safety proof.

### decision lean-maps-hold-the-numbers-of-selected-entries
The Lean model's map holds a fixed table whose place n holds the number n, and a selection of n entries has its length there, at the entries' depth.
- rejected: an agent proposed pointing the length at the selecting key set's own `len`; the architect rejected it for the owner, because a function passed the entries has no name for that set, so the ownership check and the overlap proofs would change widely.
- rejected: an agent proposed covering only a key set's `len` and `bytes`; the architect rejected it for the owner, because programs the draft accepts would stay outside the safety proof.

### decision l4-overlap-judgment-overlaps-unformed-places
L4's overlap judgment overlaps places a resolution never forms: a referent step across roots, a measure at the slots' word or a map's number table, slot steps of mixed types or a non-injective cell.
- rejected: an agent proposed keeping the judgment and giving its soundness statements a premise that their places hold no such step; the owner rejected it, because every block applying them would have to prove it of the places the checker compares, a proof no block had in scope.

### decision l4-cover-prefix-tests-check-both-starting-shapes
For covers of one target, L4 rules out ancestry by depth only if logical levels and machine depths from a place or captured elements all exclude it and neither suffix has a referent step.
- rejected: an agent proposed requiring compatible layouts, resolved suffixes and restrictions on consumption and release comparisons as premises; the architect rejected it for the owner, because part 5c4 lacks those premises and its statement and callers would have to change.

### decision l4-apart-answers-require-the-covering-comparison
L4 grounds parameter separation in covering comparisons with a write, checking selections at node entry and protecting ordinary prefixes through the first handle both ways.
- replaced: comparing final selections at node entry alone was on main; the architect changed it for the owner, because a write can replace the record holding a handle without touching the frozen byte it selects.
- rejected: an agent proposed checking boundary dependencies only for filled and last slots; the architect rejected it for the owner, because each other use would still need to rule out answers without a caller comparison.

### decision l4-apart-answers-speak-of-a-range-base
For paths meeting bounds and shape checks, L4's `.apart` separates selections including map lengths and protects even empty range bases, allowing overlap only in frozen storage.
- replaced: unconditional physical separation of well-shaped selections was on main; the architect changed it for the owner, because two handles can reach the same immutable value and every actual writer still needs physical separation.
- replaced: separation regardless of bounds and shape was on main; the architect changed it for the owner, because in a full two-slot `Ring` the out-of-bounds index 2 selects the same slot as index 0 (data: `research/investigations/spec-redesign/S5-PREMISES/1967.md`).
- rejected: an agent proposed keeping the meaning, asking the answer only of parameter pairs the row lists, and an invariant conjunct that no place a parameter may write covers another's range base; the architect rejected it for the owner, because every merged block would prove the conjunct kept.

### decision lean-arrivals-are-read-in-one-pass-from-the-start
Part L8 reads arrivals in one pass from the start, placing a parameter's referent where its reference pointed at the activation's entry, an atomic state where its binding pointed at the block's entry.
- rejected: an agent proposed keeping `arrivalsOf` and placing referent roots by a second reading proved equal to it; the architect rejected it for the owner, because `arrivalsOf` would keep the shared state's wrong place, and the second reading and a walk's equality lemma cost hundreds of lines.
- replaced: placing an atomic statement's state where its binding points at each arrival was on main; the architect changed it for the owner, because an assignment to the binding inside the block moved the state's place.

### decision lean-model-forms-pages-and-segments-only-over-their-storage
The Lean model forms a page reference only over paged storage, and a segment index or `all` only over a run of segments (`TypeCells.segmented`), as REF-4 states.
- rejected: an agent proposed leaving formation as it was and requiring an injective slot map of every type with elements; the owner rejected it, because the concurrent hash map's entries view is not injective, so that premise could likely not be proved.

### decision lean-segments-keep-count-total-and-boundaries-apart
The Lean model's run of segments stores its segment count as `len`, its element total as `cap` and its boundaries after the slots; `all`, extents, shape, fit and release read the total.
- rejected: an agent proposed making a run of segments' `len` its element total and changing only the shared statement; the architect rejected it for the owner, because the model would disagree with the specification, where `len` counts segments, and facts about `s.len` would be read wrongly.

### decision l4-part-five-proves-an-access-keeps-what-selections-read
Part L4's `RowAccess.Keeps` says an access writes neither the holder's binding, a place its selection reads, nor a descriptor word of a slot a cover selects; part 5 proves it, part 6 reads stores.
- rejected: an agent proposed that part 6 prove that clause from the checker's judgment, part 5's conclusion left as it was; the architect rejected it for the owner, because the merged skeleton would first follow every reference valid so far, and parts 4 and 5 would be restated with it.

### decision l4-target-identities-are-a-second-invariant
Part L4's second invariant, with step obligations of its own, maps each frame's target identities, anew at loop heads, a range's base and key sets included.
- rejected: an agent proposed adding the fact and its map to the frame invariant's meaning; the owner rejected it, because the conclusions of the merged start, goto and creation blocks and of the scope exit, call and waiting frame blocks in progress would change, the calls' 6,000 lines included.
- rejected: an agent proposed a separate fact for the temporaries' types, by its own induction; the architect rejected it for the owner, because every kind of step is split again, a change of the machine's steps then changes both, and the last such induction took about 1,000 lines.

### decision l4-shared-targets-use-declared-storage-types
L4 keeps the machine's values and checks the same witness from declared roots at the selected place or range base and the storage bases along both the known path and the mapped suffix.
- rejected: an agent proposed tagging storage in the machine's values; the architect rejected it for the owner, because construction, reads, writes, equality, release and their proofs would all change, and a new payload selection would still need its variant checked.

### decision l4-references-to-measures-are-only-read
Part L4 judges by TYPE-2 that no write may reach a measure, and its invariants let a reference select a descriptor word where its location may name one.
- replaced: leaving every reference to a measure out of the model by the premise `measuresKept` was on main; the architect changed it for the owner, because the specification accepts such references where they are only read, so the safety proof must cover them.
- rejected: an agent proposed refusing only the writes and naming read-only references to measures as a limit; the architect rejected it for the owner, because it leaves the gap for later.
- rejected: an agent proposed a statement of its own, with an induction over every step, that no write lands on a descriptor word; the architect rejected it for the owner, because it repeats each block's proofs by kind of step, a form the owner refused for the release block.

### decision lean-arrivals-list-the-values-their-edges-make
Each Lean symbolic arrival lists its edge's values: a call's writes by reference, runs by name and state, in-place call results by state, header summaries by header and state, others by root.
- replaced: the run fixture reading a loop header's values of its own from the header itself was on main; the architect changed it for the owner, because the symbolic code then gives them in one place, which the fixtures and part 4's proof read alike.
- rejected: an agent proposed leaving arrivals unchanged, the fixtures and part 4 each finding from the state the binding each such value is in; the architect rejected it for the owner, because the inference would be written twice and could disagree, and part 4 would compute it in the kernel too.
- rejected: an agent proposed listing a formed run by the root that holds it, as other values are; the architect rejected it for the owner, because the run would be read back from its binding and compared with itself, so a wrong capture would pass.

### decision lean-empty-blocks-have-a-point
In the Lean machine and symbolic code, a test's edge into a block that runs no statement ends at a point of its own, so that a join's inputs come from distinct points.
- rejected: an agent proposed that the machine or the arrival record carry the number of the edge taken; the architect rejected it for the owner, because the machine's control and the comparison of machines would change, and many proved theorems with them.
- rejected: an agent proposed finding the edge again from the store before the row; the architect rejected it for the owner, because a scope's releases come between leaving a point and arriving at the next, so records would change at steps that do not arrive.

### decision lean-members-in-order-are-read-in-the-activation-that-reached-their-site
Part L8 reads each member run in order in the activation that reached the site, renaming bindings in the store, references and trace so the next member continues from the state it left.
- rejected: an agent proposed keeping the meaning of an arrival and giving each member a symbolic code and state of its own; the architect rejected it for the owner, because one statement would have two states to prove equal and keep equal.
- rejected: an agent proposed proving a step-by-step correspondence with the program without sites and carrying its conclusions over; the architect rejected it for the owner, because numbering and inputs differ, every chapter's premises would be converted, and it is the most work.
- rejected: an agent proposed looking each variable up in the activation that holds it, with no renaming; the architect rejected it for the owner, because a loop's binder and a body's locals would change place at each iteration, and the state chapter's definitions of a step need one place.

### decision lean-members-are-given-outer-references-by-value
At an overlap site the Lean model reads the outer reference variables its members use one step before the launch and hands each member their values, overlapped or run in order.
- rejected: an agent proposed letting a member's row follow one more reference, through the launching activation's variable; the architect rejected it for the owner, because the deep proofs that a member's rows stay local would change, and with them the statement another item is proving.

### decision lean-arguments-are-read-where-each-name-belongs
The Lean proof that a call keeps its arguments reads each name of a member's frame in the activation that owns it, a saved parameter in its function's.
- rejected: an agent proposed that a launch also save in the member each parameter its function never rebinds, under the saved name; the architect rejected it for the owner, because rebound parameters would stay uncovered and the machine's binding and scope records would change.

### decision lean-members-hand-back-the-references-they-bind
In Lean, overlapped or in order, a member's last step writes back each reference variable it binds that outlives it, unless the reference names a place in the member's own activation.
- rejected: an agent proposed the starter taking the reference back at the join as it does an accumulated variable; the architect rejected it for the owner, because it changes the join step all groups share and its proofs, and a group run in order has no join.

### decision lean-state-headers-save-a-rebound-reference
At a loop's header part L8 keeps a rebound run, or a place known only by a prefix, as the iteration's saved reference; it names no endpoint of its own.
- replaced: giving a rebound run's endpoints and parent opaque identities was on main; the architect changed it for the owner, because a prefix would still need the saved reference, two representations would need two proofs, and no fact names an endpoint.

### decision lean-headers-keep-a-parameters-number-beside-the-cover
At a loop header the Lean model keeps the number of a parameter's entries as a location of its own, beside the one that covers the parameter's other places.
- rejected: an agent proposed letting the one cover of the parameter's places also stand for the number; the architect rejected it for the owner, because the parameter's content has no such number, so each lookup by place would need a special case for it.

### decision lean-state-writes-of-a-variant-keep-the-others
In the Lean state model, a loop's write through one variant of an enum leaves what is read through another variant unchanged.
- rejected: an agent proposed taking the other variant's whole payload as unknown; the owner rejected it, because correct programs would stay refused and need a second run-time check after the loop.

### decision lean-bounds-are-judged-at-their-own-offset
The Lean model judges a subscript's bound where its base and its own offset have values, before the place's later offsets are read.
- replaced: judging it before the act that uses the place, after every offset was read, was on main; the architect changed it for the owner, because the draft puts the bound on the subscript's own step, and a row that stops there has read nothing after it.
- rejected: an agent proposed keeping that and taking as a premise that chapter 7's bodies name every read of the acts in order; the architect rejected it for the owner, because the reader would owe one more proof of any program and the judged moment would still differ from the draft's.
- rejected: an agent proposed that acceptance refuse a program whose chapter 7 body leaves out a read of the acts; the architect rejected it for the owner, because it adds a check the specification does not have.

### decision lean-programs-with-an-unformed-step-are-not-accepted
The Lean model accepts a program only when every step of its symbolic code is formed, so its theorems say nothing of a program with a step its definitions cannot express.
- replaced: a premise of the safety proofs that every step is formed was on main; the architect changed it for the owner, because acceptance already asks that no point or call is missing, and a gap in the model then only refuses more programs.

### decision lean-constructions-name-their-fields-values
The Lean state model records a construction with fields as a value of its own kind, naming its variant and the value written for each field.
- rejected: an agent proposed giving the result as a value of unknown origin with its type alone; the architect rejected it for the owner, because the fields' values are lost and proofs about programs that read them would need the record later.
- rejected: an agent proposed recording it as an operation over its fields; the architect rejected it for the owner, because the draft's operation table has no such row, so the model would invent one and still need a rule of its own to read a field.

### decision lean-state-monitor-totals-are-recorded
`lake exe runs` requires the state monitor's numbers for each of the fragment's cases to equal that case's recorded line, and the arrivals it decides to equal the machine's.
- rejected: an agent proposed keeping only the arrival check and showing the totals once in the pull request; the architect rejected it for the owner, because a change in what the monitor decides would go unnoticed, though later changes must copy new totals into the list.
- rejected: an agent proposed keeping the summed totals in a file of their own, one named number a line; the architect rejected it for the owner, because two works changing the same number would still conflict.
- replaced: one list of totals summed over the cases was on main; the architect changed it for the owner, because a record per case only makes the check stricter, while two works changing one summed number conflicted.

### decision prepared-lean-rows-prove-their-lookup
The Lean case runner proves each lookup equals direct row construction for the full source point and actual activation, using an equality stored with each prepared row.
- rejected: an agent proposed using a plain table with targeted checks and full case comparisons; the architect rejected it for the owner, because those checks cannot establish equality at points and activations the cases never reach.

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

### decision safety-statement-takes-the-source-reading-as-a-parameter
The Lean model states SAFE-1 to SAFE-3 over a `Reader` that holds only what acceptance and execution read of a source; what their proofs choose is a separate `Witness` that no statement names.
- rejected: an agent proposed one parameter for the reading and the proofs' data; the architect rejected it for the owner, because whoever checks the guarantees would check that data too, and changing it would change the three statements and the items that depend on them.
- rejected: an agent proposed taking the reading's faithfulness as a hypothesis; the architect rejected it for the owner, because a loose one makes the statements false of a bad reading, and a tight one hides what the construct table still owes, so it would look guaranteed.
- rejected: an agent proposed waiting for the concrete reading of any source; the architect rejected it for the owner, because about 20 dependent items would wait with it, and whether the chapters' premises fit together would show only then.

### decision a-sites-view-is-read-at-its-launch
The Lean model gives an overlap site's view by its place in the program, and reads it for an execution through the machine's record of where each site was launched.
- replaced: giving a view by the origin and how many sites it reached before was on main; the architect changed it for the owner, because calls, branches and loops decide which site a count names, so the premise was false of ordinary programs.
- rejected: an agent proposed the place in the program as the key throughout chapter 12; the architect rejected it for the owner, because nearly every merged statement and proof of the chapter would change, and other concurrency proofs would have to stop and wait.
- rejected: an agent proposed recording every step in place of every launch; the architect rejected it for the owner, because each statement about a machine after a step, here and in later proofs, would have to carry the record.

### decision a-views-places-are-read-in-the-launchs-store
A Lean view selects places in its launch's store, map entries by number, last `next` as `free`, `last` as `filled`; offsets are its member's or what a reference had when formed or at a loop's header.
- replaced: reading every offset in the launch's store too was on main; the architect changed it for the owner, because an offset that a loop's body computes has no value there, so the theorems would say nothing of such a loop and the reading would have to change again.
- rejected: an agent proposed reading each place in the store before the access it covers, under a premise that the site is permitted; the architect rejected it for the owner, because the statement would change, and members' places from two stores need an induction over both members' steps.
- rejected: an agent proposed having the Lean machine record a reference's offsets when it is formed; the architect rejected it for the owner, because every proof that speaks of the machine would change, and a like record was turned down before for that reason.
- rejected: an agent proposed reading a reference's offsets in the launch's store, with no permission where its source is rebound; the architect rejected it for the owner, because some programs the draft permits would still give no parallel group.

### decision view-answers-on-handles-take-two-typings-as-premises
The Lean proof that sites' views tell where shared handles lie takes two premises: member writes are covered at their types, and shared handles lie only at places of a shared handle's type.
- rejected: an agent proposed proving both premises in the same work; the architect rejected it for the owner, because the proofs of the views' cover and of what steps do to handles already make the same inductions.

### decision derivation-soundness-takes-where-references-point
The Lean statement that the derivation is sound in a state takes that each reference an obligation reads points where the state records it, and that the stores hold named constants as folded.
- rejected: an agent proposed a derivation that refuses every obligation reading through a reference rebound in a loop; the architect rejected it for the owner, because the model would reject programs the specification accepts, and supporting them later would redo the proofs built on it.

### decision lean-code-carries-what-its-entry-receives
A code of the Lean model carries what its entry receives, as it carries its named constants' values: the arguments, the caller's storage they reach and the objects their handles name.
- rejected: an agent proposed a start as a parameter of every statement; the architect rejected it for the owner, because about 820 places would change and every running proof would have to follow at its merge, for the same theorems.
- rejected: an agent proposed the arguments in the execution environment beside the host's outcomes; the architect rejected it for the owner, because about as much would change and the draft does not list the entry's arguments among the inputs of an execution.

### decision lean-inherited-frozen-references-keep-their-caller-source
An inherited frozen selection keeps its original parameter, caller handle place and identity through forwarding, with current support for every valid holder and each saved occurrence the row uses.
- rejected: an agent proposed requiring the supporting handle in every reference's selectors; the architect rejected it for the owner, because the caller can keep the handle and pass only the reference under the existing entry checks.
- rejected: an agent proposed current backing for every saved frozen dependency; the architect rejected it for the owner, because an unused copy can still name a released key set after its holder ends (data: `research/investigations/spec-redesign/LEAN-L4/2121.md`).

### decision lean-frozen-content-is-a-path-step
L4's `StepR.content` follows the stored frozen handle to its object's root, including recursively under a descendant cover, preserving the written read path through calls.
- rejected: an agent proposed an independent starting root for the frozen value; the architect rejected it for the owner, because that loses the parameter a read belongs to and the handle a cursor followed.
- rejected: an agent proposed treating every pair of paths through frozen handles as overlapping; the architect rejected it for the owner, because this would deny read sharing through distinct paths that can reach the same value.

### decision lean-starts-may-hold-shared-objects
An entry's arguments in the Lean model may hold handles of shared objects, which the implementation created before it calls the entry and whose handles are counted from the start.
- rejected: an agent proposed starts with no shared object; the overseer rejected it for the owner, because the guarantees would say nothing of programs the checker accepts and a build can select as the entry, and no rule rejects them.

### decision lean-state-says-where-references-lead
In the Lean state a reference to a run, or one a loop's header saved, has content only where it leads to the place the state records for it.
- rejected: an agent proposed that the derivation's soundness take as a premise that each past reference leads where the state records it; the architect rejected it for the owner, because forming a reference already proves it, and kept in the state it needs no premise.

### decision lean-range-elements-hold-typed-values
The Lean model takes, of a range reference a clause reads through, that each element of the range holds a value of the element type.
- replaced: taking that each element holds a typed value or nothing was on main; the architect changed it for the owner, because the draft guarantees that elements have values, and a reference to a single place is stated the same way.
- rejected: an agent proposed using only what holds at a function's entry; the architect rejected it for the owner, because after a call that changes elements the model would still refuse reads the draft accepts.

### decision lean-ownership-and-call-views-agree-by-a-condition
The Lean model keeps chapter 7's and chapter 9's descriptions of a program apart, and `ViewsAgree` says item by item that they describe the same program.
- rejected: an agent proposed one shared resolved body from which both views are computed; the architect rejected it for the owner, because it would change both chapters' proofs, fix now how source is read, and wait for unfinished work that dependent items would then wait for too.

### decision l12-race-statements-take-that-no-step-names-a-copy
An execution's faithfulness in the Lean model includes that no step names a member's copy of a cell, and the race statements of part L12 rest on it.
- rejected: an agent proposed asking only that a site's listed cells are no copies; the architect rejected it for the owner, because it saves almost nothing of what is proved in the end.

### decision joins-and-guards-are-defined-by-acceptance
The Lean proof that no join or guard is stuck takes WAIT-3's and SHARE-2's judgments, that the reader's sites are formed, and that a site's join finds a value in each cell and copy it reduces.
- rejected: an agent proposed that the reader also give, as conditions of its own, that a start calls a function of the source and a guard only reads; the architect rejected it for the owner, because acceptance already judges both.

### decision lean-warnings-fail-the-proof-check
The Lean build of the proof check fails on any warning, a module not rebuilt included, with no linter turned off.
- replaced: A proof check that passed beside warnings was on main; the architect changed it for the owner, because they had piled up to about 160 lines while a passing fast check printed no log.

### decision lean-callee-paths-are-judged-in-the-present-store
The Lean proof that two reference parameters stay apart applies the call's judgment to the present store, where argument paths still select what was passed; after an overlap, those the row names do.
- rejected: an agent proposed an invariant that parameters stay apart, kept by every step; the architect rejected it for the owner, because each kind of step would need its own proof.
- rejected: an agent proposed one statement that paths apart at a call select apart places throughout it; the architect rejected it for the owner, because it largely repeats what the ownership chapter has proved.
- replaced: a premise that a callee's path selects the places it selected at the call was on main; the architect changed it for the owner, because it is false of a correct function that appends to a window twice.

### decision lean-overlapped-arguments-follow-the-row
Where an execution overlapped members, the Lean statements on arguments speak only of parameters the callee's row names; in any other execution, of every parameter.
- rejected: an agent proposed still proving, where members overlap, that a parameter only a contract reads stays apart from the others; the architect rejected it for the owner, because the owner had decided that the facts a state records need not hold while members overlap.

### decision l4-host-calls-are-ordinary-calls
Chapter 7's Lean model describes a host call as the call of a body with no node, which carries the host function's name and whether it waits.
- rejected: an agent proposed an event of its own for a host call; the architect rejected it for the owner, because each judgment and theorem would gain a case, and the rules for arguments, writes and results would be written twice.

### decision a-waiting-host-call-stands-at-its-resume-point
The Lean machine moves the caller's frame to the point a waiting host call goes on at when the call begins, as it does at an ordinary call.
- replaced: the frame staying at the call until the outcome arrived was on main; the architect changed it for the owner, because a second form of waiting would give every ownership definition and proof of a waiting caller one more case.

### decision lean-atomic-completion-ends-its-own-strands-references
In the Lean model `refValid` ends a reference into an atomic statement's state when the statement completes, if a binding of the completing strand holds it.
- rejected: an agent proposed keeping chapter 7's definition and adding the condition in part L8 alone; the architect rejected it for the owner, because the definition would differ from the specification and every user of validity would need the condition again.

### decision lean-read-of-a-reference-takes-a-valid-holder
In the Lean model a symbolic step that reads a reference out of a variable asks that the variable's binding is valid there.
- rejected: an agent proposed leaving the step as it was and taking the validity from the checker's conclusions in the proof of `ReferencesSelect`; the architect rejected it for the owner, because steps through references would differ and each proof would show it again.

### decision lean-unheld-references-are-checked-where-bound-or-divided
The Lean model's acceptance refuses to bind a reference, or divide one no variable holds, after an act that may end it; that a write through one still has its target is a condition of the step taken.
- rejected: an agent proposed conditions of the steps for every such use; the architect rejected it for the owner, because the two proofs that steps are taken would each have one more fact to show.
- rejected: an agent proposed that acceptance judge the write too; the architect rejected it for the owner, because the state has no judgment of computed places as apart, and exchanges the language accepts would get no verdict.

### decision lean-ways-to-references-are-kept-by-a-premise-on-the-machine
The Lean proof of unique reference targets assumes path preservation for all programs, while Lean proves it only under NoLengthReferences and NoEntrySelections.
- rejected: an agent proposed proving that fact in the same work; the architect rejected it for the owner, because the results on ownership would first have to be connected to the layouts, which makes the work much larger.
- rejected: an agent proposed that each write a step takes assert that it keeps every such way; the architect rejected it for the owner, because two other proofs would owe it, and the assertion does not say which references are live.

### decision lean-reference-paths-include-map-entries-and-readonly-words
The Lean proof follows a reference from a root's type into a map entry by its key's slot and admits every readonly word a reference can name, including the count of selected entries.
- rejected: an agent proposed excluding references into maps and to such words at program entry; the architect rejected it for the owner, because the safety proof would exclude calls the language admits.
- rejected: an agent proposed giving no path guarantee for references inside maps; the architect rejected it for the owner, because the proof that live references select their targets needs that guarantee too.

### decision lean-a-replaced-part-keeps-the-type
In Lean, replacing an occupied part reached through fields, variant payloads or physical slots by a value of its type preserves the enclosing type.
- replaced: limiting replacement to parts reached by a walk using logical indices was on main; the architect changed it for the owner, because a write through another parameter can identify a physical slot without giving its index.
- rejected: an agent proposed a second law giving every occupied slot a logical index; the architect rejected it for the owner, because each setting would owe another proof and every use at a ring slot would have to recover the index first.
- rejected: an agent proposed saying the type only of the parts a function's row observes; the architect rejected it for the owner, because an invariant's read needs the whole value typed.
- rejected: an agent proposed saying it only at the points used today; the architect rejected it for the owner, because a later use at another point would have no ground.

### decision lean-invariant-formation-is-judged-by-acceptance
The Lean model's acceptance judges that the relation of each loop invariant, invariant statement and type invariant is formed where it is judged.
- rejected: an agent proposed to take formation as a premise of the proof that what invariants read is there; the architect rejected it for the owner, because every use of that statement would have to prove it, and the model would accept relations the draft refuses.
- rejected: an agent proposed to ask it in the model's formation of a step, as a header's other conditions are; the architect rejected it for the owner, because that formation says the model cannot express a step, while an unformed relation is one the draft refuses.

### decision lean-header-formation-judges-what-an-iteration-keeps
The Lean model's formation of a loop header judges that each further iteration keeps the version of every reference the loop does not bind again.
- rejected: an agent proposed to take it as a premise of the proof that what invariants read is there; the architect rejected it for the owner, because it would stay unproved until an induction over every path of the loop's body gave it, while the check gives it for each accepted program.

### decision lean-header-formation-judges-that-its-summaries-cover
For each summarized reference, the Lean model checks at loop header formation that the summary covers every target and location from every input.
- rejected: an agent proposed proving that the earlier pass covers every target of the final pass throughout symbolic execution; the architect rejected it for the owner, because the proof would follow every operation through both passes and the header can check coverage directly.

### decision lean-joins-and-edge-acts-are-checked-at-formation
The Lean model's formation checks that a join's inputs have the same roots, a loop is entered with no unmerged whole write, and an edge has only acts a function's own code makes.
- rejected: an agent proposed proving these of the generated code; the architect rejected it for the owner, because the proofs that use these facts then owe nothing for them, at the cost that the model may refuse more programs.

### decision lean-an-iteration-keeps-the-places-of-the-headers-roots
L8's comparison of two arrivals at a loop's header asks the same place only of the roots the header's state has and of the counter.
- rejected: an agent proposed asking it of every root and clearing the places an atomic statement opened when it is left; the architect rejected it for the owner, because the definition of where names lie would change and merged proofs would be redone.
- replaced: asking it of every root was on main; the architect changed it for the owner, because a run whose loop body has an atomic statement does not meet it.

### decision l8-an-iteration-links-valuations-since-the-last-visit
L8 links each valuation at a loop's back edge to some valuation at the header's last visit, and says what the loop keeps for every stretch of the run since that visit.
- replaced: asking that all valuations of two iterations agree on the entering state was on main; the architect changed it for the owner, because nothing fixes the values of an arm not taken, so ordinary programs do not meet it.
- rejected: an agent proposed keeping that comparison, clearing an untaken arm's values at a join and making all others unique; the architect rejected it for the owner, because shared join and header definitions would change and each statement and call would need a uniqueness proof.

### decision lean-ownership-check-judges-invariant-reads
The Lean model's ownership check judges what an invariant or a separation certificate's step reads by the rule for any other access: each node lists the places read and where among its events.
- rejected: an agent proposed a separate judgment in the definition of acceptance, the ownership check unchanged; the architect rejected it for the owner, because whether a reference is valid would be judged in two places, which could come to disagree.
- rejected: an agent proposed no judgment and a premise that what invariants read is live and valid; the architect rejected it for the owner, because the model would accept programs the draft refuses, and the safety proof would say nothing of them.

### decision lean-referent-paths-take-the-selection-reads-as-a-premise
The Lean proof for paths below a reference parameter assumes the row or contract observes what selects a slot or payload when the type and bound alone do not determine it.
- rejected: an agent proposed a second check at acceptance that the row names the element or enum; the architect rejected it for the owner, because a row can name just a field of the element and a requirement alone can establish a variant [EFF-2, REF-1].

### decision lean-unwritten-parameters-keep-their-entry-contents
In the Lean proof a parameter's version keeps its entry contents where the row writes nothing of it, and has content of its type where the row does, even after the parameter ended or was assigned.
- replaced: claiming typed content only while the parameter is valid and never assigned, and for what a used reference selects, was on main; the architect changed it for the owner, because a loop no longer takes an unwritten parameter's version from the store.
- rejected: an agent proposed that a loop's list keep every referent in scope and that a proof show an accepted loop lists no unwritten one; the architect rejected it for the owner, because it needs three more links between the list and the row.

### decision lean-a-read-names-a-value-of-its-type
In the Lean model a taken read, direct or through a reference, names a value of its node's type, also where it names an older value again.
- rejected: an agent proposed leaving the step as it was and proving by an induction over the whole execution that older values have their types; the architect rejected it for the owner, because it would go through calls, joins and loop headers again for the same theorem.

### decision lean-header-formation-checks-the-list-of-writes
When a loop header keeps any part of a root, the Lean model checks at formation that each back edge's version can differ from the entering version only where the header lists a write.
- rejected: an agent proposed proving the list complete for every source program; the architect rejected it for the owner, because that proof would follow every statement, call and path through the body, and only accepted programs need the result.

### decision lean-header-formation-checks-the-counters-step
The Lean model checks at the formation of a counted loop's header that each back edge's counter is the header's plus one and that the header's is still known to be below the upper endpoint.
- rejected: an agent proposed proving it from the two checks that refuse a write of the counter through a reference; the architect rejected it for the owner, because nothing proves yet where each reference leads in execution.

### decision lean-a-row-that-keeps-parts-must-give-its-window
In the Lean model, when a table row changes less than its effect row writes and gives no window at the version's operands, the selected window's new version has no content.
- rejected: an agent proposed carrying a premise that the row gives a window through every step of a run; the architect rejected it for the owner, because the call alone needs to establish it and an arbitrary window would lose the parts the row keeps.

### decision lean-two-members-are-compared-by-their-whole-states
The Lean model compares members using all values and facts each has at its access, keeping common inputs under shared names and giving each member's own values distinct names.
- replaced: copying integer values and selected unconditional relations from the points used to compute offsets was on main; the architect changed it for the owner, because branch equalities and call guarantees can determine whether two offsets coincide.
- rejected: an agent proposed extending the partial copy with a filter for each kind of fact; the architect rejected it for the owner, because each new kind could be missed, even though copying all facts costs more and requires renaming each kind correctly.

### decision lean-library-definitions-following-the-table-is-proved
That a library definition does what its row of the operation table says is a condition the Lean proof has to prove, and no part of the trusted base.
- rejected: an agent proposed one more sentence for it in the trusted base's condition on these definitions; the architect rejected it for the owner, because the definitions are written from the table, and what can be proved should not be trusted.
- rejected: an agent proposed that a caller's state know only the postconditions; the architect rejected it for the owner, because the state would then know fewer facts than the draft gives.

### decision third-whole-program-uses-the-heap
The third Lean case uses the unchanged heap_run program for its boxed window, library calls, move and derived release.
- rejected: an agent proposed the IPv4 checksum program for constants and ranges; the architect rejected it for the owner, because it lacks release and needed constant, range and length support (data: `research/investigations/places-and-progress/THIRD-CASE.md`).
- rejected: an agent proposed a new example combining all four features; the architect rejected it for the owner, because it would need the same three additions and give up an existing program (data: `research/investigations/places-and-progress/THIRD-CASE.md`).

### decision self-tail-contract-reads-use-the-activation-entry
Lean reads a replaced activation's contract through the ordinary references it was entered with, and proves apart that what they select lasts to the return.
- rejected: an agent proposed a separate kind of reference for contract reads; the architect rejected it for the owner, because two invalidation rules would need maintenance and a proof that they agree.

### decision heap-case-separates-acceptance-and-execution
The heap case separates the window model, the statements, the acceptance and execution proofs and their composition, with both proofs using the same statements.
- rejected: an agent proposed a single sequential proof change; the architect rejected it for the owner, because it would hold the window fix until both proofs were ready, prevent parallel work and require one large review.
- rejected: an agent proposed extending the provisional derivation for an earlier start; the architect rejected it for the owner, because the equality, length and version work would be discarded and part of the acceptance proof repeated.

### decision lean-page-counts-use-one-layout-per-element-type
The Lean chapter setting interprets each unknown element layout consistently across page counts, proves the bounds for every interpretation and uses the actual layout when known.
- rejected: an agent proposed evaluating only concrete Paged values and judging generic page counts separately; the architect rejected it for the owner, because that would restrict generic construction and require a second proof of the bounds.

### decision lean-links-library-definitions-for-each-execution
Lean prepares the supplied definitions and release walks with the execution's map inputs; their names, declarations and entry points are the same for every input.
- rejected: an agent proposed one table of definitions that takes the inputs at each operation and release; the architect rejected it for the owner, because that would thread map inputs through the common execution and lifetime rules as well as the map operations.

### decision lean-identifies-invocations-by-installation
Lean identifies an invocation by the frame's installation and uninterrupted presence on that execution's stack, even when a later attempt reuses its number.
- rejected: an agent proposed storing a permanent invocation identifier in the machine; the architect rejected it for the owner, because calls, cleanup, waits and parallel members would have to carry it and the proof would have to exclude its influence on behavior.

### decision built-in-instances-must-match-standard-implementations
In the Lean model an instance on library types must unfold to the library's where it has one; literal, operator, order and BEq ones need one to match; Decidable values go unchecked.
- rejected: an agent proposed checking only registrations as they happen; the architect rejected it for the owner, because checking declarations covers local instances and structure projections without hooks in each module (data: `research/investigations/spec-proof/instance-types.md`).
- rejected: an agent proposed that a Decidable value unfold to the standard one too; the architect rejected it for the owner, because four proved list decisions would be rewritten to catch no further change of meaning (data: `research/investigations/spec-proof/instance-types.md`).

### decision lean-key-reads-keep-source-boundaries
The Lean proof records each byte key in evaluation order with its source occurrence and ordered places, even for empty keys, and checks them against execution and ownership.
- rejected: an agent proposed adding a key step to the execution model; the architect rejected it for the owner, because it would require adapting every proof that follows row and guard steps.

### decision lean-permission-counts-the-joins-inside-a-member
In the Lean model a site's permission counts the accesses that the join of each site inside its members makes of their places, under the conditions of reaching that inner site.
- rejected: an agent proposed having the machine record whether any member contributed and leave the cell alone where none did; the overseer rejected it for the owner, because it would change the copying and joining every proof shares and need those proofs checked again.
