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

### decision lean-models-and-fixtures-share-a-precompiled-library
The active model, draft model and fixtures share one precompiled Lean library and each have a root that lists every module.
- replaced: A separate Lake library for each model and for the fixtures was on main; the architect changed it for the owner, because even with direct imports, a draft definition edit rebuilt unrelated fixtures (data: `research/investigations/test-economy/lean-rebuilds.md`).

### decision the-host-layer-is-modeled-once
The model of `spec/next/` models the host call layer once; appendix B's host declarations and the outcomes and histories it permits are outside, a parameter of each theorem that depends on them.
- rejected: an agent proposed each host function's permitted outcomes as Lean predicates over an abstract host world; the architect rejected it for the owner, because thousands of lines restating POSIX and Windows behaviour would aid no safety theorem and need edits for every host function change.
- rejected: an agent proposed the host declarations hand-copied into Lean as instance data; the architect rejected it for the owner, because the copy duplicates the appendix's interface text, drift shows only through line hashes, and the grammar part reads the same text.

### decision reference-parameters-apart-by-the-enclosing-row
The Lean model's chapter 9 judgments take paths under two reference parameters as apart where the enclosing row or requirements cover both, one by a write; the trusted base keeps the entry's apart.
- rejected: an agent proposed keeping L4's judgment that any two reference parameters overlap until the draft states the rule; the architect rejected it for the owner, because the model would refuse every call passing two reference parameters to a helper that writes both, against the verdict table.

### decision syntax-attribution-is-outside-the-lean-model
The draft's Lean model leaves out which rule, place, expected terminals and first defect a lexical or grammar rejection reports, and compares such a case by the class of the judgment that fails.
- rejected: an agent proposed modeling the syntax-error attribution of the lexical and grammar chapters and comparing each rejecting case's cited rule and place; the owner rejected it, because it grows that part by a third and its proof must face it, while attribution changes no verdict or run.

### decision construct-rows-run-on-the-lean-machine
The construct table's rows run on the draft model's machine, with operation values, callee resolution, releases and field steps as parameters that later parts of the model give.
- rejected: an agent proposed describing each row as data alone (accesses, control, obligations) until the parts that give operation values and releases exist; the owner rejected it, because the rows would have no evidence from running, and the older parser's provisional rows would stay longer.

### decision source-starts-pass-only-values
The Lean proof that starts pass only values covers all code with overlap sites from a source, since the starting row is undefined if an argument evaluates to a reference.
- rejected: an agent proposed proving the premise only for programs without `spawn`; the architect rejected it for the owner, because programs with both starts and overlap sites would need an extra premise until the model checks argument types.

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
Lean parts read a program through part L13's one record view, typed by chapter 6; the construct rows and chapter 12's views read the parse tree's `Source` until that view holds starts and atomics.
- rejected: an agent proposed adding starts and atomic statements to the record view before chapter 12's views read it; the architect rejected it for the owner, because the first concurrent program's statement, proof and probes would wait for that projection.
- rejected: an agent proposed a record view of chapter 6's own beside part L13's; the owner rejected it, because a declaration's fields, readonly marks and generic lists would be written twice and could disagree, the grammar part would project twice, and L13's typed data would stay hand-written.

### decision lean-part-proofs-are-pieces-joined-by-their-statements
Parts L5, L8 and L9 are proved in pieces, items with files in `OpProof/`, `StateProof/`, `DerivationProof/`, joined only by concurrent ones' statements as premises and, in L8, L9, merged ones' lemmas.
- replaced: every L9 piece reading every other, merged or not, only through its statement as a premise was on main; the owner changed it, because a piece that starts after those it reads have merged then proves its statements now, with no new shared statement and the least code.
- rejected: an agent proposed three larger L9 pieces: the theory step with solving and elimination, soundness with elaboration, decision and composition, and the outcome's order; the owner rejected it, because only three could be written at once and the longest, the theory piece, would set the time.
- rejected: an agent proposed proving all of L9's statements in one item, one piece after another; the owner rejected it, because it is the slowest way and writes one piece at a time where six could be written at once.
- rejected: an agent proposed five larger L5 pieces after the first: all rows' Result facts, float values, accumulation with windows, intervals with small theorems, and composition; the owner rejected it, because only four could run at once and all rows' Result facts, the longest, set the time.
- rejected: an agent proposed proving all of L5's statements in one item, one piece after another; the owner rejected it, because it is the slowest way, writes on one account, and a restated statement redoes more of the work.

### decision l8-has-parallel-proof-pieces-and-a-separate-composition
After one item supplies L8's shared corrections, lemmas and interfaces, twelve pieces run in parallel, 2, 3, 4, 8 and 9 split as their decisions give, and a separate item composes them once all merge.
- rejected: an agent proposed five L8 pieces after the first: steps, entry with local invariants and uninhabited bodies, join, header, call with exit; the architect rejected it for the owner, because only five could run at once and the largest, about 2,700 lines, would set the time.
- rejected: an agent proposed splitting L8's corrections from the shared lemmas and interfaces; the architect rejected it for the owner, because every piece would wait one more item and only the second would test the corrected definitions with proofs.
- rejected: an agent proposed proving all of L8's statements in one item, one piece after another; the architect rejected it for the owner, because about ten thousand lines of proof would run in sequence on one account.
- rejected: an agent proposed proving that other strands' and the host's steps keep coverage in the item that states it; the architect rejected it for the owner, because the eleven pieces would then wait for that proof as well as for the statement.
- rejected: an agent proposed proving that other strands' and the host's steps keep coverage in the composition; the architect rejected it for the owner, because that proof would start only once every piece had merged, last on the path, and a wrong comparison would show last.

### decision l8-piece-2-is-proved-in-two-parts
L8's piece 2 has two items: the frame of a store change (`StoreChangeKeepsCovered`) with the acts of an edge, then the writes, which use the frame.
- replaced: piece 2 as one item was on main; the architect changed it for the owner, because the edge acts would merge only with the writes, a stalled write would hold the whole item, and the proof of a call's write fold, which reuses its lemmas, would wait longest.
- rejected: an agent proposed a small item merging only the frame and fold statements, listed open, then three items in parallel; the architect rejected it for the owner, because the statements would reach main checked by no proof and a fault would rework three items.

### decision l8-truth-operands-and-binder-names-are-checked-at-formation
L8's act formation asks the truth type of each truth row operand, as a well-formed state does, and that a counted binder and its upper endpoint have no named constant's name.
- rejected: an agent proposed leaving formation as it was and not expanding an operand of another type in `State.statedBy`; the architect rejected it for the owner, because the model would accept rows the specification does not allow and each proof and instance reading `statedBy` would be rechecked.
- rejected: an agent proposed taking the binder's condition as a premise of `EdgeActsCovered`; the architect rejected it for the owner, because every use of the statement, the final composition included, would have to prove it.

### decision l8-transfer-extension-is-proved-by-its-clauses
L8's `TransfersExtend` is proved from seven clause statements: piece 3 proves the reads', local invariant's and entry's with the shared lemmas; acts with calls, header and join are three later pieces.
- replaced: piece 3 as one item was on main; the architect changed it for the owner, because four to seven thousand lines, by estimate, would be written in sequence, and two corrected premises other pieces read would reach main only at the end.

### decision l8-header-condition-is-checked-at-formation
A loop header whose counted binder has a known formal's referent root is refused by L8's formation check `HeaderInfo.formedIn`.
- rejected: an agent proposed taking the condition as a premise of `TransfersExtend`; the architect rejected it for the owner, because every piece that uses the theorem would have to prove it, and the header's statement would be reopened.

### decision lean-join-premises-are-asked-at-the-join
The Lean model's join formation asks more than well-formed inputs: no bound's id or entry version's name taken, `u64` measures, no whole content of a projected root, no alias among the fork's nodes.
- rejected: an agent proposed putting the conditions on inputs in the state's well-formedness, which every transfer must keep; the architect rejected it for the owner, because asked at the join they leave the other pieces nothing to prove again.
- rejected: an agent proposed taking the fork's condition as a premise of `TransfersExtend`; the architect rejected it for the owner, because every piece that uses the theorem would have to prove it, and a merged piece's statement and proof would be reopened.

### decision l8-read-maps-are-proved-in-two-parts
L8's piece 4 has two parts proved apart: a clause rewritten over values keeps its meaning (`ReadMapMeans`), and taking those values keeps coverage (`ValuesForCovered`).
- replaced: piece 4 as one item was on main; the architect changed it for the owner, because the four shared corrections would wait for both proofs while other pieces proved against the old definitions, and the two independent proofs would be written in sequence.

### decision l8-header-piece-is-proved-in-six-parts
L8's header piece has an interface item with the shared corrections, sub-statements and their composition, then five parallel items, each on a file of its own.
- replaced: proving piece 8 in one item was on main; the architect changed it for the owner, because its proof ran in sequence for most of the piece and the shared corrections would reach main only with the whole proof.

### decision l8-transfers-extend-covers-the-headers-intermediate-states
L8's `TransfersExtend` gives a loop header's intermediate states `headerSummaries` and `headerValues` well formed, each extending the one before, as it does the final `header`.
- rejected: an agent proposed that the header's piece prove those two states well formed itself, the shared statement unchanged; the architect rejected it for the owner, because it repeats the transfer piece's work on the header, an estimated several hundred lines.

### decision l8-unwritten-kept-keeps-agreement-with-earlier-contents
L8's `UnwrittenKept` compares each iteration with the one before, keeps agreement with every earlier content, and lets only a whole-root write or a summary empty or fill a root.
- rejected: an agent proposed comparing each iteration with the arrival on entering the loop; the architect rejected it for the owner, because the symbolic run would have to record each loop's entering arrival, changing its structure, the composition and the instances that use it.
- rejected: an agent proposed keeping the comparison under a condition that the loop keep the parts above each written place and each array's length; the architect rejected it for the owner, because composing overlays across iterations is unmeasured work guessed at over a thousand lines.
- rejected: an agent proposed counting a written root that a loop may empty as written whole in STATE-5's header; the architect rejected it for the owner, because it revises the specification, the compiler and the model and gives the header fewer facts with no correct program newly accepted.

### decision l8-call-return-is-proved-in-three-parts
L8's piece 9 has three parts joined by statements: the call's writes (`CallWritesCovered`), its continuation's reads (`CallReadMapAgrees`), and their assembly with `ReadMapMeans`.
- replaced: piece 9 as one item was on main; the architect changed it for the owner, because an estimated three to five thousand lines would be written in sequence on one account, the longest L8 item, holding up the composition.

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

### decision l5-statements-reading-prelude-enums-speak-of-a-programs-inventory
Part L5's statements that read prelude enums' values, `AccumulationIdentityBool`, `AccumulationIdentityLaws` and `ResultsInResultType`, speak of a program's inventory (`Inventory.of`), as L3's do.
- rejected: an agent proposed keeping every inventory with a premise that it declares `Bool` as the prelude does; the owner rejected it, because it needs a new definition that every proof reading the two statements carries, for a generality no program uses.
- rejected: an agent proposed keeping `ResultsInResultType` over every inventory with a premise that it holds the prelude's declarations; the owner rejected it, because no other statement of the model takes a premise of that form.
- rejected: an agent proposed rows that give a `Bool` or a `Result` admitting their operand types only at an inventory that declares it; the owner rejected it, because it changes the model's selection of rows, while the specification's prelude is always there.

### decision l5-window-facts-speak-of-admitted-applications-and-layouts-that-read-back
Part L5's `WindowRowFactsSound` speaks of an application its row's Operand types cell admits, under any layout that gives a head exactly to a ring and reads back each window it stores.
- rejected: an agent proposed adding only the premise that the row admits the application, and stating it of the machine's layout alone; the owner rejected it, because the rows and the statements about them take any layout, and the machine's layout's round trip has to be proved either way.

### decision l2-proofs-are-pieces-joined-by-their-statements
Part L2's proofs are split into fourteen pieces and a composition, each an item with its own file under `proof/Whitefoot/SyntaxProof/`, and a piece reads another's statement only as a premise.
- rejected: an agent proposed six larger pieces: lexer and segments, literals, grammar data with its tables, LL(2) theory, rendering with the example, and GIVE-1; the owner rejected it, because only six could be written at once and the two longest, of five to six thousand lines each, set the time.
- rejected: an agent proposed proving all of L2's statements in one item, one piece after another; the owner rejected it, because it is the slowest way, writes one piece at a time, and keeps one work open while other works change the files it changes.

### decision l3-proofs-share-statements-before-composition
L3 has one interface, 21 pieces in `proof/Whitefoot/TypeProof/` using concurrent pieces' statements as premises and merged lemmas, 7 parts of piece 11, 4 module verdict items and one composition.
- replaced: every L3 piece reading another only through its statement as a premise was on main; the architect changed it for the owner, because a piece starting after another has merged uses its lemmas instead of rewriting 500 to 600 lines of congruence proofs, and proves its statement outright.
- replaced: piece 9's four const argument proofs and the instance reader repair as one item was on main; the architect changed it for the owner, because pieces 2 and 14 would have to wait for the longest proof or work against definitions about to change.
- rejected: an agent proposed nine pieces grouping related proofs together; the architect rejected it for the owner, because longer proofs of recursion, module composition and layout would leave fewer pieces to work on in parallel.
- replaced: piece 11, typing's five statements, as one item was on main; the architect changed it for the owner, because its corrections would reach main only with all its proofs while pieces 13 to 15 and the composition read them, and its successful roots need pieces 6 and 16.
- rejected: an agent proposed piece 11 in four parts, module premises with entry independence and value types with the view; the architect rejected it for the owner, because its longest part, 3,500 to 6,500 lines, would set the time and the corrections would wait for two longer proofs.
- rejected: an agent proposed proving all of piece 11 but the successful roots in one item; the architect rejected it for the owner, because the corrections would reach main last and the other pieces would prove against definitions with counterexamples meanwhile.
- replaced: the plan to prove the module verdicts in one item was on main; the architect changed it for the owner, because the corrections would wait for all three proofs, and other items would work on the same definitions while they change.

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

### decision l3-successful-roots-are-proved-in-seven-parts
L3's successful root types have one item for the model corrections, six shared statements and their composition, and one item for each proof, using the other statements only as premises.
- rejected: an agent proposed merging the corrections and all six proofs together; the architect rejected it for the owner, because the corrections would wait for the longest proof while other proofs could still rely on definitions with counterexamples.

### decision l3-root-fields-take-traced-consts
L3's proof that layout descendants of a concrete root stay concrete uses the shared statement `ConstsTraced` to locate the sources of const arguments in written field types.
- rejected: an agent proposed proving the sources of field consts in the field proof itself; the architect rejected it for the owner, because it would duplicate the work on nested applications, forwarded interfaces and bindings in the proof of `ConstsTraced`.
- rejected: an agent proposed a separate open statement for field consts; the architect rejected it for the owner, because it would state the same fact twice and the field proof would have to switch to `ConstsTraced` later.

### decision l3-literal-arguments-are-proved-in-three-parts
L3's literal-argument proof takes an item for the constant-type correction, two for shared statements, and for `BoundaryConstsQuiet` seven: corrections, group part, slot cover in four and composition.
- rejected: an agent proposed two items, with the nested-const coverage proof in the first; the architect rejected it for the owner, because the correction would reach main only after the longest proof while other items wrote against a definition with a counterexample.
- rejected: an agent proposed proving everything in one item; the architect rejected it for the owner, because the three proofs would be written one after another, the correction would reach main last and one review would cover them all.
- replaced: proving `BoundaryConstsQuiet` with its corrections in one item was on main; the architect changed it for the owner, because its remaining proof, estimated at 2,200 to 3,900 lines, exceeded the item's estimate, the corrections should merge soon and `BoundaryConstTypes` reuses its parts.
- replaced: proving the group part, the slot cover and the composition of `BoundaryConstsQuiet` in one item was on main; the architect changed it for the owner, because the group part alone took 705 lines, twice its estimate, and the slot cover is estimated at 2,000 to 3,000 lines.
- replaced: proving the slot cover of `BoundaryConstsQuiet` in one item was on main; the architect changed it for the owner, because only the decoding and the name classes were done when the whole was estimated at more than 3,000 lines.

### decision l3-evaluated-values-are-corrected-before-their-proof
L3's proof that evaluated root types are concrete follows a separate item that corrects operation results and value binder visibility in the model and guards them.
- replaced: the evaluated values proof as one item with the corrections its research found was on main; the architect changed it for the owner, because the corrections would merge only with two to three thousand lines of proof and one review would cover both.
- rejected: an agent proposed four items, the corrections with three shared statements first and then three proofs at once; the architect rejected it for the owner, because three more works add their overhead and the induction principle would have to be stated correctly before its proof.

### decision written-const-evaluation-takes-named-const-values
L3's written const evaluation is proved from a shared statement on the values CONST-2 gives named consts, which a later item proves after it merges.
- rejected: an agent proposed the corrections and that statement as one item, then the two proofs in parallel; the architect rejected it for the owner, because a new item would redo this research and plan, while only the final composition reads the values.
- rejected: an agent proposed proving both in one item; the architect rejected it for the owner, because two unrelated proofs of 1,500 to 2,400 lines would be reviewed together and the corrections would reach main last.

### decision lean-entry-walks-report-unfinished
The Lean model passes fuel separately to entry walks, and both `check` and `composes` return `unfinished` without a verdict when a required walk does not finish.
- rejected: an agent proposed well-founded walks under a structural bound from chapter 6, proved never to cut a walk after module checks pass; the architect rejected it for the owner, because chapter 6 would also state a rank bound and each of three walks would need a bound and a termination proof.

### decision lean-release-search-uses-finite-owned-parts
L3 decides release work on substituted types and guarantees termination for applied types in regular inventories, with no termination promise for unchecked recursive growth.
- rejected: an agent proposed computing a structural bound that also ends the search on invalid declarations; the architect rejected it for the owner, because the callers need only the finite closure of owned parts and computing a bound would need a further proof.

### decision entry-walk-completion-uses-typed-interfaces
For L3's parts and entry walks, only the sufficient-fuel proof needs operations to preserve complete, in-scope types and prelude signatures to elaborate to such types in their own scope.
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

### decision l3-layout-cycles-are-proved-in-four-parts
L3 piece 16 combines the corrected traversal, termination and composition in one item and gives field retention, search and reporting separate proofs against shared statements.
- rejected: an agent proposed merging the four parts together; the architect rejected it for the owner, because every consumer of the corrected model would wait for the longest proof and the three proofs can proceed independently.

### decision l3-layout-search-accounts-for-excluded-fields
For a reachable layout cycle L3 requires a report or, only outside `Regular`, an excluded reachable field with a potentially growing argument and a dependency path back to its owner.
- rejected: an agent proposed requiring completeness only for well-formed source records with valid generic recursion; the architect rejected it for the owner, because a missed cycle on incomplete records would need no explanation and every consumer would first have to establish source formation.

### decision l3-layout-reports-keep-the-whole-cycle
L3 checks the draft's full ordered layout cycle even when its length grows exponentially, leaving structural limits on expansion and the cost proof to the work on generics.
- rejected: an agent proposed waiting for structural limits before correcting the layout model; the architect rejected it for the owner, because that would delay the fixes for missed cycles and wrong sites and the proofs will still apply to programs within those limits.

### decision l3-piece-14-is-proved-in-five-parts
L3 piece 14 joins five parts through their statements as premises, covering the walk correction and composition, the closure, the parts walk, instance checks in nine parts and MOD-9.
- rejected: an agent proposed proving piece 14 in one item; the architect rejected it for the owner, because the correction would reach main only with all its proofs, written one after another, while other pieces used the incorrect statements.
- rejected: an agent proposed one item for all instance checks; the architect rejected it for the owner, because the corrections and shared statements would wait for the last proof, and one review would have to cover all nine parts.

### decision l3-module-checks-share-a-restricted-input
L3's module checks share an input that limits record reads to the module and reachable interfaces, and a separate proof recovers the original program's reports on success.
- rejected: an agent proposed passing the whole program to each check and proving its independence from other modules' bodies separately; the architect rejected it for the owner, because every new or changed read would need that proof even for malformed inputs.

### decision l3-piece-15-has-ten-parts
L3 piece 15 has ten parts: shared input and statements, six parallel proofs, separate statements for table source facts and for typing's declaration reports and CONST-2, and a composition and switch.
- replaced: the typing part as one item proving every declaration report and CONST-2 was on main; the architect changed it for the owner, because the walk and its reads (4,800 lines) were done and the remaining reports and CONST-2 were estimated at 3,000 to 5,000 more.
- rejected: an agent proposed merging all corrections and proofs together; the architect rejected it for the owner, because every correction would wait for the longest proof while other work relied on judgments with known counterexamples.
- replaced: the module tables as one part proving their agreement from the shared statements was on main; the architect changed it for the owner, because their source facts (field parameter bound, elaboration provenance, bundle record order) are neither in the shared statements nor proved on main.
- rejected: an agent proposed proving those source facts within the table part; the architect rejected it for the owner, because it adds several thousand lines of induction over elaboration with nothing on main to build on, and the checked agreement would wait for it.
- rejected: an agent proposed stating the field parameter bound and elaboration provenance as new clauses of the expansion statement; the architect rejected it for the owner, because it adds those obligations to the expansion part's proof while that part is in progress.

### decision l3-declaration-reports-are-proved-in-four-parts
L3's declaration reports and CONST-2 on the restricted input have four parts: three statements, their composition and a shared known-types lemma, then the three proofs in parallel.
- rejected: an agent proposed proving them in one item once the expansion proof merges; the architect rejected it for the owner, because the proofs would be written one after another, taking two to three times as long, and one review would carry them all.

### decision l3-lookups-place-the-found-module
L3's lookup proof shows that a covered lookup in a retained scope finds a declaration only of the target module or a request, and the typing proof reads it from `Lookups`.
- rejected: an agent proposed proving in the typing work that the requests cover the dependency closure and the bundle's selection; the architect rejected it for the owner, because it would repeat the lookup proof's reasoning, an estimated 600 to 1,000 lines.

### decision l3-restricted-lookups-state-their-targets
L3's restricted-input lookup statement also states that retained lookups reach retained declarations and that group paths resolve alike, which the lookup proof proves.
- rejected: an agent proposed proving them in the expansion proof; the architect rejected it for the owner, because the facts are then derived once and the expansion proof need not wait for the lookup proof.

### decision l3-piece-2-is-proved-in-four-parts
Part L3's piece 2 covers the corrections, nested function actuals with the concrete key, the laws, and the checks that close `ExpandedArguments`, in four parts.
- rejected: an agent proposed the corrections and the nested function actuals as one item and all the proofs as another; the architect rejected it for the owner, because that item, about 3,500 to 7,000 lines, would be the longest, and its two proofs neither written at once nor reviewed apart.
- rejected: an agent proposed piece 2 as one item; the architect rejected it for the owner, because the corrections would reach main only with every proof, while the other pieces prove against statements that do not hold.

### decision l3-binding-and-application-checks-in-five-items
Shared fixes and composition let the proofs of binding cycles, reports and origins, and expansion existence proceed in parallel. The kinds and scope proof joins them to close `ExpandedArguments`.
- replaced: one item for all the checks was on main; the architect changed it for the owner, because the model and statement corrections would wait for every proof and a single review would cover all the independent proofs.
- rejected: an agent proposed three items for the checks, combining cycles with reports and expansion with kinds and scope; the architect rejected it for the owner, because each pair would have to wait for its longer proof before either could merge.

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

### decision l3-instance-finiteness-is-proved-in-parts
L3's piece 13 states five parts, 13a to 13e, that later items prove, each taking the others' statements as premises, and a sixth part joins them.
- rejected: an agent proposed proving all of piece 13 in one item, with piece 10's statements as premises; the architect rejected it for the owner, because the corrections would reach main only with every proof, pieces reading the old statements might redo work, and one writer would take longest.

### decision lean-model-forms-the-standard-librarys-graph
The Lean model's bound unit forms the standard library's graph, as it forms every package's, once a program selects a module of it, after the program's own graph.
- rejected: an agent proposed keeping the model and taking ordered standard library rows as a premise of the statements and of `Regular`; the architect rejected it for the owner, because the safety theorem would assume a fact of the toolchain's library and the model would disagree with MOD-10.

### decision the-lean-model-proves-call-target-selection
The Lean model selects a bundle's standard library modules by resolving its written paths in their roles and proves `CallTargetsSelected` for L3.
- replaced: taking `CallTargetsSelected` as a premise of `InstancesFinite` was on main; the architect changed it for the owner, because the safety theorem needs a proof that selection covers written uses and the types of constants they read.
- rejected: an agent proposed correcting bundle selection while splitting the instance finiteness proof; the architect rejected it for the owner, because moving typing helpers into the modules part and changing its model and fixtures would delay the split.

### decision l4-proofs-are-blocks-joined-by-their-statements
Part L4's proofs are split into blocks under `proof/Whitefoot/OwnProofs/`, and a block reads a parallel block's statement only as a premise of an implication.
- rejected: an agent proposed four items, the static blocks together, the frame invariant's three together, and its consequences with the release once; the owner rejected it, because only three items could be in progress at once and the frame invariant's item, the longest, would set the time.
- rejected: an agent proposed proving all 21 statements of part L4 in one item; the owner rejected it, because one long item uses none of the parallel work the three accounts allow.

### decision l4-block-d-is-proved-in-forty-five-parts
Part L4's block D has forty-five parts using merged lemmas directly and parallel results only as premises; in 4c, 4d and 6c2, shared checks reach main before independent proofs.
- replaced: part 4c's formed places and entry occupancy as one item was on main; the architect changed it for the owner, because the typing correction and statements reach the boundary proofs first and three proofs proceed at once, at the cost of three shared statements.
- rejected: an agent proposed the typing correction with the entry-slot proof as one item, and the shape and existence proofs as another; the architect rejected it for the owner, because the correction would wait for the entry-slot proof, and the other two would be written one after the other.
- rejected: an agent proposed the typing correction and all three proofs as one item; the architect rejected it for the owner, because the correction would reach main last while other parts prove against the old definitions, and the item, 3,000 to 5,000 lines, would be the chapter's longest.
- replaced: part 5c4e, the node induction with its call projection, as one item was on main; the architect changed it for the owner, because the boundary witnesses and `RowCoversApart` the validity proof waits for would reach main only with the call projection, which waits for call-entry lemmas.
- rejected: an agent proposed also splitting off the atomic begin; the architect rejected it for the owner, because that part is a few hundred lines and does not repay one more item's planning and review.
- replaced: part 6c2, the shape at the row's end, as one item was on main; the architect changed it for the owner, because the state correction can reach other proofs first and the two occupancy proofs and their composition can proceed independently at the cost of two shared statements.
- rejected: an agent proposed proving selection and occupancy in one item after the shared corrections and instances; the architect rejected it for the owner, because each proof would wait for the other at delivery, though parallel proofs cost an interface and a check of their composition.
- replaced: part 4d as one item was on main; the architect changed it for the owner, because the shared corrections would wait for all three proofs while other proofs used conditions with counterexamples.
- rejected: an agent proposed one item for the corrections and one for all three proofs; the architect rejected it for the owner, because argument selection, entry typing and separation could not proceed and merge independently.
- replaced: part 4, the facts a row establishes, as one item was on main; the architect changed it for the owner, because the corrections would reach main only with all nine proofs, while other parts prove against definitions with counterexamples, and three of its proofs can be written at once.
- rejected: an agent proposed part 4's corrections with its three fits as one item and its six other proofs as another; the architect rejected it for the owner, because those six proofs would be written one after another and the longest would set the time.
- replaced: part 6c, the shape at the row's end, as one item was on main; the architect changed it for the owner, because its corrections reach the parts that read `RowAccess.Keeps` first, and the proofs of the shape, of live roots and of occupancy at a binding are written at once.
- replaced: part 5c4d as one change was on main; the architect changed it for the owner, because users of the corrected conditions would wait for all three proofs, while splitting them lets the binding, walk and access proofs proceed together at the cost of maintaining their interfaces.
- replaced: part 5c4c, the correspondence of execution prefixes, as one item was on main; the architect changed it for the owner, because the preparation and window corrections would reach other proofs only after the whole proof, and work on the old definitions might need redoing.
- rejected: an agent proposed one item for the corrections and access positions and one for the remaining proofs; the architect rejected it for the owner, because the binding, reference and window proofs could not proceed in parallel and a delay in one would hold up the others.
- replaced: part 5c4, preserving shared targets through a node, as one item was on main; the architect changed it for the owner, because the segment and intermediate shape corrections would reach the other proofs only after the entire row proof.
- rejected: an agent proposed one item for the corrections and statements and one for all of 5c4's proofs; the architect rejected it for the owner, because the comparison, prefix and edit proofs could not proceed together and their users would wait for the whole proof.
- replaced: part 5c, a shared target identity, as one item was on main; the architect changed it for the owner, because the access bound the other parts prove against would reach main only with four to six thousand lines of proof, while they prove against a definition with a counterexample.
- rejected: an agent proposed part 5c's correction and statements as one item and all its proofs as another; the architect rejected it for the owner, because that item, 3,500 to 5,000 lines, would be the chapter's longest, its proofs not written at once, and part 5b's premise waiting for it whole.
- replaced: part 5, the validity judgment's soundness, as one item with the corrections and the invariant fact its research found was on main; the architect changed it for the owner, because merged blocks' proofs would be redone, about the size of block D, and the corrections would reach main last.
- rejected: an agent proposed the corrections and the proof, its one unproved case a premise, as one item; the architect rejected it for the owner, because the corrections would reach main only with over a thousand lines of proof, while other parts prove against definitions about to change.
- replaced: part 6, what an access keeps, as one item with the shared corrections its research found was on main; the architect changed it for the owner, because the corrections reach main first and the two statements' proofs are written at once.
- rejected: an agent proposed part 6's corrections as one item and both of its statements as another; the architect rejected it for the owner, because that item, about two thousand lines, would be the group's longest, and the two proofs could not be written at once.
- replaced: the two step theorems, with the shared corrections their research found, as one item was on main; the architect changed it for the owner, because those corrections would reach main only with about 2300 lines of proof, and the two proofs could not be written at once.
- rejected: an agent proposed the corrections as one item and the two step theorems together as another; the architect rejected it for the owner, because that item, about 2300 lines, would be the block's longest, and both theorems would stall together.
- rejected: an agent proposed three items for block D: its corrections, `RowEventsAgree` whole and the two step theorems; the owner rejected it, because the item proving the whole statement, about three thousand lines, would be the chapter's longest and set its time.
- rejected: an agent proposed proving block D in one item; the owner rejected it, because it is the slowest way, and the corrections the other blocks wait for would reach main only with all of its proofs.
- rejected: an agent proposed part 5c3's three corrections as one item and its proof as another; the architect rejected it for the owner, because parts 5c2, 5c4 and 5c5 had not begun, so the corrections reaching main early would spare no part any rework.
- rejected: a reviewer agent proposed merging the correction of the boundary premise's exempt destination as an item of its own first; the architect rejected it for the owner, because one reader already used the corrected rule and the other had not begun, so it would spare little rework.

### decision l4-exit-proofs-have-eight-parts
L4's eight exit parts cover definitions, history, pending work, the scope exit interfaces and parallel proofs of holding, state origins, other stacks and the full exit step.
- replaced: the scope exit as one of four parts was on main; the architect changed it for the owner, because the atomic correction would wait for all four proofs across strands, which can proceed and be reviewed independently at the cost of three shared statements.
- rejected: an agent proposed one proof item after the corrections, with no separate interface for the history facts; the architect rejected it for the owner, because the three proofs could not proceed in parallel.
- rejected: an agent proposed one item for the definitions and all three proofs; the architect rejected it for the owner, because this delays the shared corrections and leaves no parallel work.

### decision l4-state-origins-are-proved-in-four-parts
L4's StateRootsHeld has a checked executable reading and its proof is four parts: holding's change points, root tracking over state, the origin of a state selection, and preservation with assembly.
- rejected: an agent proposed proving the whole of `StateRootsHeld` in one item; the architect rejected it for the owner, because one review would cover two to three and a half thousand lines, a rework at joins and backedges would reach every part written, and no part could proceed in parallel.

### decision l4-state-selection-origin-is-proved-in-three-parts
L4's origin of a frame's state selections has three parts: its statements, checks and resolution lemma; the proof of one row; and the run induction with its assembly.
- replaced: the origin of a state selection as one item was on main; the architect changed it for the owner, because the assembly of `StateRootsHeld` would have no statement to prove against until the end, and one review would cover 1,500 to 2,000 lines.
- rejected: an agent proposed two items, the statements first and the whole proof after root tracking over state merges; the architect rejected it for the owner, because the proof would wait as one long item, stalling whole where any part stalls.

### decision l4-root-and-state-origin-inductions-share-one-skeleton
Part L4's run inductions of root tracking and of state origins share one step-by-step case split over a fact of a frame and the frames below it, each an instance with its own obligations.
- rejected: an agent proposed a copy of the case split for state origins; the architect rejected it for the owner, because the same ~500-line split would be kept twice and every change of a machine step would edit both.

### decision l4-atomic-backedges-reach-labelled-heads
In an L4 body with an atomic begin or end, every backedge from a node labelled by the forward pass reaches a labelled head whose input equals the source's output.
- rejected: an agent proposed propagating atomic labels over all edges to a fixed point; the architect rejected it for the owner, because keeping more irregular graphs would require another propagation procedure, a termination proof and changes to the proofs that use the labels.

### decision l4-exit-history-bounds-reference-roots
Part L4's exit history admits constants, shared state and bindings on the same strand up to the current activation, with a strict bound for entry copies and prepared arguments.
- rejected: an agent proposed also relating every valid state reference to an unfinished atomic statement; the architect rejected it for the owner, because this would add tracking through calls and widen the interface of the parallel exit proofs.

### decision l4-pending-step-is-proved-in-three-parts
L4's pending work has three parts: the premise that the objects of unfinished statements live, the end of life before a state release, then `OwedStepAgrees` in items of its own.
- replaced: The end of life before a state release and `OwedStepAgrees` as one item was on main; the architect changed it for the owner, because the lemma that a consumption keeps the frames is not on main, other scope-exit proofs need it too, and the proved fact would wait for the whole proof.
- rejected: an agent proposed one item for the premise and the proof; the architect rejected it for the owner, because the shared premise would reach main only with the whole proof, which waits for the held-state statement, and works begun meanwhile on the old premises would rework more.

### decision l4-block-f-is-proved-in-four-parts
L4 block F's four parts take parallel results as premises; calls leave the update return to an item; the last has fixes, waiting (stack order, rows, creation), aliasing (cell law, call, induction).
- replaced: one item for call entry and every return was on main; the owner changed it, because the finished entry proof can merge at once and parallel work use its new conditions sooner, at the cost of one more open statement and another item.
- replaced: one item for waiting frame corrections, stack order and both preservation proofs was on main; the architect changed it for the owner, because the call proofs need the corrections early and both preservation proofs can use the same induction and be reviewed separately.
- replaced: one item for call aliasing was on main; the architect changed it for the owner, because the two proofs would delay the shared segment law and one review would have to check both a single call's coverage and induction over the run.
- replaced: one item for waiting frames, call aliasing and their shared fixes was on main; the architect changed it for the owner, because both proofs would delay the fixes and the two independent inductions would have to be reviewed together.
- replaced: block F as one item with the one file `Calls.lean` was on main; the owner changed it, because the corrections of shared definitions other blocks wait for would reach main only with several thousand lines of proof, at the highest cost of review and rework and with no parallel work.
- rejected: an agent proposed two parts of block F, the corrections with two easier proofs, then calls, returns, waiting frames and call aliasing as one; the owner rejected it, because the shared definitions reach main later and the second part, two to three thousand lines, would likely split again.
- rejected: an agent proposed splitting the row context and exporting the order of a row's reference records as an item of their own before the stack order proof; the architect rejected it for the owner, because it takes one more full round and the two waiting proofs after it would start later.

### decision call-aliasing-covers-by-the-selection-at-the-call
Part L4's `CallAliasing` covers each write during a call by a place its written paths select in the store its calling row left, the call's duration measured by depth.
- replaced: selecting the call's written paths again in the store before each write was on main; the overseer changed it for the owner, because EFF-5 fixes their indices at the call, and no fact about descriptor words is then needed (data: `research/investigations/spec-redesign/LEAN-L4.md`).

### decision l4-block-g-finishes-in-seven-parts
The last five consequences in part L4's block G have seven parts, one for shared premises, lemmas and composition and six independent proofs that take each other's statements as premises.
- rejected: an agent proposed one item for the shared corrections and all five proofs; the architect rejected it for the owner, because every block would wait for the longest proof to get the corrections and the proofs could neither run nor merge independently.

### decision l4-block-h-is-proved-in-four-parts
Part L4's block H joins four parts by their statements, one each for trace balance and frees, scope exits and returns, handle counts during execution, and the handles left at termination.
- replaced: block H as one item in `Handles.lean` was on main; the architect changed it for the owner, because the shared corrections and trace proofs would wait for all the other proofs and the work could not proceed in parallel.
- rejected: an agent proposed proving four release clauses together and pairing the terminal clause with handle counting; the architect rejected it for the owner, because the shared corrections would arrive later and one item would still have to prove both counting and termination.

### decision l4-frame-proofs-for-several-strands-come-in-four-items
Part L4's blocks D, F and H reach programs with several strands in four items: first the shared lemmas with goto and creation, then call entry, function return, and release exactly once.
- rejected: an agent proposed three items, call entry and function return as one; the architect rejected it for the owner, because that item would be large, its finished entry proof would wait for the return's, and the two could not proceed in parallel.
- rejected: an agent proposed proving all four in one item; the architect rejected it for the owner, because several thousand lines would cost the most in review and rework, a stalled part would hold up the proved ones, and nothing could proceed in parallel.

### decision l4-terminal-clause-counts-handles-left-in-states
At the entry's return with a handle-free status, L4's release statement says the handles given are those ended and those left in the states of shared objects not released.
- replaced: requiring that every handle has ended was on main; the overseer changed it for the owner, because an accepted program can store an object's handle in its own state, where it never ends, and the count still shows that only such cycles leak.
- rejected: an agent proposed promising full release only for programs with no cycle at the end; the overseer rejected it for the owner, because one cycle would leave a program with no promise at all, not even for its other handles.
- rejected: an agent proposed forbidding droppable shared types that can hold their own handle; the overseer rejected it for the owner, because shared lists and graphs accepted today would be refused, with a separate change to the specification and its verdicts.

### decision l4-realization-for-several-strands-is-built-in-three-items
Part L4's realization for several strands is built in three items, each merged on its own: starts and joins; atomic statements and further handles; the transcribed first case's instance theorem.
- rejected: an agent proposed two items, the first adding atomic statements and the first case's check, the second the instance theorem; the architect rejected it for the owner, because the first change would about double, with more reviews, and merge the state root's fix with the strands' change.
- rejected: an agent proposed one item for all three parts; the architect rejected it for the owner, because one large change would stall whole wherever a part stalls, the instance theorem's kernel check time being unmeasured, and the ownership proofs waiting for it would wait too.

### decision l4-steps-of-several-strands-are-proved-in-two-items
The six steps part L4 has for strands and shared objects are proved in two items: the five that end a row, then the steps of a strand that waits.
- rejected: an agent proposed proving all six statements in one item; the architect rejected it for the owner, because one review would cover about 3,000 lines and the hardest step would hold back the other five.

### decision l4-first-concurrent-instance-is-a-hand-transcription
Part L4's first concurrent case of realization is `tests/programs/bound_context_block_end.wf` transcribed by hand into chapter 7's bodies and run through the fixtures' lowering.
- rejected: an agent proposed first making the construct table's code realize the relation and checking the case's own code; the architect rejected it for the owner, because the generalized relation would get its first concurrent case only once that gap, which concurrency does not cause, closes.

### decision l4-first-case-walk-is-checked-by-the-kernel-in-subtrees
Part L4's walk of the transcribed first case is checked by the kernel as its top to depth 16 and 102 subtree theorems joined by a generic lemma, so its instance theorem has no premise.
- rejected: an agent proposed checking the walk only by native evaluation and stating the theorem on the walk's truth; the architect rejected it for the owner, because the item's "proved" would not be reached and an item of its own would have to supply it.
- rejected: an agent proposed first proving the environment and race checks once to cut the cost per machine, then choosing again; the architect rejected it for the owner, because it takes one or two more rounds and new generic lemmas, its result is uncertain, and failing returns to the others.

### decision l4-checks-re-slice-bounds-at-formation
L4 checks each re-slice against the elements available at formation after earlier bindings in the node, even if a later binding replaces its result.
- rejected: an agent proposed requiring the upper bound at formation only as a premise of the length theorem; the architect rejected it for the owner, because the shared check would still admit a truncated slice and each use of the theorem would need a separate proof of the bound.

### decision l4-realization-judges-each-access-in-the-store-before-it
L4's realization judges each access of a step in the store the step's earlier accesses leave, a reference parameter's root naming the target the step started with.
- rejected: an agent proposed a program-form premise excluding nodes whose accesses read a binding or measure an earlier event of the node writes; the architect rejected it for the owner, because the theorems would leave such nodes out, and a construct row making them would bring the gap back.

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
L4's induction hands each step the agreement at every earlier machine, from which one separate induction proves an open state's shape on entry; result places of waiting frames stay in the invariant.
- replaced: `OpenStateShapedOnEntry` as an open statement, a row knowing the agreement at its own machine alone, was on main; the architect changed it for the owner, because a callee may have written the state at an earlier step, whose agreement the proof needs.
- rejected: an agent proposed the open state's shape as a third conclusion of the induction beside the two invariants; the architect rejected it for the owner, because the induction would prove one more fact, and each later fact of that kind would change the shared interface again.
- rejected: an agent proposed putting the open state's shape into the definition of one of the two invariants; the architect rejected it for the owner, because every proof keeping that invariant would show one more part, merged ones that do not concern shared state included.
- rejected: an agent proposed requiring that accepted programs keep a valid reference to an open state throughout its statement; the architect rejected it for the owner, because it changes which program forms the model admits, and a fixture shows accepted programs that do not meet it.
- rejected: an agent proposed that realization also check that state's shape when each node starts, as it does when one ends; the architect rejected it for the owner, because it is one more trusted assumption about the implementation, to be proved of compiled code later.
- rejected: an agent proposed the induction over the whole run in the same item; the architect rejected it for the owner, because it must cover calls, returns and waiting callers, about doubles the item by a guess, and delays the proof that waits for it.

### decision l4-header-summaries-keep-what-backedges-add
The Lean model's loop-header summary of part L4 holds only what the header's backedges add and only grows; a head reads what enters it anew in each round of the summaries.
- rejected: an agent proposed settling a loop anew from its seed when an earlier or enclosing loop's summary changes; the architect rejected it for the owner, because round counts multiply and grow exponentially with nesting depth, against decision checking-work-never-grows-exponentially.

### decision l12-proofs-are-blocks-joined-by-their-statements
Part L12's proofs are split into blocks, one file each under `proof/Whitefoot/ConcurrencyProof/`; a block takes another's unproved statement as a premise and may use a proved one as a theorem.
- replaced: a block reading another's statement only as a premise of an implication, a proved one included, was on main; the architect changed it for the owner, because a proved statement left as a premise has to be passed on by every user and by the final composition.
- rejected: an agent proposed seven larger blocks, the three frame blocks as one, the guards with holding, separation with race freedom, and the exchange with the simulation; the owner rejected it, because at most five could be written at once and the simulation block would likely be split again.
- rejected: an agent proposed that the launch correspondence prove the protection of member places and the restriction to earlier machines itself; the architect rejected it for the owner, because it would repeat proofs of execution history, outside writes and object liveness that other items write.
- rejected: an agent proposed one change with the whole proof that an overlapped execution is rearranged; the architect rejected it for the owner, because its three parts could only be written one after another and would merge much later.

### decision l12-frame-of-reads-shares-one-correction
Part L12 has one statement of what a step reads and one file of the lemmas its three classes of step share; the three class proofs are items of their own that rest on it.
- rejected: an agent proposed proving the class of object steps in the same work as the shared part; the architect rejected it for the owner, because the two other class proofs would wait for one more long proof.
- rejected: an agent proposed that the three works each write the correction and the shared lemmas on their own branches, the later merges matching the first; the architect rejected it for the owner, because the same part would be written three times.

### decision lean-result-comparisons-take-facts-of-every-smaller-choice
L12's statements that overlap keeps the in-order result take the members' facts of every execution taking no more sites, in any order; race freedom takes only the execution at hand.
- rejected: an agent proposed asking the facts of the execution at hand alone and proving that they survive reordering; the architect rejected it for the owner, because moving a member's whole run alone to another start would take thousands more lines, by a guess, and delay the reordering proof.

### decision lean-result-comparisons-assume-no-stuck-strand
L12's statements that overlap keeps the in-order result assume that no strand is stuck in any execution they compare, which the safety theorem concludes.
- rejected: an agent proposed asking only that a member's copy hold nothing or what its cell can hold; the architect rejected it for the owner, because the typing proof would get a new obligation and it might exclude legitimate programs.

### decision lean-serial-comparison-removes-one-nesting-level-at-a-time
L12 compares a serial overlapped execution with the in-order one through choices that each overlap one level of nesting less.
- rejected: an agent proposed relating every overlapped site to none at once, the facts asked only of the same choice; the architect rejected it for the owner, because the relation would follow a chain of nested starters, five parts would handle nesting and an error would be likelier.

### decision lean-serial-comparison-is-proved-in-seven-parts
L12's `SerialMatchesInOrder` follows from seven statements: rows, calls and returns, owed releases, launches, joins, the host's and contexts' steps, and the way back with the ends.
- rejected: an agent proposed the corrected statements and every proof in one item; the architect rejected it for the owner, because the corrections would wait for eight to fifteen thousand lines, by a guess, while the reordering proof was written against false statements.

### decision lean-serial-comparison-parts-share-lemmas-from-two-items
The seven parts of L12's serial comparison share lemmas from two items: one with the corrections and the steps outside the open sites, one for the running member's step.
- rejected: an agent proposed that one part write the shared lemmas with its own proof; the architect rejected it for the owner, because the other parts would wait longer, the corrections would reach main later and the review would be long.
- rejected: an agent proposed that each part write the shared lemmas it needs; the architect rejected it for the owner, because the same proof would be written three times, unified at the merge and changed in three places later.
- rejected: an agent proposed one item for all the shared lemmas; the architect rejected it for the owner, because every part would wait for the remaining proofs, 2,000 lines or more by a guess, and the review would be longer.

### decision race-freedom-proof-has-three-parts
L12's `ChapterTwelveRaceFree` follows from orders one step establishes, stated together and proved in three parts: strands and bindings, shared states, and handles with frozen values and words.
- rejected: an agent proposed the statements and every proof in one item; the architect rejected it for the owner, because an error in a statement would be found late and, in a proof two to three times the first estimate, by a guess, one part that is held up would hold up the others.

### decision race-freedom-handle-part-has-three-items
L12's orders on handles, frozen values and words follow from how handles move, how order follows them and the order of uses in atomic statements, each stated with its proof left to its own item.
- rejected: an agent proposed proving the handle part in one item, in order; the architect rejected it for the owner, because an error in a statement would show late, while with the statements tried on small programs first, the two proofs can be written at once.
- rejected: an agent proposed proving the order of every use in two atomic statements inside the handle part; the architect rejected it for the owner, because the shared-state item proves the same order anyway, and the one argument would be written twice.

### decision simulation-frees-the-end-order-of-frozen-and-word-handles
In L12's rearrangement a frozen or word object's handles end in any order and machines compare after its cleanup, whoever did it; a shared object's keep their order but for members' exchanges.
- replaced: keeping the order in which each object's handles end was on main; the architect changed it for the owner, because the member that cleans an object up when overlapped need not be the one that does in order.
- rejected: an agent proposed making an object's cleanup a machine step of its own instead of the last holder's; the architect rejected it for the owner, because the machine's match to the specification and the merged frame, counting and determinism proofs would be partly redone.

### decision moved-cleanup-proof-has-four-parts
L12's `CleanupTransfers` follows from four parts joined by shared statements: cleanups alone, a cleanup beside a step, steps of equivalent machines, and two steps with their cleanup.
- replaced: one block for the whole proof was on main; the architect changed it for the owner, because corrected statements would wait for 5,000 to 7,000 lines, by a guess, while the reordering proof was written against false ones.
- rejected: an agent proposed the corrected statements in one item and the four proofs in turn in another; the architect rejected it for the owner, because one part held up would hold up the rest and one review would cover all of them.

### decision taken-member-steps-defined-is-open-beside-the-amended-permission
`TakenMemberStepsDefined` takes `ObligationsSound` in `MemberFacts` and its row is open, while the compiler already refuses the overlaps the amended PAR-1 and PAR-2 refuse.
- rejected: an agent proposed proving the frame statements in the change that amends the overlap permission, so that the row is proved there; the owner rejected it, because the frame blocks would join that change, one waiting for the model of calls and effects, and the compiler fix would wait too.
- rejected: an agent proposed holding the amendment until a block proves the statement; the owner rejected it, because the compiler fix would wait for a large new proof while builds with `--par` could still read out of bounds or race.

### decision taken-member-proof-has-five-parts
The five parts of the taken member proof cover premises and composition, place protection, ordinary steps (comparison and composition, rows, pending cleanup), nested joins and finite prefix induction.
- replaced: one item for ordinary steps and cleanup was on main; the architect changed it for the owner, because waiting for both proofs would delay the shared comparison fix and could make other concurrency proofs redo work.
- rejected: an agent proposed one change with all five parts of the proof; the architect rejected it for the owner, because the corrections to shared premises would wait for the whole proof and other concurrency proofs could need rework.

### decision member-place-protection-has-six-parts
Place protection for taken members has six parts, one composing five statements about the write footprint, strand lineage, access sources, ordinary places and objects.
- rejected: an agent proposed proving place protection in one item to share local lemmas and avoid five interfaces; the architect rejected it for the owner, because a delay in any part would hold up all the others and prevent independent checks and merges.

### decision nested-join-proof-has-six-parts
The nested join proof has six parts, shared premises and composition, launch correspondence, available locations, reduction and cleanup, one child's replay and replay in member order.
- rejected: an agent proposed proving all six parts in one change; the architect rejected it for the owner, because the other concurrency proofs would wait for the corrected premises and the five proofs could not be reviewed and merged independently.

### decision nested-joins-require-the-returned-copies
Before a nested join, targets stay live with unchanged contents and access rights. Each copy lookup matches the child's isolated return even if the child's first activation has ended.
- replaced: requiring every child's first activation to remain live until the join was on main; the architect changed it for the owner, because a tail transfer can end it before a defined join (data: `research/investigations/spec-redesign/LEAN-L12-PROOF.md`).
- rejected: an agent proposed keeping each child's first activation until the join in the Lean machine; the architect rejected it for the owner, because this would delay cleanup on a tail transfer and require rechecking the release rules.

### decision one-child-replay-proof-has-nine-parts
One child's replay on its starter's stack has nine parts: premise correction and composition, position correction, entry, shared lemmas, accesses, control, cleanup, paired release, return storage.
- rejected: an agent proposed the premise correction and all five proofs in one change; the architect rejected it for the owner, because the other concurrency proofs would wait for the corrected premise, and review and rework would fall on one change.
- rejected: an agent proposed correcting the replay position in the cleanup part's own change; the architect rejected it for the owner, because the correction would reach main only with a cleanup proof of 2,000 to 3,000 lines, and entry and access proofs written meanwhile would need rework.
- replaced: one item for the accesses, written after the activation-end correction and the storage facts merge, was on main; the architect changed it for the owner, because the cleanup proof would wait for it or write the shared lemmas again.
- rejected: an agent proposed three access parts, the shared lemmas, the starter's defined step with the same control and the kept storage, joined by a new statement; the architect rejected it for the owner, because both halves need the same row pairing and a new statement costs more than it saves.
- rejected: an agent proposed proving the paired release and the facts it needs in the cleanup part; the architect rejected it for the owner, because the proved cleanup would merge later, its work would about double, and the copy store lemmas would be written twice.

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

### decision ordered-replay-proof-has-seven-parts
The ordered replay at a nested join has seven parts: the counterexample to the old comparison, six statements and their composition, then proofs of launch, paths, inputs, objects, segments, storage.
- rejected: an agent proposed proving the whole ordered replay with the correction in one item; the architect rejected it for the owner, because the correction would reach main only with every proof, and a stalled part would hold up the others.

### decision later-child-inputs-proof-has-five-parts
A later child's ordinary inputs at a cut are proved in five parts: the statements and composition, then the child run's sources, its reference locality, agreement at launch and siblings apart.
- rejected: an agent proposed proving all five parts in one item; the architect rejected it for the owner, because several thousand lines would be written in sequence, a stalled part would hold up the rest, and one review would carry them all.

### decision child-run-sources-proof-has-two-parts
The child run's sources are proved in two parts: the corrections with the fields that need no walk of the isolated run, then that walk with the four fields that do.
- replaced: proving the child run's sources in one item was on main; the architect changed it for the owner, because the proved fields and the held/kept correction would wait for several thousand lines of new walk proof, and other work that depends on the correction would wait too.

### decision child-run-facts-are-stated-in-child-sources
ChildSources states each fact of a child's isolated run that the launch, sibling and storage proofs read, such as where an access lies and that each event is the child's; they track no events.
- rejected: an agent proposed proving in the launch part that every event of the child's isolated run has its origin under the child; the architect rejected it for the owner, because it redoes the step analysis with event origins, hundreds of lines, and repeats the sources part's event tracking.
- rejected: an agent proposed that the storage comparison after a nested join prove the cover of the child's accesses itself, by a walk over every kind of step; the architect rejected it for the owner, because the proof of where the child's accesses lie walks the same steps.
- rejected: an agent proposed a statement of its own for that cover, proved in an item of its own; the architect rejected it for the owner, because it adds an item and an interface for what that same walk gives.

### decision object-comparison-at-a-nested-join-has-five-parts
The objects at a nested join have five parts: the handed-on relation, statements and composition; lifetime facts; inputs at a cut; frozen values; words, corrected before their proof.
- rejected: an agent proposed three parts, the correction with the lifetime facts, the inputs with the frozen values, and the words; the architect rejected it for the owner, because the correction would wait for the lifetime proofs and the inputs and frozen values could not be written at once.
- rejected: an agent proposed doing the correction and all four proofs in one item, in order; the architect rejected it for the owner, because the correction would reach main only with every proof, and a stalled proof of the words would hold up the rest.
- replaced: one item for the words, their correction and their proof together, was on main; the architect changed it for the owner, because the correction would wait for a proof of one to two thousand lines while replay proofs in progress were written against the old interface.

### decision older-frozen-inputs-at-a-cut-need-a-live-replay-machine
A later child's input at an older frozen value is compared at a cut only where the starter, running the child's frames from the cut, reaches a machine where that object lives.
- rejected: an agent proposed keeping the statements and proving liveness at the cut apart by tracing each handle through the child's run; the architect rejected it for the owner, because that adds 1500 to 2500 lines, may need a premise on initial cell values and delays the object comparison.

### decision members-compare-words-by-lifetime
A taken member's comparison checks a word wherever neither execution has recorded its object dead, as for a frozen value, and one child's replay hands on each word not born in the child.
- replaced: comparing a word only while private to the member and live alone was on main; the architect changed it for the owner, because it cannot be carried from a join back to the pause without the starter's history (data: `research/investigations/spec-redesign/LEAN-L12-PROOF.md`).
- rejected: an agent proposed keeping it and proving the starter's history and the children's handle counts inside the words block; the architect rejected it for the owner, because it needs the unproved ordinary-step statements, several thousand lines, and repeats other blocks' work.

### decision frozen-values-at-a-nested-join-have-two-parts
The frozen values at a nested join are proved in two parts: the frozen root's event facts as public lemmas beside the one-step law, then the join statement from them.
- rejected: an agent proposed proving the event facts and the join statement in one item; the architect rejected it for the owner, because 800 to 1,300 lines would be written in one piece and one review would cover both.

### decision words-at-a-nested-join-are-proved-in-one-part
The words at a nested join are proved in one item: the word root's event fact beside the one-step law and the join statement from it.
- rejected: an agent proposed two items, the event fact first and then the join proof; the architect rejected it for the owner, because the fact is 150 to 250 lines that nothing else reads, a second item adds a round, and a parallel split would add a premise to the shared statement.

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

### decision member-prefix-proof-has-five-parts
The finite-prefix proof has five parts, the interfaces and projections, restriction to earlier machines, member births, preservation by other strands and the induction.
- replaced: one item for the entire prefix proof was on main; the architect changed it for the owner, because the interfaces would wait for all three independent machine proofs and their review would fall on one change.

### decision second-whole-program-is-a-written-subscript-program
The Lean model's second whole program is `op4-pos-subscript-bound-by-caller-requirement`, whose subscript through a reference needs the callee's requirement.
- rejected: an agent proposed `tests/programs/ipv4_checksum.wf`; the architect rejected it for the owner, because the model stops at its first statement and needs constants, ranges and two window functions (data: `research/investigations/places-and-progress/SECOND-CASE.md`).
- rejected: an agent proposed `tests/programs/heap_run.wf`; the architect rejected it for the owner, because the model stops at its first statement and needs two library functions, fields and lengths (data: `research/investigations/places-and-progress/SECOND-CASE.md`).

### decision second-whole-program-proof-has-four-parts
Statements join the second program's four parts, the case and interfaces, acceptance, the rows' run and, after a separate array layout repair, ownership of the lowered transcription.
- rejected: an agent proposed proving ownership on the construct table's code; the architect rejected it for the owner, because that code realizes no program yet and ownership would wait for its repair (data: `research/investigations/places-and-progress/SECOND-CASE.md`).
- rejected: an agent proposed one item doing all four parts in order; the architect rejected it for the owner, because the statements and interfaces would reach main only with every proof, delaying the work that uses them.
- rejected: an agent proposed unifying the array layouts in the item introducing the statements; the architect rejected it for the owner, because the changes would overlap proofs in progress and delay both interfaces.

### decision first-concurrent-case-proofs-share-statements
The Lean proof for `bound_context_block_end.wf` has thirteen parts and a composition that joins their results with coverage and the guarded division judgment.
- rejected: an agent proposed one proof of the walk, safety and progress, with the frame lemma separate; the architect rejected it for the owner, because the two uses of the walk would be written in sequence and reviewed together.
- rejected: an agent proposed proving all four together; the architect rejected it for the owner, because even the independent lemmas would wait for the proofs of acceptance and the two schedules.
- rejected: an agent proposed proving the division variants' machine behavior with the facts; the architect rejected it for the owner, because both variants could use the walk before the statement about facts was settled.
- rejected: an agent proposed separating only the symbolic rules from the proof of the facts; the architect rejected it for the owner, because the arrival and cover lemmas could be proved independently.
- rejected: an agent proposed proving arrivals, cover, symbolic rules and the instance together; the architect rejected it for the owner, because the proof would take longest and all four would need one large review.
- rejected: an agent proposed separating the walk with coverage along with the variants' syntax and operand proofs; the architect rejected it for the owner, because the interface to the walk still depended on whether the kernel could check it within budget.
- rejected: an agent proposed keeping the syntax and operand proofs with the walk and its uses; the architect rejected it for the owner, because the read through a reference could hold up the walk and the two proofs could proceed independently.
- rejected: an agent proposed proving machine comparison with the closure; the architect rejected it for the owner, because both proofs could proceed independently and one review of both would be the largest.

### decision first-concurrent-case-covers-every-ready-strand
The first concurrent case reads symbolic code from the source and states coverage for every ready strand at every machine of every execution, with coverage of arrivals as a consequence.
- replaced: `FirstCaseFactsWith`, requiring `Describes` for a given symbolic code, was on main; the overseer changed it for the owner, because one strand's symbolic steps alone do not account for another's writes to the store (data: `research/investigations/places-and-progress/FIRST-CASE-PROOF.md`).
- rejected: an agent proposed extending symbolic execution with steps by other strands and using the general statement for the case; the overseer rejected it for the owner, because this would change the shared statements of part L8 and require its unfinished proofs.

### decision lean-facts-closure-keeps-arrivals-with-the-machine
The Lean facts closure groups machines with their step counts, arrival records and witnesses, then checks each normalized machine and every outgoing edge.
- rejected: an agent proposed splitting the checks by initial scheduling choices; the architect rejected it for the owner, because this keeps the cost of checking repeated states and would require larger build budgets (data: `research/investigations/places-and-progress/FIRST-CASE-PROOF.md`).

### decision first-concurrent-case-uses-the-merge-build-for-limits
The first case's two facts closures require a passing fast proof check, at most 4 GiB per proof process and a formal merge build within its time budget and memory limit.
- rejected: an agent proposed delaying composition over fast build time and summed memory growth; the architect rejected it for the owner, because the baseline was over budget and both runs fit in memory (data: `research/investigations/places-and-progress/FIRST-CASE-PROOF.md`).

### decision first-overlap-case-is-a-program-of-two-calls
The Lean model's first case of automatic overlap is `par1-pos-two-calls-write-two-bindings`, two adjacent calls each writing a local binding through a reference.
- rejected: an agent proposed the corpus's PAR-1 case whose two calls write ranges of an array; the architect rejected it for the owner, because the model cannot yet form a range from a source, two library calls and a requirement would be stand-ins, and the work would wait for other parts.

### decision first-overlap-case-proof-has-five-parts
The first overlap case's proof has five parts: statements with derived sites, acceptance and permission, the walks, a member that never returns, and the general statements on the case.
- rejected: an agent proposed four parts, acceptance and permission together with the walks; the architect rejected it for the owner, because the mostly mechanical acceptance proof would wait for the walks and one review would check both.
- rejected: an agent proposed one item doing the five parts in order; the architect rejected it for the owner, because it is the slowest way and the shared statements would reach main only with every proof.

### decision first-overlap-case-speaks-of-its-call-site
The first overlap case's statements speak of the choice at the site of its two calls; sites derived from a source hold only calls, so PAR-1's overlaps of its `let` statements are outside them.
- rejected: an agent proposed making the second `let` read the first binding, so that the compiler permits only the pair of calls; the architect rejected it for the owner, because the probes' results would no longer hold and the work would wait for another round of CI.
- rejected: an agent proposed first letting a declaration or an assignment be a member of a site; the architect rejected it for the owner, because it is a new mechanism of unknown size that the two trees' proofs might follow, and the case and its later parts would wait for it.

### decision first-overlap-case-general-statements-have-three-parts
The check of the two trees' general statements on the first overlap case has three parts: deciders and tables, per-machine premises, and premises over every point.
- rejected: an agent proposed one item doing the three parts in order; the architect rejected it for the owner, because the table for the re-cut would wait for over a thousand lines of proof, one review would check all three, and a blocked part would hold the others.
- rejected: an agent proposed only the deciders and the tables, with the premises left to native runs; the architect rejected it for the owner, because the forms only approximate their propositions, so the premises would not be shown satisfiable, and proving them would need another item.

### decision draft-lines-before-a-rule-form-a-lead-block
The draft's coverage list counts the lines under a heading before its first rule as a block of its own, except a chapter's or an appendix's opening ownership sentence.
- rejected: an agent proposed cutting only appendix B's row of the type property table into a block of its own by its heading; the owner rejected it, because chapter 12's normative paragraph would stay in no block, and the next sentence written outside a rule would again go unseen.
- rejected: an agent proposed moving those sentences into the neighbouring rules, appendix B's row into PRE-2 and chapter 12's paragraph into PAR-1; the owner rejected it, because it edits two chapters that other works own, and the moved sentences would not belong to those rules' judgments.

### decision machine-records-what-ownership-reads
The draft's machine carries each release's type walk, holds a range reference as its base place and its element places in order, and records reference bindings and scope ends in its trace.
- rejected: an agent proposed leaving the machine unchanged and stating part L4's theorems over a record kept beside it; the owner rejected it, because the machine would still release in the wrong order and hold no range reference, and reference validity could not be computed from its runs.

### decision lean-map-entries-have-stable-sparse-places
Each byte sequence has a stable place in the Lean machine's sparse map, read as `None` without a write until set, so growth keeps references and nested maps use ordinary release.
- rejected: an agent proposed a separate layer translating logical places to dense slots; the architect rejected it for the owner, because lookup, growth, reference transfer and release would each require a proof that the two layers agree.

### decision lean-references-carry-their-selecting-key-sets
Lean references carry their targets and selecting key sets through aliases, projections and calls, so a write to a selecting set invalidates even an empty or unchanged selection.
- rejected: an agent proposed tracking dependencies in a separate table; the architect rejected it for the owner, because every transfer, rebinding and scope exit would need to update the table and preserve its agreement with the references.

### decision update-target-is-marked-on-the-access
The machine marks an in-place update's take and records the old value, realization matches its place and value to the destination and first argument, and reference validity treats the take as a write.
- rejected: an agent proposed a separate execution event for the take and its destination; the architect rejected it for the owner, because every proof by cases on events would gain a branch and the common logic of a consumption would need reorganizing.

### decision l4-calls-protect-the-update-destination
L4's shared call checks compare a copied target with each substituted write and match the first read, value and destination, with separation required from entry through the wait.
- rejected: an agent proposed taking separation and agreement on the selected place as premises of the waiting proofs alone; the architect rejected it for the owner, because shared checks would still admit both counterexamples and joining the proofs could require redoing the call proof.

### decision l4-only-tail-call-nodes-leave-prepared-references
L4's node form lets only scope exits follow a self-tail call, and realization checks after each step of a node making none, and while waiting, that the frame holds no prepared reference.
- replaced: the check at suspension alone, the node's shape after a self-tail call only a release premise, was on main; the architect changed it for the owner, because `RowEntriesTyped` is false after a write that follows a self-tail call's preparation, in its node or a node between.
- rejected: an agent proposed only a premise of `RowEntriesTyped` that each self-tail call is followed by its transfer; the architect rejected it for the owner, because it would pass through `RowEventsAgree` to the statements reading it, and an induction over runs by step kind is still needed.
- rejected: an agent proposed moving the whole of `tailCallsTransfer` into the shared program form, with no check of the references a step leaves; the architect rejected it for the owner, because it still needs that induction over runs, and the release block's reading of the rule would change.
- rejected: an agent proposed requiring the full transfer order in all run proofs; the architect rejected it for the owner, because other proofs would change and the waiting proofs would still need to locate the prepared references in the transferring frame.
- rejected: an agent proposed protecting each prepared reference across intervening calls; the architect rejected it for the owner, because protecting targets and range bases at each change of writes would serve calls outside the specified handoff order.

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

### decision l4-attempts-are-compared-in-a-premise-of-their-own
Beside `RealizesProgram`, `RowsAttemptTheirNode` says that each access a row attempts, completed or stuck, is its node's next, and never that the access is defined.
- rejected: an agent proposed the comparison of stuck rows alone; the architect rejected it for the owner, because one too strict for correct code would show only in the construct table's proof, and later proofs would treat completed and stuck rows apart.
- rejected: an agent proposed putting the comparison into the realization relation; the architect rejected it for the owner, because every theorem and instance using the relation would be rechecked and parallel proofs changed, most of which do not need it.

### decision l4-ownership-stops-are-proved-by-group
Five statements that compose exclude chapter 7's stuck reasons; the rows' one follows from four statements proved in parallel after its premise, partial row and composition.
- rejected: an agent proposed proving every group in one item; the architect rejected it for the owner, because the three groups could only be proved one after another, and the new premises would reach main last, so that other work built on the old ones would be redone.
- replaced: the rows group as one item was on main; the architect changed it for the owner, because the corrected premise reaches main first and four proofs proceed and are reviewed at once, though the theorem waits for all four and four more items need planning and review.

### decision l4-frame-invariant-says-only-live-bindings-own
Part L4's frame invariant says a frame holds a value whose release does work only in a live own-mode binding, an argument temporary or a place owed a release, and none where a control writes later.
- rejected: an agent proposed an invariant of the release block's own, proved for each kind of step, leaving the shared invariant unchanged; the owner rejected it, because that block would redo the three frame blocks' case proofs for one fact, a second similar structure to maintain.

### decision l4-invariant-types-what-references-select
L4's frame invariant holds, beside `heldFits`, that a place a reference selects has the type its root's binding or statement gives, read through no primitive or handle, or is rooted at a constant.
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

### decision l4-structural-writes-lie-under-structural-entries
Part L4's premise `rowsCover` asks that a written path of a non-primitive declared type lie, wherever it resolves, under a `writes` entry of a non-primitive type.
- rejected: an agent proposed checking only the layout of a call's written paths and proving that a reference's targets have its declared type; the architect rejected it for the owner, because that needs a new induction of unknown size, delaying every proof of the waiting frames.

### decision l4-program-form-closes-scopes-and-lands-results-on-empty-places
Part L4's program form says scopes agree where edges meet, results land on places owning nothing or primitive, a transfer, join, atomic begin or end stands alone, rows name only reference parameters.
- rejected: an agent proposed allowing other operations before a transfer in its node and checking the old parameter targets just before handoff; the architect rejected it for the owner, because this adds an intermediate store check and a preservation proof that the modeled transfers do not need.
- rejected: an agent proposed having the checker reject such graphs, extending the draft's rule that liveness agrees at a join; the owner rejected it, because it changes the specification and the checker while no real source program can write these graphs.
- rejected: an agent proposed moving the release statement's tail-call premise here in place of the transfer's clause; the architect rejected it for the owner, because it admits a function with no parameter releasing a value in its transfer's node, and the release block would move its premise.

### decision l4-releases-before-reusing-a-field-owner
Part L4's graph keeps a field move's owner free of whole writes until the row's releases finish, carrying a rebuilding assignment's result in a fresh binding to the next row.
- rejected: an agent proposed moving the remainder to a temporary in the same row; the architect rejected it for the owner, because field moves need extra accesses and handle checks must recognize partial values (data: `research/investigations/spec-redesign/LEAN-L4.md`).

### decision l4-self-transfers-record-reference-bindings
Part L4's self-tail call captures each reference argument and hands it to its parameter with ordinary writes that record both bindings, allowing claims at unrelated places.
- rejected: an agent proposed checking the trace for matching new bindings after each transfer; the architect rejected it for the owner, because ordinary writes already record them and a separate check would need its own proof relating the trace to writes and validity.

### decision l4-atomic-entry-excludes-live-state-references
L4 excludes an atomic begin while any frame of its strand holds a typed reference into state, and a begin or local state access when any reference parameter names state.
- rejected: an agent proposed tracking each handle's origin and state type through the run; the architect rejected it for the owner, because that must cover moves, aggregates and calls and still permits nested statements with matching declarations.
- rejected: an agent proposed checking only the frame that begins and giving the statement that waiting frames keep agreement its own premise; the architect rejected it for the owner, because that statement is false under the shared premises and every proof reading it would pass the premise on.

### decision l4-atomic-entry-requires-a-binding-record
Part L4 checks that every atomic begin records the binding of its state reference, even on reentry with the same target.
- rejected: an agent proposed forbidding claims at the atomic binding and deriving the record from the write; the architect rejected it for the owner, because the proof would also have to trace the write to its destination and show that it records a binding.

### decision l4-shared-state-evidence-is-a-realization-premise
L4 takes agreement with the creation at begin and state fit at guard evaluation and row exit as premises, allowing a consumed update destination only until its result arrives.
- rejected: an agent proposed proving preservation through creation, calls, moves, edits and handback before the binding proofs; the architect rejected it for the owner, because those proofs can proceed with explicit premises that each instance checks while the general derivation remains separate.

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
Where the graph relies on a primitive type to allow overwriting a pending destination, L4 checks that any value still present there at the end of the row fits that type.
- rejected: an agent proposed checking the shape of every intermediate write in the row; the architect rejected it for the owner, because every write would need type information and the machine records and their proofs would change more widely.

### decision l4-program-form-limits-referent-steps-at-bindings
L4's program form requires projections from a reference variable to start with a referent step and allows no other referent step in a path binding a reference.
- rejected: an agent proposed checking every resolved local target of a write to existing storage for ownership and liveness; the architect rejected it for the owner, because that adds a graph premise and misses malformed projections never used for writes.
- rejected: an agent proposed requiring the location witnessing frame agreement to have no referent step in its known path; the architect rejected it for the owner, because that changes the shared invariant and requires checking again which runs meet its premises.

### decision header-summary-naming-a-dead-local-invalidates
The draft's REF-1, and the Lean checker with it, hold a reference invalid at a loop header where its settled summary has a location rooted at a local binding not live there.
- rejected: an agent proposed binding a refused formation's reference to its intended place, marked invalid, with one variant question for a path and a cover; the architect rejected it for the owner, because passes still differ otherwise, so the header fact still needs the analysis proved monotone.
- rejected: an agent proposed building the header summary from the last pass's contributions only; the architect rejected it for the owner, because the summary would no longer only grow, the draft's argument that the analysis completes would be rewritten, and the analysis might not stop.

### decision l4-frame-invariant-holds-entry-targets-outside-and-range-slots-distinct
Part L4's frame invariant says what entry bindings and argument temporaries pass, and a passed range's base, lie outside the activation, and each range holds distinct slots (`heldWellFormed`).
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
L4's call typing checks measure arguments against the storage layout independently of `measuresKept` and leaves declarations of individual fields to source typing.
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

### decision lean-arrivals-are-read-in-one-pass-from-the-start
Part L8 reads arrivals in one pass from an execution's start, placing a parameter's referent where its reference pointed at the activation's entry, an atomic binding's state where it points.
- rejected: an agent proposed keeping `arrivalsOf` and placing referent roots by a second reading proved equal to it; the architect rejected it for the owner, because `arrivalsOf` would keep the shared state's wrong place, and the second reading and a walk's equality lemma cost hundreds of lines.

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
Part L4's second invariant, with step obligations of its own, maps each frame's target identities, anew at loop heads, and checks what argument temporaries hold, a range's base and key sets included.
- rejected: an agent proposed adding the fact and its map to the frame invariant's meaning; the owner rejected it, because the conclusions of the merged start, goto and creation blocks and of the scope exit, call and waiting frame blocks in progress would change, the calls' 6,000 lines included.
- rejected: an agent proposed a separate fact for the temporaries' types, by its own induction; the architect rejected it for the owner, because every kind of step is split again, a change of the machine's steps then changes both, and the last such induction took about 1,000 lines.

### decision l4-shared-targets-use-declared-storage-types
L4 keeps the machine's values and checks the same witness from declared roots at the selected place or range base and the storage bases along both the known path and the mapped suffix.
- rejected: an agent proposed tagging storage in the machine's values; the architect rejected it for the owner, because construction, reads, writes, equality, release and their proofs would all change, and a new payload selection would still need its variant checked.

### decision lean-model-leaves-references-to-descriptor-words-out
Part L4's model gives a storage's descriptor words no typed position, and its premise `measuresKept` takes no reference bound or passed at a measure.
- rejected: an agent proposed a frame invariant conjunct that a reference a frame may write through selects no descriptor word; the architect rejected it for the owner, because every block keeping the invariant, merged ones too, would prove it kept, some hundreds to a thousand lines more.
- rejected: an agent proposed a statement of its own, with an induction over every step, that no write lands on a descriptor word; the architect rejected it for the owner, because it repeats each block's proofs by kind of step, a form the owner refused for the release block.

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

### decision lean-state-monitor-totals-are-recorded
`lake exe runs` requires the state monitor's totals over the fragment's cases to equal a recorded list, and the arrivals it decides to equal the machine's.
- rejected: an agent proposed keeping only the arrival check and showing the totals once in the pull request; the architect rejected it for the owner, because a change in what the monitor decides would go unnoticed, though later changes must copy new totals into the list.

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

### decision safety-premises-are-listed-and-proved-in-separate-items
One Lean item lists what gives each premise of the safety composition and corrects the premise on overlapped members' ends; seven other parts prove the premises no chapter gives.
- rejected: an agent proposed doing every part in one item in stages; the architect rejected it for the owner, because the parts would queue, and other items would start from the wrong premise until all of it merged.
- rejected: an agent proposed two further items, one for ownership, calls, syntax and types and one for facts and concurrency; the architect rejected it for the owner, because unrelated parts would still queue within each and each review would be larger.

### decision a-sites-view-is-read-at-its-launch
The Lean model gives an overlap site's view by its place in the program, and reads it for an execution through the machine's record of where each site was launched.
- replaced: giving a view by the origin and how many sites it reached before was on main; the architect changed it for the owner, because calls, branches and loops decide which site a count names, so the premise was false of ordinary programs.
- rejected: an agent proposed the place in the program as the key throughout chapter 12; the architect rejected it for the owner, because nearly every merged statement and proof of the chapter would change, and other concurrency proofs would have to stop and wait.
- rejected: an agent proposed recording every step in place of every launch; the architect rejected it for the owner, because each statement about a machine after a step, here and in later proofs, would have to carry the record.

### decision chapter-twelve-premises-are-proved-in-five-items
One Lean item corrects and splits the premise that steps match their sites' views and proves the parts the code alone gives; four more prove covered accesses, own places, declared waits, and joins.
- rejected: an agent proposed proving every part in one item; the architect rejected it for the owner, because the correction would reach main late, after other items' proofs it waits for, while others went on proving from the wrong premise.

### decision l12-race-statements-take-that-no-step-names-a-copy
An execution's faithfulness in the Lean model includes that no step names a member's copy of a cell, and the race statements of part L12 rest on it.
- rejected: an agent proposed asking only that a site's listed cells are no copies; the architect rejected it for the owner, because it saves almost nothing of what is proved in the end.

### decision lean-warnings-fail-the-proof-check
The Lean build of the proof check fails on any warning, a module not rebuilt included, with no linter turned off.
- replaced: A proof check that passed beside warnings was on main; the architect changed it for the owner, because they had piled up to about 160 lines while a passing fast check printed no log.
