# Soundness proof

The machine-checked evidence that the specification's rules are sound: the Lean model of the rules, its proofs and the check that keeps them in step with the specification; how proof work is divided into items is in the research records, not here.

### decision soundness-is-proved-over-a-faithful-lean-model
The specification's soundness is evidenced by Lean 4 proofs over an executable model in `proof/` that formalizes the covered rules' own sentences, for the constructs modeled so far and for any host.
- rejected: an agent proposed proving an idealized core calculus in Rocq with Iris, in the manner of RustBelt; the owner rejected it, because the proof would hold of the calculus, while the defects found so far lived in rule details the calculus leaves out.
- rejected: an agent proposed a faithful model in Isabelle/HOL; the owner rejected it, because the model would run the conformance cases only through code generated in another language, and agents write Isabelle far less well than Lean.
- rejected: an agent proposed an executable model tested with no proof, as the end state; the owner rejected it, because testing finds counterexamples but cannot show there are none.

### decision soundness-proof-is-checked-in-the-same-work
`proof.yml` gates each change to the specification, its draft or the models: every covered rule line is marked or listed with its hash, and every theorem uses only Lean's three standard axioms.
- rejected: an agent proposed bringing the model and proofs up to date before each release; the owner rejected it, because a defect admitted by a changed rule would reach downstream pins before the proof saw it, and the catch-up is a separate cadence of its own.
- rejected: an agent proposed bringing the model and proofs up to date from time to time; the owner rejected it, because every formal model in the specification-representation study's precedents that was kept on its own cadence drifted and then froze.

### decision open-lean-statements-have-files-of-their-own
`lake exe theorems` derives which statements of the draft model are proved from the built library, and each open statement has a file of its own under `proof/Whitefoot/open/`.
- replaced: One table listing every statement as proved or open was on main; the architect changed it for the owner, because works that each proved their own statements conflicted on it at merge (data: `research/investigations/merge-conflicts/README.md`).
- rejected: an agent proposed keeping the table sorted by name with a blank line between entries; the architect rejected it for the owner, because progress would stay readable in the repository, but 5 of 60 replayed conflicts would remain (data: `research/investigations/merge-conflicts/README.md`).

### decision lean-models-and-fixtures-share-a-precompiled-library
The active model, draft model and fixtures share one precompiled Lean library and each have a root that lists every module.
- replaced: A separate Lake library for each model and for the fixtures was on main; the architect changed it for the owner, because even with direct imports, a draft definition edit rebuilt unrelated fixtures (data: `research/investigations/test-economy/lean-rebuilds.md`).

### decision the-host-layer-is-modeled-once
The model of `spec/next/` models the host call layer once; appendix B's host declarations and the outcomes and histories it permits are outside, a parameter of each theorem that depends on them.
- rejected: an agent proposed each host function's permitted outcomes as Lean predicates over an abstract host world; the architect rejected it for the owner, because thousands of lines restating POSIX and Windows behaviour would aid no safety theorem and need edits for every host function change.
- rejected: an agent proposed the host declarations hand-copied into Lean as instance data; the architect rejected it for the owner, because the copy duplicates the appendix's interface text, drift shows only through line hashes, and the grammar part reads the same text.

### decision syntax-attribution-is-outside-the-lean-model
The draft's Lean model leaves out which rule, place, expected terminals and first defect a lexical or grammar rejection reports, and compares such a case by the class of the judgment that fails.
- rejected: an agent proposed modeling the syntax-error attribution of the lexical and grammar chapters and comparing each rejecting case's cited rule and place; the owner rejected it, because it grows that part by a third and its proof must face it, while attribution changes no verdict or run.

### decision construct-rows-run-on-the-lean-machine
The construct table's rows run on the draft model's machine, with operation values, callee resolution, releases and field steps as parameters that later parts of the model give.
- rejected: an agent proposed describing each row as data alone (accesses, control, obligations) until the parts that give operation values and releases exist; the owner rejected it, because the rows would have no evidence from running, and the older parser's provisional rows would stay longer.

### decision lean-parts-read-unmodeled-chapters-through-an-interface
The Lean model's relation part reads the machine's values and places, and merged parts' definitions over them, directly, and the rest of other chapters through one interface their parts instantiate.
- rejected: an agent proposed writing the relation part only after the parts for types, ownership, the operation table and calls merge, on their definitions; the owner rejected it, because the relation part, and with it the switch that needs every part's model and statements, would wait behind them.

### decision lean-parts-read-one-record-view
Lean parts read a program through part L13's one record view, typed by chapter 6; the construct rows and chapter 12's views read the parse tree's `Source` until that view holds starts and atomics.
- rejected: an agent proposed adding starts and atomic statements to the record view before chapter 12's views read it; the architect rejected it for the owner, because the first concurrent program's statement, proof and probes would wait for that projection.
- rejected: an agent proposed a record view of chapter 6's own beside part L13's; the owner rejected it, because a declaration's fields, readonly marks and generic lists would be written twice and could disagree, the grammar part would project twice, and L13's typed data would stay hand-written.

### decision l4-first-concurrent-instance-is-a-hand-transcription
Part L4's first concurrent case of realization is `tests/programs/bound_context_block_end.wf` transcribed by hand into chapter 7's bodies and run through the fixtures' lowering.
- rejected: an agent proposed first making the construct table's code realize the relation and checking the case's own code; the architect rejected it for the owner, because the generalized relation would get its first concurrent case only once that gap, which concurrency does not cause, closes.

### decision l4-first-case-walk-is-checked-by-the-kernel-in-subtrees
Part L4's walk of the transcribed first case is checked by the kernel as its top to depth 16 and 102 subtree theorems joined by a generic lemma, so its instance theorem has no premise.
- rejected: an agent proposed checking the walk only by native evaluation and stating the theorem on the walk's truth; the architect rejected it for the owner, because the item's "proved" would not be reached and an item of its own would have to supply it.
- rejected: an agent proposed first proving the environment and race checks once to cut the cost per machine, then choosing again; the architect rejected it for the owner, because it takes one or two more rounds and new generic lemmas, its result is uncertain, and failing returns to the others.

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
The Lean facts closure groups machines with their step counts, arrival records and witnesses, then checks each normalized machine and every outgoing edge.
- rejected: an agent proposed splitting the checks by initial scheduling choices; the architect rejected it for the owner, because this keeps the cost of checking repeated states and would require larger build budgets (data: `research/investigations/places-and-progress/FIRST-CASE-PROOF.md`).

### decision first-concurrent-case-uses-the-merge-build-for-limits
The first case's two facts closures require a passing fast proof check, at most 4 GiB per proof process and a formal merge build within its time budget and memory limit.
- rejected: an agent proposed delaying composition over fast build time and summed memory growth; the architect rejected it for the owner, because the baseline was over budget and both runs fit in memory (data: `research/investigations/places-and-progress/FIRST-CASE-PROOF.md`).

### decision first-overlap-case-is-a-program-of-two-calls
The Lean model's first case of automatic overlap is `par1-pos-two-calls-write-two-bindings`, two adjacent calls each writing a local binding through a reference.
- rejected: an agent proposed the corpus's PAR-1 case whose two calls write ranges of an array; the architect rejected it for the owner, because the model cannot yet form a range from a source, two library calls and a requirement would be stand-ins, and the work would wait for other parts.

### decision first-overlap-case-speaks-of-its-call-site
The first overlap case's statements speak of the choice at the site of its two calls; sites derived from a source hold only calls, so PAR-1's overlaps of its `let` statements are outside them.
- rejected: an agent proposed making the second `let` read the first binding, so that the compiler permits only the pair of calls; the architect rejected it for the owner, because the probes' results would no longer hold and the work would wait for another round of CI.
- rejected: an agent proposed first letting a declaration or an assignment be a member of a site; the architect rejected it for the owner, because it is a new mechanism of unknown size that the two trees' proofs might follow, and the case and its later parts would wait for it.

### decision first-overlap-case-general-statements-have-three-parts
The check of the two trees' general statements on the first overlap case has three parts: deciders and tables, per-machine premises, and premises over every point.
- rejected: an agent proposed one item doing the three parts in order; the architect rejected it for the owner, because the table for the re-cut would wait for over a thousand lines of proof, one review would check all three, and a blocked part would hold the others.
- rejected: an agent proposed only the deciders and the tables, with the premises left to native runs; the architect rejected it for the owner, because the forms only approximate their propositions, so the premises would not be shown satisfiable, and proving them would need another item.

### decision lean-proofs-use-merged-results-as-they-are
A proof in the draft model may use a merged lemma or theorem as it is; only a statement not yet proved has to be taken as a premise.
- replaced: Reading another L12 statement only as a premise, a proved one included, was on main; the architect changed it for the owner, because a proved statement left as a premise has to be passed on by every user and by the final composition.
- replaced: Reading every other L9 statement only as a premise, merged or not, was on main; the owner changed it, because a proof written after those it reads have merged proves its statements outright, with no new shared statement and the least code.
- replaced: Reading another L3 statement only as a premise was on main; the architect changed it for the owner, because using merged lemmas avoids rewriting 500 to 600 lines of congruence proofs and proves a statement outright.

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

### decision lean-segments-keep-count-total-and-boundaries-apart
The Lean model's run of segments stores its segment count as `len`, its element total as `cap` and its boundaries after the slots; `all`, extents, shape, fit and release read the total.
- rejected: an agent proposed making a run of segments' `len` its element total and changing only the shared statement; the architect rejected it for the owner, because the model would disagree with the specification, where `len` counts segments, and facts about `s.len` would be read wrongly.

### decision lean-state-monitor-totals-are-recorded
`lake exe runs` requires the state monitor's numbers for each of the fragment's cases to equal that case's recorded line, and the arrivals it decides to equal the machine's.
- rejected: an agent proposed keeping only the arrival check and showing the totals once in the pull request; the architect rejected it for the owner, because a change in what the monitor decides would go unnoticed, though later changes must copy new totals into the list.
- replaced: one list of totals summed over the cases was on main; the architect changed it for the owner, because a record per case only makes the check stricter, while two works changing one summed number conflicted.

### decision prepared-lean-rows-prove-their-lookup
The Lean case runner proves each lookup equals direct row construction for the full source point and actual activation, using an equality stored with each prepared row.
- rejected: an agent proposed using a plain table with targeted checks and full case comparisons; the architect rejected it for the owner, because those checks cannot establish equality at points and activations the cases never reach.

### decision safety-statement-takes-the-source-reading-as-a-parameter
The Lean model states SAFE-1 to SAFE-3 over a `Reader` that holds only what acceptance and execution read of a source; what their proofs choose is a separate `Witness` that no statement names.
- rejected: an agent proposed one parameter for the reading and the proofs' data; the architect rejected it for the owner, because whoever checks the guarantees would check that data too, and changing it would change the three statements and the items that depend on them.
- rejected: an agent proposed taking the reading's faithfulness as a hypothesis; the architect rejected it for the owner, because a loose one makes the statements false of a bad reading, and a tight one hides what the construct table still owes, so it would look guaranteed.
- rejected: an agent proposed waiting for the concrete reading of any source; the architect rejected it for the owner, because about 20 dependent items would wait with it, and whether the chapters' premises fit together would show only then.

### decision lean-ownership-and-call-views-agree-by-a-condition
The Lean model keeps chapter 7's and chapter 9's descriptions of a program apart, and `ViewsAgree` says item by item that they describe the same program.
- rejected: an agent proposed one shared resolved body from which both views are computed; the architect rejected it for the owner, because it would change both chapters' proofs, fix now how source is read, and wait for unfinished work that dependent items would then wait for too.

### decision lean-warnings-fail-the-proof-check
The Lean build of the proof check fails on any warning, a module not rebuilt included, with no linter turned off.
- replaced: A proof check that passed beside warnings was on main; the architect changed it for the owner, because they had piled up to about 160 lines while a passing fast check printed no log.
