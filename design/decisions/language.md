# Language

The language the specification defines as a whole: safety, the cost of checking, one behavior, what the backend may be told, and the form of the specification itself.

### decision accepted-source-has-no-unchecked-escape
Every fact a source needs is machine-checked before acceptance and erased before lowering; a writer has no unsafe block, trusted theorem or runtime trap [SCOPE-2, EFF-4].
- rejected: an agent proposed a Rust-style `unsafe` policed by convention; the owner rejected it, because any escape a writer can reach becomes a failure edge in the generated code that no one can audit.
- rejected: an agent proposed admitting panics as a language feature; the owner rejected it, because any escape a writer can reach becomes a failure edge in the generated code that no one can audit.

### decision checking-work-never-grows-exponentially
Checking one module never takes work exponential in the program or its written proofs; checks and builds aim to be about as fast as Rust's and C++'s, and incremental builds must be fast.
- rejected: an agent proposed admitting exponential families and keeping them practical with timeouts or work budgets; the owner rejected it, because the target projects must stay practical to iterate on, and a checker that is sure to end is not usable for that alone.
- replaced: the same demand on compiling and checking a whole program was on main; the owner changed it, because a library's body change must not stop an unchanged user from compiling, incremental builds must be fast, and growth over levels in separate modules is an accepted cost.

### decision an-accepted-program-has-one-behavior
An accepted program has one observable behavior fixed by the language; no build mode, flag, optimization or backend changes what it does.
- rejected: an agent proposed build modes or switches that trade behavior for speed, such as debug and release builds that differ on integer overflow; the owner rejected it, because then the program that was checked is not the program that runs.
- replaced: licensing each optimization by its own rule, with no general sentence, in the draft, was on main; the owner changed it, because an optimization no rule lists would never have a ground in the text.
- rejected: an agent proposed dropping the separate licence to merge equal pure calls once a general sentence stands; the owner rejected it, because the condition for which calls may merge would be lost and each compiler writer would derive it anew.

### decision proved-facts-may-reach-the-backend
A discharged fact may reach the backend in any form, in an overlapped member only as the overlap judgment derives the member's obligations; it adds no runtime branch and changes no verdict [DIAG-2].
- replaced: A supply confined to disjointness and independence facts as attributes and metadata, never an assumption, was on main; the owner changed it, because correctness comes first and performance is pursued on top of it, and a proved fact is correct to state in any form the backend reads.
- replaced: supplying every discharged fact, in overlapped members too, was on main; the architect changed it for the owner, because a fact that rests on an earlier statement or on a loop's invariants may be false when the member arrives.

### decision the-specification-has-no-ground-ledger
The specification stands on its own, and the design tree, not an index or ledger in the specification, holds the reasons for its rules.
- replaced: A rule-to-ground ledger that the specification required [META-6] was on main; the owner changed it, because the specification and the design tree are the two records, and a third record that nothing reads only drifts.

### decision language-choices-are-made-on-merits
Whitefoot's language choices are made on their merits, never on migration cost, on corpus counts, on the effort a change takes or on how a model writes today.
- rejected: an agent proposed design driven by compatibility with existing designs; the owner rejected it, because before real projects adopt the language there are no users to migrate.
- rejected: an agent proposed design driven by how often the current tests and programs show something; the owner rejected it, because that corpus was written to exercise the compiler, not to represent real programs.
- rejected: an agent proposed design driven by how easily writers write today, as a writer trial measures it; the owner rejected it, because the language trades human writing convenience for performance and checked correctness on purpose.

### decision recoverable-failures-are-values
A recoverable failure is an ordinary `Result` or `Option` value, dispatched by `match` and forwarded by `propagate`; there is no exception, unwinding or panic [EFF-4].
- rejected: an agent proposed exceptions; the owner rejected it, because a second control mechanism would repeat what the values already say and add non-local control flow that the proofs would have to model.
- rejected: an agent proposed algebraic effect handlers that resume; the owner rejected it, because effect rows describe state and not control, and a second control mechanism would add non-local control flow that the proofs would have to model.

### decision the-worked-example-is-normative
The specification's worked example is normative, byte-exact canonical form.
- rejected: an agent proposed an informative illustration beside the rules; the owner rejected it, because everything that appears in the specification is part of the specification.

### decision each-specification-fact-is-stated-once
The specification states each normative fact once, and every other mention cites it by rule id.
- rejected: an agent proposed local restatements and except-when carve-outs so that each rule reads on its own; the owner rejected it, because a restated fact or an exception clause is a second statement of one thing, and it can drift from the first.

### decision the-specification-fixes-what-a-repair-achieves
The specification fixes a rejection's rule, place and payload, which rejections carry a repair and what each repair must achieve, and leaves a repair's words to the compiler [DIAG-1].
- replaced: A repair sentence for each rule in the specification was on main; the owner changed it, because a fixed sentence cannot name the case or pick a proof route, and 22 of 42 reachable prescriptions differed from the printed repairs (data: `research/investigations/repair-wording/DESIGN.md`).
- rejected: an agent proposed prescribing each repair's content while leaving its words free; the owner rejected it, because content varies by position and case: the bare-affine repair has six printed forms where the specification has two (data: `research/investigations/repair-wording/DESIGN.md`).
- rejected: an agent proposed requiring only that a repaired construct is not rejected again by the same rule; the owner rejected it, because that catches one of the seventeen failed literal applications in the probes (data: `research/investigations/repair-wording/DESIGN.md`).
- rejected: an agent proposed requiring every repair alternative to succeed unconditionally; the owner rejected it, because no proof route for a goal over computed values can promise that, and without those routes only a guard is left, which changes what the program does.

### decision the-redesign-is-drafted-beside-the-active-specification
The redesigned specification is drafted in `spec/next/` beside the active one, with no authority until one merge makes it the active specification.
- rejected: an agent proposed drafting it on a long-lived integration branch; the owner rejected it, because main is tagged first and downstreams pin a release, so main can change in place.
- rejected: an agent proposed drafting it in a separate repository; the owner rejected it, because main is tagged first and downstreams pin a release, so main can change in place.
- rejected: an agent proposed revising the active specification on main in stages, each merging its specification, compiler, conformance and coverage changes together; the owner rejected it, because a new specification written whole is not bound by the old structure and comes out cleanest.

### decision each-rule-states-one-judgment
Each rule of chapters 3 to 5 of the redesigned specification states one judgment, and its one rejection line names one kind of location.
- rejected: an agent proposed keeping such a rule whole with its several rejections written as one rejection line; the owner rejected it, because a line that hides several judgments keeps the fixed rule form only in form, and a review cannot tell whether a rule has one rejection.

### decision each-rejecting-rule-states-its-stage
In the redesigned specification each rule that rejects states the stage that judges it, and the rejection chapter only names the stages and orders them.
- rejected: an agent proposed a table in the rejection chapter that maps each stage to the rules it judges; the owner rejected it, because the chapter would cite rules other chapters have not written and may renumber, and each renumbering or split would have to revisit the table or let it drift.

### decision one-node-rejections-cite-the-first-defined-rule
In the redesigned specification rejections at one node cite the established rule that the new document defines first, so its chapter order decides the citation.
- rejected: an agent proposed a separate precedence list that keeps the active specification's citations; the owner rejected it, because a second order beside the chapter order must follow every added or moved rule and drifts, and it states one fact twice.

### decision relation-subscripts-are-rejected-at-rel-6
In the redesigned specification a contract's or invariant's subscript whose bound is not derived is rejected at REL-6, naming the clause; one the body evaluates is rejected at OP-4.
- rejected: an agent proposed citing OP-4 for every subscript out of bounds wherever it is written; the overseer rejected it for the owner, because the draft's REL-6 would have to change, and one failed contract would cite either of two rules by the part that fails.

### decision a-rule-lists-its-rejection-conditions
In the redesigned specification a rule whose one judgment fails on several conditions lists them with their sites and fields, and its one Rejection line names the failed condition's site.
- rejected: an agent proposed splitting each such rule into one rule per condition; the owner rejected it, because it multiplies rule ids and scatters one ordered table of conditions over several rules, so that no rule states their order.

### decision the-first-refused-part-is-reported
In the draft `spec/next/`, a type refused at a place is reported at itself where its own cell refuses, and otherwise at its first refused part, depth first in declared field order.
- rejected: an agent proposed reporting the first refused type argument in written order; the overseer rejected it for the owner, because a field that holds no type parameter would need a further rule, and the checker would change.
