# Research and design evidence

This directory holds investigations and experiments that expose language or
compiler needs and test possible solutions. Treat agent authorship as a
changed design condition: identify what a candidate restriction or capability
should buy, compare plausible alternatives, and retain the observed limits. An
investigation exists to decide something. A record that several works write
gets one file for each work's part, so that concurrent works do not edit the
same lines. Attribute a performance loss with a
same-source comparison before and after the change and a falsifier; profile
proof cost by formation, automatic derivation, certificate checking and fact
propagation before attributing it to `use`. An agent writer trial keeps four
observations apart: whether the program and its proofs can be expressed;
whether the tested agent writes them with the supplied interfaces, context,
tools and repair help; whether separately written parts meet independent
expectations when composed; and whether the result meets its runtime cost
goal, and why. Model identity and assistance are experimental conditions, not
ceilings on the language.

The active [specification](../spec/kernel-spec.md)
defines the language, the [design trees](../design/) record why the language
and the compiler are the way they are, and [AGENTS.md](../AGENTS.md) defines
the work-branch and merge boundary.

- `investigations/`: a selected question's design, measurements, and rejected
  alternatives. Keep useful evidence here after implementation; an ended task
  does not require relocating it.
- `experiments/`: reproducible measurements and their inputs, comparisons,
  limitations, and maintained harnesses.
- `notes/` and existing documents at this directory's root: bounded design
  questions and supporting analysis.
- [Design trees](../design/): what was settled, why, and which alternatives
  were refused. The owner-wide agent instructions own how decisions reach
  the tree and the owner's rulings on them.
- [Archive promotion audit](archive-promotion-audit.md): a non-authoritative
  map from historical findings to useful successors and remaining questions.
- [Decision workflow investigation](investigations/decision-workflow/DESIGN.md):
  external practices, the constitutional reassessment and index migration,
  and the evidence still needed to assess the selected workflow.
- [Forms the draft's rules cannot judge yet](investigations/draft-form-coverage/README.md):
  contract and constant forms that stop at the active checker under the draft's rules.
- [Merge conflicts between concurrent works](investigations/merge-conflicts/README.md):
  which files conflict when main is merged into a work, and which layouts avoid it.
- [Places and progress](investigations/places-and-progress/DESIGN.md)
  [plans a Lean proof from one concurrent program to reusable rules](investigations/places-and-progress/PROOF.md)
  and [predicts that program's behaviour from the draft alone](investigations/places-and-progress/PREDICTION.md).
  It compares alternative bindings and execution models against current
  Whitefoot programs and Firn's needs.
- [Prior compute-runtime bundle](investigations/compute-runtime/PRIOR-BUNDLE.md):
  the two-runtime comparison behind the 2026-09-09 current-stack selection, the
  grain panel and recursion-frontier evidence, and what the compute scoreboard
  replaced.
- [Compute expression and cost](investigations/compute-model/DESIGN.md):
  blocked and irregular algorithm consumers, independent correctness criteria,
  and the runtime costs that test the compute model after range loans.
- [Fixed-resource execution](investigations/fixed-resource-execution/README.md#deferred-work-and-resumption):
  deferred research into no-heap computations with proved completion and
  storage bounds; retained stack/rank/cleanup evidence, proposals and a
  resumption checkpoint reached from the single TODO topic.
- [Implicit generic expansion](investigations/generic-expansion/README.md):
  how per-origin and pooled limits compare on repeated calls, recursive
  resets, containers and pinned downstream programs, and [a limit that grows with
  the written code](investigations/generic-expansion/LIMIT.md), the one
  chosen for each module's own check and proved in Lean.
- [Containers over x1](investigations/containers-and-resources/X1-LIBRARY.md):
  complete container operations and representation costs over merged PR #70,
  the restored source-library home, and the next implementation trials.
- [Source certificate checking cost](investigations/proof-certificate-architecture/CHECKING-COST.md):
  separate written-proof length from entering-context size and attribute the
  large `proof_use` cost without changing its accepted rules.
- [Result proof transport](investigations/result-proof-transport/DESIGN.md):
  compare verified result facts across direct matches, named outcomes and
  propagation, including capture, invalidation and composition boundaries.
- [Origin transport](investigations/origin-transport/DESIGN.md): the proposed
  finite goal disposition over live ordinary-let definitions, including
  invalidation, joins, contract expansion and retained derivation evidence.
- [Range field terms](investigations/range-field-terms/DESIGN.md): range
  terms that read a struct field, `Box` content or an enum payload below an
  element, with copy provenance, for Snowghost's stored left inverse.
- [Range facts for ordinary obligations](investigations/ordinary-range-obligations/DESIGN.md):
  how a bounds, overflow or invariant obligation uses a range fact, comparing
  deferral to the range judgment with range facts inside ordinary entailment.
- [Window references across calls](investigations/window-call-references/DESIGN.md):
  current prefix and named-removal invalidation, the post-call range-bound
  repair, and a proposed surviving-slot rule for direct removals.
- [Range type invariants](investigations/range-type-invariants/DESIGN.md):
  a struct's range fact over its own stores, kept by its module's writers and
  assumed by every function that receives the struct.
- [Bounded trials](investigations/bounded-case-trials/README.md): what DER-1's
  case split costs, how many nested levels of trials existing programs need,
  and where the new checker's slow cases spend their time.
- [Checks that grew too fast](investigations/checking-growth/README.md): which
  of eleven reported places, and one more, still multiply with each branch,
  level or loop, what multiplied there, and which are left to the switch.
- [Carried invariants](investigations/carried-invariants/README.md):
  how much work a boundary creates through distinct owned paths to the
  same declaration, and which limits preserve the required combinations.
- [Writer-lost facts](investigations/writer-lost-facts/DESIGN.md): facts
  agent writers established and the checker dropped (loop exit, conjunction,
  value `if`, `Option`, chained certificates), each classified against v0.77
  with its proposed rule change and the URL parser's clamp census.
- [Facts about places a write does not name](investigations/kept-place-facts/README.md):
  which facts a write through a slice, a payload, two conditions or a reference
  of unknown depth takes away, in the compiler and by the specification (#2445).
- [Loop relations at joins](investigations/join-relations/DESIGN.md): the
  Q137 design for transporting written header relations over current input
  images, canonical merge boundaries, per-input induction, the independent
  scheduling model, counted next-slot identities and the proposed
  specification and checker changes.
- [Aggregate postconditions](investigations/aggregate-postconditions/DESIGN.md):
  integer fields of struct results and routed Ok payloads as relation data,
  the placement transport they need, and the separate lockstep-join limit.
- [Value equality](investigations/value-equality/DESIGN.md): `==` on
  structs, enums and Arrays with one definition for code and proofs, the
  equality types, floats, `eeq` retirement, the `Eq` bound and the proof
  decomposition, against other languages' rules.
- [Indexed reductions](investigations/indexed-reductions/DESIGN.md): PAR-2
  permission for histogram-like loops whose iterations combine into shared
  indexed cells, the lowering choices and the criterion recorded before
  implementation.
- [Window growth under parallel workers](investigations/grow-allocator-contention/DESIGN.md):
  why `realloc` growth serialized Snowghost's four workers on glibc's arena
  lock, the copy-below-a-size proposal and its rejection criteria.
- [Readable diagnostics](investigations/readable-diagnostics/DESIGN.md): the
  labeled record every compiler stop prints, its text and JSON renderings,
  and the rejected rendering paths.
- [Incremental L0 closure](investigations/proof-certificate-architecture/INCREMENTAL-CLOSURE.md):
  keep fact states' closed cores and insert fresh edges instead of recomputing
  the cubic closure, relaxing only which equal-bound L0 derivation is retained.
- [Automatic operation facts](investigations/automatic-operation-facts/DESIGN.md):
  the inventory of operation-derived facts, corpus and idiom-sweep evidence,
  and the operation table that replaced the idiom menu of [ENT-3], with its
  measured checking cost.
- [Modular compilation](investigations/modular-compilation/DESIGN.md):
  modules for large projects and for an architect agent that owns module
  interfaces while implementer agents write bodies in parallel. Self-contained
  `module.wfm` interfaces sit beside their implementation files, with a fixed
  `pkg::` root qualifier, file-local name aliases, one root file for ordered
  module dependencies, module verdicts that depend only on interfaces,
  persistent proof dependencies, and incremental cross-module optimization
  through object generation, with ordinary final linking. Its
  [source boundary rules](investigations/modular-compilation/LANGUAGE.md)
  select one visibility rule for code and annotations, module-relative
  `readonly`, result-projection contracts and complete formation rules; the
  active specification v0.70 now carries the module grammar and most of those
  rules. A [complete source demo](investigations/modular-compilation/demo/README.md)
  follows a queue through shared libraries, a no-heap entry and a heap-using
  tool.
- [Echo-server scaling with core count](investigations/echo-scaling/DESIGN.md):
  whether a Whitefoot echo server, one context per connection, gets at least
  1.6 times faster each time its cores double from 1 to 8 on Linux, against an
  io_uring and an epoll server in C, with the criteria fixed before measuring.
- [Concurrent hash index](investigations/concurrent-map/DESIGN.md): a
  keyed concurrent index in the trusted runtime under atomic statements on one
  key, its standalone measurement against other languages' concurrent maps,
  and the criteria fixed before measuring.
- [Model checking the runtime's protocols](investigations/runtime-model-checking/README.md):
  the concurrent map and the shared objects' hand-off checked from their C
  source over every execution of small clients, what that leaves open, and
  which protocols to check next.
- [Enumerating and clearing a concurrent hash map](investigations/map-enumeration/DESIGN.md):
  a scan in steps from a cursor in a position order every map shares, its
  exactly-once guarantee across moves and other contexts' writes, a clear
  whose entries are released after the hold, copying a key set's key out,
  and the review that preceded the implementation.
- [Shared state locked by parts](investigations/shared-state/DESIGN.md): one
  sharing primitive whose atomic statement owns the whole state at one point,
  a keyed table as a field whose entries are named in the statement's header,
  locking by parts as an implementation liberty with its order, taking and
  release, and the forms it replaced.
- [Atomic targets as one form](investigations/atomic-targets/DESIGN.md): the
  target forms of the atomic statement designed together, present and
  pending (entries, key sets, shards, the atomic value, a target held only
  when a condition holds, a guard wait with a deadline), with three ways to
  place the condition, Firn's programs under each, other languages' designs
  and failures, and the recommendation of a per-target condition in the
  header.
- [Meta commit](investigations/meta-commit/README.md): whether two atomic
  statements on different keys of a shared map compute at the same time and
  meet only when each takes the next sequence number from a shared Meta object
  at its end, with the control that holds Meta through the computation and the
  duration criterion that compares the two runs in the same test.
- [Repair wording](investigations/repair-wording/DESIGN.md): every repair the
  specification prescribes against the compiler's printed text, refuted and
  unproved probes of each, and whether the words belong to the specification
  or the compiler.
- [Layout friction](investigations/layout-friction/DESIGN.md): four costs the
  writers of Snowghost's layout stage met (length guards, from facts coarse
  rows kill and from positions stored in other windows; module names closed
  to every local; allocation clamps; parameters only a contract reads), each
  with its witness, rule, census of the layout code and directions.
- [Proof-only data](investigations/proof-only-data/DESIGN.md): what removing
  data only proofs read would take, what the optimizer removes today in the
  scatter, cascade and Snowghost witnesses, a `proof` declaration rule
  compared with five alternatives and refused, what a compiler pass would
  need instead, and a timing of Snowghost's style stage without the data.
- [Cold compile speed](investigations/compile-speed/DESIGN.md): where a
  fresh-cache check of Snowghost's largest entries spends its time, the
  concurrent module verdicts, closure seeds and implicit-only snapshots that
  removed most of it with unchanged verdicts and LLVM, and the costs that
  remain.
- [Checks whose cost follows the change](investigations/checks-follow-the-change/DESIGN.md):
  a design with no code yet, for after the redesigned specification and its
  checker land: tests as kept calls that run from the start with a cache and
  stop where an output is unchanged, the store, the interpreter of the
  checked program, the merge rule, the batch class, the rules for the shape
  of a project, the order up to a compiler written in Whitefoot, the six
  numbers measured first, and three principles proposed to the owner.
- [Wide-match checking cost](investigations/check-time/DESIGN.md): the Q140
  attribution, Q155 comparison of join reduction, affine-index reuse and
  backward proof queries, the lazy-index differentials, historical M5 reuse results, and the
  manual base/twin/head timing panel run on the i9-14900K CI runner in December
  2026. Nothing is timed on that machine now, and a reading taken on it is not
  compared directly with a reading from the NUC.
- [SHARE-1 object judgments judged again](investigations/object-judgment-repeats/README.md):
  how often the shared-state and frozen-content judgments ran in Firn's
  rebuild after a one-line change, and the processor seconds and output of
  keeping each accepted instance once its types are complete.
- [Proof receipts for every function](investigations/proof-receipt-coverage/README.md):
  why Firn's rebuild after a one-line change analyzed hundreds of functions
  afresh, the key spelling and permission evidence that let every analysis
  be taken from its receipt, the cause of keys that missed under another
  path, and one run's reference figures for phase B, output and receipt size.
- [Machine-checked soundness of the specification](investigations/spec-proof/DESIGN.md):
  the rule-level defects that motivate a proof, which rules carry each safety
  claim, three proof assistants and five modeling approaches compared, the
  same-work check that keeps a Lean model in step with the specification, the
  first phase's fragment, theorem and cost.
- [Specification version churn](investigations/spec-version-churn/README.md):
  why open amendments of the specification renumbered, re-archived and
  repaired the change log each time another merged (112 of 307 merges of main
  over 62 amendments), the alternatives compared, and what would reject the
  version derived from the log.
- [Data placement and the regression comparison](investigations/data-placement/README.md):
  why `stencil` runs 26 to 43 percent slower on Zen 3 and Zen 4 hosts when
  its two grids lie 128 MiB less 4 KiB apart, how a program's startup order
  decides how often that happens, which moves of data alone show it, and the
  control `compute-regression` ran until the measurement replaced it, with its confirmation on 20 hosted jobs.
- [Chunk building in the stable scatter](investigations/scatter-chunk-building/DESIGN.md):
  which whole-block clears and copies the scatter's optimized code still
  holds, the lowerings that would remove them and the criteria fixed before
  measuring; on 2026-11-26 none resolved a gain at eight workers, where the
  `--par` call took about four times the sequential build's.
- [The IR's analysis phase](investigations/ir-analysis-phase/DESIGN.md):
  whether the analysis phase's validator passes on the corpus and the three
  downstream programs, the run that shows it can fail there, and the time
  building and validating the form add to a downstream check, against a
  criterion fixed before timing.
- [Function parameters and three rare forms in the new checker](investigations/formal-contracts/README.md):
  which functions it decides once it reads a parameter's contract, and what
  long equalities need.
- [One relation formation for the five sites](investigations/relation-formation/README.md):
  the shared formation of the draft's REL-1 compared with the active checker's over the
  conformance corpus, the relations each refuses, the three compiler limits,
  and notes for chapter 10 on the shapes the shared formation takes.
- [One derivation for every obligation](investigations/derivation-ceiling/DESIGN.md):
  today's range derivation posed at every obligation record, what it fails
  to prove and why, the owner's join rule for the redesign measured on the
  corpus, `apps/firn` and chains of joins against the study's predictions,
  and the build time against Redis.
- [The one derivation on values](investigations/one-derivation-on-values/README.md):
  the draft's derivation as the new checker's block on values, run beside the
  active checker over the corpus, the study's probes and chains of joins, and
  the T2 record's derivation problems.
- [Redundancy judged on values](investigations/redundancy-on-values/README.md):
  the draft's redundancy rules judged by the new checker's basis beside the
  active checker over the corpus, against the targets the redesign's works
  handed to the redundancy block.
- [The new checker's missing fact sources](investigations/new-checker-fact-sources/README.md):
  the cause and draft rule of each pending ledger line's missing fact, by a
  witness or the code, and ten reports against the active checker judged
  again under the draft's rules.
- [The join rule's revision and its cost on long chains](investigations/join-carry-cost/README.md):
  [STATE-4]'s four changes from #783, measured one at a time on five chains
  of joins, the derivation study's probes and new witnesses, and the corpus.
- [Shortcuts of the one derivation](investigations/derivation-shortcuts/README.md):
  what the difference closure, AUTO and MSR-4 are once facts are about
  values, whether the one derivation proves what each proves, where the
  derivation's time goes per obligation over the corpus and `tests/programs`
  with stand-in facts, and what cheaper procedures prove of the same
  problems.
- [How the new checker names the lengths the storage rows leave](investigations/storage-row-lengths/README.md):
  the values one read forms after rounds of `append` and `split_off`, with
  each length a new value or the sum its row gives.
- [What the new checker does not prove downstream](investigations/downstream-gaps/README.md):
  each obligation and loop permission of Firn, Halo and Snowghost that only
  the active checker grants, with its cause, a minimal program and the form to
  write instead where the draft drops the old one.
- [Facts one iteration of a loop does not have](investigations/apart-iteration-facts/README.md):
  the programs whose permitted loops raced or read out of bounds because a
  proof used what earlier iterations establish, the cause, and the downstream
  ledgers before and after.
- [Overlapped members judged alone](investigations/overlap-judged-alone/README.md):
  every pair, run and loop of the corpus, Firn, Halo and Snowghost whose
  permission differs between the two checkers, with its cause, and the work of
  judging each member without what those before it establish.
- [How many cases, levels and paths the new checker meets](investigations/checker-case-counts/README.md):
  the case splits, the depth of case trials each proof needs, the sizes of the
  problems and the paths references hold, over the corpus, the downstream
  programs and the growth shapes, for the bounds of #1749 and #1750.

Open research questions and evidence links are in [ideas](../docs/ideas.md);
known compiler defects and implementation costs are on the
[status board](https://claude.ai/artifact/7tocXS3iUdthCLCQCMd3ip).
Dated results state what their recorded program, toolchain, and environment
established; they are not descriptions of current compiler capabilities.
Historical approval or phase language in evidence does not add current
workflow requirements.

Research runs only on explicit request. Neither daily CI nor the canonical
`make check` may compile, execute or import research tools, or depend on their
programs, fixtures or datasets. Useful regression observations are extracted,
with their necessary inputs and oracles, into the formal compiler, program,
conformance or performance test system. Research may reuse those maintained
fixtures; formal tests do not reach back into research. A useful experiment
does not become a permanent test suite merely because it runs.

Keep the remaining models, comparisons and measurements here for their stated
questions and dated evidence. No cleanup or modernization is required merely
to preserve that evidence. A deferred prototype that needs a retired compiler
states that limitation; active tools do not import archived code. Remove
superseded material when it no longer carries useful evidence.

Retained records use role placeholders such as `<repository-root>` and
`<scratch-root>` instead of personal filesystem paths. When a reproducibility
bundle hashes a redacted record, its digest describes the redacted bytes.
