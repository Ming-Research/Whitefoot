# Design tree change log (archived)

The change record of the design tree up to 2026-12-20, newest first, one entry
per change: a dated title, `Nodes:` naming every node changed and `Summary:`.
It is frozen and nothing is added: a change to the design tree is recorded by
its decisions in `design/decisions/` and by git history. `make design-ready`
fails while `design/log.md` exists. Older entries also record refused
amendments and a mechanism since retired, and carry an `Owner-approved:` line,
a field since retired.

## 2026-12-20 L4's state origins have a checked reading and a proof in four parts

Nodes: language/soundness-proof

Summary: For #1585 the architect chose option 1 of the question scope-of-the-state-origin-proof for the owner: this work merges an executable reading of `StateRootsHeld` over every interleaving of the hand-written graphs, with its controls, and a research record, and the proof is four further parts joined by their statements. The decision l4-state-origins-are-proved-in-four-parts records them and the rejected approach of proving the whole statement in one item, where one review would cover two to three and a half thousand lines and a rework at joins and backedges would reach every part written.

## 2026-12-20 L4's proof of the owed step starts with the end-of-life fact in an item of its own

Nodes: language/soundness-proof

Summary: For #1605 the architect chose option 1 of `pending-step-split` for the owner. The decision l4-pending-step-is-proved-in-two-parts is renamed l4-pending-step-is-proved-in-three-parts: the end of life before a state release is an item of its own, which proves that a queued release of an object's root names an object whose life has ended, and `OwedStepAgrees` follows in items of its own, with the lemma that a consumption keeps the frames agreed with #1586 and #1587. The one item for both is recorded as replaced.

## 2026-12-20 The one-child replay takes held objects' liveness as an open premise

Nodes: language/soundness-proof

Summary: For #1168 the architect chose option 1 of held-object-liveness for the owner. A child's release of the whole state of an object the statement around the site holds is paired with the starter's only where that object lives on both sides, which no replay premise relates, so the control statement takes the open statement SoloHeldObjectsLive, proved by #1629, that a member run alone from its actual launch keeps live each object its reach holds. The decision replay-takes-held-objects-live-as-an-open-statement records the choice and the two rejected approaches.

## 2026-12-20 The one-child replay compares release queues through the copy's target

Nodes: language/soundness-proof

Summary: For #1168 the architect chose option 1 of queue-correction for the owner. A member that releases a place under an accumulated cell owes the release of its copy taken and of the cell on its starter's stack, so the replay's position maps each release the child owes from its copy to the target before comparing the queues, and the cleanup statement pairs queue heads by the same map. The decision replay-queues-compare-through-the-copys-target records the choice and the rejected member premise and release-time redirection.

## 2026-12-20 One child's replay proof gains a part for the two runs' shared lemmas

Nodes: language/soundness-proof

Summary: For #1167 the architect split the access proof of one child's replay for the owner: the lemmas the access and cleanup proofs both read of the starter's run and the child's run come first, in a part of their own. The decision one-child-replay-proof-has-seven-parts is renamed one-child-replay-proof-has-eight-parts, lists the new part beside #1169's position correction, records the replaced single access item and the rejected three-part split of the accesses.

## 2026-12-20 L4 states the two occupancy obligations of the shape at a row's end in parts

Nodes: language/soundness-proof

Summary: In #1518 the architect chose option 1 for the owner in state-origins version 1 and split version 2. The state-origins choice is the decision l4-separates-entry-state-from-local-statements, which reached main with #1517 together with the begin restriction of l4-atomic-entry-excludes-live-state-references. Decision l4-block-d-is-proved-in-thirty-two-parts is renamed l4-block-d-is-proved-in-thirty-five-parts: part 6c2 has four parts, the correction and the two occupancy statements first, then the two occupancy proofs and the composition at once, with one item recorded as replaced.
## 2026-12-20 The one-child replay corrects its position before the cleanup proof

Nodes: language/soundness-proof

Summary: For #1169 the architect chose option 1 of `split` for the owner. The decision one-child-replay-proof-has-seven-parts, renamed from one-child-replay-proof-has-six-parts, adds a part: the correction of the replay position (the same walks for the child's objects, and no handle of one in an older object's root but the held state), which merges before #1614's cleanup proof. It records the rejected correction inside the cleanup part's own change.

## 2026-12-19 an empty waiting-frame spare leaves the heap count

Nodes: library/system-interface/memory-statistics

Summary: For #1535 the owner chose option 2 of `spare-chunk-counting`. The decision an-empty-frame-spare-leaves-the-heap-count records the exclusion of an idle grant and the reason to keep reusing it, and heap-in-use-counts-requests now says the pool's live blocks are counted by granted size.
## 2026-12-20 The gate before a merge selects its groups from the changed paths

Nodes: development/verification

Summary: For #852 the architect chose option 1 of which-runs-use-path-scope and option 1 of where-skipped-groups-run for the owner. Engine candidates and automatic pull request checks run the static group and the groups their changed paths need, against one review base that static and the verdict also use; author, main, weekly and release runs take every group. The decision a-green-hosted-gate-is-make-check records the scope and the rejected narrower and wider scopings. The decision main-is-checked-whole-each-week now has weekly.yml call the gate in full, and records the rejected daily gate run. The decisions branch-checks-share-one-merge-base, macos-joins-only-hand-started-gates, ready-event-reuses-a-manual-run and slowest-gate-groups-run-in-parts-on-linux follow the selection and the pinned base. The decision ready-event-reuses-a-manual-run also requires that a reused gate run held every job of a full gate, because a manual run on the branch can carry a `call` and select fewer groups.
## 2026-12-20 L3's argument expansion proof supplies raw exchange operand types

Nodes: language/soundness-proof

Summary: For #1418 the argument expansion proof derives the types of `swap` operands written as function arguments from the written callback paths and the module verdicts, so the scope proof no longer takes them as an open premise. The decision l3-scope-takes-raw-exchange-operand-types now says so and keeps its rejected alternative.

## 2026-12-19 The engine merges this repository's works in lots

Nodes: development/verification

Summary: The declared lot size is a maximum, so the engine can take a single ready work. The engine merges a lot only after the full check passes on its last commit. When a multi-work lot fails, the engine checks earlier commits to find the first failing work and can merge the passing works before it. The decision works-are-merged-in-lots-the-declaration-sizes records the grounds for batching. The decision main-pushes-reuse-verified-batch-checks records why Gate, I/O hosts and sanitizers verify the App's `wf-agents check` before reusing results on a push to main. The decision gate-runs-where-a-merge-is-decided refers to it for main pushes.
## 2026-12-19 L4 checks shared state at atomic boundaries before the two binding proofs

Nodes: language/soundness-proof

Summary: In #1516 the architect chose option 1 for the owner in state-evidence version 1 and split version 3. The decision l4-shared-state-evidence-is-a-realization-premise requires agreement with creation at begin and state fit at guard evaluation, row exit and handback. Each program instance checks these premises while their general derivation remains separate. The decision l4-block-d-is-proved-in-thirty-two-parts lets the last binding's selection and slot occupancy proofs proceed independently after the shared checks.

## 2026-12-16 L3 compares instance keys under the nominal argument order

Nodes: language/soundness-proof

Summary: For #1282 the architect chose option 1 of nominal-order for the owner. The decision lean-instance-identity-assumes-nominal-argument-order records the order premise and the rejected alternative of storing kind order in the key. The premise still permits comparison of both capacity forms.
## 2026-12-10 Code is generated from the rewrites of the analysis phase

Nodes: compiler/ir, development/measurements

Summary: The compiler emits the rewrites of each function's analysis phase. The decision the-ir-has-an-analysis-phase reflects the switch and debug-assertion-builds-compare-the-rewrites-with-lowering is retired with the comparator. The decision the-run-phase-is-rewritten-in-steps adds a final numbering pass and records why the architect rejected keeping unused ids and reordering slots in the backend. The new decision generation-builds-the-analysis-phase-again records the cost of passing the checker's form to generation. The decision compiler-build-is-measured-on-the-downstream-programs adds Snowghost's layout oracle and records why the architect rejected a one-off timing on hosted machines.
## 2026-12-19 L3's scope proof takes raw exchange operand types as a premise

Nodes: language/soundness-proof

Summary: In #1270 the architect chose for the owner to state the types of `swap` operands written as function arguments as an open shared statement, which the argument expansion proofs prove, so the scope proof can be delivered now (question raw-exchanges, decision l3-scope-takes-raw-exchange-operand-types). The decision records the alternative of proving the correspondence between written and expanded arguments in the scope work.

## 2026-12-15 L3 reads placement reports on the original unit and checks interface types before proving completion

Nodes: language/soundness-proof

Summary: In #1270 the architect chose to transfer the original program's TYPE-9 reports once in the module verdict proof so the scope proof can reuse them (question module-reports, decision l3-scope-uses-original-module-reports). An operation returned a free parameter and a prelude signature supplied an incomplete type. The architect chose to require valid interface types for the sufficient-fuel proof (question walk-domain, decision entry-walk-completion-uses-typed-interfaces). The decisions record the alternatives of duplicating the transfer and proving completion separately for malformed types.
## 2026-12-19 Part L4's part 4 is split in four, and only a self-tail call's node leaves prepared references

Nodes: language/soundness-proof

Summary: The architect chose for the owner in #921's questions split and tail-call-form. Decision l4-block-d-is-proved-in-thirty-parts is renamed l4-block-d-is-proved-in-thirty-two-parts: part 4 has four parts, ownership after a row among them, the corrections and the three fits first, then three proofs at once, with one item and two items recorded as replaced and rejected. Decision l4-waiting-callers-hold-no-prepared-references is renamed l4-only-tail-call-nodes-leave-prepared-references: the node's form lets only scope exits follow a self-tail call, and realization checks after every step whose node makes none, in place of the check at suspension alone; a premise of one statement and the whole transfer rule in the shared form are recorded as rejected.

## 2026-12-15 The second whole program exercises a subscript through a reference

Nodes: language/soundness-proof

Summary: The architect chose a counted array fill and sum for #1222. The real candidates stop before the model reaches the subscript. Decision second-whole-program-is-a-written-subscript-program records the choice. Decision second-whole-program-proof-has-four-parts records how the shared statements let acceptance and execution proceed independently of the ownership instance, which uses the first realization proof and the shared array layout.
## 2026-12-16 A spawned call delivers its guarantees at its implicit join

Nodes: language/parallelism, runtime/waiting-contexts

Summary: The owner chose the completed join for a bound result and no guarantees for a discarded one (spawn_facts in #1174). In join_text in #1178 the owner kept implicit waits, superseding the explicit join considered in #1189. Only executable code places the joins. Attached proofs follow them and a proof that reads an undelivered result fails at that read.

## 2026-12-15 A stage over its time budget is judged by the engine before a merge, and main is checked whole each week

Nodes: development/verification

Summary: GitHub's nightly schedule started 14 to 16 hours late, and five of the seven nightly workflow runs reviewed for the change failed solely on budget overruns. The decision overruns-fail-only-the-final-verdict is renamed overruns-are-judged-by-the-engine-before-a-merge. It replaces main-only enforcement of overruns with engine reporting before merge, retains failures for missing rows or unreadable tables, and removes the earlier rejection of report-only Linux overruns. The decision main-is-checked-whole-each-night is renamed main-is-checked-whole-each-week. The engine dispatches `weekly.yml` every 7 days to run I/O hosts and sanitizers on main, with Gate covered before each engine merge. Deleting the weekly run would remove the periodic full I/O host and sanitizer checks after engine merges. The decision io-hosts-and-sanitizers-check-what-a-change-touches names the weekly run. The final Gate decisions describe the ordinary run's use of its own matrix and the engine-requested run's additional requirement for a pair of timing CSVs per job in the merged artifact.

## 2026-12-15 L3 proves each const argument guarantee on its own inputs

Nodes: language/soundness-proof

Summary: The architect chose local premises for the owner in question coverage-domain. A new decision records which conclusions need complete expansion and which need lookup agreement. Requiring a complete program for every conclusion is recorded as rejected.

## 2026-12-15 Lean proves that written call targets belong to selected modules

Nodes: language/soundness-proof

Summary: The follow-up requested in the architect's answer to call-targets-selected replaces the temporary premise of instance finiteness. A bundle selects the standard library modules its records name in each role. The proof covers calls, function arguments, binding entries and the types of constants read by unit declarations. The rejected alternative concerned doing both pieces of work together.
## 2026-12-15 The first case's walk is checked by the kernel in subtrees

Nodes: language/soundness-proof

Summary: The kernel's check of the whole walk of the transcribed first case, 4765 machines with the realization test at each, ran out of a proof build's memory, with the analysis read from a table as well, so #1224 asked how to carry the cost (question kernel_walk_cost). The architect answered for the owner with option 1: the walk is checked as its top to depth 16 and 102 subtree theorems joined by a generic lemma, and the instance theorem has no premise. The new decision l4-first-case-walk-is-checked-by-the-kernel-in-subtrees records it, with native evidence under a conditional theorem and first cutting the cost per machine as rejected lines.

## 2026-12-15 L3's instance finiteness is proved in parts, over a judged standard library graph and selected call targets

Nodes: language/soundness-proof

Summary: The research for piece 13 of part L3 found that the Lean model selected standard library modules without forming that library's graph, and that a bundle's selection could leave out the standard library modules declaring the functions its calls, function arguments, binding entries and read constants' types name. Three new decisions record the owner's choices, each answered by the architect for the owner. The model forms the standard library's graph once a program selects any of its modules (question std-graph-fix); taking ordered standard library rows as a premise is refused as a rejected line. `InstancesFinite` takes `CallTargetsSelected` (question call-targets-selected); changing part L13's selection now is refused as a rejected line. Piece 13 states five parts and a join for later items (question instances-split); proving all of it in one item is refused as a rejected line.

## 2026-12-15 The first overlap case's check of the two trees' general statements has three parts

Nodes: language/soundness-proof

Summary: The check of part L12's two trees, #918 and #1031, on the first case of automatic overlap was found to need over a thousand lines of soundness lemmas and kernel walks for the premises at each machine, and a lemma over the row builders for the two premises over every point. A new decision records the owner's choice, answered by the architect: three parts, the deciders with the reach and premise tables first, then the per-machine premises, then the premises over every point. One item doing all three, and the deciders and tables alone with the premises left to native runs, are refused as rejected lines.

## 2026-12-15 The state monitor's totals over the fragment are recorded

Nodes: language/soundness-proof

Summary: The Lean runner's state monitor was made generic over the state setting and now runs the first concurrent case. A new decision records that `lake exe runs` keeps the monitor's totals over the fragment's cases as a list read off the unchanged monitor, beside the check that its decided arrivals equal the machine's; the approach of keeping only the arrival check is refused as a rejected line.

## 2026-12-08 The new checker's invariants run beside the active one

Nodes: compiler/checker/invariants

Summary: The new checker forms its loop header, local and type invariants beside the active checker. A new node records the owner's answer for them: an invariant's REL-6 rejection carries its payload and repair, unprinted until the switch and pinned by the compiler's tests, as the fact sources' rejections are, leaving them to the switch refused.
## 2026-12-08 A stage over its time budget fails the verdict only on main

Nodes: development/verification

Summary: The check before a merge went red on 9 of 82 full checks only because a stage ran 1.6% to 25% over its budget. The decision overruns-fail-only-the-final-verdict now says the verdict fails on a Linux or Windows overrun only on main, in a push to it and in the nightly run of `nightly.yml`, and on a missing row everywhere; its replaced line records the earlier rule (the check before a merge failed on it). Two approaches are refused as rejected lines: re-running an overrun stage at once and failing only on two overruns, and declaring the gate, sanitizers and I/O workflows to the engine so that it reads their latest run on main. The numbers are in research/investigations/test-economy/time-budgets.md.

## 2026-12-08 Main is checked whole each night, and the push of an engine merge is not checked again

Nodes: development/verification

Summary: A push to main ran the gate, the I/O host checks and the sanitizers whole even where the wf-agents engine had just checked the same commit by hand with the same three, a second whole check of the same tree after each merge. The decisions gate-runs-where-a-merge-is-decided and io-hosts-and-sanitizers-check-what-a-change-touches now say that a push to main whose head is an engine merge, a commit with two parents whose tree is its second parent's and whose merged pull request is from a `work-*` branch of the repository, starts none of them; each gains a replaced line for the earlier rule (every push to main ran them whole), and the replaced line about a nightly run is removed, because a nightly whole check of main is back on main. The new decision main-is-checked-whole-each-night records `nightly.yml`, a workflow of its own that the schedule starts once a day and that calls the three on main's head, declared to the engine as its nightly workflow so that a night's red makes main red; it checks what the narrowing left unchecked and judges the time budgets of the stages. Two approaches are refused as rejected lines: a run every 6 hours, and a whole run after every few merges. The record of the counts is in research/investigations/test-economy/main-push-runs.md.

## 2026-12-07 The new checker's overlap permission runs beside the active one

Nodes: compiler/checker/permission, compiler/checker/derivation, compiler/diagnostics/repairs, development/verification

Summary: The new checker judges every adjacent statement pair and every counted loop's two iterations by their accesses and accumulated cells by their values, beside the active checker. A new node records the owner's answers for it: its report is formed only in the compiler's tests, the command-line switch that would print it refused; the verdict ledger pairs only a permission the active checker grants and the new one refutes or excludes, and a separation certificate whose verdicts differ, pairing every difference refused for the hundreds of pairs later works would keep; the permission forms its state without the new checker's fact sources and checks no certificate steps, counting what they would prove, waiting for them refused; and the permission poses a separation certificate's obligation over the two iterations it forms, which the certificate-step work would otherwise form again. The derivation node's first decision, renamed new-derivation-runs-beside-the-active-checker, now lists what the derivation judges: local invariants, postconditions at returns, the fact sources' records, which pose call requirements since those sources merged, and the permission's overlap questions. The repairs node gains the decision that a separation certificate's rejection carries a repair only for a refuted pair, unpinnable routes for an unproved pair refused. The verification node gains the decision that a case whose redesigned verdict the draft front end cannot reach keeps its reached ledger entry with an obligation pair beside a ready line, early wiring for one case and a list of known exceptions in the test refused.

## 2026-12-07 Linux LLVM installs take only the packages their job uses, without recommended packages

Nodes: development/verification

Summary: The decision that the sanitizer job installs LLVM without recommended packages is renamed linux-llvm-installs-have-no-recommended-packages, and its first line now states the rule for every Linux job that installs the pinned LLVM from apt.llvm.org: no recommended packages, so no lldb or clangd. Each job's package set (clang and lld, clang alone, or the sanitizer set) is a mode of the one shared install and is not decision text. Its replaced line for the full installer is kept. A rejected line is added to research-stays-out-of-daily-ci: the owner refused an exemption from the research-input check for temporary measurement workflows, so such a run is started by hand and the check stays strict for every workflow.

## 2026-10-23 A returned computed integer expression proves a postcondition as a `let` of it would

Nodes: language/checks-and-proofs/automatic-facts

Summary: A selected return read its result datum only from a returned place, a construction's field operand, a literal or a forwarded payload, so the float-text module's rounding function returning `value + 1_u64` under `ensures result <= 1000000000000000000_u64;` was refused, while the same value bound by a `let` first proved the clause. The node gains a decision: an integer `cvt` or a row of the operation-fact table returned for a result ordinal gives a fresh returned value, bound as an ordinary `let` of the expression binds its binding, its affine value image and a captured division included, which is the binding a value initializer's `give` already gives such an expression; a returned call still supplies no datum. Admitting only expressions with an affine image is refused because a remainder or a mask carries its bound only through the operation-fact rows, and publishing a returned call's relations is refused here because it changes the call boundary, not what a return reads. The specification's change log records the FN-9, ENT-2, ENT-3.S7 and ENT-6 amendment.

## 2026-10-23 Cooperative switches account invocations per executor and unwind for pending host work

Nodes: compiler/waiting-contexts, compiler/waiting-contexts/suspension-accounting

Summary: A native context invocation is now accounted by an odd/even sequence on its physical executor's own cache line instead of a process-wide active count and change counter that every driver wrote on every resume, and the stuck check collects all 128 sequences before and after its driver scan under one cold mutex that also serializes idle, wake and transfer transitions, with logical idleness persisting across empty polls so a persistent deadlock is eventually seen. A fairness suspension reaches its driver's ready queue after unwind without the external-wake gate, and the 64-answer rule now also unwinds when the driver has a pending host wait or ingress, because a sleeping context is not in the ready queue and a lone busy context otherwise never returns to expire its timer. The stuck-check decision in `compiler/waiting-contexts` gains the invocation and transfer exclusion, and its predicate decision no longer calls the counter representation unsettled. The deadlock report's recheck takes the cold mutex inside the context roster's lock, and nothing under the mutex enters the roster. Four alternatives are refused in the new node: the shared count, one slot per logical driver, a single collect or Boolean, and a double collect without the cold mutex. The reasoning and the snapshot argument are in `research/investigations/suspension-accounting/DESIGN.md`; the saving is measured only on the sharded-counter study branch, together with a shorter whole-read ticket wait, and not on the main line.

## 2026-10-14 An enum's route states are computed only for values a later reader demands

Nodes: compiler/checker-facts

Summary: Per-branch ensures for own enums established route states wherever evidence arose, so programs writing no such ensures paid for snapshots, closures and joins of states nothing read; constructing one variant stored a context for every field of the other variants, and the Halo VM test host's check grew from about 2 s to about 630 s. The checker now collects, alongside binding types, which values a later match, error propagation, routed ensures or nested routed requirement reads, and omits conditional-state computations with no reachable reader; a read value keeps every version and every source through copies, assignments and `give`, and a routed call still establishes the root that diagnostics require. Establishing states at every evidence site regardless of readers is rejected because the omitted work feeds no proof and no required diagnostic root. Interleaved hosted-runner timings, recorded in the "Validation and outstanding evidence" section of research/investigations/enum-route-check-cost/DESIGN.md: Halo VM module 1.025x and Firn 0.978x against the revision before per-branch ensures, Halo VM test host 1.005x against wf-d837678c6905.

## 2026-10-23 A name below a directory is the same bytes on every host, and a listing leaves out `.` and `..`

Nodes: language/system-interface, language/system-interface/directory-enumeration

Summary: A program that names `config.txt` to `open_file`, or skips the one-byte `.` among listed names, worked on POSIX and failed on Windows, where the runtime took and gave UTF-16 code units; `tests/programs/wfgrep.wf` opened `.` and `..` of every directory there and reported them unreadable. The root gains a decision: a name below a directory, taken by a single-name operation or given by a listing, is name bytes, a POSIX host's bytes and on Windows the WTF-8 encoding of the UTF-16 code units, with a function copying a host string into them, so a text name is its UTF-8 on both hosts and no host name is lost, with the native code units, an encoding chosen per call and UTF-8 only refused. The enumeration node's decision that self and parent entries are reported unfiltered is replaced: a listing leaves them out and a successful batch over a nonempty window holds an entry, since a name given with a root never denotes them and the extra host call is the one a caller makes anyway to reach the end; the host operation makes that call before it completes, so the waiting frame suspends once and both reads run where the operation runs; the old decision, an empty successful batch and a second read submitted from the finish are refused.

## 2026-10-22 A deadlock report names where every waiting context waits

Nodes: compiler/waiting-contexts, compiler/incremental-compilation

Summary: A deadlock report enumerates an intrusive roster under one lock, registering the root once and each child at its first actual guard or join park and removing it before reclamation, because at all-stuck every live context is such a waiter while registering every child at spawn cost 8.4% on one driver's concurrent spawns; a guard registers under its watch lock with the roster lock nested inside. The pre-registered one-percent comparison rejected no spawn panel, five of eight being inconclusive against the twin's spread, so the global roster stays provisional. Diagnostic fields occupy a cold tail initialized at first registration, and every all-stuck decision calls one inactive predicate. Cache keys still exclude host display paths, and emitted wait-site positions are templates whose display path is bound from the current invocation on reuse, so a different spelling of the same graph reuses its build while its reports name the paths this invocation wrote.

## 2026-10-23 The Linux and macOS packages are qualified by the getting started guide's own commands

Nodes: compiler/downstream-releases

Summary: A decision is added: the acceptance of a bundled release installs the Linux and macOS archives with the commands of their section of the getting started guide and builds and runs the guide's programs with the installed compiler, as the Windows decision already does for the Windows archive, instead of extracting the archive by the acceptance's own command. Only the download (replaced by a copy of the candidate) and, on macOS, `xcode-select --install` (the hosted image already holds the Command Line Tools) differ from what a reader runs. The guide's `apt-get` line becomes the only source of the Linux libraries the toolchain links against that the stock image does not already hold, so a library the guide forgets to list is missing in the clean container, except `libstdc++6`, `zlib1g` and `liblzma5`, which the stock image holds before the line runs.

## 2026-10-13 A window reference survives a call when its formation bounds are re-proved after it

Nodes: compiler/checker-facts

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the design-tree change: when a reference into a window crosses a call, re-prove its formation bounds from the facts after the call and keep it when they hold? (Ming-Research/Whitefoot#440, head 61c635f54)" (translated).

Summary: The reference-validity decision adds one sentence. Where the specification lets a window reference survive, its formation bounds reuse the existing retained-question record but are judged after the call's invalidation and postcondition publication, destructured results included, and the reference is kept when they are proved, because the specification keeps a reference valid while its bounds hold, instead of invalidating every window reference at any call that writes the window's length, end or filled part. A write to a prefix of the reference's path, a moved Ring start, and `take_back`, `remove_at` and `clear`, whose specified guarantees exclude those bounds, still invalidate it independently.

## 2026-10-23 An implementation that leaves a place unwritten discharges an interface's frame equality

Nodes: language/contracts, compiler/generic-validation-scope

Summary: A supplied actual may now satisfy each formal `ensures` by its frame or by its stronger own `ensures`: an equality between the exit and entry values of one integer place, or of one measure of a place, is discharged when the actual's declared row writes nothing overlapping that place, so Halo's reads-only host function binds its interface unchanged. Aliasing between the framed place and another parameter's write is left to each call, whose contract-read footprint already separates the framed place (kernel specification FN-4, EFF-5). The compiler decision records how the frame query identifies the exit and entry datums in an isolated zero-premise query and retains the actual and unwritten place as its authority. Refused: implementations declaring wider rows than their bodies, stubs performing a dummy write, a binding-time requirement of a formal access covering the framed place, and discharging frame equalities only for actuals that write nothing.

## 2026-10-20 A guard written as a helper call filters wakes through a callback

Nodes: compiler/waiting-contexts/state-locks

Summary: A wait guard written as a call to a helper function, such as `atomic m = &meta when reply_covered(...)`, gave the wake derivation no atom, so each write to the object could wake a waiter whose guard was still false, which woke, reacquired, found it false and parked again; a counted program test measured eight such wakes for a helper guard and none for the same comparison written inline (`tests/programs/helper_guard_false_wakes.wf`). When the atom derivation yields no test for a guard containing a helper call, the guard now compiles to a read-only, nonwaiting, nonlocking, nonallocating, nonrecursive function over the written object's state and the values captured at registration, kept with its captures in the waiter's frame and called by the writer under the hold it already has; a guard the audit cannot cover, or one reading another target, still contributes true, and atom tests are still preferred. A helper whose body is a single `return` of an expression over its parameters is also expanded into atom tests, which the earlier derivation dropped as an unknown call. The existing rejection of the releaser running each waiter's guard is narrowed to every guard, and a rejection of field-read footprints is added, because a write flag names the whole object. The cost of the callbacks against the wakes they remove is unmeasured and reopens the decision.

## 2026-10-22 Definitions are substituted into every clause before its range terms are checked

Nodes: language/checks-and-proofs/requires-entry-contract

Summary: The changed decision substitutes a define into every clause before that clause's range terms are checked, so the range-term restriction holds independently of abbreviation spelling (a linear index admitted, a product of two parameters refused, in requires and ensures alike), instead of refusing a range term because it uses a define name.

## 2026-10-22 A manual gate run can add macOS, so a release is qualified once per release

Nodes: compiler/verification

Summary: With the gate on Linux alone, no downstream release could be made, because the release workflow requires a successful gate run with macOS jobs on the released commit and no gate run had any. The gate's manual trigger now takes a `macos` input that runs every group on macOS as well as Linux, and the final job requires every group green on each platform the run was asked for; every other trigger still runs Linux alone. A release is qualified by one such run started on the commit before the release is dispatched, so the macOS queue is entered once per release and not once per pull request, and a fault only macOS shows, such as an unused import that clippy reports on macOS alone, reaches the main line and surfaces when a release is qualified. Linux alone for every other run stays provisional, reopened when the hosted macOS runners no longer hold merges back. Refused: a release from a gate run without macOS jobs, macOS on every push to the main line, a release workflow that runs the macOS groups itself, and a daily scheduled macOS run of the main line in addition.

## 2026-10-22 A layout rejection lists every differing gap of its source in its repair

Nodes: compiler/diagnostic-repairs, compiler/formatting-command

Summary: A FORM-2 rejection reported one differing gap per compile, so a writer fixing a file with several layout faults spent a round on each; in a writer trial three of fifteen programs spent four to five rounds that way. The rejection still reports only the first gap, as the specification fixes for the canonical stage, and its repair now lists every differing gap of the rejected source, the first twenty with the line, the terminals around the gap and the bytes to write instead of the bytes found, and the count of the rest. The list comes from a walk over the rejected source's terminals that compares each gap with the one canonical-gap function the renderer emits from, so it cannot disagree with rendering; the walk has a work ceiling of its own, and reaching it leaves the rejection without a list. The formatting request's reason is restated: a writer without it applies the listed changes by hand.

## 2026-10-22 The specification carries no version and an amendment adds no archive

Nodes: compiler/build-inputs

Summary: Open amendments of the specification kept merging main to renumber the title line, re-archive the outgoing version and retitle their change log entry each time another amendment merged first: 112 of 307 merges of main over 62 amendments in two weeks, measured in the [version-churn investigation](../research/investigations/spec-version-churn/README.md#measurement). The version was a counter every branch took at the same three places while its order was fixed only at the merge, and nothing read it, since the compiler's identity of the specification is the SHA-256 of its bytes. The first line of the specification is now `# Kernel Specification`, an amendment adds one entry at the top of the change log and no archive, and an entry's version is derived from its place in the log, so an entry directly above v0.9 is v0.10. The build-inputs node now records that decision. Refused: renumbering by script, assigning the number by a commit to main after the merge, a date or time in the title line or in archive names, naming an amendment by the date and title of its entry, and one amendment in flight at a time.

## 2026-10-22 The kernel owns clearing a window while keeping its storage

Nodes: language/data-model/kernel-minimality

Summary: A program that reuses one byte buffer per batch could not empty it without one boundary operation per element or a transfer of every element into another window, as the [retained-buffer comparison](../research/investigations/slots-clear/DESIGN.md#existing-operations-do-not-supply-the-required-reset) shows. The kernel therefore owns `clear` over every droppable element type: it runs each element's derived release, sets the length to zero and keeps the storage, capacity, ring origin and pages, so an element type that needs no release is reset independently of length. Clearing leaves the list of operations that begin as source libraries, and clearing as a source library over `take_back` is recorded as rejected.

## 2026-10-21 A column for a model with too few runs takes the larger of the row's largest class and its own runs

Nodes: compiler/verification

Summary: The time-budget decision said a model with fewer than 20 recorded runs has no column, while the budget table has carried a column for one Intel Xeon model since the owner added it, valued at the larger of the row's largest class budget and the model's own runs by the rule. The tree now says so: such a column exists only when the owner adds it and takes that value, because a few runs can show that a class needs more time but not that it needs less, instead of the model's own runs alone or the unmapped-model fallback alone. The recompute tool applies this value to every such column, so the tree states what the table and the tool already do; no budget value changes. The grounds are in the [time-budget investigation](../research/investigations/test-economy/time-budgets.md#xeon-platinum-8573c-column-candidate-compiler-budget-and-cached-baseline-compiler-2026-10-13), which also records the recompute of the Linux columns.

## 2026-10-22 An assignment evaluates its right-hand side before its target

Nodes: language/ownership/reference-validity, compiler/checker-facts

Summary: A decision is added: `set p = e;` evaluates `e` first and then evaluates the target in the state `e` left, so, other than an atomic in-place update, it means exactly binding `e` and assigning the binding; the atomic update keeps the place it reads out because its first argument reads the target's offsets, which the call's pairwise effect comparison keeps its function from writing. Two accepted programs showed that a target evaluated first can go stale across its right-hand side, a double free after `remove_at` shifted the target's slot and a store into the block `grow` released ([incidental finding 6](../research/investigations/spec-proof/DESIGN.md#incidental-findings)). The checker's fact node now says an assignment target's captures read the state the right-hand side left. Refused: holding the target's storage under reference validity across the right-hand side, the atomic update's prefix condition for every assignment, and reading subscripts first while locating the place afterwards.

## 2026-10-22 Heap storage holds elements aligned up to 16 bytes with the ordinary allocator

Nodes: compiler/storage-representation

Summary: The target records state 16 bytes, not 8, as the alignment of the heap blocks the runtime hands out, so `std::process::MemoryMeter` and the other 16-aligned opaque host handles can be stored in a Box cell, Slots, Ring, Paged and the HashMap built on Slots instead of failing in target qualification. Nothing else in the runtime changes: the allocator of each supported host returns 16-byte-aligned blocks, which `heap.c` asserts through `_Alignof(max_align_t)` wherever C's fundamental alignment is 16 and, on Apple, where `max_align_t` is 8 bytes on arm64 although libmalloc returns 16, through the 64-bit pointer alone, the alignment tests observing the returned pointers. Shared objects and shared-map entries already qualified through their pool blocks (state at offset 64, 16-byte entry grain), and a `Frozen` payload cannot hold a host handle [SHARE-1]. [OP-9] admits no stored type above 16, so an aligned system allocation up to 4096 bytes, with an original pointer stored beside each pool object, a 32-byte frozen header and a 4096-byte shared empty header, and the variant that derives the original address from the element type's static alignment, were refused as ranges nothing reaches that every `Frozen` and `Shared` object would pay for. A stored type aligned above 16 bytes reopens the decision.

## 2026-10-22 A continuing kill event's overlap at the loop head is judged without facts

Nodes: language/checks-and-proofs/obligation-discharge/loop-fact-retention

Summary: ENT-5 did not say in which state the loop head judges whether a continuing kill event may kill a pre-loop fact, and judging index separation needs facts that on a later iteration come from the head being formed. The new decision states the judgment the checker already makes: index, range and page steps at one position always overlap there, field and payload steps and window parts separate as usual, and liveness proved before the loop holds at the event; a lost fact is kept by a header invariant. Compiler probes on main's compiler (this item's temporary workflow) show a body write of `a[1]` or of `a[j]` with `j` unchanged removing `a[2] == 0` from the head and a loop with no element write keeping it. Refused: separation by pre-loop facts, which is unsound when the body changes the offset; separation by facts no continuing event writes, a second implicit pass the invariant already covers; separation by literal offsets only.

## 2026-10-21 A call's range write footprint is bounded by its first captured range, and capability limits are judged per obligation

Nodes: compiler/range-judgment

Summary: Two decisions are added. Provisionally, when a call's argument is a formed range, its write footprint is bounded by the first captured range and the full path frame is kept only as diagnostic provenance, because that separates range overlap from read identity without adding equalities to the accepting query, instead of versioning storage by full path, whose correspondence to the fixed derivation rules is unsettled; some same-range sibling-field proofs report an implementation limit until a program needs that precision, and a requirement whose reads lost their provenance at a join, a `give`, an aggregate copy or an aggregate or routed result, or whose formal selector identities are not remapped, keeps the ordinary verdict even where RANGE-2 and OWN-7 admit the program, a known exception to the rule that a limit of the checker is never reported as the program's error and not a rule of the language. A capability limit is judged per failed obligation from its conclusion, quantifier bounds, guards and read domains, instead of replacing every conclusion of a function with an unresolved write, and the counterfactual queries that explain a precision loss serve diagnostics only and never acceptance.

## 2026-10-22 A name written with a reserved spelling is refused with what reserves it and a fresh spelling

Nodes: compiler/diagnostic-repairs

Summary: A name written with a reserved lowercase spelling (a fixed grammar word such as `copy` or `is`, a mode word such as `checked`, or a dotless operation name) is refused with one sentence at both refusals, the grammar's and declaration inventory's: that the spelling is reserved, what takes it, and a fresh spelling to write at the declaration and every use, the spelling with `_value` or, when the program already writes that, the least ordinal after it. What takes it is derived from the reserving sets' own data, the productions whose right-hand side writes the fixed grammar word with one written phrase per such production, or the operation spellings a mode word suffixes, so an amendment that moves a word changes the sentence and a test fails when a production has no phrase, where a written list of spellings would drift silently. The grammar offers the rename only where an IDENT written in the word's place lets the failing frontier match the token after it, because at `outer(musttail 0_u32)` no name derives in place of the call marker and the rename would fail when carried out [DIAG-1]. Before, the grammar's refusal listed the expected tokens and inventory's gave a class and an ordinal in the reserved set, and neither said why `copy` or `checked` is not a name. Refused: a written description for each reserved spelling, and the rename at every FORM-3 refusal of a fixed grammar word. Evidence is seven pinned pairs over let, parameter, field and match-binder names with grammar words and mode words, each a rejected program and the program with the rename carried out, which must be accepted.

## 2026-10-22 Taking turns with a resource that must be closed explicitly needs no lease construct

Nodes: language/waiting/shared-objects

Summary: Several running contexts that take turns with one resource that must be closed explicitly, such as the write file of a log, were thought to need a construct that lends the resource and makes sure it is put back. With a shared object whose state may be linear, the resource sits in a one-slot window that is the state: a guarded atomic statement moves it out, the context uses it as an ordinary linear local across waiting calls and a second statement puts it back, so the checker already requires it to be consumed on every path, it cannot be copied, a context that wants it waits in its guard, and the handle that ends last receives it and closes it exactly once. The shared-objects node now records that decision. Refused: a lexical lease block and an explicit lease value, each with a reclaim protocol and a contract against swapping the file away, because they add only the automatic put back and a same-window contract that refuses the file swap of a log rewrite.

## 2026-10-21 HashMap probes from high-bit homes and scans from a hash-space cursor

Nodes: language/data-model/hash-map-storage

Summary: The ordinary HashMap could not offer a resumable bounded scan, because a home of the hash modulo the bucket count lets a rebuild reposition keys relative to any physical cursor, and the [hash-scan study](../research/investigations/hash-scan/DESIGN.md#why-a-physical-bucket-cursor-is-insufficient-for-todays-linear-probing) found pairs present throughout a pass that a bucket cursor never reports. The map still probes linearly, but its bucket count is now zero or a power of two of at least two and a key's home is the top bits of its hash after one odd multiplication, so each home is an interval of the hash space that doubling splits in two; capacity now counts the pairs held before a rebuild, three quarters of the buckets and at most the ceiling, and the ceiling bounds pairs. `hash_map_scan` resumes from a position in the hash space, takes the key binding, and lends every pair homed in up to limit buckets, hashing only the pairs at the two ends of its walk, so its limit is a hint as Redis 7.2.16's COUNT is. Home-bucket chains were built and measured first: the [second comparison](../research/investigations/hash-scan/DESIGN.md#second-comparison-the-link-word-in-the-node) found hits and removals still slower than probing and more memory at ten thousand pairs, so they are refused with the stable-identifier directory, cache-line buckets with fingerprints, pairs inline in chain heads, a parallel link array, stored hashes, a physical cursor, low-bit homes with a reverse-binary cursor, and lending without hashing the end runs.

## 2026-10-21 Windows programs target MinGW, and a bundled release gains a Windows x86-64 package

Nodes: compiler/toolchain-resolution, compiler/downstream-releases, compiler/waiting-contexts

Summary: Windows x86-64 programs now target `x86_64-w64-windows-gnu` (MinGW-w64 with the Universal C Runtime, linked by LLD's MinGW driver) whatever Rust environment built whitefootc, as the single Windows ABI for the gate and for packages; every clang command names the target and every link uses LLD, with the stack-probe helper `___chkstk_ms` in the target record, and the MSVC target record is removed. The reason is that a self-contained llvm-mingw toolchain can be redistributed while the MSVC target needs the Visual Studio linker, C runtime libraries and Windows SDK, which a package may not carry. The release node adds the Windows bundle: a zip with a statically linked `whitefootc.exe` and the trimmed llvm-mingw toolchain, built only in bundled mode, and its acceptance in a Windows Server Core container that holds no other compiler, where the archive is installed by the commands of the getting started guide's Windows section so that the instructions a user reads are the ones that are tested, because a hosted Windows runner holds the tools and the redistributable that would hide a missing component; the one image that ends in a crash with a gibibyte of committed stack, the stack exhaustion witness, is built in the container and run on the runner, where the crash ends in about a second instead of about twenty minutes ([measurements](../research/experiments/windows-container-crash-exit/README.md#result)). Refused: keeping MSVC as the Windows target, deriving the ABI from whitefootc's own build, carrying both ABIs, requiring Visual Studio Build Tools, shipping the Visual C++ redistributable DLLs, a tar.gz Windows archive, hiding the runner's clang instead of using a clean container, extracting the archive in the acceptance by a command the guide does not state, and running the documentation example test against the package's compiler (the container holds no Rust, so the acceptance reads the guide with a small reader that fails on any fence form it does not read). The lock-free atomic requirement of waiting contexts now names the Windows GNU target in place of Windows MSVC.

## 2026-10-13 A failed proof's repair names the lost header relation, the rewritten value parameter or the callee whose own proof failed

Nodes: compiler/diagnostic-repairs, compiler/rejection-payloads

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve all" (translated), on the card "approve the three new decisions and one qualification that Whitefoot#446 (a failed proof's repair points at the real cause) adds to the design tree?" (translated), shown at head commit 9d4277166, whose background set out each decision with its rejected program and its message before and after, and asked whether replaying the caller with a callee summary added, only after a rejection and with the result discarded, is the re-run DIAG-2 prohibits; option A answered that it is not.

Summary: Three cause-specific repairs are added, each given only when a private copy of the state confirms the cause without a contradiction and none of them feeding acceptance or proof-receipt keys. A loop-header relation withheld at a join leaves an explanation-only record, so a later unproved subscript, call requirement, invariant or postcondition names the header relation and the path, including a writing call and its preserving `ensures`, that lost it, instead of a guard that leaves the loop's induction unproved. An uncovered indexed write through a rewritten value parameter names the dominating assignment and offers a fresh local, or moving the access before it under a conservative source check, instead of widening the row, which hid the cause; such a repair omits `expected_row`. A caller's failed proof names a callee whose own failed obligation withheld its summary, found by replaying the caller once with that summary as a hypothesis after the rejection is selected, because restoring a summary at a call changes every later state on its paths, which a copy at the failing point cannot represent, and DIAG-2 governs acceptance-bearing routes rather than this discarded explanation.

## 2026-10-21 The invocation supplies the process identifier, the wall clock reads the local time offset and the handle factory reads and raises the open-files limit

Nodes: language/system-interface, language/system-interface/clocks, language/system-interface/handle-factory, language/waiting/shared-objects

Summary: Four decisions are added or widened. `process_id: Option<u64>` is an ordinary `Inputs` field, because the identifier is fixed for the run like the driver count and a target without processes needs a total answer (refused: a nullary pure function, a read through the memory meter or the stop signals, a bare `u64` with zero for missing). `local_offset_seconds` reads the wall clock, with the offset bounded to less than a day by two postconditions on `Some` and `None` otherwise, because the zone rule is host state that changes between reads and the bound lets a caller add it with no overflow check (refused: a nullary function and the Windows zone API, which ignores `TZ`). The open-files limit is read and raised through the handle factory, because a raise changes the factory's credit budget and must be ordered with acquisitions through it, and a request above the soft limit, the hard limit included, goes to the host, which refuses what it will not set. `HandleFactory` joins the self-changing host handles that an atomic statement's guard cannot reach, because another process can change the limit with no write that wakes a guard (refused: keeping factories readable in guards and waking on a raise). Evidence is the conformance and corpus cases that compare the identifier with the child's, the offset with the C library at fixed instants in several zones, and the limit under `ulimit`.

## 2026-10-21 Borrowing a measure with no field declaration is refused under MSR-1

Nodes: language/surface-form/measure-spelling, language/effects

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the two specification clarifications of Whitefoot#462 (the ground for refusing a measure borrow is written into MSR-1; EFF-2 states that a declared write must be exhibited by a write) and its design-tree decision?" (translated), shown at head commit 13b5d5dd9, whose background stated the new measure-spelling decision and the rejected alternative. The revision merged here differs from 13b5d5dd9 by the merge of main and the renumbering of the specification from v0.152 to v0.159, because main reached v0.158 first.

Summary: Borrowing a measure with no field declaration is refused at the complete path under MSR-1 and the measure is read by value, because the observation supplies a value rather than a borrowable declared field, instead of materializing a temporary reference target. The effect-visibility decision in language/effects is reworded to cite the body's covering write as exhibiting the entry under the tabulated EFF-2; its choice is unchanged.

## 2026-10-21 The specification's soundness is evidenced by a Lean proof over an executable model checked in the same work

Nodes: language/soundness-proof

Summary: A new node records how the rules' safety claims get machine-checked evidence. A Lean 4 model in `proof/` formalizes the covered rules' own sentences for a fragment of the constructs, with an interpreter that takes no step where the specification gives an operation no meaning, and its theorems say that what the model's checker accepts runs without such a state. Seven rule-level defects fixed in 22 days of the change log, each a detail an idealized calculus would abstract away, decided against a core calculus in RustBelt's manner ([study](../research/investigations/spec-proof/DESIGN.md#why-the-rules-need-their-own-evidence)). The specification-representation decision refused a formal model kept on its own cadence; this one is checked in the same work instead: `proof.yml`, a merge precondition for changes to the specification or the model, fails when a covered line's hash, a mark beside the formalizing definition and the coverage list disagree, when a covered family gains an unclassified rule, or when a theorem needs an axiom beyond Lean's standard three, and once the model parses programs it also compares the model with the fragment's conformance cases. Measured on the 75 versions from v0.81 to v0.153, about half the changes would touch a covered rule and 9% to 16% would need model work ([study](../research/investigations/spec-proof/DESIGN.md#keeping-the-proof-in-step)). Lean was chosen over Rocq with Iris and Isabelle/HOL because the model must run on the conformance cases with no extraction step and agents prove most in Lean; SMT-backed verifiers were excluded because their verdicts can change with solver version. The first slice models the value part of [OP-2].

## 2026-10-21 A shared object may hold a linear state

Nodes: language/waiting/shared-objects, language/ownership/linearity, language/ownership/copy-classification, language/parallelism

Summary: A shared object's state was released with its last handle, so it had to be droppable, and no value that must be closed explicitly could pass between running contexts. The shared-objects node now ends a handle by its release or by `shared_close` in one order whose last end takes the state, makes a handle to a linear state linear so that each of its handles ends in a close, refuses a linear state type that reaches its own handle type, and keeps an atomic statement's object live without a handle of its own when the state is linear; the order in which one object's handles end is an input of the execution like the atomic order; the linearity node counts the state behind a `Shared` handle among the places a linear value can be contained, and the copy-classification node among the parts a type's capabilities follow; the parallelism node counts the ends of an object's handles among the points where contexts affect one another, and names every shared effect there rather than atomic statements alone, the decision-cell calls being shared effects too. The owner chose linear handles with an explicit close on 2026-10-09 (board item firn-wf-linear-share); the study is on board item linear-in-shared.

## 2026-10-21 Documentation examples are complete programs whose stated outcome the gate checks

Nodes: compiler/verification/documentation-examples

Summary: A claim in user documentation must stay bound to the program it describes. Complete programs in `docs/guide/` and both READMEs sit in ```whitefoot blocks whose info string states the outcome (accepted as `--check` does, `run exit=N`, or `reject RULE`), matching the annotation Whitefoot-kit already uses; a Rust test in the corpus integration target checks every block through the same entry `--check` uses and the existing build-and-run support, reporting every failing block; and an optional ```whitefoot-output block after a rejection is compared byte for byte, because the rejection text is part of the example and changes only when its author changes it. Refused: a Python extractor (the compiler is checked through cargo test), treating unmarked blocks as programs (articles hold fragments and output), and checking every file under `docs/` with the current compiler (15 article and essay programs disagree with it by the articles' own convention of naming their compiler revision; recorded on the first-release articles item).

## 2026-10-21 Exchange's equality allowance covers slots whose containing paths differ only in index steps

Nodes: language/ownership/exchange

Summary: A new decision records the relation under which `swap` tolerates equality: two equal-depth slots whose containing paths are identical step for step or differ only in index steps are the same slot or disjoint storage, so an exchange between two runtime-selected rows needs no proof that the rows are the same, instead of limiting the allowance to slots under one identical array or window. The specification states the relation the checker already applied; the checker is unchanged. Refused: tightening the checker to require one identical array or window.

## 2026-10-13 An atomic target named only in proofs is held from statement entry

Nodes: compiler/waiting-contexts/state-locks

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the design-tree change: an atomic target that appears only in proofs takes its lock at statement entry? (Ming-Research/Whitefoot#434, head 5811a8c89)" (translated).

Summary: The lock-order decision's entry-acquired groups gain the groups of targets with no executable use in the guard and block, acquired with every earlier group, because once proofs are erased such a target has no first use to acquire at and entry acquisition keeps the hold SHARE-1 requires, instead of omitting its lock; "before the guard" is reworded to "before the guard or block" without changing the choice. The checker now counts invariant and `use` mentions toward SHARE-2's naming rule.

## 2026-10-13 The compiler offers an explicit formatting request

Nodes: compiler/formatting-command

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve; I write the spec/log.md and design/log.md approval records, mark the pull request ready and run the gate on both platforms, renumber when its turn comes and report to the coordinator for merging" (translated), on the card "approve the specification and design-tree changes of Whitefoot#438 (head commit 6320188fc)? It gives the compiler a command that rewrites source files into the canonical layout" (translated), whose background quoted FORM-1 and FORM-2 before and after, stated that no rule was added or retired and no conformance verdict changed, and listed the three decisions of the new node. The revision merged here differs from 6320188fc by the merge of main, the renumbering of the specification from v0.149 to v0.156, because main reached v0.155 first, and the wording of the new node's second decision, which the later card fmt-render-single-fn replaced because the code walks the derivation twice (see Summary).

Summary: A new node records that `whitefootc --format` replaces, in place and all or nothing, every source whose bytes differ from its FORM-2 rendering, over the sources `--check` takes or a module graph, while checking and compilation keep rejecting non-canonical input, because the canonical bytes are fixed by derivation and a FORM-2 rejection reports only the first difference; that its bytes come from one rendering function that stops after grammar derivation, so a program with semantic errors can still be formatted, while the FORM-2 judgment walks the derivation on its own and shares only the layout derivation, with a corpus test holding the judgment and the rendering together; and that graph formatting forms the module program as `--check --graph` does and reports any other failure as `--check` would. Refused: formatting during checking, a formatter script per downstream project, and writing canonical bytes to standard output.

## 2026-10-13 Rejection text spells source constructs as the writer wrote them

Nodes: compiler/rejection-payloads, compiler/diagnostic-rendering

Summary: Proof-goal places share the one canonical place renderer; a computed call argument or range endpoint is spelled by the source text retained at that occurrence, kept out of proof identities, and a binding rewritten since then still prints `?`, replacing the earlier refusal to invent an expression for a computed index with refusals of invented text and of a rewritten binding's current name; a callee keeps the alias or `pkg::` prefix written at the call with its generic arguments. A normalized relation keeps its mathematical form and writes each constant as a legal literal or exact literal expression, because normalization can produce a negative bound from unsigned operands. A failed postcondition keeps `relation` and adds `clause`, the written comparison with each result datum replaced by the returned value, because normalization can reverse and fold what the writer wrote. Text-format list items that are strings are double-quoted, because a string can contain the list separator.

## 2026-10-21 Safety claims are stated on one checked page

Nodes: language/safety-claims

Summary: The safety claims were spread over the README, the constitution, the specification and articles, with no place that connected each claim to the rules and cases behind it. A new node puts them on one page whose rows cite specification rules and conformance cases, with the limits quoted from the specification and the trusted base sized, and `make static` holds every citation to the specification and the manifest and the presence of each limit, because a page nothing reads drifts, which the refused rule-to-ground ledger already showed. Tagging cases in the manifest, generating the page from the manifest, leaving the page unchecked and holding the size figures to the checkout are rejected.

## 2026-10-20 Programs open host paths through an explicit authority no program can construct, and an open of an existing directory never creates one

Nodes: language/system-interface/host-paths

Summary: A program opens a file or an existing directory at a host path, absolute or relative to a directory it holds, only through `std::fs::HostPaths`, a fieldless value that `Inputs.host_paths` supplies on POSIX and Windows hosts and no program can construct, because Firn must open a configuration file named on its command line and an included file and data directory whose paths are read from configuration bytes while a function given only a directory half gains no new authority; widening the relative path type and giving every directory a path open were refused, since either lets a directory parameter authorize more paths that ignore it. Six opens take a host string or a byte window with a stated encoding, follow every link, resolve `..` as the host does and never create an entry, instead of the create-if-missing directory open, which hides a misconfigured data directory; the single-name opens below a directory keep refusing a link at the name. The directory pair comes from one lookup and takes two credits, a byte window is copied into a bounded runtime block, and a Windows host path is UTF-16 code units looked up in the Win32 dialect, a relative path whose normalized form begins with the base's reported spelling opening from the base's handle so a rename of the base cannot redirect it. A host without a host filesystem supplies no authority. The study is research/investigations/host-paths/DESIGN.md.

## 2026-10-21 Syntax diagnostics are segmented per top-level declaration, expected tokens come from the parse stack, and repair hints stay where they compile

Nodes: compiler, compiler/diagnostic-rendering, compiler/diagnostic-repairs, compiler/incremental-compilation, language/grammar

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve; I write the specification and design logs, mark it ready and merge it through the coordinator after the gate on both platforms (if main advances, the version is main plus one and the rules are unchanged)" (translated), on the card "approve the grammar-diagnostic rules of specification v0.150 and the design-tree change in PR Whitefoot#430 at head commit 832bdd593?" (translated); it carries out the owner's 2026-10-13 rulings on the cards "report the first error of each top-level declaration instead of one per compilation" and "list only the tokens that can follow at the failure position" (translated). The revision merged here differs from 832bdd593 by the merge of main and the renumbering of the specification from v0.150 to v0.154, because main reached v0.153 first.

Summary: The grammar node records three decisions: syntax errors are reported per top-level declaration segment rather than by whole-source recovery or one error per compilation, the module-graph file's line records parse through a diagnostic-only production, and expected tokens are computed from the parse stack rather than the grammar-wide FOLLOW set, each with its refused alternative. Diagnostic rendering keeps every rule, coordinate and expected-token set of a module rejection as structured data so cached and rechecked runs give the same ordered syntax diagnostics. Repair hints list up to eight accessible same-role names for an unresolved qualified name, offer hoisting an inner call into a `define` only in a definition's initializer where the operation is contract-admitted and never in a requires or ensures clause, and limit the disjunction repair to requires. The compiler node fixes the front end's segmentation and phase order by DIAG-1, leaving implementation order only for semantic rejections after name resolution, and incremental compilation checks the whole program's front end before judging modules concurrently and reuses the successful parses.

## 2026-10-21 Accepted programs run under host sanitizers in CI

Nodes: compiler/sanitized-builds

Summary: No emitted Whitefoot code had ever run under a sanitizer: the compiler linked with fixed clang arguments and the tests linked through their own recipe, and clang adds no sanitizer attribute to LLVM input, so even a sanitized link would have left the emitted definitions unchecked. A new node adds `whitefootc --sanitize address|thread`, which puts the sanitizer's attribute in the emitted definitions' shared attribute group and the sanitizer's arguments in every runtime compile and link and in the native-cache keys, keeping the fork-child closure uninstrumented; and a Linux workflow on the gate's revisions that runs the corpus target's programs and every running conformance case, also built with the `--par` lowering, under AddressSanitizer with UndefinedBehaviorSanitizer and under ThreadSanitizer, where any report fails the job and blocks the merge; AddressSanitizer's notice that it leaves the runtime's 1 GiB thread stacks uncleaned at a call that does not return, which the first full run wrote once with every case passing, counts as no report. The node also states what a clean run does not cover: accesses inside memory the runtime maps and divides itself, such as the pool holding waiting contexts' frames. Because an accepted program has no memory error, undefined behavior or data race, a report is a soundness defect found independently of the checker. Refused: instrumenting only the harness link, an environment variable selecting the runtime, a gate group, which platform-specific qualification stays apart from, judging cases by exit status alone, and leak detection.

## 2026-10-13 A write asks separation questions only against support on the same containing place

Nodes: compiler/checker-facts

Summary: A new decision has fact invalidation submit index and range separation questions only between a write and live support positions with the same containing place, through the ordinary proof families in that write's context, because the specification keeps a fact whose support is provably disjoint from the write even when no earlier call or reference check asked that question, instead of relying only on separations asked elsewhere or comparing unrelated bases. Each live item's support is collected once and identical positions are removed before path resolution; proved answers are shared across that write's supports only, keyed by the subscripts' current binding identity, instead of being published as immutable captured relations; and no support is pruned because it would be kept anyway, since its numeric separation may protect another support that cannot ask the question. Measured: Halo's check time is 1.021 times main's, under the 1.03 rejection line set beforehand. Known limit, not decided here: a support whose containing place differs from the write's only in index steps is not asked, so such a fact can still be removed although OWN-7 proves the places disjoint; this is the follow-up item wf-disjoint-write-outer-index.

## 2026-10-13 Every emitted function carries unwind tables and the Linux LTO link keeps code at its file offset, so profilers recover callers

Nodes: compiler/profiler-unwinding

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve two compiler decisions: every generated function carries an unwind table (uwtable), and the Linux LTO link passes -z separate-code to LLD, so that perf can recover callers along Whitefoot call stacks? (Whitefoot#461, head commit 5f99db772)" (translated); later on 2026-10-13 the owner chose option A on the card "approve the rewording of one rejection reason in the unwind node (Whitefoot#461, head 639a831cd): only the wording narrows, no decision changes?" (translated), approving the rejection reason as narrowed to perf 6.17, the witness and the LLD-linked C control.

Summary: A new node records two decisions that let a sampling profiler's DWARF unwinder walk Whitefoot call stacks. Every emitted function carries `uwtable`, so a leaf that cannot unwind by exception still has a frame-description entry; and the Linux LTO link passes `-z separate-code` to LLD, so the code segment's virtual address equals its file offset, because under LLD's default layout perf 6.17 recovered no caller. In the witness, `uwtable` gave the hot leaf its frame-description entry and raised the samples recovering the resume function from 83 to 85 percent to 88 to 89 percent at 208 bytes of `.eh_frame`; `-z separate-code` then raised the samples reaching resume and the thread entry from none above resume to 100 percent, at 992 bytes (1.2 percent) of executable. Keeping frame pointers and documenting the limitation instead were rejected. The reason for the second decision separates the measured layout dependence from the inferred lookup mechanism, which is not yet reproduced; the decisions are unchanged.

## 2026-10-13 Field- and dereference-subscript terms carry captured place and formal offset identities

Nodes: compiler/checker-facts

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the design-tree decision added for how subscripts with a field or a dereference record their identity? (#454, head commit ef598ae35)" (translated).

Summary: A subscript such as `table^[s^.k]`, `nodes^[n^.parent_slot]` or `nodes^[r^]` is identified by a captured place id (its root and field or dereference steps) or, in a contract, a formal offset id (a parameter-relative suffix), both interned in one compilation-owned table shared by the checker's parts. While its support is unchanged the id stands for the current value with its complete support; a write or rebinding of any support place degrades it to an immutable capture with no support. At a call the actual's path is joined to the formal's remaining suffix and interned again. Small copyable ids let parallel checking and contract substitution share one identity and support without conflating sibling fields, captured and later values, or formal and body names; refused were root-only identity (which cannot separate `n.a` from `n.b`), embedding the recursive path in every capture, and per-part identity and support tables.

## 2026-10-13 An allocation that does not fit the heap names its type, layout, limit and call

Nodes: compiler/diagnostic-rendering

Summary: A target layout failure caused by a runtime allocation now names the payload type, its size and alignment, the violated target limit with its value, and the nearest writer-written call requiring the allocation, found through the call origins lowering already records, because a writer can repair a source-valid program only from those; an unlocated allocation category, guessing the call from source text or symbol names, and moving target representability into source acceptance were rejected, the last because STOR-6 places it after checking. Allocation obligations are checked before the program-wide layout walk so the failure keeps its allocation; every check still runs before emission and the failure cites no source-language rule.

## 2026-10-13 Rebinding a reference variable is its own invalidation event

Nodes: compiler/checker-facts

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the design-tree change: pointing a reference variable elsewhere becomes its own kind of event that invalidates proof facts? (Ming-Research/Whitefoot#439, head b1ee96910)" (translated).

Summary: A new decision makes a reference rebinding a distinct invalidation event that removes only the facts spelled through or reached through that reference variable, and loop summaries carry the event unchanged, because the specification says a rebinding writes no storage, instead of synthesizing a whole write of the variable and removing facts by its function-wide provenance list, which removed facts established through other names on the old or new target.

## 2026-10-13 A Slab reserves capacity up to its type limit without disturbing handles

Nodes: language/data-model/slab-storage

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve: the new decision and the two rewordings take effect; write the design-tree approval record, mark ready, run the gate on both platforms, merge through the coordinator's queue and release to Firn" (translated), on the card "approve the Slab storage design node's changes (Whitefoot#448, head commit 2c2890351119)?" (translated), whose background listed the new reservation decision, its three refused alternatives and the two rewordings.

Summary: A Slab may reserve capacity explicitly up to its type limit through the ordinary window growth, so existing slots, indices and generations stay and old handles remain valid while a value's address may change; the free list's end marker becomes the type limit instead of the initial capacity, which growth would turn into a valid index. A request beyond the limit returns Err without mutation and a sufficient capacity returns Ok without shrinking, as HashMap reservation does. Fixed capacity after construction, rebuilding the slot records on growth and promising stable value addresses were refused. The first decision now says the Slab uses (not reserves) one backing and keeps slot indices, and the refused dense-array alternative is refused for changing another value's slot index.

## 2026-10-21 The gate runs on Linux only for now

Nodes: compiler/verification

Summary: The hosted gate stops adding macOS for ready pull requests, the main line and manual runs, and its final job requires every group green on Linux alone. The hosted macOS runners take five jobs at a time; with several ready pull requests at once, a run's macOS jobs waited about 43 minutes for a runner while five ran and ten more queued, and merges waited behind them. The change is provisional: macOS returns, in a form still to be chosen, before the first release, whose release workflow still requires a gate run with macOS jobs on the released commit. The decision on a failed scope query no longer mentions dropping macOS.

## 2026-10-21 A draft pull request's pushes start no gate, and the full check is started by hand once

Nodes: compiler/verification

Summary: The hosted gate and the I/O host checks no longer run for a push to a draft pull request's branch or for a draft's opening or reopening; they run for the main line, a ready pull request's pushes, a hand-started run and the event of marking a pull request ready, which skips when the head already has a successful manual run of the same workflow. With the draft pushes gone, every run that checks a revision runs both platforms, so the Linux-only run is retired and the earlier refusal of both platforms on every push is restated for the case that no longer holds. The gate also fails while a `tmp-` workflow file exists in the checked head, and the performance comparison skips a draft as the design-readiness job already does. The run record of a week shows 122 checked runs on 40 branches other than the main line, up to 10 on one branch ([measurements](../research/investigations/test-economy/time-budgets.md#gate-at-ready-not-at-each-draft-push)); the author now gets results from a temporary workflow while writing.

## 2026-10-20 Conditions the checker decides are rejected

Nodes: language/checks-and-proofs/redundant-tests, compiler/acceptance-records, compiler/proof-query-context

Summary: A new node rejects an `if` or `value_if` condition when every fact its selected branch establishes at entry is already derivable, with a repair that deletes the test and its dead branch; it judges a generic body once at its own parameters' symbolic instance and admits a condition in a contradictory state. It rejects judging only the goal origins and a language facility for a program to check its own final result, since the harness can compare the output. The acceptance-records decision adds the redundancy judgment to the obligations the structural checker records. The proof-query-context decision keeps reusing a closed view when goals are appended, after checking them for newly derivable contradictions, so the redundancy queries share preparation without changing a judgment.

## 2026-10-20 The merge-base compiler is cached per main commit, and its cold build is report-only

Nodes: compiler/verification, compiler/merge-base-compiler-cache

Summary: The paired performance comparison builds the main line's compiler as its baseline, a cold build of about 110 s that overran its 115 s budget on about one run in four and turned unrelated pull requests red. The owner chose on 2026-10-13 to cache that compiler per main commit and toolchain, with an exact key and no prefix restore, and on 2026-10-14 to make the baseline build report-only, because it builds the main line's own code that no pull request changes. The cache misses after each runner image change, so the first pull request after one builds cold; that build is recorded but does not fail the verdict. The candidate build keeps its own enforced budget.

## 2026-10-13 One compilation lists every non-exhaustive match

Nodes: compiler/rejection-payloads

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the decision that Whitefoot#444 (one compilation lists every non-exhaustive match) adds to the design tree?" (translated), shown at head commit 4cca9198f.

Summary: A non-exhaustive match records its edit site and the same structural walk continues over the written arms and later functions, reporting the first established event with every recorded site, because ERR-2 promises site-enumerated edit lists and one site per compile costs an agent a round per match when adding a variant, instead of stopping at the first site. Missing arms contribute no path or guessed binding, pending sites fail before proof analysis or receipt publication, and a same-node rejection under an earlier-defined rule still wins under DIAG-1; re-running with masked matches or a second checker and narrowing ERR-2 to the first site are rejected.

## 2026-10-13 Release packages carry their own clang, and macOS stack probing follows the clang in use

Nodes: compiler/toolchain-resolution, compiler/resource-exhaustion-floor, compiler/downstream-releases

Summary: The compiler ran /usr/bin/clang, so a host without it, or with another LLVM version, could not build programs or got code nobody tested. A new toolchain-resolution node makes a packaged installation (a clang beside the compiler, or a toolchain manifest at the package root) use the packaged clang for every compile, link, LTO run and capability probe, with no fallback to the host clang; Linux packages use the packaged ld.lld, macOS packages the system SDK and Apple linker with the packaged libLTO, and the build cache key includes the toolchain identity. The resource-exhaustion floor now gives every generated function the selected backend's stack-probe attribute: on macOS a capability probe tries Apple's probe function with the clang in use and otherwise emits inline page-by-page probing at a 4096-byte interval, never a function without probing, because upstream LLVM 22.1.8 accepts only inline probing on Apple silicon; refused were deciding by vendor string, Apple's function everywhere, requiring inline on Apple clang now, disabling probing, a hand-written probe function, and an interval without a method. Downstream releases replace the deferral of a bundled clang with a release-workflow option, off by default, that produces `-bundled` Linux x86-64 and macOS arm64 packages (148 MB and 140 MB compressed) and publishes them only after acceptance on three hosts, and the weekly removal keeps a bundled release of a main commit past 30 days without letting it take the newest release's place (refused: the 30-day rule unchanged, and a longer separate window). The floor states that its probing covers generated functions and that the runtime's own C frames are a known gap with their own work item (refused: claiming containment for them from the generated-code qualification).

## 2026-10-13 The final gate job retries GitHub API errors and skips cancelled jobs

Nodes: compiler/verification

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve; I write the design-tree change log, mark ready and, once the gate on both platforms passes, tell the coordinator 'to merge'" (translated), on the card "approve the new decision in the design-tree node 'compiler verification' that the final gate step retries when the GitHub API errs?" (translated), whose first revision at head 3782dfbc2 listed retrying each failed query up to five times with doubling waits, listing again up to four times while an expected job has no entry, failing at once on a job that did not succeed, and the two refused alternatives; and then option A, "approve" (translated), on the card "may the final gate step skip cancelled jobs rather than count them as results?" (translated), at head a653fb527, which added that cancelled jobs are left out because they belong to a superseded or stopped run. The revision merged here differs from a653fb527 only by the merge of main.

Summary: The final job "Gate on both platforms" failed one pull request four times while every group was green, twice on HTTP 502 or 504 answers and twice on listings that lacked jobs which had passed, and on this branch a duplicate run cancelled one second after the run it duplicated had finished a job made that cancellation the latest entry. The job now retries each GitHub query up to five times with doubling waits, lists runs and jobs again up to four times while an expected job has no entry, leaves cancelled jobs out, and fails at once on any job whose latest completed run did not succeed and on a job still absent after the last listing. Refused: trusting one listing and re-running the whole run on an API error, and listing again after a failure.

## 2026-10-13 One release classification decides whether release does work, and key sets and concurrent hash maps release runtime storage

Nodes: compiler/cleanup-traversal, language/ownership/linearity, language/waiting/shared-objects/keyed-tables

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Ming-Research/Whitefoot#437 (head 47003fdd5)'s specification revision and design-tree change: key sets and concurrent hash maps count as types whose release does work?" (translated), adding the comment that the root cause is that the checker does not know which values hold runtime resources and that adding exceptions one by one is a stopgap (translated); that broader question is recorded as its own board item.

Summary: Semantic tail-transfer eligibility and backend cleanup emission read one cycle-safe type-release classification instead of separate lists in the checker, the IR and the backend, which had diverged and let a KeySet's release pass as empty; the parallel mode's broader storage-reclaim question derives from the same shapes and stays conservative. Release-action emptiness follows the actions a type can execute, so a constant-zero Array, Slots or Ring contributes no element action while its element type keeps its linearity obligation. A KeySet returns its runtime-held storage on release and a ConcurrentHashMap releases its held values and then returns its storage, independently of their declared fields.

## 2026-10-13 The range walk checks every object partition of possibly aliased atomic targets

Nodes: compiler/range-judgment

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the design-tree change: for several atomic targets that may be the same object, the range judgment checks every possible object partition? (Ming-Research/Whitefoot#441, head cb26294b1)" (translated).

Summary: At an atomic statement the range walk checks each partition of the possibly aliased whole-object targets that their pairwise relations allow, giving targets placed in one object one storage location and the others separate ones, so the existing write, call, branch and exit judgments keep a same-or-different relation throughout the block; it replaces the unsupported report for multi-target blocks with range type invariants. Refused were treating possible aliases as always equal or always distinct (each misjudges one case) and conditional alias handling at every mutation. The invariants to restore at exit are keyed by the original entry targets, and loop proof records merge only after every partition proves them. The provisional cost grows with the Bell number of the targets, without a work bound; it is reassessed when real multi-target atomic blocks slow development.

## 2026-10-13 Conformance rejections pin their byte range, and an out-of-order requirement is moved rather than restated

Nodes: compiler/verification, compiler/diagnostic-repairs

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve these two decisions" (translated), on the card "approve the two decisions Whitefoot#445 (rejections cite the rule and location the specification gives) adds to the design tree?" (translated), whose background named head commit 4c3e0252f, no specification change, and the two added decisions with their refused alternatives.

Summary: A single-file conformance rejection case may declare an expected byte range in its manifest, and the Python runner and the native adapter compare file, range and rule from the same rejection, instead of accepting any rejection whose rule matches, because a rule match alone missed a misplaced report such as a capability-bound failure marked at the type argument rather than the whole instantiating call. When an equivalent requirement is already written but after the requirement that needs it, the repair moves the existing clause ahead, keeping the definitions it uses before it, and suggests a new clause only when no equivalent one exists, because requirements take effect in written order and restating one hides the ordering error; equivalence is judged by meaning after expanding definitions and evaluating constants, in a diagnostic-only state, instead of by spelling, and implicit type invariants are never offered as clauses to move.

## 2026-10-13 Match branches on integer constant values, with one exclusion fact for `else` and one switch

Nodes: compiler/checker-facts, compiler/match-dispatch-lowering, compiler/range-judgment, compiler/structured-emission, language/checks-and-proofs/automatic-facts, language/checks-and-proofs/range-facts, language/dispatch, language/grammar, language/name-resolution, language/surface-form/match-form

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Whitefoot#424's specification and design-tree change: match can branch on integer constant values, a value arm gives 'equals that value', `else` gives one 'not among these values' fact? (head commit e8393a057)" (translated), covering the language nodes, and option A, "approve" (translated), on the card "approve the compiler part of Whitefoot#424's design-tree change: how integer match is represented, how its facts are kept and how it is lowered? (head commit 69c06a0bc)" (translated), covering the compiler nodes; the direction was the owner's earlier choice to add integer-value match for the first release.

Summary: `match` takes integer constant arms (literals or consts of the scrutinee's type, pairwise distinct, `else` last unless the arms cover the type), because dispatch on integer codes, as in Firn's command table, otherwise needs a long `if` chain whose accumulated disequalities make checking quadratic; refused were a code-to-enum helper (itself an `if` chain) and matching on Bool. A value arm establishes `scrutinee == value` and `else` one shared exclusion-set fact, instead of one disequality per earlier arm. The compiler keeps an explicit integer selection in checked matches instead of synthetic enum tags, holds the exclusion as one expression with one sorted shared value set that joins intersect and queries consult by membership, advances endpoint tightening across a whole excluded run, represents `else` in the range judgment as one whole-set literal counted per RANGE-3, keeps integer-match loops on ordinary switch lowering instead of the nominal-enum split planner, and emits one LLVM switch over the once-evaluated scrutinee instead of an equality chain.

## 2026-10-13 A postcondition's places are formed at each selected return and a formal offset is substituted at each call

Nodes: language/checks-and-proofs/requires-entry-contract

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve the specification revision (v0.134 to v0.135) and design-tree change for postcondition formal subscripts, exactly the content at commit 1e1e19ee3" (translated), on the card "approve the specification revision (v0.134 to v0.135) and design-tree change of Whitefoot#380 at commit 1e1e19ee3?" (translated); it carries out the owner's 2026-09-25 ruling that a postcondition's subscripts are checked at each return the clause applies to, as a precondition's are at entry. The revision merged here differs from 1e1e19ee3 by the merge of main (adapting place formation to main's per-variant payload evidence, with two added conformance cases for a forwarded success route), and the renumbering of the specification from v0.135 to v0.143.

Summary: One decision is added: a postcondition's places are formed at each return that selects the clause and judged over what each place denotes (an offset's entry value, an entry datum's entry length or an exit term's length at the return, an unknown element below a rebound offset), and a formal written as a subscript offset is substituted by the body's formal and by the caller's actual, so facts from calls with different offsets never stand for one element. Refused: forming the places at body entry, since a routed clause's subscript could not rely on the guard selecting its success return; leaving their subscripts unjudged, since the relation would name an element that need not exist; judging on the offset's current binding and the base's length at the return, since the clause names the entry element; and reading the relation over a rebound offset through an entry datum, since a place's offset must be a tracked place or a constant for kills to reach it.

## 2026-10-13 A statement that cannot park queues a claim on the object it missed

Nodes: compiler/waiting-contexts, compiler/waiting-contexts/state-locks

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the design-tree change of Whitefoot#388 (head commit 9040b5480) so that an atomic statement holding map entries that cannot park registers a first-come claim when it misses a shared object, bounding how often it is overtaken?" (translated); before it, on 2026-10-11, the owner chose option B on the mechanism card "a statement holding keys that takes a shared object is overtaken without bound (measured); which progress mechanism for phase two?" (translated): escalate to a hand-off after K overtakes, keep borrowing, and never wait behind a guard reservation.

Summary: A statement that holds a table's entries or an earlier object cannot park, so when it missed its object it retried with no place and a stream of newcomers overtook it without bound (43 of 47 hosted macOS trials over 64 x N), which the progress promise for begun unguarded statements excludes. It now queues a first-come claim at its first confirmed miss (a provisional count of one), claims alternate with the parked queue so a claim waits at most h + 2q + 1 holders, only the oldest claim borrows a hold handed to a parked statement, a reservation never delays a claim, and the claims' queue lives in the claimants' stack records sharing the header's reservation slot. A ticket for every acquisition and one arbiter over parked statements, claims and reservations were rejected. Hosted sweeps on Linux and macOS kept every trial within the bound (at most one overtake), the control without claims failed at exactly 65, and the uncontended take measured 0.04 percent slower than the base on the 14900K against a 2 percent limit (research/investigations/shared-take-fairness/DESIGN.md).

## 2026-10-13 An atomic statement counts its handle only when its block may lose it

Nodes: compiler/waiting-contexts

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Whitefoot#409 (head commit 37d392caf)'s change to the design tree? The change: an atomic statement no longer updates the object's handle count whenever its block cannot write, move or release the place it read the handle from" (translated), whose background listed the four tree edits; the merge still waits for the registered 14900K throughput criterion.

Summary: The shared-object decision now has an atomic statement count a handle of its own only when its guard or block may write, move or release a place it read the handle from, the release of that place with the rest of its owner when a part beside it is moved out included, or when it read the handle from no place or from a place not rooted at a binding, because a handle place the guard and block leave alone keeps the object live until the statement completes [SHARE-1] and no other context reaches a place rooted at a binding [WAIT-3], while the pair of count updates writes one line every driver's statements on the object share. The figures measured for handles a caller lends moved to the rejection of the replaced rule, and the gain for a handle in a local, a value parameter or a field is stated as not yet measured. Rejected: omitting the count only for a handle reached through a reference parameter whose row writes nothing below it.

## 2026-10-13 The final affine family skips only images proved unable to prove the target

Nodes: compiler/proof-query-context

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve this set of design-tree changes; after the 14900K comparison is in, write the design change log, mark ready and merge through the queue, then tell Halo" (translated), on the card "approve the design-tree decisions of Whitefoot#429's change that lets the final proof step skip known facts that cannot prove the target (head commit 205f0024a)?" (translated), whose background listed the reworded reuse decision, the new skipping decision and the three rejected alternatives.

Summary: AUTO's final L0-image family visits images in their original order but skips an image only when it shares no atom with the target, its interval feasibility is proved, it cannot be an exact-L0 complement raw or GCD-tightened, and the target's checked interval maximum already exceeds its bound; a recorded deduction shows every skipped image fails on every success route, so verdicts and first successful parents are unchanged. Prepared endpoints, measure lookup, residual scratch and interval classifications are shared within one numeric proof and discarded together when the view changes. Failed-query reuse, overlap-only pruning and countermodel certification were rejected. On pinned Halo the check's CPU time fell to 0.600 of its base on hosted runners with identical verdicts.

## 2026-10-13 A copied range reference is identified through its source, a qualified constant is cited at its path, and a saturating form that cannot saturate gets no exact image

Nodes: language/checks-and-proofs/proof-identity, language/name-resolution, language/checks-and-proofs/automatic-facts

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve the specification revision and design-tree changes of the three items range alias, qualified-path constant diagnostic and the `+sat` record, exactly the content at commit eee7848bb" (translated), on the card "approve the specification revision and design-tree changes of Whitefoot#376 at commit eee7848bb?" (translated); before it, on the same day, the owner chose option A on the card "after `let q = r;` from a range reference, should q and r share proof terms?" (identify the alias through its source), option B on the card "should a qualified path name another module's constant directly?" (keep the grammar and fix only the diagnostic), and option A on the card "should a `+sat` that cannot saturate carry the exact sum?" (write `+` there; extend the design-tree rejection, specification unchanged) (all translated). The revision merged here differs from eee7848bb only by the merge of main and the renumbering of the specification from v0.134 to v0.143.

Summary: Proof identity gains one decision: a range alias (`let q = r;` from a range-reference variable, neither rebound) is identified through its source, instead of publishing only a length equality, which carries no element facts, or identifying every range-reference variable through itself, which loses every fact after the copy TYPE-7's repair suggests. Name resolution gains one decision: a qualified path in an `expr` or `affine_factor` value position that continues no call is rejected over the path citing MOD-5 with the alias repair, and atom positions keep GRAM-9 with the same repair; admitting qualified constants as operands stays refused by the decision above it. The automatic-facts rejection of exact images now also names saturating forms that cannot saturate, on the added ground that the exact operation states no overflow occurs while a wrap or saturating spelling tells the reader it may; it is reopened when a program must keep `+sat` and needs the exact sum.

## 2026-10-13 A written routed postcondition binds one field of any variant of an own enum result

Nodes: language/checks-and-proofs, language/checks-and-proofs/automatic-facts, language/checks-and-proofs/range-facts, compiler/checker-facts

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the specification revision (v0.143 to v0.144) and design-tree change of Whitefoot#431 at commit 400ddd437?" (translated), after choosing option A the same day on the direction card "should routed postconditions extend to any variant of a program-declared enum, beyond Ok and Some?" (translated).

Summary: Written routes were restricted to Result's Ok and Option's Some. They now bind one declared data-supplying field of any variant of any own enum result, because Halo's array-slot and node-slot indices need bounds against different tables and type-invariant routes already carry per-field conditional relations; multi-field clauses are rejected until a program needs a cross-field relation. The checker's conditional fact states, the automatic-facts transport and the range-fact routing are restated per variant field, the rejected implicit success route for an arbitrary enum is restated as having no distinguished success variant, and a propagated error exit owes exactly the written Err range clauses.

## 2026-10-13 A call inside its own call-graph component receives every callee postcondition as an induction hypothesis

Nodes: language, language/checks-and-proofs, language/checks-and-proofs/obligation-discharge

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the specification revision (v0.142 to v0.143) and design-tree change of Whitefoot#427 at commit ae19f6b4e?" (translated); before it, the same day, the owner chose option A on the direction card "after a recursive function calls itself (or another member of its cycle), may it use the ensures the callee wrote?" (translated): in-component calls receive every callee postcondition as an induction hypothesis on call-return order.

Summary: The obligation-discharge decision now gives a call to a member of its own component every callee postcondition, written and generated, affine and range, unrouted and routed, as an induction hypothesis on call-return order, with every selected return proved once and no summary fixed point, because the strong-induction argument for partial correctness does not depend on whether a clause was written or generated and Snowghost's recursive halving count needs a written result bound after its recursive calls; the old refusal of written postcondition hypotheses, grounded only on no program having needed one, is replaced by a refusal of limiting hypotheses to generated type-invariant postconditions. The cached-compilation decision in `language` and the multi-module component decision in `language/checks-and-proofs` are reworded to point to that judgment; their choices are unchanged.

## 2026-10-13 Borrowed parameters a recursive group forwards unchanged travel in one record

Nodes: compiler/recursive-environment

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the new design-tree node 'recursive-group shared record' in PR Whitefoot#413 at head commit 5529cacf6?" (translated).

Summary: A new compiler node with four decisions; the specification and the set of accepted programs are unchanged. In a strongly connected component of ordinary source definitions, read-only borrowed parameters every member has and every in-component call forwards unchanged travel in one `noalias readonly` record; each slot is loaded in the blocks that use it, forwarded classes present in every member take aligned positions first, and the public symbol stays the entry from outside and builds the record, because Snowghost's selector matcher passed 9 and 8 argument words against six registers and paid stack passing and spills on every call, instead of a source-level reference record or a different calling convention. The record is used only when it replaces at least two words and some member exceeds the target's integer argument registers, provisionally, because below that every argument is already in a register. The calls closing the component's cycles are `noinline` and forward calls stay inlinable, because inlining a cycle copy into a rare arm put a callee-saved frame on every call of the witness's test. Internal entries are named by their form and chosen in one place, shared with the split-part calling-convention entry. Measured: the witness's with-table and without-table gap fell from 4.3 and 4.2 instructions per call to 0, and Snowghost's renderer ratio rose from 0.9047 to 0.9829.

## 2026-10-13 A release carries the specification and the standard library interfaces of its commit

Nodes: compiler/downstream-releases

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A on Whitefoot-kit's card "how do the specification and the standard library interfaces get into kit: ask Whitefoot to pack them into every release, and kit downloads them with the compiler into the same directory, so the specification always matches the compiler version the project pins?" (translated), whose option A read "Whitefoot adds one package to its release workflow, the specification and the standard library interfaces, also in SHA256SUMS" (translated).

Summary: The provisional decision that a release carries no documents for writers is replaced. A release now also holds `whitefoot-language.tar.gz` with its commit's specification, standard library module table and module interface files at their repository paths, listed in the manifest and the checksums, because downstreams pin different releases while the specification changes almost daily, and an external user has only the release. Refused: a copy of the newest specification in Whitefoot-kit, which differs from what each downstream pins, and fetching the files from this repository at the pinned commit, which ties writers to this repository's layout and access.

## 2026-10-13 Linux time budgets are set per CPU model, and macOS overruns are reported only

Nodes: compiler/verification

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A (translated: "set Linux budgets per CPU model at the maximum of at least the 20 most recent runs plus 10%, the slowest model's budget for an unseen model, flagged in the report; macOS budgets only mark an overrun in the report and no longer fail the gate") on the card "change the gate's time budgets: Linux set per CPU model, macOS only reports its time and no longer fails on an overrun?" (translated).

Summary: The budget decision now keeps one row per stage with one Linux column per CPU model of at least 20 recorded runs, each the maximum plus 10% rounded up to 5 s, and an unmapped model takes the stage's largest Linux budget with a note. The [197-run Linux sample](../research/investigations/test-economy/time-budgets.md#per-cpu-sample-on-2026-10-13) records corpus-group medians of 280.7 s on EPYC 7763 and 181.6 s on EPYC 9V45; a single Linux budget can hide growth on faster classes. Refused were one budget recomputed at the observed maximum (blind to growth on fast runners) and no change (re-run on every overrun). macOS overruns are recorded and shown but fail no verdict. The [44-run macOS sample](../research/investigations/test-economy/time-budgets.md#macos-sample-on-2026-10-13) records four corpus-group overruns and five corpus-case overruns on the reported Apple M1 (Virtual) model; this one morning's spread does not isolate machine variation from differences among revisions. The 10 s floor is retained from the earlier rule, not part of the 2026-10-13 ruling. Edits that change no decision: the former single decision is split into the budget rule, the verdict rule and the overrun-judgment rule, and the fixed 10 s raise now applies to Windows budgets, the only ones still set by the former rule.

## 2026-10-13 A call result may take the storage of a copied argument no longer read

Nodes: compiler/storage-placement

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve; I write the design-tree change log and mark the PR ready after Halo's re-measurement" (translated), on the card "approve Whitefoot#408's change to the design tree: a call result may also reuse the storage of an argument that was copied in and is not read afterwards (head commit 1e2d6fa09265)?" (translated), whose background stated the changed reuse decision, the added exception for entry parameters and read-only snapshots, and the Halo store-forwarding measurement.

Summary: A call's result may be written into the storage of the call's only owned binding argument of the result's type when that argument is not read after the call, whether it was moved or copied in, with the callee still reading its arguments before any overlapping result write, because a callee cannot tell a copied argument from a moved one and copy types can never be moved, so under the old moved-only rule their results always took a separate slot and a copy at the join; in Halo's fib that copy read 16 bytes across two separately written 8-byte fields and raised store-forwarding blocks from 3.000 to 4.008 per Lua call, 42 cycles each call. Entry parameters and read-only snapshots keep their own storage, since they are read in place without a copy and sharing would add one.

## 2026-10-13 The lock ledger reports when each atomic target group is taken

Nodes: compiler/waiting-contexts/state-locks

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve this decision" (translated), on the card "approve the design-tree change of Whitefoot#421 (head commit 0d2e4f75b)? It adds one decision: the compiler gains a `--lock-ledger` flag reporting when each atomic statement takes each lock group" (translated).

Summary: One decision is added. `whitefootc --lock-ledger` reports, for each atomic statement, its ordered target groups with their bindings and state type, whether each is taken before the guard, on every body path, on some body paths or never, and the first use or later group that takes it, because a writer could not otherwise see that an early read or a preceding type group extends a hold, as Firn's write commands did. Lowering records the acquisition requests it emits and classifies them on its control-flow graph, instead of a warning on early use, which is often intended, or a separate source analysis that could disagree with the acquired groups; the report changes neither acceptance nor acquisition placement.

## 2026-10-13 A range fact can state an element's variant, and each conclusion stands on its own reads

Nodes: language/checks-and-proofs/range-facts

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Whitefoot#394's specification and design-tree change ... (head commit 25cb94f9d)" (translated), whose background listed the changed Bool-guard decision, the four added decisions and the four added refusals.

Summary: The Bool-guard decision now writes Bool data only as `is True` / `is False`. Four decisions are added: the variant relation `e is V` / `e is not V`; each conclusion holds by its own reads; a conclusion that can never hold is an error, identity being the written spelling; and a reference-bound payload binder denotes the element's payload projection in goals. Four refusals are recorded: `==` for variants (value equality would equate two values of one variant with different payloads), the pattern form `e is V(..)` (its parentheses suggest a binding), one definedness condition for the whole clause (it accepted vacuous clauses), and requiring the payload to be copied to a local first (it refuses the natural form).

## 2026-10-13 A tracked integer field place has a current image, and a quotient's upper bound follows from its dividend and divisor

Nodes: language/checks-and-proofs/automatic-facts

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the specification and design-tree changes of Whitefoot#406: every tracked integer field place has a current image, a quotient's upper bound follows from its dividend and divisor, and `ishl(1, s)` has its own name? (head commit f722d963a)". The revision merged here differs from f722d963a only by the removal of a temporary measurement workflow and the merge of main.

Summary: One decision is added: every tracked integer field place, whether its root holds the value or is a reference, carries a current affine image that only a commit to the field replaces and every event invalidating its supporting facts removes, instead of limiting images to fields reached through reference parameters, which the owner widened on an earlier card. The same change states the quotient upper bound as dividend below (k+1) divisors with the divisor proved at least one, and treats a variable right shift as division by the named power `ishl(1, s)`, instead of product terms or a writer-supplied proof step.

## 2026-10-13 A fact some arms hold survives their join, and a joined value is free where its join was bypassed

Nodes: compiler/range-judgment, language/checks-and-proofs/range-facts

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the specification revision and design-tree change of Whitefoot#414 at commit cd4851320? It covers two things: keeping a fact that holds in only some arms after a join, and fixing the soundness defect where, when an inner arm returns early, the outer other path is wrongly treated as impossible" (translated).

Summary: Three decisions are added and one is reworded. A fact active at the end of only some arms of a join stays active where one of those arms was taken, instead of being dropped, which refused v2h's slot-move loop, or kept unconditionally, which would accept an index bounded only in one arm. The range judgment carries such a fact under the literals that the join's selector differs from each arm lacking it, and splits a bare selector over arm numbers only, instead of one guarded copy per arm, which multiplies rules, or a split over the arms' full conditions, which asserts an inner join's conditions on paths that bypassed it. A join records the earlier joins some of its arms bypassed, and the choice defining a joined value or version adds one `selector == arm` alternative per bypass, transitively, instead of a choice over the inner arms alone, the soundness defect where an inner returning arm let `251_u8 + v` be accepted, or a free not-reached alternative, which loses the arms' values on paths through the join. The derivation decision now says a joined value is the arm taken's, or no value where a later join bypassed its join.

## 2026-10-13 A struct's type invariants travel through enum payloads, bare type parameters, recursive calls and branch deliveries

Nodes: language/checks-and-proofs, language/checks-and-proofs/automatic-facts, language/checks-and-proofs/obligation-discharge

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the specification revision and design-tree change of Whitefoot#398 at commit b8d1126d3? (including bare type parameters symmetric, recursive results carrying invariants, and branch give delivering values)" (translated); before it, on 2026-10-12, the owner approved the enum-payload part at commit f42b49029 (option A, "approve"), chose option B on the card asking whether bare type parameters also take invariants at entry before merging, and chose option A on the direction cards "a recursive function's own successful result carries the invariant" and "a struct delivered by an if-branch give carries the invariant" (translated).

Summary: Type invariants cross a function boundary inside an own enum's variant field as routed requirements and postconditions, because fallible producers return their structs inside `Result` or `Option`; refused were a written every-exit-is-`Err` form alone or beside the routes and assuming a parameter's routed invariant at body entry. Boundary positions are judged on the instance's type, instead of the written type (a wrapper would owe the invariant at exit and get nothing at entry) or parameters only (a `Span` result and a `T` result would promise different things). A callable whose definition the build supplies requires and promises no invariant, because no body proves the promise. The multi-module component decision now admits generated invariant postconditions inside a component as induction hypotheses, since they come from signatures and struct declarations, keeping each module's verdict a function of its own bodies and its dependencies' interfaces; written postconditions stay withheld, because no program needs them and they would change which written clauses are accepted. The `give` delivery decision splits into integers (unchanged) and other own values, delivered as a `let` binding; delivering only type invariants and re-calling the producer in each branch were refused.

## 2026-10-13 A program reads a socket address's parts and a connection's local address

Nodes: language/system-interface/socket-addresses

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Whitefoot#402 (head commit 3cd02e6d4)'s specification change and design decisions, letting a Whitefoot program read the parts of a socket address and the local address of a connection?" (translated).

Summary: A new node records four decisions. The family and components of a `SocketAddress` are read by the nonwaiting `socket_address_ip`, which returns the enum `IpAddress` with the constructors' own components, because a pattern match yields them with no proof, instead of a byte-window copy, a per-byte reader, a fixed 16-byte array or formatted text. The port is read by `socket_address_port`. An IPv6 address keeps only address and port, as a provisional choice reopened when a program must reconnect to or print a link-local peer. The local address is `local_address` on the receiving half, returning `Result<SocketAddress, IoError>` with the new origin 10, instead of a field of `AcceptedConnection`, a query on `TcpConnection` or on each half, or an infallible query, each refused with its reason in the node.

## 2026-10-13 A split-dispatch frame slot whose contents never cross a transfer belongs to each part

Nodes: compiler/match-dispatch-lowering

Owner-approved: On the shared status board on 2026-10-13, written in Chinese, the owner chose option A, "approve; I write the design-tree change log, mark the PR ready and hand it to the coordinator's merge queue" (translated), on the card "approve Whitefoot#405's change to the design tree: in split dispatch, frame slots whose contents do not cross a transfer between parts belong to each part (head commit 3605cbec0640)?" (translated), whose background stated the changed shared-frame decision, the added refused alternative and the Halo fib(32) measurement.

Summary: A frame slot of a split `loop { match }` stays in the shared frame only when its contents cross a transfer between parts (the outer function's call into dispatch, a part's tail call or a part's return) or its address can reach another part; every other slot belongs to each part that uses it. The join after a `match` is copied into every arm, so the refused rule of keeping a slot local only when exactly one part uses it put the join's slots in the shared frame and cost Halo 14 dead stores per Lua call; with the new rule Halo's fib(32) fell from 862.53 to 841.53 executed instructions per Lua call ([the join's slots in each arm](../research/investigations/halo-call-path/DESIGN.md#the-joins-slots-in-each-arm)). Slots holding an element address stay shared because the analysis does not track derived addresses.

## 2026-10-13 A range postcondition states that an element is unchanged and reads entry versions

Nodes: compiler/range-judgment, language/checks-and-proofs, language/checks-and-proofs/range-facts

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the specification revision and design-tree change of Whitefoot#395 at commit 26f62c5fd?" (translated), including `unchanged` becoming a reserved word; the rule text is unchanged since that commit, only renumbered from v0.136 to v0.138 because main reached v0.137 first.

Summary: A range postcondition may read a written reference parameter's entry version through `entry(p)`, and the new one-sided `P unchanged` proposition says an element position at exit is the version it had at entry, for any element type and without an equality operator. A whole-element read identifies a storage version and a copy is a fresh version keeping only value projections, which closes the copy-back hole the first review found. Callers expand a callee's `unchanged` only for reads already present, inside the existing two-round instantiation bound. It is motivated by Snowghost's growth and append helpers, whose callers lost every fact about old elements, including type invariants of elements that own a Box.

## 2026-10-13 A const argument is judged where it is written; a symbolic integer constant keeps its exact type

Nodes: language/generics, compiler/checker-facts

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve the specification revision and design-tree change of Whitefoot#390 at commit c80159911?" (translated), whose background listed the added generics decision (a const argument is admitted when each name in it has exactly the parameter's integer type and its value lies in that type's range, judged at the argument when it names no const generic and at each concrete instance when it does, with six refused alternatives) and the changed reason of the checker-facts decision that a symbolic integer constant keeps its declaration's identity and exact type.

Summary: A u8 const parameter given 300 was truncated to 44 in code generation while the checker reasoned from the written type's range facts, which allowed an out-of-bounds read. A const argument is therefore admitted only when its names have exactly the parameter's integer type and its value lies in the parameter's range, judged where the argument is written or, for an operation over a const generic, at each instance, where the unsigned 64-bit domain is already judged. The refused alternatives are checking only at instantiation, requiring literals to carry the exact type, restricting const parameters to u64, admitting narrower names, and two ways of admitting operations over names of other types. The checker-facts decision keeps its choice and now gives the sharper reason: a use taking its consumer's type would read a const generic with bounds its own instances never checked.

## 2026-10-12 Source calls the restricted snapshot export under a held contract

Nodes: compiler/completion-runtime, compiler/parallel-lowering, compiler/prelude-records, compiler/structured-emission, language/contracts, language/contracts/held-observations, language/system-interface, language/system-interface/snapshot-export

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Ming-Research/Whitefoot#367 (head commit bb4fa03b8) changing the specification and the design tree so that Whitefoot source can call the restricted fork snapshot export, with the new general held contract HOLD-1?" (translated), whose background listed the rule-by-rule table (HOLD-1, SNAP-1, SNAP-2 and SNAP-3 added, twelve rules changed), the new reserved word `held` with 114 existing conformance case sources renamed and no verdict changed, the eight design-tree nodes with their proposed decisions, and the known limitation of conservative whole-block protection. The directions were the owner's choice of A on each of the cards gran-fork-callable-shape, gran-fork-held-contract and gran-fork-memory-promise on 2026-10-11. The approval also accepted the refusals of the conservative whole-block protection as a known limitation, recorded as board item gran-hold-cross-state-precision.

Summary: Source requests the snapshot through the ordinary generic host function `std::snapshot::capture_export` with one value-type argument, a prepared linear reserve, a whole-map reference and a sequence cut, instead of a user callback, a new statement or function kind, a privileged direct call or general source fork. An ordinary `requires held` clause names reference parameters whose referents share one caller-held atomic statement and stay unchanged at its effect point, instead of privileged operations or a direct lexical call; it belongs to a nonwaiting callable with no writes in its row, instead of borrowed outputs under a disjoint-from-all-held-states contract; only the named regions are protected against writes in the statement's whole block, instead of refusing every other write; origin facts are finite and forwarded symbolically, instead of scalar-history tracking, body inspection or runtime hold tokens; and an actual's held set may be a subset of the formal's, with the formal authoritative. The export excludes shared, frozen and host handles through a finite owned-type graph check, encodes typed logical values with the concrete type as schema and preserves floating-point bits, instead of copying native layouts or canonicalizing NaNs; records stream in bounded segments with record and stream completion markers and a confirmed child outcome, instead of treating EOF as success; a linear job owns collection and one confirmed reap, instead of one success flag; and the fork route is research-only, promising bounded encoder workspace and output quota while copy-on-write retention and cleanup time stay measurements. The compiler and runtime nodes follow: contracts hold effects plus optional held requirements, instead of the effect row alone; host boundaries share definitions where possible and use supplied specialized definitions where layouts are concrete, instead of universal sharing; the runtime prepares before holding, owns waitpid, drains before reap and is qualified for Linux x86-64 glibc; held-requiring calls are placed sequentially; and identical external declarations share one definition while inconsistent ones stop emission.

## 2026-10-12 A one-shot decision cell decides a kill against a held write

Nodes: compiler/waiting-contexts, language/ownership, language/waiting/shared-objects, language/waiting/shared-objects/frozen-objects

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Ming-Research/Whitefoot#364 (head commit 5991bc527) changing the specification and the design tree to add the one-shot decision cell DecisionCell to the prelude?" (translated), whose background listed the thirteen changed rules, that no existing conformance verdict changes, and the four design-tree nodes with their proposed decisions, including the revised rejection of atomic fields and lock-free cells. The direction was the owner's choice of A on card gran-kill-decision-cell on 2026-10-11.

Summary: A one-shot decision cell exposes only an Open, Written or Killed verdict through nonwaiting reads and competing claims, each with its own shared effect point and an absorbing winner, because deciding cancellation against an irrevocable step that holds shared keys requires the verdict to become visible before the statement ends without exposing the held state's contents, instead of publishing it at statement exit or exposing general atomic fields, which the shared-objects decision on mutable state now permits only for this separately decided control verdict. The cell is an opaque owning handle shared explicitly by retaining another handle, instead of reference-sharing permissions or a source-addressable atomic field. Guard admission and optional overlap use a declaration-derived decision-cell-free boundary covering contained types and callable parameters, instead of recognizing direct prelude calls or inferring effects from bodies. A frozen object's type contains no `Shared`, `SharedRead`, `DecisionCell` or host handle at any depth, instead of a shallow freeze. The runtime reuses the shared allocation and handle count with a private atomic 32-bit verdict, a sequentially consistent load for reads and one strong compare-and-swap from Open for claims, and requires an always-lock-free word atomic with no locking fallback, because a lock could wait while shared keys are held; this is a lock-free argument, not a wait-free latency promise.

## 2026-10-12 Conditional waits notify the oldest waiter whose wake test holds

Nodes: compiler/waiting-contexts, compiler/waiting-contexts/state-locks

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Whitefoot#377's change to the design tree? The change: conditional waits use registered wake tests; a write notifies only the oldest waiter whose condition may hold; a waiter that has waited longer than 1 ms gets one attempt first, and newcomers cannot take it ahead of it" (translated), whose background listed each changed and added decision of the two nodes and the four added refusals. The direction was the owner's choice of A on the card for design A, registered wake tests, on 2026-10-12.

Summary: A statement whose guard reads false registers a watch with a wake test of at most four comparisons over its object's own fields and fixed values, every other part of the guard counted as true, so a false test proves a false guard. A write to an ordinary object evaluates each distinct test once and notifies only the oldest watch whose test holds, instead of waking every watcher, because waking watchers whose guards stay false was the measured cost of the earlier oldest-only handoff; a map entry's write still wakes the map's watchers. A notified watch that has waited longer than 1 ms reserves the object's next attempt against statements holding nothing, a provisional threshold with its reopening condition, while holders of earlier objects, map-entry holders and cancel triggers pass to avoid deadlock. A notified retry that reads false or does not write passes the notification on, a holder's release rescans after writes during its hold, and a release carries its statement's write flag so read-only releases notify nobody. Watches sit in per-test buckets and the acquisition queue stores only its tail, freeing the slot for the reservation. On the 14900K, 50 waiters' longest wait fell from 534 ms to at most 1.34 ms against a 3.3 ms criterion, with run time 0.69 to 0.70 of the base; strict turns, bounded overtaking, oldest-only handoff, a releaser running guards and frozen foreign comparisons are refused.

## 2026-10-12 The gate runs for revisions that can merge

Nodes: compiler/verification

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Whitefoot#399 (head commit b8f67f29a423)'s changes to the design tree and the repository guidance, which make the gate run only for branches with an open PR, the main line and manual runs?" (translated), whose background listed the changed trigger decision, the opening and reopening runs' own concurrency group, the final job skipping on cancellation, the failed-query rule and the unchanged Linux and macOS scope.

Summary: The gate and the I/O host checks run for a push to the main line, a push to a branch with an open pull request created no later than the push's run, a pull request's opening or reopening, the event of marking one ready (the gate only) and a manual run, and one deciding job skips every other push, because the merge precondition needs only the gate of a revision that can merge, instead of every push, skipping branches by name, or pull request events alone, which GitHub does not send for a conflicting branch. An opening or reopening has a concurrency group of its own so it cannot cancel the run of a push that follows it; an opening skips when the branch has already moved, while a reopening always runs because pushes made while the pull request was closed were skipped. The final both-platforms job runs on `!cancelled()` so a superseded run leaves no red result beside its replacement, and a failed GitHub query fails the run instead of silently skipping checks or dropping macOS.

## 2026-10-12 A guard reaches no self-changing host handle; an IoError's class description; what concurrency promises about progress

Nodes: language/parallelism, language/system-interface, language/waiting/shared-objects

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Whitefoot#392 (head commit 70aca3925)'s specification v0.136 change and three design decisions?" (translated), whose background listed the three decisions: a guard reads no self-changing host handle, listed in a specification table instead of a declaration marker; the class description by variant alone; and the concurrency progress promise with its refused alternative.

Summary: A guard reads or writes no path that is or holds a self-changing host handle, and PRE-2 lists those handles in one table instead of marking their types, because a guard is woken only by writes and these handles change with no write. `error_copy_class_description` describes an `IoError` by its variant alone, ignoring its code and origin, through PRE-2's class-to-code table. Concurrency promises no failure that one driver would not show: apart from the driver count a program reads, an execution on several drivers is one the language permits on one; a context that does not wait eventually takes its next step while every context keeps reaching its completion or a wait; and a program in which every unfinished context waits for a false guard or another context, with no host operation outstanding, may be stopped with a report on any number of drivers, which the runtime does. It does not promise freedom from deadlock, because the owner set the bar at behaviour equal to or better than one thread; refusing programs whose guard may never become true is rejected, since whether a guard eventually holds depends on what other contexts do at run time.

## 2026-10-12 Cache keys carry no host path

Nodes: compiler/incremental-compilation

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve" (translated), on the card cache-key-logical-identity, "approve the design tree decision that cache keys contain no host path? (Whitefoot#383, head commit 1821dc02d42d)" (translated), whose background listed the new decision and the new Rejected item.

Summary: No build-cache key contains the host path an invocation read a record from; a key identifies each record by its stable resolved module identity and logical path with the content its query reads, and a recorded rejection is reused only while the host paths its diagnostic prints are unchanged, because a graph reached through a relative path, an absolute path or a path with a `..` component is the same input whose acceptances and built modules should be reused, while its diagnostics must still name this invocation's paths. Keying every verdict on display paths, which rebuilt an unchanged graph whenever the spelling changed, is replaced; rewriting the paths inside a recorded rejection's text is rejected because a rendering quotes several paths in free text beside quoted source.

## 2026-10-12 A heap reading loads the pool counter without the pool lock

Nodes: language/system-interface/memory-statistics

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Whitefoot#381 (head commit d83539e29)'s change to the design tree? The change: reading memory use no longer takes the memory pool's lock, and the pool's total becomes an atomic on a cache line of its own" (translated), whose background listed the narrowed allocation-accounting decision, the added pool-reading decision with its refused alternative, and the two 14900K acceptance runs.

Summary: The allocation-accounting decision now says only that the pool counter changes under its lock. A new decision has a reading load that counter without the lock, the counter being an atomic padded to its own cache line that only a lock holder changes with a relaxed load and store, because each stored value is exact when stored, so PRE-2's quiescent exactness and concurrent bound hold, while a reading under the lock wrote the lock's line on every driver. On the i9-14900K a loop of readings fell from 51.1 to 16.3 million per second in total from 2 to 8 performance cores under the lock and rose to 4.0 times its 2-core rate without it, and firn's GET on 8 performance cores became 40% faster against a 5% twin spread ([pool counter read without the pool lock](../research/investigations/memory-statistics/README.md#pool-counter-read-without-the-pool-lock)); reading the counter under the pool lock is refused.

## 2026-10-12 A released small KeySet stays as its thread's spare

Nodes: compiler/waiting-contexts/concurrent-map

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Whitefoot#378's change to the design tree? The change: when a KeySet is released, its small blocks stay as the thread's spare instead of returning to the runtime pool each time, and the memory account still counts them as released" (translated), whose background stated the reading that PRE-2's "released blocks retained by an allocator" covers the spare, the 128 KiB per-thread bound kept until the process ends, and the 14900K measurement.

Summary: A KeySet release still lowers the heap reading by exactly what `key_set_bytes` reported, but a store of at most 1,024 keys with an arena of at most 64 KiB may stay as the releasing thread's one spare, recorded as released, instead of always returning to the runtime pool, because the pool takes its one free-list lock on every driver and returning every release cost firn's two-core `MSET` a quarter of its throughput, which the spare recovers within twin noise; PRE-2's heap holding excludes released blocks an allocator retains. The refused alternative of a spare whose kept blocks stay in the reading is recorded, since its release would lower the reading by nothing.

## 2026-10-12 A call separates the places a callee's contract reads

Nodes: compiler/checker-facts, language/effects/call-site-check

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Ming-Research/Whitefoot#373 (head commit 4d8025bb6) changing the specification and the design tree?" (translated), whose background listed EFF-5's contract-read footprint with its kept and widened positions, EFF-2's pointer to it, and the two design-tree decisions in call-site-check.md and checker-facts.md.

Summary: Each place a callee's contract reads through a reference parameter joins the call's pairwise overlap comparison as a read supplied by that argument while staying erased proof syntax, because the callee's proof treats reference parameters as separate roots and the call must guarantee that separation for the storage its contract reads, instead of dropping the separate-root assumption and killing facts on every possibly overlapping parameter. Captured offsets of erased contract positions take call and position identities whose substituted expressions exist only in a temporary call-entry proof state, so the comparison reads the call's values without adding runtime captures.

## 2026-10-12 Cursor transport through mixed joins

Nodes: compiler/match-dispatch-lowering

Owner-approved: On the shared status board on 2026-10-12, the owner chose option A, "approve these three design tree changes" (translated), on the card lm-b1-design, "approve Whitefoot#371 (head 4ef89a503)'s change to the design tree node on match dispatch lowering, cursor transport at joins (B1)?" (translated), after choosing option B, "merge B1 as an exception" (translated), on the card lm-b1-adopt.

Summary: The element-address decision now moves the received address through joins whose incoming values are all the received index plus the same constant, where it required every incoming value to be the index. A new decision carries the address through a join that merges a constant step with an index from elsewhere and only tests that index below a bound: the test moves onto each incoming path, the stepping path moves the received address and the others form it from the run, merged by a pointer join, instead of forming the address from the run on every path or before the test. On the 14900K it raised the stage-3 wasm interpreter's CoreMark score 1.3% with Halo unchanged, below the 2% criterion; the owner kept it as an ordinary optimization. The ledger decision also prints how many joins carry the address.

## 2026-10-12 The runtime's driver count is an invocation input

Nodes: compiler/completion-runtime, compiler/waiting-contexts, language/system-interface

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Ming-Research/Whitefoot#365 (head commit 48abf5b2f) changing the specification and the design tree so that a program reads the runtime's actual driver count from Inputs.drivers?" (translated), whose background listed the WAIT-2 and PRE-2 changes, the three design-tree nodes with their proposed decisions, and that existing destructurings of Inputs bind the new field with their conformance verdicts unchanged. The direction was the owner's choice of A on card gran-driver-count-shape on 2026-10-11.

Summary: The invocation supplies the runtime driver count as the ordinary public u64 field `drivers` in `Inputs`, because a count fixed for the run is an execution input a program passes as an ordinary value, instead of a new function or a field reporting the requested configuration before runtime limits and host availability apply. The runtime selects and retains the count before calling the entry, probing the root kernel ring without starting helper or driver threads, then starts exactly that many driver roles on first need and stops with a report if a later role cannot initialize, instead of rereading configuration or CPU affinity on first spawn or silently starting fewer drivers; the driver-placement decision now refers to PRE-2 for the count. Only a root ring absent or refused by the pre-entry probe falls back silently to the blocking-helper adapter, while secondary-ring initialization follows the fixed count and a target failure after acceptance remains a fail-stop, because after acceptance a fallback would duplicate the operation and ignoring the error would strand it; the `MADV_DONTFORK` decision now refers to the same rule.

## 2026-10-12 A KeySet reports its retained heap bytes and a scan bounds their growth

Nodes: compiler/proof-query-context, compiler/waiting-contexts/concurrent-map, language/checks-and-proofs/automatic-facts, language/checks-and-proofs/requires-entry-contract, language/waiting/shared-objects/keyed-tables

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Ming-Research/Whitefoot#361 (head commit 5ea2664eb) changing the specification and the design tree so that a KeySet reports its retained heap bytes and a caller can use 'a scan grows them by at most limit' in proofs?" (translated), whose background listed the rule-by-rule table for the specification change, SHARE-1's cross-reference-only change, the one existing conformance verdict that changes (the MSR-5 case, from Reject(FN-9) to Run(42)), and the five design-tree nodes with their proposed decisions. The directions were the owner's choice of B on card gran-scan-retained-shape and of A on card gran-scan-retained-proof, both on 2026-10-11.

Summary: `key_set_bytes` is a read-only operation reporting a key set's heap holding, including unused capacity and exactly what release returns, with `map_scan_within` declaring unconditional monotonicity and an entry-plus-limit bound over it, because firn must prove its reservation accounting after temporary allocations end, instead of estimating storage from key lengths or changing `ScanStep`. A normal-return relation may add one own integer parameter with coefficient one to one side, because callers then prove both subtractions of the reservation account through an ordinary contract that user functions also use, instead of an operation-specific fact or a runtime check; the runtime keeping the account and a runtime check in firn are rejected. The window-transfer contract keeps its exact-length guarantees and does not admit a second entry measure on one side, because the chosen extension adds a scalar parameter, not a measure, and a caller reads the destination's exact length after the call. The sum is an internal term in the existing relation and proof path, with operand support union, affine expansion and immutable bound images, instead of a second publication domain or a scan-specific rule. `key_set_bytes` sums the host-granted capacities of the item/index store and the byte arena and every release returns both to the runtime pool, instead of counting only occupied bytes or caching a set's allocations in a thread-local spare; the cost of removing that cache is unmeasured.

## 2026-10-12 An IoError's host description is copied into a caller window

Nodes: language/system-interface

Owner-approved: On the shared status board on 2026-10-12, written in Chinese, the owner chose option A, "approve" (translated), on the card "approve Ming-Research/Whitefoot#362 (head commit f38c25590) changing the specification and the design tree so that std::io can copy the host's description of an IoError into a window the caller supplies?" (translated), whose background listed the PRE-2 addition of error_copy_description, its text-selection rules, the code and origin meanings per host, the one design decision in system-interface.md, and that merging without the musl run planned on card gran-io-error-text-shape is accepted. The direction was the owner's choice of A on card gran-io-error-text-shape on 2026-10-11.

Summary: An IoError exposes its complete host description through a nonwaiting ordinary function that copies into a proved destination window and returns the required length without writing when the window is too small, using C-locale POSIX text, US-English Windows system messages as UTF-8, fixed texts for code-less and synthesized conditions, and a distinct unavailable result, because diagnostics need the host's explanation while the caller keeps storage ownership and ambient locale must not select the bytes; an allocated writer-visible string, truncation, changing the process locale and formatting only the portable error class were rejected.

## 2026-10-12 Bool range guards, operation relations and `take_back` images

Nodes: compiler/range-judgment, language/checks-and-proofs/range-facts

Owner-approved: On the shared status board on 2026-10-12, the owner chose option A, "approve" (translated), on the card proof-bl-range-v0128-approve, "approve the specification amendment v0.131 and the added design tree decisions in Ming-Research/Whitefoot#366 (head 4f881b446)?" (translated), whose background summarized every added and changed decision and the refused alternatives.

Summary: range-facts adds three decisions: a range guard may be one Bool datum, because writers guard on the same field and its tag is already a versioned integer read; an S7 operation the walk does not name exactly carries its S7 row's relations, because both judgments share one table and v2h's jump-table index needs it; `take_back` hands over the removed element's image, because moving a prepared element must keep its proved facts. range-judgment adds that ordinary entailment records the operand intervals S7 read at each operation in the proof receipt (proof-receipt 3), which the walk uses to build those relations, instead of the walk computing its own intervals, receiving derived relations or rerunning entailment; its first decision now says the walk retains only those intervals beyond the ordinary evidence.

## 2026-10-12 Paged shares the empty header and grows a small first page

Nodes: compiler/storage-representation, language/data-model/storage-shapes

Owner-approved: On the shared status board on 2026-10-12, the owner chose option A, "approve" (translated), on the card paged-small-design-approve, "approve Whitefoot#363 (head 6127336ed)'s design-tree changes: Paged shares the empty header, page 0 grows step by step, and the two rejected approaches are recorded?" (translated); the direction was the owner's choice of B on the card paged-small-owners on 2026-10-11.

Summary: The shared read-only empty header extends to Paged, and a positive-capacity Paged allocates page 0 at the least power-of-two element count covering its capacity, capped at B, replacing and copying it only while growth exceeds that count before B, because Snowghost's many empty and tiny Paged owners paid 89,038 extra header allocations and 100,466 extra full pages while shift-and-mask addressing stays unchanged and all replacements together copy at most B - 1 elements. Paged growth may therefore relocate only page 0 before it reaches B, with full pages kept in place, and a future page-adoption operation would adopt only full pages. A fixed smaller page 0 with non-uniform indexing (a compare and branch on every element address) and full first pages with per-owner headers (leaving Snowghost to route around the gap) are rejected. The storage-shapes decision on whole-storage effect entries now states overlap only and leaves fact survival to the relocation classification approved for Whitefoot#352.

## 2026-10-12 Storage-role facts, in-place looping consumers and source-independent transfers

Nodes: compiler/backend-facts, compiler/checker-facts, compiler/payload-enum-layout, compiler/storage-placement

Owner-approved: On the shared status board on 2026-10-12, the owner chose option A, "approve" (translated), on the card lm-357-design-approve, "approve Whitefoot#357 (head 4c9a3e47f)'s design-tree changes: alias facts, looping callees reading parameters in place, field-wise transfers from every source (with #351's tag prefix), and the two rejected approaches?" (translated), and option A, "merge #357 and split the remaining slowdown into its own item" (translated), on the card lm-357-accept-split.

Summary: Whitefoot#344 and #345 slowed Halo's concat and Snowghost's edits. Compiler-owned window length, capacity and head words, Paged directory entries, Box owners and explicit source scalar writes receive storage-role TBAA, and reads through a read-only reference parameter whose effect row covers its whole state receive alias scopes that a whole-state writer's header writes exclude, so LLVM keeps window metadata in registers across element writes; lowering records declared whole-state reads and the absence of writes for those scopes without changing any judgment. A body that is only one window placement primitive is expanded at a caller holding a read-only owner scope. A looping callee reads an immutable indirect own parameter in place, because Halo's node_find materialized its key only because the consumer check excluded loops. Structs and enums of at most 128 bytes and 16 granules are transferred field by field from every source, unions after replacing the tag with #351's common tag-and-padding prefix, because limiting granules to values the same function had just stored restored wide loads across separately stored caller fields (Halo concat 1.174, string-key 1.300). Whitefoot's own IR-budget forced inlining is rejected: it forced 44% of Halo's functions inline, grew text by 25.7% and still missed the target. Snowghost's word and sentence edits remain 6-11% slower than before #345 because small accessors returning records by value are no longer inlined; that remainder is a separate item.

## 2026-10-12 A range reference's referent is a run, not a value

Nodes: language/ownership/range-reference

Owner-approved: On the shared status board on 2026-10-12, the owner chose option A, "approve" (translated), on the card proof-bl-range-referent-approve, "approve the TYPE-7 amendment and the added design tree decision in Ming-Research/Whitefoot#369 (head 3cd31ceb8)?" (translated), whose background summarized the added decision and its refused alternatives.

Summary: The referent `r^` of a range reference names the run and is admitted only as the base of an element subscript, a range step and its `len` measure, so `&r^` and every other use are refused with a repair, because the complete-run borrow was typed as one element while it named the run and let two places of different types share one proof term. Forming a second range reference from `&r^` and giving the borrow the first element were refused: the first duplicates `let q = r;` and nothing in the spelling selects the second.

## 2026-10-11 Payload enum tags sized by variant count

Nodes: compiler/payload-enum-layout, compiler/storage-placement, compiler/tag-only-lowering

Owner-approved: On the shared status board on 2026-10-11, the owner chose option A, "approve" (translated), on the card wfbl-06-01-351-approve, "approve Whitefoot#351 (head 80c1d9b06)'s enum tag width design changes: two added and four changed decisions?" (translated), whose background quoted every added and changed decision verbatim.

Summary: Payload enums and tag-only enums of more than two variants use the smallest of 8, 16 and 32 bits that represents their variant ordinals, keeping the tag first and fields in declaration order, because count-sized tags reduce stored size within OP-9's unchanged ceilings; Halo's instruction Cell shrinks from 12 to 8 bytes. A union's carrier, initialization and bounded transfer combine the tag with the leading padding common to every variant into one 1-, 2- or 4-byte prefix, because exposing that gap as a separate three-byte interval slowed Halo by 5-11%, instead of widening the physical tag or moving the padding separately; with the prefix the 14900K retest ratios were 0.983-1.016. Union layout, memory-only transfer and the bounded struct transfer follow the count-sized tag and the prefix, their other content unchanged.

## 2026-10-11 Growth keeps length and filled-element facts

Nodes: compiler/checker-facts, language/checks-and-proofs/automatic-facts, language/checks-and-proofs/range-facts

Owner-approved: On the shared status board on 2026-10-11, the owner chose option A, "approve" (translated), on the card paged-grow-352-approve, "approve Whitefoot#352 (head 174c2cd36)'s specification and design tree changes: keep facts on length and filled elements across growth (grow, grow_paged)?" (translated), whose background quoted every added and changed decision and Rejected item verbatim.

Summary: Growing a boxed Slots or Paged window preserves facts supported by its length and filled elements while capacity and invalidated-reference support die and the whole-cell row stays, because growth moves storage without changing those values; per-element equality postconditions, a capacity-only effect row and re-proving facts in a loop were rejected. The checker marks canonical growth calls' proof write events as relocations, keeping their full resolved write places, and one support classifier applies the mark to every fact component and range version. The range walk places growth by that classification next to `place_back` and `take_back`.

## 2026-10-11 The gate runs macOS where it decides a merge

Nodes: compiler/verification

Owner-approved: On the shared status board on 2026-10-11, written in Chinese, the owner chose option A, "approve" (translated), on the card wf-gate-368-approve, which asked "approve the design-tree change in Whitefoot #368 (head f6d7da395) recording that the gate's macOS jobs run only for ready pull requests, main and manual runs?" (translated); the direction was the owner's choice of A on the card coord-gate-macos-queue the same day.

Summary: The hosted gate runs every group on Linux for each push and adds macOS for a push to a ready pull request, the ready event, main and a manual run, and a final job passes only when the revision's latest check runs show every group green on both platforms, because macOS jobs waited far longer than Linux jobs for hosted runners in busy hours while a macOS-only fault must still be caught before the main line ([macOS runner queue](../research/investigations/test-economy/time-budgets.md#macos-runner-queue)). Both platforms on every push with sessions asked to push less was rejected because nothing enforces fewer pushes.

## 2026-10-11 Goal data admit integer terms by the place as written

Nodes: compiler/checker-facts

Owner-approved: On the shared status board on 2026-10-11, written in Chinese, the owner chose option A, "approve; I then write design/log.md, mark the PR ready and ask the coordinator to queue it" (translated), on the card "approve Ming-Research/Whitefoot#358 (head 11fa213a5) adding this decision to the design tree node compiler/checker-facts?" (translated).

Summary: The checker admitted writable fields below a subscript as ENT-2 terms when a constructor or call result was placed into indexed storage, accepting eight programs the specification rejects. Carried values are now published only when their target place as written is admissible, and a goal datum carries its written place as an admission annotation outside its typed identity: one canonical goal per identity keeps whole-goal truth, so a `+defined` guard or Boolean fact still crosses spellings, while integer projection and normalization belong to one admission view per spelling, so a numeric relation admitted through one spelling cannot reach an inadmissible one. Refusing the goal datum of an inadmissible indexed field was rejected because it removes the value identity that a guard on a writable indexed field and a readonly field reached by struct-equality projection need.

## 2026-10-11 Freeing moved map tables once their statements end

Nodes: compiler/waiting-contexts/concurrent-map

Owner-approved: On the shared status board on 2026-10-11, the owner chose A ("approve") on the card gran-reserve-reclaim-approval, which asked, written in Chinese, "approve Whitefoot#355's changes to the design tree design/compiler/waiting-contexts/concurrent-map.md?" (translated) and quoted the added publication-lifetime decision, the two added rejections and the replaced reserve-release decision verbatim at head 5a4a19657.

Summary: An executor's map user kept its table publication after its statements ended and only a table switch reclaimed moved tables, so a moved table could stay pinned and firn's reserve release kept answering zero while over its memory limit. Users now keep their publication as an address token, and reclamation protects a retired table only while a matching entry-map user is active or the whole-map gate is closed, word maps keeping publication-only protection; a reserve release also detaches and frees the retired tables no statement uses. Releasing only the spare, which never advanced reclamation, and clearing the publication at every statement exit, which added two locked operations per x86-64 statement, were rejected; single-thread entry reads were unchanged within 0.1% on the 14900K ([measurement](../research/investigations/concurrent-map/DESIGN.md#freeing-moved-tables-once-their-statements-end)).

## 2026-10-11 Recursive effect-row repairs widen by argument suffixes

Nodes: compiler/rejection-payloads

Owner-approved: On the shared status board on 2026-10-11, written in Chinese, the owner chose option A, "approve; I then write design/log.md, mark the PR ready and ask the coordinator to queue it, and notify firn after the merge and release" (translated), on the card "approve Ming-Research/Whitefoot#346 (head 12f9482b5) changing the design tree node compiler/rejection-payloads?" (translated).

Summary: For a function recursing along a Frozen or Box tree, EFF-2's suggested row grew by one level each round and never converged. Acyclic repairs keep their covered-entry removal and their separate uncovered entries, now stated as a decision of their own. For a recursive component identified by source declarations, a growing parameter-cycle edge adds the complete argument path it supplies, such as `writes(root.inner.next.Some.value)`, instead of merging growing paths at their longest common prefix, because the merged `writes(root.inner)` makes EFF-5 refuse a recursive call that passes a sibling path as a separate read. The proposed component rows are checked by the ordinary checker before any repair is printed, and a failed validation omits the repair as DIAG-1 permits; firn's recursive lookup compiles with the suggested `reads(root.inner)`. The rejected merge is now stated for acyclic entries.

## 2026-10-11 References to compile-time measures point at shared constants

Nodes: compiler/storage-representation

Owner-approved: On the shared status board on 2026-10-11, written in Chinese, the owner chose option A, "approve; I then write design/log.md, mark the PR ready and ask the coordinator to queue it" (translated), on the card "approve Ming-Research/Whitefoot#359 (head f03ba8de1) adding this decision to the design tree node compiler/storage-representation?" (translated).

Summary: The specification admits a readonly reference to a prelude-declared measure such as `&source^.inner.len`, but a constant-capacity container keeps its compile-time measures out of memory, so the reference had no address. Such a reference now lowers to a private unnamed_addr read-only constant holding the u64 value, one per distinct value in each emitted module, because the measure never changes for the owner's lifetime and the language observes no reference address. Adding the word to every constant-capacity header was rejected because it enlarges every fixed container, which matters most on weak embedded targets, and refusing the borrow would narrow what the specification admits.

## 2026-10-11 Joins at implicit bounds record implicit evidence; delivery tests derivability

Nodes: compiler/checker-facts, compiler/incremental-closure

Owner-approved: On the shared status board on 2026-10-11, written in Chinese, the owner chose option A, "approve" (translated), on the card lm-c3-353-approve, which asked "approve Whitefoot #353 (head 640014c4c) and its three design decisions: the join shortcut, the conditions for sharing a proof, and delivery judging redundancy by derivability?" (translated) and quoted the three decisions verbatim.

Summary: At a branch join the checker built, for every pair, a proof whose parents were all N predecessors, so doubling the arms multiplied checking time about tenfold. A join now first reuses a shared explicit proof every non-contradictory predecessor independently selects, and otherwise stops at the first contributing input that reaches the pair's implicit-only closed bound and records an implicit derivation, because every closed state already entails the implicit facts and their closure, so ENT-5's weakest common bound cannot exceed it. Bounded relation delivery judges a candidate redundant by exact derivability from implicit facts instead of by the ancestry of its chosen proofs. No program's verdict changes; on the 14900K the synthetic 640-arm sequence checks about 69 times faster, v2h is unchanged and Halo about 2% faster.

## 2026-10-11 Copy struct destructuring and the prelude's release

Nodes: language/ownership/copy-classification, language/ownership/linearity

Owner-approved: On the shared status board on 2026-10-11, written in Chinese, the owner approved the item request "approve Whitefoot #341's specification v0.126 changes and two design decisions: GRAM-4 makes `move` optional on the right of a destructuring let, judged by OWN-1 from the value's class; PROV-6 renames the destructuring consume to struct destructuring, a copy value's destructuring copies its fields and leaves the original usable while affine and linear values still need `move` and are consumed, and early release reads 'the prelude supplies this function as `release`'; PRE-1 adds `fn release<T: drop>(value: T) -> result: unit pure;` at the end of its declarations and preorder; FORM-2, CALL-4, MOD-5 and MSR-3 follow the rename without change of meaning; two new ownership decisions: copy destructuring without `move`, and the prelude's ordinary consuming function `release`" with "agreed" (translated).

Summary: Struct destructuring takes a bare copy place and copies its bound fields while leaving the source live, affine and linear operands keeping `move`, because a struct of copy fields otherwise could not be destructured and OWN-1's repair produced a grammar rejection; redundant `move` on copy values and destructuring confined to noncopy structs were rejected. The prelude supplies the ordinary consuming function `release<T: drop>`, because firn wrote the same empty consuming function three times; block statements and per-project definitions were rejected, and the separate early-release mechanism stays rejected.

## 2026-10-11 Destination results read their inputs in place, and small values move by layout granules

Nodes: compiler/storage-placement, compiler/payload-enum-layout

Owner-approved: On the shared status board on 2026-10-11, written in Chinese, the owner answered "agree" (translated) on item lm-bl-frame-store-forward to the request "approve #345's three design decisions: (1) storage placement: a function returning its result through a destination pointer keeps reading a by-value aggregate parameter through the caller's pointer until it may be changed, and takes a private copy only on the path that may change it, before the change (writing the result destination counts as a possible change); (2) storage placement: whole-value copies of small structs (at most 128 bytes and 16 granules) are split by field width; (3) payload enum layout: union-laid-out values are copied in granules at every variant's field boundaries, falling back to one memmove for pointers, one-bit leaves and oversized cases" (translated). The direction was the owner's choice of A on the card lm-dec-store-forward on 2026-10-10.

Summary: Halo's frames and register values were written field by field and read back by 16-byte loads that store forwarding cannot serve. A definition returning through a destination now reads an immutable by-value aggregate parameter through the caller's pointer and captures it privately only on a path that may invalidate it, counting every write of the result destination as one because the caller may pass the same storage; this removes `table_get`'s key copy. Stored structs of at most 128 bytes and 16 granules move leaf by leaf at their own widths, and union enum values move by the intervals between every variant's leaf boundaries, capturing every source granule before any destination store. On the 14900K all seven Halo kernels got faster (fib 0.955, integer-table 0.858, twin within 0.8%) ([Halo timing of both steps](../research/investigations/in-place-parameters/DESIGN.md#halo-timing-of-both-steps)); LLVM still merges two adjacent 8-byte Frame fields into one 16-byte load, so the frame stall is only partly removed.

## 2026-10-11 A scan bounded by the heap it may grow

Nodes: language/waiting/shared-objects/keyed-tables, compiler/waiting-contexts/concurrent-map

Owner-approved: On the shared status board on 2026-10-11, written in Chinese, the owner approved the item request "approve #343: the three changes of the specification (SHARE-1 adds map_scan_within, PRE-1 adds ScanStep, one sentence of MSR-1) and the two design tree decisions; also raise io-hosts' linux-asan-ubsan budget from 10 s to 20 s" (translated) with "agreed" (translated), after choosing option A on the card "how can map_scan give a bound a caller can rely on before it allocates?" (translated) on 2026-10-10.

Summary: A byte-bounded scan is a separate `map_scan_within` returning `Next` or `Needs`, with `map_scan` unchanged, because a caller budgeting heap needs whole-position progress and the exact budget of an indivisible first position before anything is copied, instead of turning the count hint into a bound or returning an unchanged cursor silently. The runtime preflights whole positions without allocating, simulates the key set's growth with fresh allocations and allocates its exact sort workspace only after admitting a prefix, because gathering or sorting an unaffordable position would itself exceed the bound and a thread-local spare could change the answer, instead of copying first and testing the final heap delta or discounting held spare storage; the repeated reads within a colliding home this costs are unmeasured. Two existing concurrent-map decisions now name `map_scan` as their subject, their content unchanged.

## 2026-10-10 Empty contiguous runtime windows share one header

Nodes: compiler/storage-representation

Owner-approved: On the shared status board on 2026-10-10, written in Chinese, the owner chose option A on the card "can a capacity-0 Box<Slots/Ring/Array> avoid allocating heap memory? (changes STOR-1)" (translated).

Summary: An empty runtime-capacity Array, Slots or Ring Box points at one read-only shared header that release and retake recognize, because Halo's binary-trees spent at least 25.6% of its time in glibc malloc and free with a capacity-0 header allocated per table and Rust's `Vec::new` and PUC Lua's dummynode allocate nothing; a null cell pointer tested on every header read and a fat Box carrying its header were rejected. The one-allocation owner, `grow` and small-block copy decisions now state the capacity they apply to: positive-capacity growth from the shared header always takes a writable block, including for a zero-stride element whose size equals the header's.

## 2026-10-10 Lazy syntax paths and descendant index, shared declaration reads and indexed generic provenance

Nodes: compiler/typed-syntax-access, compiler/generic-validation-scope

Owner-approved: On the shared status board of 2026-10-09, written in Chinese, the owner approved the item request "approve #305's two design decisions: syntax views build node paths only when used, and declaration reads of the modules of one resolved unit share one adjacency; generic argument provenance is indexed by (substitution, parameter), still taking the minimum source position" with "agreed" (translated); and on 2026-10-10 the item request "approve #305's second-round design decision: a syntax view builds, on its first descendant query, a preorder table of subtree intervals and per-kind node lists that later descendant queries read" with "agreed" (translated).

Summary: A borrowed syntax view builds its node paths and reverse lookup on the first path query, and the declaration-read queries of one resolved unit share immutable adjacency and module roots while keeping separate traversal state, instead of each module rebuilding a full view only to count entries. Generic argument provenance is indexed by the ordered substitution without its region axis and by parameter key, keeping the minimum source-node index, instead of scanning every recorded site. A syntax view also builds a preorder descendant index on its first descendant query instead of walking the subtree on every query. None of these changes a judgment, diagnostic, path or read set; with a stack array for missing bound slots the first round takes Halo's `pkg::vm` check from 8.701 to 7.729 s on the 14900K (0.888, twin 1.001), leaving the wasm interpreter and the arm series within twin spread ([check-time](../research/investigations/check-time/DESIGN.md#halos-profile-and-the-first-cost-reductions)), and the second round, with direct declaration lookup in effect projection and reused affine scratch, from 7.165 to 6.358 s (0.887, twin 1.000) ([second profile](../research/investigations/check-time/DESIGN.md#the-second-profile-and-three-further-reductions)).

## 2026-10-10 Driver handoff: idle drivers borrow, a spare takes a computing driver's role

Nodes: compiler/waiting-contexts, compiler/waiting-contexts/bounded-waits, compiler/waiting-contexts/concurrent-map, compiler/completion-runtime

Owner-approved: On the shared status board on 2026-10-10, written in Chinese, the owner answered "agree" (translated) on item firn-gap-ctx-starve to the request "approve two things of driver handoff (#335 and #336): (1) the cost criterion counts as met: throughput within 3% in all 12 cells; p99 equal in 11 cells; the one cell, mset at depth 16 on 2 cores, has about plus or minus 20% measurement noise and shows no increase (paired median 1.006); (2) the design-tree changes, with their provisional marks removed: in waiting-contexts a driver becomes a role that threads can take over; bounded-waits adds idle-driver borrowing (step 1) and handing a whole role to a spare thread (step 2); concurrent-map numbers users by thread; completion-runtime drops COOP_TASKRUN from io_uring" (translated). The plan, D first then whole-role transfer, was the owner's choice of A on the driver-handoff card earlier the same day.

Summary: A context that computes without waiting no longer leaves its driver's deadlines and published completions unserviced: an idle driver borrows the computing driver for one bounded pass over due sleeps and terminal records, and with no idle driver a monitor hands the whole driver role to a spare thread from a pool of at most twice as many threads as drivers, the displaced thread giving its context back when it next suspends. Map users are numbered by thread because a displaced thread can still be inside a statement, and rings drop cooperative task run so a replacement can reap them. A 100 ms timer beside a two-second computation now fires at about 0.103 s on one or two CPUs, and firn's throughput stays within 3 percent.

## 2026-10-10 Runtime-capacity contents are never exchanged in place

Nodes: language/ownership/exchange

Owner-approved: On the shared status board on 2026-10-10, written in Chinese, the owner chose option A on the card "can the contents of runtime-capacity windows (`a.inner` of type `Slots<T>` and the like) be exchanged with `swap`?" (translated).

Summary: An exchange is a place its type parameter takes, so a runtime-capacity window, a run of segments or a paged window, whose only home is a heap cell's content, is exchanged by exchanging the owning cells, because an in-place exchange moves one fixed-size value and these contents vary with their capacity; exchanging the cells' pointers or whole blocks was rejected because a content reached through a reference has no cell slot to rewrite.

## 2026-10-10 Rings stay out of fork children; the restricted fork capsule

Nodes: compiler/completion-runtime

Owner-approved: On the shared status board on 2026-10-10, written in Chinese, the owner answered "agree" (translated) on item firn-gap-fork-runtime to the request "approve PR #337's two new decisions in design-tree compiler/completion-runtime: (1) every io_uring mapping gets MADV_DONTFORK at ring creation, and a refused advice refuses the ring and falls back to the existing helper adapter; (2) a snapshot child forked inside a hold runs only a restricted capsule: signals reset by raw system calls, descriptors outside an allowlist closed, one fixed native encoder, exit by exit_group, the parent reaping it through a pidfd; and record the rejected alternative 'running ordinary runtime or Whitefoot code in the child', because the child inherits locks and allocator state of threads that no longer exist" (translated).

Summary: A forked child no longer inherits the parent's live io_uring mappings, so it cannot read or advance a queue the parent's ring still owns; a refused advice refuses the ring before any request uses it. A child forked for a snapshot inside a hold runs only a capsule whose every step is a raw system call or a fixed encoder over prepared memory, because it copies a multithreaded process whose locks and allocator may be held by threads absent from it; the process registers no pthread_atfork handler, and the parent keeps reaping ownership through a pidfd, or waitpid when the pidfd fails after the child exists.

## 2026-10-10 Frozen objects

Nodes: language/waiting/shared-objects, language/waiting/shared-objects/frozen-objects, compiler/frozen-representation

Owner-approved: On the shared status board on 2026-10-10, written in Chinese, the owner chose option A on the card "Should Whitefoot add a born-frozen shared type Frozen<T> with lock-free reads?" (firn-q-frozen-type): add Frozen<T>, created from a uniquely owned value, frozen from birth, transitively immutable, reclaimed by reference counting, read without an atomic statement anywhere; taking a snapshot back stays a managed-cursor protocol of the library (translated). The owner then approved, on the same board on 2026-10-10, the item request "approve the details of the Frozen<T> specification beyond card A (choosing A only set the direction): (1) the value is read through the readonly field `inner`; (2) the argument of `frozen_new` owes its struct's type invariants (TYPE-11, as for `shared_new`); (3) a `no_heap` program may use `frozen_new` as it may use `shared_new`; (4) the wording of PROV-6, STOR-3, TYPE-2 and OWN-1 becomes 'release and moves out follow only the fields an object owns; the handle does not own the frozen value'; (5) the first decision of the parent design node shared-objects narrows to 'mutable state'; (6) the new compiler design node compiler/frozen-representation: a lock-free pool block, an atomic handle count, and a frozen release class as a Box type kind" (translated).

Summary: The new node frozen-objects records `Frozen<T>`: a value moved into a frozen object by `frozen_new`, shared by `frozen_share`, read through its readonly `inner` without an atomic statement anywhere, and released with its last handle, because the persistent-dataset prototype could not read a node inside an atomic statement on its registry; and its transitive immutability, since a snapshot must not see a later write. It refuses relaxing the nested-statement rule for `SharedRead`, a `freeze` conversion of a shared object, a snapshot storage domain and relaxing the reserve's service-first abort. shared-objects now states that its atomic-statement access governs mutable state, since a frozen object is read without one. compiler/frozen-representation records the lowering: a lock-free pool block with an atomic handle count, modelled as the cell kind with a frozen release class (board item `proof-bl-frozen-nominal-kind` tracks a distinct kind).

## 2026-10-10 Symbolic validation reads summaries and renames canonical instances

Nodes: compiler/generic-validation-scope

Owner-approved: On the shared status board on 2026-10-10, written in Chinese, the owner approved the item request on "Halo's check still takes about 9 seconds": "approve the two changes to the design-tree node generic-validation-scope. First, symbolic validation analyzes only the callee components that publish postcondition summaries (candidate 10). Second, a renamed symbolic instance forms only its contract and copies its outcomes from the canonical instance (candidate 11)" (translated).

Summary: compiler/generic-validation-scope narrows symbolic entailment to the postcondition components of canonical generic bodies and, transitively, the callee components containing a postcondition, because a component without one publishes no summary a judged body could read. It qualifies the reuse rule for renamings and has a symbolic instance that renames its declaration's canonical instance one to one, with the same bounds and interface members, form only its contract and copy the canonical instance's outcomes, ordered after it in the postcondition schedule, because FN-2 checks a generic body once at its own symbolic instance. Re-checking those bodies took 95% of the body-check time in Halo's `pkg::vm` check. The two changes took that check from 8.84 s to 3.76 s on the i9-14900K with unchanged verdicts and LLVM, as research/investigations/compile-speed/DESIGN.md measures.

## 2026-10-10 Whole-value reads of a const item

Nodes: language/ownership

Owner-approved: On the shared status board on 2026-10-10, written in Chinese, the owner chose option A on the card "can a constant such as `const PATTERN: Array<u8, 97>` be copied whole into a local: `let text = PATTERN;`?": allow the whole-value read, which yields a copy, structs alike (translated). After the implementation narrowed the read to copy types, because a struct declared `nocopy` can be const-eligible, the owner approved the item request on the same board on 2026-10-10: "confirm limiting the whole-value read to consts of a copy type (a nocopy struct const keeps only partial reads)" (translated).

Summary: language/ownership adds the decision that a const item of a copy type is also read as a whole value, a copy into the reader's storage, because copying static read-only data changes no owner, and refuses restricting a const to its four partial reads, which forced element-by-element copies of templates.

## 2026-10-10 Statement groups keep their calls across an independent non-call statement

Nodes: compiler/parallel-lowering

Owner-approved: On the shared status board on 2026-10-10, written in Chinese, the owner chose A on the card "when a statement group meets an unrelated non-call statement, should the calls before and after it stay in one group?" (translated), whose option A read "cross the unrelated non-call statement: change as in PR #329, and change the design-tree decision, recording 'end the group at every non-call' as a rejected alternative because PAR-1 already proves the whole run pairwise independent" (translated).

Summary: Lowering kept a statement group's calls only up to the first non-call member, so two independent calls around an ordinary statement never overlapped although PAR-1 proves the whole run independent. The non-call statement now stays on the owning thread at its source position inside the group's window, checked against the group's calls with the release-and-borrow boundary, and a `set` that displaces a releasing owner counts as a release; ending the group at every non-call is recorded as rejected.

## 2026-10-10 Statement groups end before an implicit context await

Nodes: compiler/parallel-lowering

Owner-approved: On the shared status board on 2026-10-10, written in Chinese, the owner answered "agree" (translated) on item gran-p0-await-window to the request "approve #331's change to the design tree's parallel-lowering: a statement group also ends before a statement preceded by an implicit context await (reason: the await may suspend and resume on another driver, while the group's hand-outs and join belong to the original thread's task queue). Recommended: approve; it is required to fix a P0 defect on main, and waiting-contexts already assumes no suspension between hand-out and join" (translated).

Summary: Lowering inserts the await of a bound context's result before the statement that reads it without a new IR block, so a compute group could hand out a call, suspend at that await, resume on another driver and then join and release on the first thread's compute lane, whose state only its owner may write. A site preceded by an implicit await now ends the current group before it, restoring the waiting-contexts premise that no suspension falls between a compute offer and its join.

## 2026-10-10 Value equality

Nodes: language/data-model/tag-only-equality, language/data-model/value-equality, language/checks-and-proofs/range-facts, compiler/range-judgment

Owner-approved: On the shared status board on 2026-10-10, written in Chinese, after investigation #326 the owner chose option A on each of six cards: "which types can == compare, decided by what rule?" (structure decides, automatically); "can a struct with a float field use ==, and how do floats count in value equality?" (floats and types with a float part are not comparable; floats keep feq); "should eeq/ene merge into ==/!= and retire?" (merge and retire); "how does generic code use ==: is an eq bound needed?" (keep the bound, meaning copy with no float part, and admit opaque copy structs); "how do proofs use value equality: decompose by definition or an opaque predicate?" (decompose by definition); and "what happens to #323?" (rewrite it in place into the full implementation) (all translated).

Summary: tag-only-equality is retired into the new value-equality node, which records `==`/`!=` as one value equality over structurally decided equality types, opaque copy structs included; floats outside it; `eeq`/`ene` retired; the `Eq` bound for generic code; and proofs reading equality by the same definition, keeping the old node's rejected alternatives and refusing the range-clause-only expansion this branch first proposed. range-facts and range-judgment cite value equality for generic and non-generic range clauses and keep a by-value parameter's entry snapshot for postconditions; range-judgment adds the solver's single probe per run of rules sharing one guard list. Grounds are in [the value-equality investigation](../research/investigations/value-equality/DESIGN.md).

## 2026-10-10 Frozen dataset library and service-first snapshot retention

Nodes: language/data-model/frozen-datasets, language/data-model/frozen-datasets/retention-budget

Owner-approved: On the shared status board on 2026-10-10, the owner answered "choose A" (translated from Chinese) on each of cards firn-q-snap-budget and firn-q-snap-form.

Summary: Frozen datasets begin as an opt-in persistent library under existing ownership rules, with a new storage domain considered only after a prototype identifies an inexpressible operation and restricted fork retained as a possible backend. Snapshot reserve exhaustion aborts the attempt, preserves the previous authoritative base and log, and requires bounded cleanup and consumer-set pause/latency targets because service availability takes priority over persistence progress.

## 2026-10-10 Cite status board items instead of docs/todo.md

Nodes: compiler/code-alignment, compiler/downstream-releases, compiler/match-dispatch-lowering, language/checks-and-proofs/automatic-facts

Owner-approved: On the shared status board on 2026-10-10, written in Chinese, the owner answered "agree" (translated) on item coord-todo-wf to the request "approve wording edits to four design-tree nodes that change only their citations, not their decisions? ... Recommended: approve; only the place the citations point to moved" (translated).

Summary: The four nodes cite status board item keys where they linked to docs/todo.md, which this branch deletes because the project's TODO list moved to the status board; no decision changed.

## 2026-10-10 Small blocks copied on growth

Nodes: compiler/storage-representation

Owner-approved: On the shared status board on 2026-10-10, written in Chinese, the owner chose option A, "split by block size: copy a block smaller than 1 KiB into a fresh block on growth and keep `realloc` for larger blocks" (translated), on the card "Box<Slots> growth takes glibc's arena lock under several threads; how to fix it?" (translated).

Summary: `grow` reaches `wf__heap_retake`, which copies a block below 1024 bytes into a fresh block and calls `realloc` for larger ones, because glibc's `realloc` always takes the owning arena's lock and four workers queued on it in Snowghost's text preparation, while copying small blocks uses the per-thread cache; Halo's single-threaded integer-table and sort kernels kept #280's gain. Calling `realloc` for every size joins the rejected alternatives, and contention on larger blocks remains unmeasured.

## 2026-10-10 Owner slots ordered only against releases at or above them

Nodes: compiler/parallel-lowering

Owner-approved: On the shared status board on 2026-10-10, written in Chinese, the owner approved the request "approve the change to the parallel-lowering overlap-group boundary decision: an owner slot loaded during reference formation conflicts only with a release at or above that slot?" (translated).

Summary: An overlap group ends at a release that overlaps a loaded owner slot only when the release is at or above the slot, because storage below a Box slot lies in the block it points to and a release frees and writes only its own subtree; the full formation borrow recorded beside each slot keeps every other overlapping release ordered. Snowghost's sibling-field swaps in one element had been serialized by the symmetric prefix rule.

## 2026-10-10 Header-only construction of constant-capacity windows

Nodes: compiler/storage-representation

Owner-approved: On the shared status board on 2026-10-10, written in Chinese, the owner approved the request "approve the new storage-representation decision: when constructing a value containing a constant-capacity window, initialize only the header and value-bearing fields and do not zero the element slots past len?" (translated).

Summary: Constructing a value with constant-capacity Slots or Ring storage writes only headers and value-bearing fields, because WIN-1 makes slots past `len` unobservable and Snowghost's profile showed the whole-value zero fill of a short-lived 64-frame window as a large share of style computation; inactive enum payload zeroing and complete Array initialization are kept, and zero-filling the whole value was the refused alternative.

## 2026-10-09 Cancellation handles are droppable structs over shared handles

Nodes: language/system-interface/context-cancellation, language/system-interface/declaration-home, language/system-interface, language/data-model/opaque-struct, compiler/waiting-contexts/state-locks

Owner-approved: On the shared status board on 2026-10-09, written in Chinese, the owner approved the item request on "Whitefoot: a cancellation source cannot be put in shared state" that asked to approve PR #319's specification text and the changes to five design nodes (context-cancellation becoming droppable structs with three rejected alternatives recorded; declaration-home, system-interface, opaque-struct and state-locks made consistent) with "agree" (translated), after choosing option A' (A-prime) on the board card firn-wf-cancel-drop-card.

Summary: Cancellation sources and watches are droppable opaque structs whose private fields hold the cancellation state's shared handles, because that state is ordinary runtime memory and shared state must be droppable for a source to live in it, as wake generations need; their release is the shared handle's, through ordinary field-wise cleanup. Nodrop handles were rejected because they exposed only two forgotten-fire mistakes at compile time while keeping sources out of shared state, a host-specific nonempty release because the field-wise release needs no new rule, and droppable sources alone because a connection could still not obtain a new generation's watch. The neighbouring nodes now state that fielded opaque structs inherit their fields' release and that fieldless host handles keep an empty one.

## 2026-10-09 A map's reserve is released through the memory meter in std::process

Nodes: language/system-interface, language/system-interface/memory-statistics, compiler/prelude-records

Owner-approved: On the shared status board of 2026-10-09, written in Chinese, the owner chose option A of the card "with what effect does the operation that releases a concurrent map's reserve keep out of guards without spreading a write effect to every caller" (the release takes the memory meter and writes it), option A of the card "where does the release that takes the memory meter live: in the prelude or in std::process" (it moves to `std::process` and host functions may declare type parameters), and approved the item request asking to approve #317's compiler decision that a generic host function's instances share the host declaration's link symbol and refuse a boundary whose machine representation could depend on a type argument, together with the rewording that drops a stale count from an existing decision of the same node ("choose A", "choose A", "approve", translated).

Summary: v0.111's `shared_map_release_reserve` wrote the map's handle to stay out of atomic guards, which made every caller up a server's command path write the store although an atomic statement changes the same map under `reads`. The release now writes the memory meter, as `heap_in_use` does, since its answer is a drop in the heap reading, and lives beside it in `std::process` as `release_map_reserve`, the prelude not referencing host-module types. Host functions may be generic; each instance keeps its own checked signature and effect substitution and calls the one definition the build supplies, rather than a per-instance symbol the host would have to provide for every value type.

## 2026-10-09 Segment and page selectors as direct bases

Nodes: language/ownership/range-reference, language/checks-and-proofs/proof-identity

Owner-approved: On the status board on 2026-10-09, written in Chinese: after Snowghost's request that `s[i].len` and `s[i][j]` be admitted and the card asking how far the direct forms should extend, recommended option A, reads and writes for `Segments` segments and `Paged` pages alike: "choose A" (translated); then, after the card that presented the OP-4, REF-4, MSR-1, TYPE-9, GRAM-5, ENT-2 and ENT-3 changes, the two design decisions and the review findings: "choose A" (translated); in the paged session after the report of the CI-green PRs: "from now on I authorize you to merge every PR whose CI is green yourself, without updating the board and waiting for me" (translated).

Summary: Run-selecting places serve directly as bases of their length read and of element subscripts because they name exactly the place their borrow forms, so they add no proof or permission mechanism, instead of requiring a borrow before every length read or element access. Direct page selections and nonterminal page steps take index-step proof identity because they capture no extent and length writes kill their terms, while a page-reference borrow keeps per-formation identity because its captured extent survives growth.

## 2026-10-09 No merging or reordering of waiting calls

Nodes: language/effects

Owner-approved: On the shared status board of 2026-10-09, written in Chinese, the owner chose option A on the card "may `pure` merge waiting calls that change shared state?" (translated).

Summary: The merge-and-reorder licence of a `pure` row covers only calls that do not wait, because a waiting function's shared-object changes take effect in the execution's order and appear in no row; redefining `pure` and a backend-only exclusion were refused.

## 2026-10-09 Scientific float spelling

Nodes: language/surface-form/float-literals

Owner-approved: On the shared status board of 2026-10-09, written in Chinese, the owner chose option B on the card "canonical float spelling: change the compiler or the specification?" (translated).

Summary: A float's canonical spelling is chosen among scientific forms (one nonzero integer digit before an exponent) and the fixed form, by bytes and then lexicographic order, so the specification agrees with what the compiler generated and with how writers spell numbers; the rejected alternatives were generating the `0.5e3` forms the old rule selected and accepting every rounding decimal.

## 2026-10-09 Copied cells and helper-call updates in indexed reductions

Nodes: language/parallelism/loop-permission, compiler/parallel-lowering

Owner-approved: On the status board on 2026-10-09, written in Chinese, after the card that presented Snowghost's recount of 11 of 32 candidate loops permitted by v0.107 and recommended admitting the copied-cell spelling and updates made inside helper calls: "choose A" (translated); then, after the card that presented the four PAR-2 changes (copied cells, helper-call updates through an indexed summary, families identified by resolved storage, and the recombination argument), the two design decisions, the recount of 17 of 32 against the criterion of 16 and the review findings: "choose A" (translated); in the paged session after the report of the CI-green PRs: "from now on I authorize you to merge every PR whose CI is green yourself, without updating the board and waiting for me" (translated).

Summary: Loop permission admits a copied-cell accumulator operand and helper calls whose callee treats a reference parameter as an indexed accumulator, identifying families by resolved storage, because both preserve the per-cell order-independence argument and recover the six natural spellings that kept Snowghost below its criterion. Lowering gives every root with a call-updated family one private block per leaf with the root's storage shape and measures, all of that root's families in it, identity-filled for operations and filled with the constant's inverted-low-bit sentinel for marks, because a callee indexes the whole root by logical index and may read its measures, so a dense family slab cannot be passed; passing dense slabs or rewriting the callee are rejected ([lowering](../research/investigations/indexed-reductions/DESIGN.md#lowering)).

## 2026-10-09 The release/borrow group boundary uses proved separations

Nodes: compiler/parallel-lowering

Owner-approved: On the shared status board on 2026-10-09, written in Chinese, the owner approved the item request "approve adding 'with the same proved separations used by the parallel permission' to the parallel-lowering decision that keeps a released place and a borrowed place out of one overlap group" with "agree" (translated); earlier the same day, on Snowghost's card handing the owning-element serialization to Whitefoot: "choose A" (translated).

Summary: The overlap-group boundary that keeps a call releasing storage apart from a call borrowing it compares released and borrowed places with the separations the permission judgment proved for that ordered pair, because the unproved oracle it used serialized sibling calls on proved-disjoint ranges of an owning-element run (Snowghost's layout lost its 4-thread parallelism between releases 631d3ff and b2209fd); unknown roots and unproved overlap still split the group, and every member's borrowed and released places now come from the same statements as its footprint, which closes conditional-call and call-rooted-match members that recorded none.

## 2026-10-09 Guards observe cancellation through read-only shared handles

Nodes: language/waiting/shared-objects, language/system-interface/context-cancellation, compiler/waiting-contexts, compiler/waiting-contexts/state-locks

Owner-approved: On the shared status board on 2026-10-09, written in Chinese, the owner approved the item request on "Whitefoot: an atomic statement's guard can see cancellation" that asked to approve PR #304's specification text and the changes to the two design nodes (language/waiting/shared-objects and language/system-interface/context-cancellation) with "agree", and then the item request that asked to approve PR #304's changes to the two compiler design nodes (compiler/waiting-contexts: a host wait may also suspend for a shared-unit acquisition; state-locks: the cancellation state is protected by one ordinary shared unit, with an atomic mirror bit for host waits) with "agree" (translated), after choosing option A on the board card firn-cancel-guard-shape.

Summary: A general read-only handle, `SharedRead<T>`, joins `Shared<T>` as an atomic target with the same selections, identity and lifetime, and its read-only authority follows the resolved state root through aliases, descendants and call effects, because a guard must read state that no helper or alias can turn back into a write; a cancellation-specific target and cancellation interrupting a pending statement were rejected. `cancel_state` gives that view of a watch's cancellation state, and `cancel_fire` is a waiting held transition that wakes guard watches while host waits keep find-at-fire notification. The compiler keeps the cancellation state in one ordinary shared unit, publishing an atomic mirror for host waits during the held transition, and its waiting lowering suspends for that unit's acquisition as atomic statements do.

## 2026-10-09 Range facts below elements, route A and range type invariants

Nodes: language/checks-and-proofs, language/checks-and-proofs/range-facts, language/checks-and-proofs/automatic-facts, compiler/range-judgment, compiler/diagnostic-repairs

Owner-approved: On the shared status board of 2026-10-09, written in Chinese, the owner approved the item request "approve proof-facts (#315)'s specification changes (v0.112, rule by rule in the PR description) and design-tree decisions" with "agreed" (translated), covering the choices the owner made on the status board on 2026-10-08 and 2026-10-09 that the specification log entry for v0.112 lists.

Summary: Range facts read integer values below an element, a range type invariant replaces the decision that live storage carries no range fact across passes, ordinary obligations whose goals are range-term comparisons are proved by the range judgment while every other undischarged obligation keeps its ordinary verdict, `place_back`/`take_back` are placed writes, a computed give delivers its relations, instantiation runs two rounds, possibly aliased atomic targets that would establish a range type invariant are an unsupported capability for now, and a counted-element repair offers its range alternatives per row; grounds and measurements are in the range-field-terms, ordinary-range-obligations and range-type-invariants investigations.

## 2026-10-09 Selected call results produced in place and read-through snapshots

Nodes: compiler/storage-placement

Owner-approved: On the shared status board of 2026-10-09, written in Chinese: on the card asking whether the compiler may read a by-value array element directly from its source when the snapshot is only read and the source is unchanged until its last use, recommended option A, a compiler rule decided from checked effect facts with the language unchanged: "choose A" (translated); and on the item request approving the design decision of #310 that unobserved join parameters are removed before storage planning so a selected call result is written directly into its final place: "agreed" (translated).

Summary: Internal block parameters and their incoming arguments that no operand, scrutinee, return, drop or cleanup observes are removed before storage planning, because a continuing match carried every binding in scope and an unobserved duplicate kept a provisional call result and the selected result in separate storage, copying the whole value on the unchanged arms (Halo's `instruction_call`). A by-value snapshot that is never written or exposed reads through its source wherever checked effects prove the source unchanged up to the use, and a use that cannot read through copies from the source right before it on that path only, because Halo's `prepare` copied each called element before reading its tag; making writers borrow-match instead and making indexed by-value reads borrows were refused. Read-only facts now cover range and run parameters as well [CALL-1, REF-4]. In Halo's call path both copies are gone from the optimized IR ([read-through snapshots](../research/investigations/in-place-parameters/DESIGN.md#read-through-snapshots)).

## 2026-10-09 A payload-only keyed statement takes nothing for an absent key

Nodes: compiler/waiting-contexts/concurrent-map

Owner-approved: On the shared status board of 2026-10-09, written in Chinese, on the request on the item "a statement that accesses an absent key's entry allocates a node and then frees it", the owner approved both changes to this node: the new decision that a single-entry statement whose writes all pass through the `Some` payload takes no cell or node on an absent key and locks a present key exclusively, and the claim decision narrowed to writers that may make an absent entry present ("approve", translated).

Summary: A GET that refreshes an access stamp inside the entry's payload may write the entry, so it claimed a cell and built a node for every absent key and freed the node at unlock; on firn's GET miss workload on the i9-14900K that cost 12 to 20 percent of throughput against a build without the stamp. The checker now marks each single-entry target that can only write inside the `Some` payload, through its own writes, call rows and aliases taken from the statement's header, and the runtime then locks a present key exclusively and runs the block on the map's shared none slot for an absent one, the miss taking effect when the absence is observed, as the read path's does. With the stamp's rows narrowed to the stamp field, firn measured 0.99 to 1.04 of the stampless build's throughput. Deferring the node until the first write was refused because it still claims and unlocks a cell.

## 2026-10-09 A map's reserve is released on request without waiting

Nodes: compiler/waiting-contexts/concurrent-map

Owner-approved: On the shared status board of 2026-10-09, written in Chinese, after the explanation of what a map's moves and its kept reserve are, the owner chose option A of the card "what form does the operation take that releases a concurrent map's reserve array when memory is tight": a one-shot operation on the handle that returns the bytes released, an ordinary call needing no atomic statement ("choose A", translated).

Summary: `shared_map_release_reserve` frees the cells a map keeps for its next move of their size and answers their bytes. It only tries the map's own short lock and answers zero while a mover or a reclaim holds it, since its caller, a server over its memory limit, asks again on its next command; waiting would add a move to that command's latency.

## 2026-10-09 A moved map keeps spare cells only of its current size

Nodes: compiler/waiting-contexts/concurrent-map

Owner-approved: On the status board on 2026-10-09, written in Chinese, on the card asking whether the concurrent map should keep a moved table's spare cells only when they match the current table's size, recommended option A: "choose A" (translated); the same day the owner chose option A on Firn-wf's card counting the spare table in `heap_in_use`, which names this change.

Summary: A map whose size holds steady still moves between two warm tables of one size (12 ms against 111 ms for 2^22 cells at four threads), but the cells a growing table leaves behind are half its size and would serve only a move back to that size, holding up to half a table of memory idle that firn's memory limit counts. `reclaim` now keeps the newest freed cells only when they match the current table's size and frees a spare of any other size. Keeping every newest freed table and freeing every host-mapped table are kept as rejected alternatives.

## 2026-10-09 Cross-context cancellation of host waits

Nodes: compiler/completion-runtime, compiler/waiting-contexts, compiler/waiting-contexts/bounded-waits, language/system-interface/context-cancellation, language/system-interface/deadlines, language/system-interface/outcome-typing

Owner-approved: On the shared status board on 2026-10-09, written in Chinese, the owner approved the item request on "Whitefoot cross-context cancellation" that asked to approve PR #296's specification text and design nodes (PRE-2's cancellation sources and watches, the `cancel` parameter on the eight waiting host functions, `IoError::Cancelled` and its outcome rules, and design/language/system-interface/context-cancellation.md) with "agree" (translated), after choosing shape S1 on the board card firn-cancel-shape and direction A on cross-context cancellation, and agreeing that guard observation of cancellation moves to the stacked PR #304.

Summary: A waiting host call names an explicit cancellation watch, shape S1, instead of an until-value, a context-scoped watch or a handle-bound watch, and the runtime finds the waits a firing ends at fire time on each driver's own list instead of registering every wait with the cancellation state, because the firing is rare and the wait common. On Windows without a completion port, bounded socket sends run non-blocking so a send ends at its bound as Winsock's blocking contract does not guarantee. Evidence and the rejected shapes are in research/investigations/context-cancellation/README.md.

## 2026-10-09 Separate allocations for every ordinary frame root

Nodes: compiler/storage-placement, compiler/waiting-contexts/state-locks

Owner-approved: On the shared status board of 2026-10-09, written in Chinese, the owner approved the item request "approve #292's two design node changes (storage-placement, state-locks, see the latest log)" with "agreed" (translated), after choosing option A of the card "should every stack slot be allocated separately" ("choose A", translated); the completion report stated that the card's extent formula undercounted and that the implementation checks the corrected bound.

Summary: Every positive-sized, naturally aligned root of an ordinary frame becomes its own entry allocation whatever the roots' alignments, and the target plan checks the sum over roots of size plus alignment minus one, plus the largest alignment minus one, which bounds every ordering the host may choose; split dispatch frames and their part signatures, parallel lane frames and context argument frames keep one object because their parts or runtime share its pointer and field offsets, and zero-sized or over-aligned roots keep the struct. A shared frame struct let one slot pointer passed to a surviving call pin a dead 152-byte snapshot copy; separate roots remove it in the witnesses and in Halo's `sort_compare`, where Halo's comparator sort runs 0.941 times as long and string-key 0.748 on the 14900K ([in-place parameters](../research/investigations/in-place-parameters/DESIGN.md#halo-with-separate-roots)). Uniform-alignment-only independent allocations and alignment groups were refused. The state-locks word-sized flag keeps its decision on restated grounds, since its former reason was the uniform-alignment rule.

## 2026-10-09 Offset disequalities, invariant L0 facts and origin transport

Nodes: language/checks-and-proofs/automatic-facts, language/checks-and-proofs/obligation-discharge/origin-transport

Owner-approved: On the shared status board of 2026-10-09, written in Chinese, the owner approved the item request "approve checker completion (#286)'s specification changes and the design decisions of the automatic-facts and origin-transport nodes" with "agreed" (translated). The choices it records were the owner's earlier: offset disequalities and invariant difference bounds in L0 on the status board item for Q148; accepting that three explicit certificates become PRF-1 redundancy rejects ("choose A", status board, 2026-10-08, translated); and query-local origin equivalence in the session of 2026-10-08 ("Q1, Q2, Q3 agreed", translated).

Summary: L0 stores offset disequalities and tightens a bound at the excluded constant in either orientation, with the same support, snapshot and join judgments as zero-offset ones; joins keep ENT-5's finite disequality candidates rather than every common derivable exclusion, deferred until a program needs it. A proved invariant's exact difference bounds become ordinary L0 facts, so an equality-sentinel loop proves its increment; three-term and scaled conclusions stay affine premises. A goal's disposition identifies value trees whose currently valid origin expansions agree, in a finite query view built from the live definition links with ordinary kills and join intersection, publishing no flow fact. Keeping constant disequalities out of L0, a branch-entry special case, expanding only the submitted goal and retaining killed equivalences were refused.

## 2026-10-09 Conditional calls join statement groups

Nodes: compiler/parallel-lowering

Owner-approved: On the status board, written in Chinese: on 2026-10-08, on the card asking whether the compiler should let an `if` statement such as a guarded recursive call join a statement group as PAR-1 allows, recommended option A, conditional calls: "choose A" (translated); then, approving the request that presented the two departures from that card, a guard handed out whether or not its condition holds and arguments limited to forms safe to evaluate unconditionally: "agree" (translated); and on 2026-10-09, on the card asking whether to merge the change although it alone does not let Snowghost's suffix translation run in parallel, recommended option A, merge it as a general improvement: "choose A" (translated).

Summary: An `if` whose one acting arm is a single call statement needing no release, whose condition has no call and whose arguments are constants or total reads of places without an index step or operator, is a PAR-1 member with the footprint of its condition and the call; next to an adjacent call member in a permitted run or pair, outside atomic blocks, it lowers to an ordinary call of a synthesized guard function, so hand-out, join, call grain and recursion budget apply unchanged. The planner had refused every such statement although PAR-1 admits it; Snowghost's edit spends about 80 percent in a recursion whose left call is guarded this way, though that recursion needs the stored-data invariant and more of its statements as members before it can run in parallel ([edit parallelism](../research/investigations/edit-parallelism/DESIGN.md)). Admitting and outlining every `if` and `match` statement, and leaving conditional statements refused until the invariant exists, are kept as rejected alternatives.

## 2026-10-09 Promote the demanded affine index before cubic demand

Nodes: compiler/proof-query-context

Owner-approved: On the shared status board of 2026-10-09, written in Chinese, the owner approved the item request "approve the design addition 'proof-query index promotes to the complete index when exhausting'" with "agreed" (translated).

Summary: The demanded affine L0 index now builds the complete strongest-vector map once per cache residency when the final AUTO family is entered or when cold demands reach the candidate count, because exhausting that family otherwise scanned every candidate for each of up to N^2 vectors and made Halo's check 12-13% slower; with promotion Halo's check takes 0.835 of the demanded-index base and the wasm interpreter keeps its gain ([check-time](../research/investigations/check-time/DESIGN.md#promotion-after-halos-regression)). The map equals the eager builder's, so results are unchanged.

## 2026-10-09 A break-free loop has no normal successor

Nodes: language/loop-completion, compiler/checker-facts

Owner-approved: On the shared status board of 2026-10-09, written in Chinese, the owner approved the item request "approve loop-diverge's specification changes (the 7 above) and two design decisions" with "agreed" (translated), after choosing on the status board of 2026-10-08 that a `loop` with no `break` has no normal exit edge ("choose A", translated) and asking that the change follow the specification process with its approval recorded here.

Summary: An ordinary loop keeps a normal successor exactly when a break resolves to it, and a final loop without one delivers a value initializer by divergence, because a return-only or endless loop cannot fall through and a required trailing `return` invents a path with no execution; giving every ordinary loop a conservative fallthrough edge was refused. The checker records each loop's continuation once on the checked loop, and proof reachability, the invariant induction inventory and lowering read it rather than rediscovering exits from labels.

## 2026-10-09 Proof queries demand the affine index

Nodes: compiler/proof-query-context

Owner-approved: On the shared status board of 2026-10-09, written in Chinese, the owner approved the item request "approve the design decision 'proof queries build the index on demand' (see the latest log)" with "agreed" (translated), after selecting direction A2 of the wide-match checking investigation (Q155).

Summary: Ordinary affine queries and certificates keep one function-local memo of unchanged states; on a miss they pair only candidates whose coefficient vector a DIRECT or residual query needs and enumerate the final AUTO family lazily in its first-occurrence order, so endpoints, bounds and parents equal the full rebuild's, which the tests keep as their oracle. Reuse alone recovered about 10% of the natural wasm interpreter's check on the M5; demanding the index cuts that check to 0.215 of its base on the 14900K, while the constant-assignment series, whose cost is the join, is unchanged ([check-time](../research/investigations/check-time/DESIGN.md#14900k-timing-results)). Eager all-pair rebuilding, target-overlap pruning and cross-event winner repair were refused.

## 2026-10-09 Handler words for whole-program dispatch families

Nodes: compiler/match-dispatch-lowering

Owner-approved: On the shared status board of 2026-10-09, written in Chinese, the owner approved the item request "approve the handler word's design decision (see the latest log)" with "agreed" (translated), after the completion report that stated the decision, including the exclusion of nominals whose values the runtime creates or zero-fills; the direction itself was the owner's choice of an address in each value (Q135 A).

Summary: A whole-program split dispatch family stores one compiler-private word per family in every value of its matched enum, holding the variant's arm address, when the complete family set fits the layout ceiling and every value of the nominal is built by emitted code; constructors and checked primitives write it, copies carry it, replacement rewrites it, and the dispatch loads the next handler from the next element. Nominals reachable through native signatures or whose values the runtime creates or zero-fills (concurrent-map slots and absent entries, I/O, completion and scheduler transfers), families that do not fit, and fragment builds keep tag-and-table dispatch. On the 14900K the natural `loop { match }` form of the wasm interpreter runs CoreMark 1.099 times as fast as without the word, and Halo's `fib` and `loop` stay within 2% ([match-dispatch](../research/investigations/match-dispatch/DESIGN.md#outcome-of-the-handler-word-on-the-natural-form)). A tag-indexed table on those edges and source-visible handler addresses were refused.

## 2026-10-08 Address-stable paged storage

Nodes: language/data-model, language/data-model/storage-shapes, language/data-model/kernel-minimality, language/data-model/opaque-struct, language/ownership/range-reference, compiler/storage-representation, compiler/backend-facts, compiler/parallel-lowering

Owner-approved: In the session of 2026-10-06 and 2026-10-07, written in Chinese, after the design rounds on Snowghost's nested access concluded that the root problem is storage: "Q122, do it all at once" (translated), selecting a built-in `Paged<T>` with Snowghost's requirements R1 to R6; after the cards that presented the page length fixed by the language stride ceiling as Q135 and the Paged specification and design-tree text as Q136: "135 and 136 approved" (translated); after the card that presented the header-first cell as Q147: "approve them all" (translated); on the status board on 2026-10-08, after the card that presented judging the C3 criterion on the like-for-like Snowghost port, re-approving the header-first cell and not adopting the X1/X2 allocation experiments: "choose A" (translated); on the status board on 2026-10-09, approving the item that presented covering the Paged overlap cuts by the general released-and-borrowed-place boundary: "Agree: covering Paged's overlap cuts by #275's general released/borrowed-place rule and deleting #263's two Paged-specific cuts, with the design tree rewritten accordingly" (translated); in the paged session after the report of the CI-green PRs: "from now on I authorize you to merge every PR whose CI is green yourself, without updating the board and waiting for me" (translated).

Summary: Storage whose slots never move and whose index is one ordinary step is a language shape, `Paged<T>` in `Box` content, instead of a library page tree with quotient and remainder facts, returned references or visitors, because a caller then forms every place itself and the existing index, separation and parallel-permission rules apply unchanged. Runs (`&Run<T>`) are a distinct parameter-only reference kind, pages a selector giving contiguous `&[T]`, and B is fixed by the language stride ceiling so it is the same on every target. The lowering keeps one owner pointer to a header-first cell holding the length, capacity, directory capacity and page pointers, re-approved after the C3 attribution: Snowghost's like-for-like port measured the whole layout stage within noise of its hand-written pages on the i9-14900K, the earlier 9% coming from a pooled-store port design; a directory floor and lazily allocated pages were measured and rejected, cutting page faults without saving time. Overlap lowering keeps a growth of the Paged cell apart from borrows of its cell, elements, pages and runs through the general released-and-borrowed-place boundary, without a Paged-specific cut; Paged allocations are counted through the heap wrappers.

## 2026-10-08 More indexed reduction forms

Nodes: language/parallelism/loop-permission, compiler/parallel-lowering

Owner-approved: On the status board on 2026-10-08, written in Chinese, after the card that presented Snowghost's count of 0 of 32 candidate loops permitted by v0.102's indexed reductions and recommended keeping the rule and admitting a len read of the indexed root, a single-assignment temporary, constant marks, integer or Bool fields of record cells and unsigned `+sat`, then recounting: "choose A" (translated), which superseded the earlier "choose A" deferring constant marks; in the paged session after the report of the CI-green PRs: "from now on I authorize you to merge every PR whose CI is green yourself, without updating the board and waiting for me" (translated).

Summary: Indexed accumulators also admit a len read of the root, one single-use temporary, unsigned `+sat`, constant marks and record-field families, instead of only the spelling `set R[e] = R[e] op x`, which Snowghost's loops did not use. A split carries each family's kind (a reduction with its identity, or a mark with its constant) and its cell projection (element stride and field offset); marks reduce into private Bool masks and store the constant where any leaf marked the cell, and field families reduce into dense private slabs combined into each record's field, all slabs counted through the heap wrappers.

## 2026-10-08 grow reallocates its cell

Nodes: compiler/storage-representation

Owner-approved: On the status board on 2026-10-08, written in Chinese, approving the item that presented the change: "Agree: approve the storage-representation change in the design tree: `grow` becomes one realloc, replacing the provisional decision of allocating a new block, copying and freeing (the old route recorded as rejected, with Halo's measurement)" (translated); in the paged session, after the report of the CI-green PRs: "from now on I authorize you to merge every PR whose CI is green yourself, without updating the board and waiting for me" (translated).

Summary: `grow` of a `Box<Slots<T>>` cell reallocates the cell at the new size instead of allocating a new block, moving the filled slots and freeing the old one, so the allocator can extend in place or remap large blocks. The provisional decision had waited for performance grounds: Halo-wf's in-place table growth measured 1.000 of its copying source with the copying `grow` and 0.860 with `realloc` on the i9-14900K (integer-table 14.0% faster, sort 2.5%, other kernels within noise; [Halo-wf `research/experiments/halo-bench/RESULTS.md`, "Growing the array in place with a reallocating grow"](https://github.com/Ming-Research/Halo-wf/blob/6fc3b83ebdd0/research/experiments/halo-bench/RESULTS.md#growing-the-array-in-place-with-a-reallocating-grow), run 37773076340). The block keeps the alignment `malloc` gave it, STOR-7 already permits the address change, and a failed `realloc` terminates as STOR-8 states.

## 2026-10-08 Overlap groups order a release before borrows of the storage it frees

Nodes: compiler/parallel-lowering

Owner-approved: In the session of 2026-10-08, written in Chinese, after the report that presented fixing the general case of the Paged overlap cut, a call that relocates a Box block and a call borrowing through its content sharing one overlap group, as Q151: "approve them all, finish everything, then hand over" (translated); on the status board, after the card that presented comparing checker-resolved released and borrowed places, instead of IR tracing or a class-only cut, as "how is the overlap cut judged?": "choose A" (translated); in the paged session after the report of the CI-green PRs: "from now on I authorize you to merge every PR whose CI is green yourself, without updating the board and waiting for me" (translated).

Summary: The overlap lowering may hand out a call before it enters and run the next one; PAR-1 does not count a borrow's formation or entry as a read, so a call that frees or relocates storage, such as `grow(cell: &p, ...)`, could share a group with a call borrowing `&p.inner`, breaking the borrowed argument's dereferenceable entry or racing its owner-slot load. The permission pass now records each call's released places (owned arguments with a release action, written references through which a write can release storage, views such as `Entries<Box<T>>` included, and aggregates consumed by argument cleanup) and borrowed places (every origin of a reference argument and the owner slots loaded to form it), and lowering ends a group before a member whose released and borrowed places overlap another member's under OWN-7. Tracing argument values through the IR (control-flow joins, range formation and aggregate consumption each escaped it) and keeping every releasing call apart from every borrowing call (which stopped `tests/programs/parallel/tree.wf`'s recursion over disjoint written Box subtrees from overlapping) are kept as rejected alternatives. No source permission or specification rule changes.

## 2026-10-08 Memory statistics

Nodes: language/system-interface/memory-statistics

Owner-approved: On the shared status board of 2026-10-08, written in Chinese, the owner approved the item request "approve #277's specification text and design node: MemoryMeter in std::process, appended to Inputs after stops and shared with meter_share; heap_in_use counting requested sizes (the runtime pool its granted sizes); one counter per driver, taken modulo 2^64, a reading that is not a snapshot and clamps a negative total to zero; the counting functions in a separate source file, so a program without a heap links no malloc; resident_bytes returning Option<u64>, None when the host cannot report it" (translated), after approving proposal A of the memory-statistics investigation in the Firn session of 2026-10-08 ("218 agreed", translated).

Summary: A program reads its heap and resident set through a capability, `MemoryMeter`, as it reads time through `Clock`. Emitted allocations and releases go through counting functions that add the requested size to a counter of the calling driver, without a write shared across drivers, and the runtime pool counts its grants under its lock; counters are taken modulo 2^64, so blocks allocated on one driver and released on another cannot overflow anything, and a read sums them, clamping a total that a concurrent move made negative. The counting functions live in their own source file so a heap-free program still links no allocator, and the resident set is an Option because a host may not report it. Redis 7.0.15 keeps one shared atomic counter of allocator usable sizes instead; usable-size queries, allocator-wide queries and the resident set as the heap reading were refused ([investigation](../research/investigations/memory-statistics/README.md)).

## 2026-10-08 Scalar bindings a reference reaches in the range walk

Nodes: compiler/range-judgment

Owner-approved: On the shared status board of 2026-10-08, after the request on the item fixing two range-judgment soundness defects on main (PR #281) to approve its new compiler decision (written in Chinese), the owner approved: "approve #281's new compiler design decision: an integer or Bool binding a reference was taken to has its value forgotten at every write the range judgment cannot place (the alternative, giving such bindings a storage location in the judgment, is more precise but changes how the judgment models every binding); recommended" (translated).

Summary: The range walk held a scalar `let` binding's value directly and forgot only containers, slots and variants at a write it could not place, so after `let w = &n; set w^ = 4_u64;` it kept `n == 1` and accepted a false range requirement over `0..n`. A scalar binding now becomes exposed when a reference to it is formed; every unplaced write and `atomic` forgets exposed bindings, joins keep a binding exposed if any arm exposed it, and loop headers forget what the body's dry walks expose. Giving such bindings a walk location, which would place the write, was not selected because it changes how the walk models every binding.

## 2026-10-08 The call grain exempts only recursion that offers its own calls

Nodes: compiler/parallel-lowering

Owner-approved: On the status board on 2026-10-08, on the card asking whether the call grain's recursion exemption should cover only recursion whose own recursive calls are handed out, recommended option A, written in Chinese: "choose A" (translated).

Summary: A statement-group call offer is kept when its callee belongs to or reaches a cyclic component one of whose remaining groups calls into it, the only recursion whose depth the recursion budget bounds, or when its static work reaches the work unit; a callee that reaches only recursion offering none of its own calls is priced like any other, and classification is repeated with pruning until a pass omits nothing. Snowghost's incremental layout had handed out a cursor read reaching a one-way page-directory descent at each of about 13,600 tree nodes per edit, 10 to 13 times slower at four workers than sequentially; with the rule the edit is 1.08 to 1.10 times sequential on the 14900K, and full layout and style show no loss ([recursive offers](../research/investigations/recursive-offer-grain/DESIGN.md)). Spending a budget level at every activation that offers and rewriting the downstream program are kept as rejected alternatives.

## 2026-10-08 By-value parameters read in place

Nodes: compiler/storage-placement

Owner-approved: On the shared status board of 2026-10-08, after the card asking whether to reopen the rejected in-place reading of by-value aggregate parameters and adopt it (written in Chinese), the owner chose option A, recommended: reopen and adopt, with firn measured for no slowdown on the 14900K before merging.

Summary: Reading a by-value aggregate parameter through its caller's pointer, rejected earlier because firn showed no gain, is adopted: Halo's interpreter ran fib 3.8% faster on the 14900K with the rule widened to functions with branches, which met the rejection's reopening condition, and six other kernels stayed within noise. A slot qualifies when every value it holds originates from the parameter through block transfers alone, so an `if` or `match` continuation carrying the parameter unchanged no longer forces the copy.

## 2026-10-08 Stop signals

Nodes: language/system-interface/stop-signals, compiler/completion-runtime/signal-delivery

Owner-approved: In the Firn session of 2026-10-08, written in Chinese, after the report that presented stop signals as Q222 option A, recommended: "222 agreed" (translated); after the completion report that presented runtime-observation order with host-merged requests counted once as Q228, holding the Windows close, logoff and shutdown handlers until the listener closes as Q229, PR #273's specification text and its two design-tree nodes as Q233 and the merge order as Q234, each recommended: "Q225-Q234 all approved" (translated). On the shared status board of 2026-10-08, after the card "On which thread does the stop receiver loop run?", the owner chose option A, the launcher's original thread; and approved the item request "a failure to create the entry thread stops the program at start instead of running it on the launcher thread".

Summary: A program receives a host's interrupt and termination requests through a capability passed with its inputs and a linear listener whose waiting `stop_next` returns them in runtime observation order, instead of shared state every context must poll, an input stream whose end hides the request, or a handler the runtime calls outside the waiting model. The runtime keeps observed requests in a growing queue under the completion pool's lock so none is lost between waits; on Linux the invocation blocks SIGINT and SIGTERM in every thread it creates and the launcher's original thread, which otherwise only waits for the entry, reads them through signalfd instead of a receiver thread created at start, which slowed a compute kernel by 11 to 28 percent on AMD hosts ([measurement](../research/investigations/stop-signals/README.md#startup-cost-on-amd-hosts)); a failure to create the entry thread stops the program at start, since running the entry on the launcher thread would leave no receiver; macOS observes them through kqueue, and Windows publishes from its console handler and holds the close, logoff and shutdown callbacks until their listener closes, since Windows ends the process when they return ([host constraints](../research/investigations/stop-signals/README.md#hosts)).

## 2026-10-08 Indexed reductions in counted loops

Nodes: language/parallelism/loop-permission, compiler/parallel-lowering

Owner-approved: In the session of 2026-10-07, written in Chinese, after the classification of Snowghost's denied loops that presented indexed reductions as the next PAR-2 extension, recorded as Q148: "approve them all" (translated); in the paged session of 2026-10-08, after the card that presented the lowering as Q153 with private copies per split leaf combined in leaf order recommended, and the investigation's open choices: "agree to all" (translated); on the status board, after the cards that presented a scalar accumulator beside indexed accumulators and deferring constant marks: "choose A" and "choose A" (translated); in the paged session after the report of the CI-green PRs: "from now on I authorize you to merge every PR whose CI is green yourself, without updating the board and waiting for me" (translated).

Summary: A counted loop may combine into an indexed family of cells with one fixed associative and commutative operation, instead of refusing every loop where two iterations may write one cell. When it splits, each leaf reduces into its own identity-filled private range, folded into the root in leaf order after the join and freed, with pricing that charges leaves times cells so small loops stay sequential; atomic read-modify-write (synchronization in generated code, contention, compare-and-swap loops for `imin`, `imax` and `*wrap`) and partitioning cells among workers (every worker evaluates every subscript) are kept as rejected alternatives. A failed slab acquisition releases the slabs already acquired before STOR-8 termination; heap exhaustion during a leaf terminates as for every owner. A scalar accumulator and indexed accumulators recombine independently in one loop; constant marks are deferred.

## 2026-10-08 continue, and loop relations carried through joins

Nodes: language/continue, language/checks-and-proofs/join-relations, compiler/checker-facts, language/surface-form

Owner-approved: In the session of 2026-10-07 and 2026-10-08, written in Chinese: after the cards for `continue` and for carrying loop relations through joins, "137 and 138 agreed" (translated), selecting Q138 option A and Q137 option B; after the card for canonical merge-only frontiers, "146 agreed" (translated), selecting Q146 option A; after the completion report that presented PR #270's specification and design-tree text rule by rule, "agreed to all the other rulings" (translated). After main merged PR #271 (proof-path identity), the owner chose option A on the shared status board on 2026-10-08, on the card asking whether a counted next header's target instance is identified by proof path or by source spelling: by proof path.

Summary: `continue;` and `continue @label;` transfer to the next iteration of the nearest or the labeled enclosing loop with the current bindings, through ordinary cleanup and the next-header proof, instead of a value-carrying transfer, an unlabeled form only, or keeping only fallthrough and `break`; surface-form's iteration decision leaves transfers to that node. A join carries an enclosing loop header's written relation to the joined values when every non-contradictory input proves it over its own values, and the next header's batch is proved on each incoming edge, because a guarded update, a conditional length-preserving call and correlated updates each lost the relation when the join intersected differing images ([witnesses](../research/investigations/join-relations/DESIGN.md#evidence-and-the-four-witnesses)). Consecutive merges with no real event between them form one frontier joined once, releases and scope kills being per-edge events, because publishing at every merge made nesting the same branch set change acceptance ([counterexample](../research/investigations/join-relations/DESIGN.md#canonical-proof-boundaries)); a statement between two merges is a publication point. A counted next header's measure indexed by the binder is a separate target-instance term, because reusing the current slot's term proved a false bound. The reference-rebinding pre-scan builds the source control graph before binding allocation so a labeled `continue` reaches its outer header. The target-instance term is identified by proof path, as ordinary terms are, so an exact reference alias and its referent share it.

## 2026-10-08 Places through exact reference variables share their target's identity

Nodes: language/checks-and-proofs/proof-identity, compiler/checker-facts

Owner-approved: In the session of 2026-10-07, written in Chinese, after the card that presented giving a place reached through a reference the identity of the place it names as Q142 option A: "approve them all" (translated); after the report that presented PR #271's specification and design-tree text, with the rule restricted to reference variables no `set` rebinds over the per-read rule, as Q144, and fixing the v0.97 acceptance of guards on rebound parameters and `atomic` binders in the same PR as Q145: "approve 144, approve 145" (translated); after the reports that presented the exact-step rewording of ENT-2 as Q149 and the FN-9 exit state of a rebound written reference parameter as Q150: "approve them all, finish everything, then hand over" (translated).

Summary: A place written through a reference variable that no `set` of its body rebinds, whose path is one exact path (no descendant cover, every index step a literal, const or binding its formation read and every range step its formation's endpoints, rooted at owned or constant storage or at a parameter or `atomic` binder no `set` rebinds), is now the term and Goal datum of that path; every other place keeps its spelling. A guard read through a payload binder or a local alias therefore proves the requirement of a call through it after `grow` and in append loops, which Snowghost's Paged port needed. Spelling-only identity, judging exactness at each read (which switched a loop-rebound variable's identity at the header and lost header invariants' entry proofs, `inv1-pos-header-invariant-through-rebound-reference`), and entry referents for rebound variables are kept as rejected alternatives. The compiler carries the exact path as a proof base on checked places, which only term and Goal formation read, and finds rebound declarations by a syntactic scan before the walk. The change also closes two unsound acceptances that v0.97 had: a reference formed from a later-rebound parameter or `atomic` binder shared that variable's spelling after the rebinding, and a postcondition on a rebound written reference parameter was proved from the local it named.

## 2026-10-08 Writable subdirectories, moving files and names below a root

Nodes: language/system-interface/writable-directory

Owner-approved: In the Firn session of 2026-10-08, written in Chinese, after the report that presented opening a subdirectory's write half as Q216 option A, moving a file between two directories as Q217 option A, and refusing `.` and `..` below a root as Q221 option A, each recommended: "216 agreed, 217 agreed, ... 221 agreed" (translated).

Summary: The node gains three decisions beside its unchanged ones: a program opens the write half of a directory below a write half, created when missing and reading its root as `open_append` does, instead of a separate creation or a flat layout in the program; a file moves between two directories' write halves through a second operation, since a rename writes the directories it changes and one handle cannot fill two written roots of a call, instead of a `rename_file` with two roots; and a name given with a root denotes only an entry directly below it, so `.` and `..` are refused and a write half cannot reach the directory above it ([design](../research/investigations/writable-subdirectories/README.md)).

## 2026-10-07 Element loops may read the written storage's measures

Nodes: language/parallelism/loop-permission

Owner-approved: In the session of 2026-10-07, written in Chinese, after the proposal to admit measure reads in PAR-2 element loops as the next work once FN-6 was done: "OK, continue with it once FN-6 is fine" (translated), recorded as Q138; after the completion report that presented PR #268's specification and design-tree text as Q140, approval recommended: "approve them all" (translated).

Summary: A counted loop that writes proved affine elements of a root, or writes through proved range references of an origin, may also read that root's or origin's measure words, `len`, `cap` and `head`, as the certified-element family already admitted. A measure read touches descriptor storage, which MSR-2 makes disjoint from element storage, and the unchanged write rule confines every write of the body to elements, so no iteration writes a measure; a body that appends, grows or takes back still denies. Refusing those reads is kept as a rejected alternative: Snowghost's Paged port found an in-body guard such as `if s < values.len` the dominant barrier to its parallel layout loops (0 of 415 corresponding loops newly permitted; five controls all permitted once the read was hoisted).

## 2026-10-07 Recursion cycles admit closed-term arguments

Nodes: language/generics

Owner-approved: In the session of 2026-10-07, written in Chinese, after the explanation of FN-6 closed terms presented as Q137: "open a PR for FN-6 and do it" (translated); after the completion report that presented PR #266's specification and design-tree text as Q139, approval recommended: "approve them all" (translated).

Summary: An instantiation cycle may now supply, at each argument position, either the caller's own parameter at that position forwarded unchanged or a closed term naming no caller parameter, instead of forwarding the whole vector unchanged. Every component of an instance key reached through a cycle then comes from the entry key or from the program's finite set of closed terms, so instantiation stays finite by a syntactic check with no search or budget, while a callback may call its own generic helper again with another written callback, which the forward-only rule refused with two instances in reach (Snowghost's `c5-changing-callback-negative` probe; firn's nested `hash_map_lookup`). Arguments built from a caller parameter, permuted forwards and kind changes still reject. The forward-only rule is kept as a rejected alternative; the deferred question of exponentially many finite instances (D7) gains one more family, recorded in `docs/todo.md`.

## 2026-10-07 Files are renamed, removed and synced below a writable directory

Nodes: language/system-interface/writable-directory

Owner-approved: In the session of 2026-10-07, written in Chinese, after the card that presented renaming, removing and syncing within one writable directory as Q212 option A: "212 agreed" (translated); and after the completion report that showed the PRE-2 text and the writable-directory decision as Q214 and the merge as Q215: "approve 214 215" (translated).

Summary: The node's second decision extends appending, cutting and syncing a file with renaming a file over an existing name, removing a name and syncing the directory, all through the directory's write half, with open files keeping their bytes after their name is replaced or removed. An append-only log rewrite needs a synced temporary file atomically renamed over the log, then a directory sync and the removal of obsolete parts; positioned writes would leave a partly rewritten log after an interruption, and one combined replacement operation could not remove the obsolete parts ([design](../research/investigations/file-replacement/README.md#proposal)).

## 2026-10-07 Clang's forms are probed when whitefootc runs

Nodes: compiler/backend-facts, compiler/match-dispatch-lowering, compiler/downstream-releases, compiler/verification

Owner-approved: In the session of 2026-10-07, written in Chinese, after the report that presented probing at run time as Q134 option A, recommended: "133 and 134 agreed" (translated), and later "if Q134 is green, merge it" (translated).

Summary: `preserve_none` support, the no-capture spelling and `llvm.coro.end`'s result type are probed once per process, when `whitefootc` runs, against the clang it hands its modules to, instead of when the compiler is built. A compiler built against one clang runs on hosts whose clang accepts other forms: the macOS release `wf-0b7f5c5b9854`, built where clang takes the `void` `llvm.coro.end` call, emitted it to Apple clang 21, which refuses it. The split dispatch's convention follows the same run-time probe. The Linux LLVM pin for releases, their consumers and the gate stays, now because the forms probed and the code generated are then those of the one LLVM the gate tested and measured.

## 2026-10-07 Cursor edges by their step; the spill order counts every read

Nodes: compiler/match-dispatch-lowering

Owner-approved: In the session of 2026-10-06 to 2026-10-07, written in Chinese, after the report on PR #261 that presented edges by their step for the code cursor as Q130 and keeping the spill-order correction as Q131, option A recommended for each: "Agree to both" (translated). Earlier the owner had directed: "we are still optimizing general match compilation into tail calls, not the particular wasm interpreter; in the end this capability must serve Lua and other interpreters" (translated).

Summary: An edge back to the header moves the received element address only where its index is the received index plus a constant, seen through joins whose every incoming value is the index. Every other edge forms the address from the run, and the parts receive the run's address only where an arm has such an edge. Moving the address by the index's change on every edge is refused: on Halo's Lua interpreter, whose arms take the next index from helpers, it made the `loop` kernel 5.7% slower. With edges by their step Halo returns to its times before the cursor, and CoreMark is 2.4% above the cursor on the 14900K. The spill order now counts an arm as reading a value through a projection that emission replaces by it or through a pin slot, and a value no part reads is no part parameter. That brings the implementation in line with the recorded rule of spilling the values the fewest arms read first. Alone it measured +1.3% against the 2% rule set for it, and the owner kept it as that correction. Measurements are in [the match-dispatch results](../research/experiments/match-dispatch/RESULTS.md#edges-by-their-step).

## 2026-10-06 Scanning and clearing a concurrent hash map

Nodes: language/waiting/shared-objects/keyed-tables, compiler/waiting-contexts/concurrent-map

Owner-approved: In the session of 2026-10-06, written in Chinese, after the decision cards on the scan cursor, the clear and copying a key set's key out: "The default options of these proposals look OK, but I suggest you run Astra max to review them" (translated); after that review and the implementation: "OK. Start" (translated); and, on the downstream trial: "when CI is done you can just continue, notify Firn, and once it has tested, merge" (translated).

Summary: A program enumerates a map by `map_scan` steps from a cursor in a position order every map shares, a key `Some` for a whole scan being inserted exactly once; `map_clear` empties a map through any reference to it, replacing its earlier rejection because a nonwaiting callee cannot take the second map a swap needs, and its entries are released after the hold; `key_set_read_key` copies a key out. The runtime scans the current table only and writes nothing, sizes a step by how full the table is, and releases a clear's entries through the map type's drop helper after the hold is given up ([design](../research/investigations/map-enumeration/DESIGN.md)).

## 2026-10-06 Dispatch parts carry the matched element's address beside the index

Nodes: compiler/match-dispatch-lowering

Owner-approved: In the session of 2026-10-06, written in Chinese, after the report on PR #258 that presented carrying the matched element's address beside the index, with carrying it in place of the index refused, as Q129 with option A recommended: "Q129 as recommended" (translated).

Summary: When the header's `match` reads the element that a register-carried header parameter indexes in a `Slots` run at an address the loop cannot change, and the arms read the element through its address, the split parts carry that address beside the index, in the parameter that already held it. An edge back to the header moves the received address by the index's change, so the header no longer forms it from the index. On the stage-3 wasm interpreter this raised the CoreMark score 13.0% on the 14900K with LLVM 22, and 13.3% in a repeat against a twin of the base. Carrying the address in place of the index is refused: it scored 1.6% below the address beside the index, below it in every pair, and its code is kept on `claude/stage3-cursor-instead`. Measurements are in [the match-dispatch results](../research/experiments/match-dispatch/RESULTS.md#a-and-b-on-the-14900k).

## 2026-10-06 Releases built with the gate's pinned LLVM, which Whitefoot-kit gives each downstream

Nodes: compiler/downstream-releases, compiler/verification

Owner-approved: In the session of 2026-10-06, written in Chinese, after Q124 asked how a released compiler and its consumers' clang should agree: "Q124: use A for now" (translated), A being one LLVM for releases and consumers, moved together; then "the consumers are just ourselves for now, and we have whitefoot-kit, so defining it in the kit should be enough" (translated); and, on ownership, "you are now responsible for wf" (translated).

Summary: A release's Linux compiler is built with the LLVM major its commit pins for the gate in `.github/llvm-major`, now 22. The release manifest records it as `linux_llvm_major`, and Whitefoot-kit installs or checks that major for each downstream. The reason is that `whitefootc` fixes the forms its build's clang accepts, and clang 22 refuses the `llvm.coro.end` of a compiler built against clang 18. Bundling clang into releases waits for the first formal release (`docs/todo.md`, "A formal release must carry its own clang").

## 2026-10-06 x86-64 dispatch parts budget for their table-loaded transfer; one pinned LLVM in the gate

Nodes: compiler/match-dispatch-lowering, compiler/verification, compiler/backend-facts

Owner-approved: In the session of 2026-10-06, written in Chinese, after the report on PR #256 that presented its three tree changes as Q123 and the release-compatibility question as Q124: "Agree to Q123. For 124 I think fixing one version is better" (translated). Earlier the same day the owner directed the gate's toolchain: "if it is daily CI it must use GitHub's x64 machines, and I suggest using the latest clang" (translated).

Summary: The dispatch parts' `preserve_none` budget is 11 integer registers on x86-64 outside Windows, because the parts' guaranteed tail call through a table-loaded address needs one of the twelve, and with all twelve clang 19 failed in register allocation; Windows keeps 12 and AArch64 24. The gate's Linux jobs build with one pinned LLVM major from apt.llvm.org, now 22, so CI exercises `preserve_none`, which Ubuntu's clang 18 lacks, and a raise of the pin is its own change. The build probes `llvm.coro.end`'s result type, which LLVM changed from `i1` to `void`, as it probes the no-capture spelling. Measurements are in [the match-dispatch results](../research/experiments/match-dispatch/RESULTS.md#argument-registers).

## 2026-10-06 By-value parameters keep their entry copy

Nodes: compiler/storage-placement

Owner-approved: In the session of 2026-10-06, written in Chinese, after the report that the read-in-place change (Q41, PR #255) left firn's SET code unchanged and its instructions per SET within one of the base's: "Do not merge Q41 for now. Keep the record in the design tree. The code can go in research or somewhere" (translated).

Summary: Reading a by-value aggregate parameter through its caller's pointer instead of copying it at entry is recorded as not adopted: on firn, the program that motivated it, SET's inlined statement body did not change and its instructions per SET measured 1,616 against 1,615 without it and for its twin, so the gain criterion set before measuring was not met, while the change would bind every later storage-planning change to an exact slot condition and give up the private copy's freedom from aliasing. The branch `research/in-place-parameters` keeps the implementation; the question reopens when a measured program shows the entry copy surviving inlining at a cost. [The investigation](../research/investigations/in-place-parameters/DESIGN.md) has the measurements.

## 2026-10-06 The probe, the join and delivery over the closure universe

Nodes: compiler/incremental-closure, compiler/checker-facts

Owner-approved: In the session of 2026-10-05, written in Chinese, after the handoff that presented decisions Q20, Q22 and Q23 on PRs #232 and #235: "Leave decision 2; it is not something we should do, I will clean locally myself. Agree to all the others" (translated). Then on 2026-10-06, after PR #254's report presented, as Q120, the port of those decisions onto main's closure with the amended text of both nodes: "Q120 approved" (translated).

Summary: The proof-free contradiction probe of a state with no recorded closure closes the closure universe instead of every registered term, because over every term it kept the check of a function with many `match` arms or `give` edges cubic after the closures themselves were not. The stage-3 wasm interpreter's check falls from 73.71 to 3.89 s, and its inline-handler form from 431.57 to 3.31 s, with identical LLVM. A join keeps a disequality between a row term and a term outside its rows where the inputs bound the row term strictly above the other term's range on one path and strictly below it on another, and it retakes the full join over the rows the ordinary join adds. Value-initializer delivery evaluates candidate disequalities through each edge image's zero bound on the receiver (Q22). These two restore completeness that main lost against the compiler before the narrower closures. The materialization gap of Q23 stays deferred in `docs/todo.md`. Measurements and tests are in [the incremental-closure record](../research/investigations/proof-certificate-architecture/INCREMENTAL-CLOSURE.md#the-probe-the-join-and-delivery-over-the-closure-universe).

## 2026-10-06 Every compiler-produced function on a 64-byte boundary

Nodes: compiler/code-alignment, compiler/verification, compiler/parallel-lowering

Owner-approved: In the session of 2026-10-06, written in Chinese, translated: after the fix plan for the 16-byte code shift that changed `records` by 40 percent, "1-5 approved as recommended" (Q1-Q5): `align 64` written on every definition of the module (Q1), the C runtime compiled with `-falign-functions=64` (Q2), loop headers left at LLVM's alignment and measured only as an arm (Q3), a unit test and a placement control in the regression qualification (Q4) and 64 bytes on every target (Q5); and after the handoff of PR #252 at `02aa1489` that presented Q6: "OK, agree with the recommendation", accepting the aligned layout's cost to `records` on some processors (Q6 A).

Summary: Every function the compiler produces starts on a 64-byte boundary, the module's through an `align 64` attribute on each definition because clang ignores `-falign-functions` for LLVM input, the C runtime's through `-falign-functions=64`, because a kernel whose code did not change failed the paired regression comparison when one runtime import moved every function by 16 bytes, and with every function aligned no shift moved any kernel's time on the four processor models the [placement experiment](../research/investigations/code-placement/DESIGN.md#conclusion) reached. Each function is padded rather than only each module's start, 64 bytes holds on every target provisionally until arm64 can be measured, loop headers keep LLVM's alignment since `-falign-loops=32` met the selection rule on no host, and the fixed layout's cost to `records` on some processors is accepted provisionally with a TODO to find a deterministic layout without it. The regression qualification gains a control that shifts the candidate's images by 96 bytes and first checks that each module moved. The parallel-lowering refusal of forced alignment is retired: its evidence passed `-falign-functions=64` to the module's LLVM, which aligned no kernel function. Refused: aligning only hot functions, aligning only each module's code section, `-mbranches-within-32B-boundaries`, and a placement-robust measurement with the compiler unchanged.

## 2026-10-05 The derived-address refusal states only its measured ground

Nodes: compiler/match-dispatch-lowering

Owner-approved: In the session of 2026-10-05, after PR #250 showed the Q21 Rejected line before ("below the 2% criterion set for it, for about 165 lines of emitter code, so it is not adopted now;") and after ("below the 2% criterion set for it, so it is not adopted now;"): "q21 ok".

Summary: The refusal of addressing frame slots from a pointer each split part derives at entry no longer cites the size of its emitter code, which AGENTS.md does not allow as a reason; its ground stays the measured 0.9% score gain against the 2% criterion, and its reopening condition is unchanged (Q21).

## 2026-10-05 A file set to a length

Nodes: language/system-interface/writable-directory

Owner-approved: Q40, adding a way to cut an append-only file whose end did not load, as Redis does, was approved in the firn session of PR #245 (2026-10-05). In the session of 2026-10-05, written in Chinese, after the handoff of PR #251 that showed the amended decision and the v0.93 change: "The two design nodes OK. The spec OK" (translated).

Summary: A file is written by appending and set to a length: `truncate_file` sets the length of an open `WriteFile` so that the next append writes after it, because an append-only log whose end did not load must be cut after its last whole record before anything is appended, as Redis cuts its append-only file. Truncation leaves the refused-for-now list; positioned writes, renaming, a truncation by name and a specified crash model stay refused.

## 2026-10-05 Compiler releases for projects outside this repository

Nodes: compiler/downstream-releases

Owner-approved: In the session of 2026-10-05, written in Chinese, translated: Firn and Halo leave for repositories of their own (Q43 A); a downstream takes a published compiler instead of building it (Q44 B); no scheduled downstream CI, "I only need to have an agent often update every downstream project to the latest Whitefoot" (Q45); the design-tree skill as a submodule everywhere (Q49 B); releases made when a downstream needs one, "clean up those older than a month" (Q51); the documentation bundle deferred, "put it in the TODO; future releases will certainly carry it, not now"; "no automatic releases, manual is fine; the 30-day cleanup is fine for now, it may need another way once the rapid-development period is over"; and after the handoff of PR #249: "The two design nodes OK".

Summary: Programs written in Whitefoot that are projects of their own live in their own repositories with their own gates, because one shared gate ran the compiler's suite on every application push and the applications' cases on every compiler push while their real gates belong in no compiler gate. A downstream pins a compiler release by name, `wf-` and twelve hex digits of a main commit whose gate passed, made by hand on request, with experiment releases `wf-exp-` for unmerged commits on experiment branches; a specification version is no pin, since the compiler changes within one. Releases carry no documents for now, provisionally. A weekly run removes releases published more than 30 days ago except the newest of main, provisionally for the period of rapid change. This repository's gate builds no downstream program; the periodic upgrade finds a compiler change that breaks one. Refused: application lanes in this gate, one repository for every application, releases per specification version or per day, a Whitefoot submodule in each downstream, and a scheduled downstream run.

## 2026-10-05 A box pinned across calls that cannot replace it; cache pruning and derived addresses refused

Nodes: compiler/match-dispatch-lowering, compiler/incremental-compilation

Owner-approved: In the session of 2026-10-05, written in Chinese, after the handoff that presented decisions Q17-Q23 on PRs #228, #229, #232, #233 and #235 (heads `382e2b05e`, `357f343e4`, `ccb71f1ef`, `312273610` and `b2d9af410`): "Leave decision 2; it is not something we should do, I will clean locally myself. Agree to all the others" (translated), and then, asking for one combined PR: "just put all the content together, one PR, I'll look at it and merge if it is fine" (translated). The checker decisions Q20, Q22 and Q23 are carried by a separate change onto main's closure work.

Summary: A passed-through reference whose box the loop keeps stays pinned when the loop hands it to non-waiting callees whose every declared write lies below that box's content, because such a callee cannot replace the box [EFF-1, EFF-5]; removing the stack box's per-dispatch reload raised the stage-3 wasm interpreter's CoreMark score 3.8% (Q17). Addressing frame slots from a pointer each split part derives at entry is refused for now: with an accumulator register it raised the score 0.9%, below its 2% criterion, and it reopens when another interpreter or an x86-64 measurement shows at least 2% (Q21). The compiler does not prune cache directories: a developer's local cache is the developer's to clean (Q18). Measurements are in [the match-dispatch results](../research/experiments/match-dispatch/RESULTS.md).

## 2026-10-05 Raise a time budget by a fixed 10 s

Nodes: compiler/verification

Owner-approved: In the session of 2026-10-05, written in Chinese: every raise is a fixed 10 s and still needs the owner's approval (chosen from the offered options, "Overrun -> +10 s, still approved"); the compute-regression candidate compiler's budget set to 130 s ("use 130"); and Q3, the raise also covering the group stage that contains the stage and new or recomputed budgets keeping one and a quarter times the slowest run ("Q3 agreed", translated).

Summary: compiler/verification's budget decision now sets a budget at one and a quarter times the slowest run only when a stage is added or recomputed over a new sample, and a new decision makes every approved raise add 10 s to the stage and to its group stage, if any, so a raise stays small and fixed and growth beyond it must be explained, instead of recomputing one and a quarter times a slower run. Evidence for the 130 s budget, the first cold build of compute-regression being 10 to 15% slower whichever compiler it builds, is in the [time-budget investigation](../research/investigations/test-economy/time-budgets.md#the-gate).

## 2026-10-05 Cold compile speed: concurrent verdicts and analyses, reused renamed instances, narrower closures

Nodes: compiler/incremental-closure, compiler/incremental-compilation, compiler/generic-validation-scope

Owner-approved: In the session of 2026-10-05, written in Chinese: Q1, reusing a renamed symbolic instance's analysis ("Q1 agreed", translated); keeping the concurrency without a user-visible thread count ("keep the parallelism, do not expose WHITEFOOT_JOBS to users", translated); and, after the progress reports on PR #227 that listed these changes with their single-thread and four-thread measurements, "merge these optimizations into main once they are done" and "update the PR, then once CI is all green you can merge it yourself" (translated).

Summary: An entry composition computes its module verdicts concurrently and an inventory analyzes one postcondition level's functions concurrently, under one worker budget and with no environment variable. A renamed symbolic instance takes the analysis of an instance of the same declaration, argument kinds and const parameter types. A fact state without a closure record closes from its remembered view; snapshots keep implicit-only proofs unwrapped; a closure computes rows only for terms a fact reaches through more than zero, reading every other term, and each dormant implicit component, through zero; matrices and stores are laid out over their own terms and the term table caches its implicit structure. Fresh-cache checks of Snowghost's `layout_oracle` went from 262 s to 77 s on one processor and to 34 s on four; measurements and refused alternatives are in [the compile-speed investigation](../research/investigations/compile-speed/DESIGN.md).

## 2026-10-05 Shared maps and several objects per atomic statement

Nodes: language/generics, language/waiting/shared-objects, language/waiting/shared-objects/keyed-tables, compiler/checker-facts, compiler/waiting-contexts/concurrent-map, compiler/waiting-contexts/state-locks

Owner-approved: In the session of 2026-10-05, written in Chinese, translated: the direction that a concurrent hash table is shared by nature and is created together with its guard ("KeyedTable is by nature a concurrent hash table, so it should by nature be shared"; "a type's behavior should not change with where it is put"); several objects per atomic statement ("why can atomic take only one? taking several at once is convenient"); Q11 ("agree"); Q14, Q15 (`ConcurrentHashMap`), Q18, Q20, Q23, Q24, Q25 and Q26 ("all agreed"); Q17, FLUSHALL by swapping in a fresh map ("obviously, map_clear is not needed at all"); Q21, a swap of two maps the statement holds ("swap inside atomic is fine, provided the atomic takes both"); after the handoff of PR #231 at `a5d7b3840`, Q28 ("agree", with TYPE-9 written simply), Q29 ("agree"), Q30 ("A"), Q31 ("agree") and Q32 ("Q32 agree").

Summary: `ConcurrentHashMap<V>` replaces `KeyedTable<V>` and exists only as the state of a shared object, made with its guard by `shared_map_new`, so one type has one runtime regime; TYPE-9's placement table gives each restricted type one home, a reference takes no place, and a type argument is placed where its parameter lands in the instance. An atomic statement holds several objects, each header item a target (`&h`, `&h[k]`, `&h[ks]`); same-type targets may name one object, which the runtime holds once and the checker treats as possibly overlapping by the ordinary rules; locks follow a static order of types by identity, then object identity, with later groups taken at first use; FLUSHALL swaps in a fresh map. Amendment A's table bindings, header grants, provenance sets and local-table pending holds retire, and `map_clear`, `map_reserve` and a `shared struct` form are refused with their reasons in the nodes.

## 2026-10-05 App builds in the program cases: cached locally, in-process under CI

Nodes: compiler/verification

Owner-approved: In the session of 2026-10-05, written in Chinese: Q16, "keep it locally, turn it off on CI; that way both routes are tested and local runs are faster" (translated); after the handoff of PR #226 at `a5fc19e9a`, which showed the decision's text, "Confirmed" (translated).

Summary: Outside CI a program case builds an app under `apps/` with the compiler executable and a persistent incremental cache, reusing the checked module and objects when neither the app nor the compiler changed; under CI it compiles the app in-process as before. A cache record is keyed by the compiler's identity and its exact inputs and every assertion reruns, so this is not the cached test verdict the existing reuse decision refuses, and alternating the routes keeps both builds under test.

## 2026-10-05 Hoisted dispatch invariants, the frame past the registers and the ledger

Nodes: compiler/match-dispatch-lowering

Owner-approved: In the session of 2026-10-04, written in Chinese: Q9 A, the developer ledger ("A is fine to do together if the work is small", translated), and the follow-ups to hoist invariant loads, carry reference facts, spill to the frame and pass the table base ("the rest are all approved, start", translated); after the handoff of PR #222 at `74cfeaade`, which presented decision cards Q10 and Q11 and the ledger edit, "Agree to 10 and 11" (translated).

Summary: A split dispatch loop entered by one edge computes in the enclosing function what the loop cannot change: the box projections and measures of a read-only reference passed through unchanged, the box projection of a passed-through reference used only for it, no parameter for a reference left unread, and a function parameter's reference facts on the part parameter holding its pointer (Q10), which brought the WF interpreter to 1.00-1.13x of the C tail-call form. Past the convention's argument registers, values the loop cannot change wait in enclosing-frame slots, the fewest-read first, and the handler table's address is a parameter where a register is left (Q11). `whitefootc --dispatch-ledger` reports each loop's split verdict or first failed condition, instead of a source marker that would make acceptance depend on the host (Q9). Measurements are in [the match-dispatch results](../research/experiments/match-dispatch/RESULTS.md).

## 2026-10-04 Interpreter dispatch through match

Nodes: compiler/match-dispatch-lowering, compiler/backend-facts

Owner-approved: In the session of 2026-10-04, written in Chinese: Q3, the unreachable default of an enum-tag switch ("Change 3", translated); and, after the handoff of PR #217 at `9a09561d9`, which presented decision cards Q4-Q8 and the backend-facts ground edit, "Agree to all" (translated).

Summary: A loop whose header ends in a `match` over a nominal enum, entered only through the header and left only by returning or jumping back, is emitted as an enclosing function that calls an always-inline dispatch function once, plus one function per arm chained by guaranteed tail calls through a per-loop handler table (Q4), all parts sharing one parameter list (Q5), under `preserve_none` where a build-time probe finds it and the C convention otherwise, with a loop that needs more argument registers than the convention has emitted whole (Q6); the enclosing frame is shared by pointer and a slot only one part uses is that part's own (Q7); waiting, budgeted, cloned, overlapped, synthesized and prelude-carrying functions stay whole and the table holds function addresses (Q8, which closes Q2 provisionally). The default of every enum-tag switch is `unreachable` (Q3), its ground now naming the runtime's linked bodies. The owner's direction for values beyond the registers, a spill block in the enclosing frame (Q1), is deferred to `docs/todo.md`. Measurements and refused alternatives are in [the match-dispatch investigation](../research/investigations/match-dispatch/DESIGN.md) and [its results](../research/experiments/match-dispatch/RESULTS.md).

## 2026-10-04 Key sets in insertion order, the lock order the runtime's

Nodes: language/waiting/shared-objects/keyed-tables, compiler/waiting-contexts/concurrent-map

Owner-approved: 2026-10-04, in the session, written in Chinese: direction E for key sets after the MSET investigation ("I think E is fine"; the payload dropped, "2 agreed"; block order apart from lock order agreed once unit order was shown unchanged, "I meant the former, so it is not affected, good", translated); after the handoff of PR #221, which showed every rule change with its before and after behavior and these tree edits, Q36 A ("Q36 agreed", translated).

Summary: A key set keeps its distinct keys in first-insertion order and `key_set_insert` answers a key's index, so a command naming several keys replies and records in its arguments' order and keeps its own merge policy in data at that index, instead of keys in byte order with payloads, which made every insertion search and move items and leaked the runtime's lock order into program-visible order; holds lock in increasing order of the keys' 62-bit tags, then their bytes, which compares integers where byte order called `memcmp`. The cost of the byte-ordered set and the effect of this one are measured in [MSET after the redesign](../research/investigations/shared-state/DESIGN.md#mset-after-the-redesign).

## 2026-10-04 Package bindings

Nodes: language/packages, language/name-resolution, language/standard-library

Owner-approved: In the session of 2026-10-04, written in Chinese: direction A, adding package dependencies first ("I agree with A, adding package dependencies. This probably has to be done first", translated); Q1-Q5 ("Agree to all", translated); Q6, allowing one name to bind different packages in different graphs ("I feel it should perhaps be allowed? After all an alias name only takes effect within its module, right?", translated, taken as the ruling); Q7 ("Q7 agreed", translated); and, after the handoff of PR #214 at `10f5df2a1`, which showed every rule change with its before and after behavior, Q8 and Q9 ("Q8 and Q9 both agreed", translated).

Summary: A new packages node records how a module program reaches other packages: a graph binds them by relative location (Q1), a package is its directory so diamonds share types (Q2), names are the binder's own and visible only in its package (Q3, Q6, Q7), bindings expose public declarations of every registered module and are not transitive (Q4), no versions yet (Q5), packages are read depth first with cycles refused (Q8), and bound packages' modules are checked with the program while their entries are judged for form (Q9). The name-resolution decision on `pkg` and `std` no longer defers other packages, and its refusal of binding the standard library now rests on the library shipping with the compiler; the standard library's container decision no longer rests on bindings being deferred. The design and its refused alternatives are in [the packages investigation](../research/investigations/packages/DESIGN.md).

## 2026-10-04 Shared state locked by parts: one Shared<T>, keyed tables as fields, entries named in the header

Nodes: language/waiting/shared-objects, language/waiting/shared-objects/keyed-tables, language/waiting/shared-objects/shared-maps, compiler/waiting-contexts, compiler/waiting-contexts/state-locks, compiler/waiting-contexts/concurrent-map, compiler/completion-runtime, compiler/incremental-compilation

Owner-approved: The redesign's direction and Q1-Q18 were settled with the owner in the sessions of 2026-10-02 and 2026-10-03; on 2026-10-03, in conversation, written in Chinese: "Q19-Q26 approved as recommended (option A where options were given)", recorded on PR #208; on 2026-10-04, in the session, written in Chinese, after the handoff of PR #208 at `cb05ed6ae`, which showed every rule change with its before and after behavior: "I approve it again now. These are the exact words." (translated), and Q35 A ("No problem, do it this way", translated).

Summary: The shared-maps node is retired. `Shared<T>` is the one sharing primitive, and `KeyedTable<V>` is a value held as a field of a shared state instead of a separate `SharedMap` handle with nested keyed statements, because one primitive gives `atomic` one meaning, exclusive access to the whole state at one point, while the implementation locks only the parts a statement touches. An atomic statement names a table's entries in its header, by one key or by a `KeySet`, so every key is a value when the statement begins and the lock set is known before the guard. The compiler takes a state's lock units, each table field and one unit for the other fields, in declaration order, every table with header entries before the guard (Q26), and releases them at every exit; a guard that reads false registers its watch while still holding what it read (Q20); writing or swapping a table exchanges its entries in place (Q19). The runtime holds a key set's entries in the statement's frame in byte order (Q23), counts a whole hold's own entries (Q21), and sets SO_REUSEADDR on POSIX listening sockets (Q24). The design, firn's statements mapped onto it and the refused alternatives are in [the shared-state investigation](../research/investigations/shared-state/DESIGN.md).

## 2026-10-03 Firn's standalone deployment and Whitefoot Lua direction

Nodes: language/firn

Owner-approved: In the session, the owner accepted the standalone deployment
scope and Whitefoot Lua interpreter direction, then requested (translated
from Chinese): "Okay. Open a new PR, update the TODO to confirm this overall
direction, and give the Lua work its own TODO item with the important work."
This records Q1 (complete standalone application workloads) and Q2 (a
Whitefoot interpreter, beginning with a vertical slice); it does not approve
a VM, GC, locking design, schedule or merge revision.

Summary: Firn demonstrates Whitefoot through usable cache/session and scripted
conditional-update workloads with existing clients and unchanged business
logic, instead of a benchmark-only release or complete Redis ecosystem parity
as a prerequisite. Replication, clustering and unused feature families remain
later scope. Lua will be implemented in Whitefoot for Redis's execution
environment and tested first through a vertical slice; native Lua would not demonstrate
those language capabilities, and JIT is not a release prerequisite. The
[deployment direction](../research/investigations/firn/DESIGN.md#deployment-direction)
defines the evidence boundary; the TODO tracks unfinished work rather than
claiming these capabilities exist.

## 2026-10-02 Keep data only proofs read ordinary, and leave its cost to the compiler

Nodes: language/checks-and-proofs

Owner-approved: 2026-10-02, in the session, written in Chinese, after the handoff of PR #210's card and the witnesses written under its option A: Q25 A-prime, no proof declarations and the cost measured first ("Q25 choose A-prime, measure the cost first"); after the measurement, the node's ground as shown, naming what was measured ("agreed")

Summary: Data that only proofs read stays ordinary data under no declaration of its own, and removing its run-time cost is the compiler's work once a measurement shows it worth a pass, because a proof marking splits every name into two kinds with a one-way flow between them that a reader must keep straight, for a saving bounded below 1% of Snowghost's sequential style stage on two pages, while the compiler, which erases proofs before lowering and sees every call, finds the same data unaided ([proof-only data](../research/investigations/proof-only-data/DESIGN.md)). Proof declarations, proof-only parameters and a logical model are refused.

## 2026-10-02 Make box_segments_filled heap exhaustion instead of a refusal past 2^62

Nodes: language/checks-and-proofs/obligation-discharge, language/checks-and-proofs/range-facts, language/data-model/storage-shapes, compiler/storage-representation

Owner-approved: 2026-10-02, in the session, written in Chinese: Q34 A ("for Q25 option A I need to see what the code actually looks like; the others agreed"); after the handoff of PR #211, which showed every rule change with its before and after behavior and these tree edits, the change as shown ("agreed")

Summary: `box_segments_filled` returns its cell, summing its lengths and sizing its block at run time with the checked arithmetic of every other runtime allocation, so a total that wraps or a size the target cannot allocate is heap exhaustion, because its `None` covered only sizes above `2^62` bytes, which no supported heap can supply, while a smaller size the heap cannot supply already ended the program. Refused: keeping the target-independent predicate's `None`, and a `None` sized by the selected target, which would make a result depend on the target. The storage-representation, storage-shapes and range-facts nodes drop the predicate and the `Some` route from their wording.

## 2026-10-02 Compute an allocation's size at run time, and make a size the target cannot allocate heap exhaustion

Nodes: language/checks-and-proofs/obligation-discharge, language/data-model, compiler/diagnostic-repairs, compiler/prelude-records

Owner-approved: 2026-10-02, in the session, written in Chinese: after the handoff of PR #206's cards, Q33 B ("apart from 25, which I think needs research, I agree to all the others"); after the handoff of PR #209, which showed every rule change with its before and after behavior, the change as shown ("for Q25 option A I need to see what the code actually looks like; the others agreed")

Summary: An allocation's byte size is computed at run time with checked arithmetic, and a size that wraps `u64` or exceeds the selected target's runtime-allocation maximum is heap exhaustion before the allocator is asked, so no allocation count carries a static obligation, because a size the target cannot represent and a size the heap cannot supply both end the program from the trusted base, while proving the bound made writers clamp counts to ceilings no program needed ([layout friction](../research/investigations/layout-friction/DESIGN.md)). The static obligation and standing length bounds are refused; the OP-9 repair, the target-stop report and the per-site count bound retire with the obligation, and the opaque-struct decision keeps a uniform layout ceiling without the allocation-size proof.

## 2026-10-02 Separate callables from values in name competition, and name the call behind a lost bound

Nodes: language/name-resolution, compiler/diagnostic-repairs

Owner-approved: 2026-10-02, in the session, written in Chinese: after the handoff of PR #206's cards, Q29 A and Q32 B ("apart from 25, which I think needs research, I agree to all the others"); after the handoff of PR #207, which showed every rule change with its before and after behavior, Q35 A and the change as shown ("for Q25 option A I need to see what the code actually looks like; the others agreed")

Summary: The lexical identifier domain splits into callables and values, a module alias being both, and two declarations compete only within a class, except that two declarations of one module's inventory compete whatever their class, because no use admits both a callable and a value while an alias binds by path alone; a local value beside a function of its spelling is therefore neither a redeclaration nor a shadow, which the layout census found cost every merge of separately written records renames ([layout friction](../research/investigations/layout-friction/DESIGN.md)). An unproved subscript bound whose length facts a call's row removed is asked again on a copy of its state with those cells put back, and when that discharges it the repair names the call and offers the callee's `ensures` and, where it would help, the row the callee's body exhibits, beside the guard; acceptance never reads the copy, and receipt keys leave out what bodies exhibit.

## 2026-10-02 Keep killed length facts and stored positions to the writer, after the layout-stage census

Nodes: language/effects, language/checks-and-proofs/range-facts

Owner-approved: 2026-10-02, in the session, written in Chinese, after the handoff of PR #206's cards: Q30 A and Q31 A, together with Q29 A, Q32 B and Q33 B, which their own changes record, Q25 being left for research ("apart from 25, which I think needs research, I agree to all the others")

Summary: A census of Snowghost's layout stage, deleting each of its 228 length guards in turn, found that a callee row covering a window killed the caller's length fact behind 9 of them, that 68 were not needed, and that 151 bounded an index no fact had bounded, 90 of them a position read from another window ([layout friction](../research/investigations/layout-friction/DESIGN.md)). `language/effects` now records that a write at a computed index stays attributed to the window that holds it and a covering row keeps killing its callers' length facts, the writer narrowing the row, passing a range reference or stating the length unchanged; refused: attributing such writes to the window's filled slots, requiring the narrowest row, and inferring private functions' rows. `language/checks-and-proofs/range-facts` now records that no ordinary obligation consumes a range fact, so a subscript at a stored position is bounded by a guard; refused: written instances in local invariants with range terms over integer fields, and range terms over enum payloads.

## 2026-10-02 Keep shared maps of entries in a runtime concurrent index, and bound every wait on them

Nodes: language/waiting/shared-objects/shared-maps, language/waiting/shared-objects, compiler/waiting-contexts/concurrent-map, compiler/waiting-contexts

Owner-approved: 2026-10-02, in the session, written in Chinese, after the handoffs of PR #202: cards #1 to #11 as recommended, #6, #7 and #9 after they were explained again ("the others agreed as recommended", then "9 agreed. The others agreed too"); the revised card #9, which replaced the per-cell hand-off and the owed reservation first approved with the keyed statement's patience and ticketed holds and with the borrowed hold ("#9 approved"); and the wording added to #9 after review, that every retry counts against patience, why it counts pauses rather than wakes, and that the count is provisional ("confirmed"). This ruling authorizes no merge.

Summary: State that many contexts reach by key is a shared map, `SharedMap<V>` with state `SharedMapState<V>`, keyed by byte strings, whose entries are reached only inside keyed statements that hold one entry and whole-map statements that hold them all; a keyed or whole-map block may hold objects but not wait, so entries are always taken before objects and no cycle of waits forms, which replaces the rule that an atomic statement's block contains no atomic statement. The runtime keeps the map in one concurrent hash index in C with 16-byte cells locked by one compare-and-swap, cooperative moves, entry nodes from per-user chunks, claims of removed cells settled by pending marks, and huge-page cell arrays; it led or tied every cell of the fourth duel against growt and DashMap. A keyed statement that has waited 2^16 pauses, each retry counted, holds the whole map, whole-map statements take turns by ticket, and an object statement in a map block borrows a hold handed to a parked context, so every begun statement takes effect [WAIT-2]. A statement reached through a reference parameter whose row writes nothing below it no longer counts a handle of its own. Refused: a library map behind a `Shared` object, keys of any type, shards of `Shared` objects, guarded object statements in map blocks, cache-line buckets, a per-cell waiter mark, racing holds, take-back and an owed reservation. Evidence: [the investigation](../research/investigations/concurrent-map/DESIGN.md).

## 2026-10-02 Make the range derivation order-free and refute it by conflict-directed backjumping

Nodes: language/checks-and-proofs/range-facts, compiler/range-judgment, language/checks-and-proofs, language/parallelism/loop-permission, language/ownership, language/data-model/storage-shapes, compiler

Owner-approved: 2026-10-02, in the session, written in Chinese, after the handoff of PR #204: Q22, Q23 and Q24 as recommended ("22-24 approved")

Summary: The range judgment's theory solves a set's equalities over the integers, renaming an atom by an integer change of variables until an equality has a unit coefficient, and tightens each inequality over the free atoms, so its verdict depends only on the set of literals and a contradiction stays one as literals are added; solving only equalities that already had a unit coefficient made `x == 3z, x == -2y, x == 3` refuted in one order and open in the other. Refused: an order of solving stated in the specification, and rational solving with literals tightened in the problem's own atoms. A branch is split on any open item into all of its cases, two reads kept from being one element split over their differing positions, so the clause's verdict is the same in every split order; a pair kept apart at two positions was left unsplit, and a pair at strided indices was split without end. Refused: a split order stated in the specification. The solver records the splits each literal and contradiction rests on and closes a split's other branches when a branch is refuted without its case, conflict-directed backjumping, which keeps every verdict and takes `owner_loop.wf` from about 12.5 s to about 1 s. Refused: the full case analysis, a memo of refuted literal sets, and splitting first on the read pairs the open conclusion reaches. Evidence: [the order-free derivation and the result](../research/investigations/unique-keys/POINTWISE.md#an-order-free-derivation). The last five nodes named here are unchanged by this entry and carry the ruling of the entry below; they are listed because this change, made on that one's branch before it reached main, reaches main with it.

## 2026-10-02 Prove range facts over derived index arrays, hand them back as postconditions, and certify scattered writes

Nodes: language/checks-and-proofs, language/checks-and-proofs/range-facts, language/parallelism/loop-permission, language/ownership, language/data-model/storage-shapes, compiler, compiler/range-judgment

Owner-approved: 2026-10-01 and 2026-10-02, in the session, written in Chinese: before the work, Q1, Q2 and Q3 as recommended and Q4 with a change, both steps done and the second needing no further confirmation ("Q4, two steps, but do not confirm the second step"; "agree to the rest"); after the first handoff of PR #203, Q5 to Q15 as recommended ("Q5 to Q15 all approved as recommended"); then Q16 B, which reopened Q11 and Q12 for range postconditions ("Q16 choose B, hand off again when done"); and after the second handoff, which showed each card, the other tree edits and every rule change against v0.83 with its before and after behavior, Q17 to Q21 as recommended, with the proof-cost work in a pull request of its own after this one ("Q17 to Q21 all approved as recommended; the proof-cost optimization goes after 203, in a separate PR"). This ruling authorizes no merge.

Summary: A function's requirements and postconditions and a loop's header invariants may state bounded range facts, one or two bound variables over integer element reads, which a separate range judgment run after ordinary entailment proves at calls, loop entries, backedges and the exits that select a postcondition, by one fixed derivation: instances only at values the problem's own reads select, case splits on writes, joins, read pairs and disequalities, and a theory of unit equalities, read congruence and Fourier-Motzkin over integer-tightened literals asked for a rational solution, so the verdict does not depend on an order; only the problem's size is bounded, provisionally 4096 atoms and 256 instances of one fact, and a loop nest or header the walk cannot follow within eight is the checker's unsupported capability. Copies out of storage are new storage with unknown contents. A fact crosses a call both ways: as a requirement owed at the call, and as a postcondition owed at the exits that select it and taken by the caller at the result ordinals it names, a routed one in the arm of a `match` that takes its variant; the caller also takes each FN-9 relation whose sides are range terms, and the fill constructors' contents are postconditions of their PRE-1 rows. A routed postcondition is selected by the walk's own knowledge of variants, an inhabited instance must select each postcondition, a postcondition never reads a parameter the call consumes, and in a generic function a clause over a type parameter's values states nothing at a non-integer instance. Live storage carries no fact across passes. A counted loop's `apart` certificate proves two iterations' element accesses disjoint; a holding one admits its placed writes to the counted permission as the one separation source besides the shared overlap relation, and a failing one rejects the program. Refused: keeping no quantified storage facts with a copy back into document order, a ghost model of the document as a forest, facts inside the entailment flow's domain, branch and elimination ceilings, three or more bound variables, written instances for every obligation, and facts that cross a call only as requirements beside the fill constructors' contents as a separate source. The storage-shapes refusal of a monotone offsets fact now stands on the range reference, since quantified facts are no longer refused outright. Evidence: [the derivation and measurements](../research/investigations/unique-keys/POINTWISE.md).

## 2026-09-30 Rebuild a hash map before three quarters of its buckets are used, and not at its ceiling

Nodes: language/data-model/hash-map-storage

Owner-approved: 2026-09-30, the owner approved the PR #200 handoff's cards Q31 and Q32 as recommended and the rest of the handoff ("Q31 and Q32 agreed; Q33 A; the rest agreed", written in Chinese); on 2026-10-01 the owner confirmed the two wording corrections the final review brought after it, an empty map's growth to one bucket and three eighths of the buckets in the refused rebuild at the ceiling ("confirmed", written in Chinese). This ruling authorizes no merge.

Summary: A HashMap now rebuilds before an insertion once its filled and vacated buckets number three quarters or more of its buckets, at the same capacity when fewer than half that mark are filled and otherwise at twice the capacity, or at one bucket from none, up to its ceiling, because linear probing walks every filled and vacated bucket and firn's `INCR` ran 1.87 times as fast as with growth only when full ([firn](../research/investigations/firn/DESIGN.md#the-hash-maps-growth-results)); the two constants are provisional. A map already at its ceiling is not rebuilt by an insertion, so a map created at its ceiling never allocates again and its vacated buckets wait for `hash_map_rehash`; that ruling is provisional, and the churn it leaves is a todo item. Refused: rebuilding only when no bucket is left, counting only filled buckets, and the same-capacity rebuild at the ceiling.

## 2026-09-30 Correct storage operation spellings and scope-end release wording

Nodes: language/data-model/storage-shapes

Owner-approved: 2026-09-30, the owner confirmed the PR #197 handoff's storage-shapes wording corrections ("confirmed", written in Chinese): use named operation arguments and qualify ordinary scope-end release by the content's drop capability. This ruling authorizes no merge.

Summary: Correct the place_back and free_empty examples to name their arguments and write the zero length as a typed literal. State that ordinary scope-end release requires drop, while a window can be drained by taking out and consuming its elements and then consuming the proved-empty cell. These wording corrections match the existing OP-14 and PROV-6 rules; they introduce no new language or compiler decision.

## 2026-09-30 Retain runtime hashing and retire the module-product import prototype

Nodes: compiler, compiler/diagnostic-rendering, compiler/incremental-compilation

Owner-approved: The owner approved the complete PR #160 retain/remove list in the session ("agreed", written in Chinese): retain runtime SHA and its dependencies, CI and tests, the independent example syntax corrections and research evidence; remove structural-body and lowering import, their identity/serialization support and their dedicated fixes/tests from mergeable code, preserve the historical prototype, keep the approved SHA and diagnostic grounds, and leave the unqualified import proposal in research. The earlier approval of the SHA and diagnostic choices remains in force. This ruling authorizes no merge.

Summary: Keep runtime cache SHA-256 through the safe sha2 API with full key/checksum checks and independent constant specification hashing, and keep the diagnostic-schema rationale without its obsolete dependency-free premise. Restore the incremental tree's ordinary composition stage and reject the tested per-product import representation on its recorded matched-hashing latency, memory and storage costs; retain the broader incremental objective and the technical wording of the finer-query work order. Retire the import implementation and tests of that mechanism together, preserving the complete prototype at the revision linked by the [experiment disposition](../research/experiments/modular-build-cost/RESULTS.md#disposition-of-the-module-product-prototype). Existing module verdict, proof-receipt and native-object reuse and their checks remain. No specification or conformance rule changes.

## 2026-09-30 Complete a bounded wait even under a pinned pool, and record the switch it makes

Nodes: compiler/waiting-contexts/bounded-waits, compiler/waiting-contexts, compiler/completion-runtime, language/data-model/opaque-struct, language/system-interface/clocks, language/system-interface/deadlines, language/system-interface/writable-directory, language/system-interface/outcome-typing

Owner-approved: 2026-09-30, the owner approved decision cards 6 to 9 of the completion review's findings as recommended ("all agreed", written in Chinese): card 6 took the pinned-pool exception, card 7 option B, and card 8 the opaque-struct wording.

Summary: compiler/waiting-contexts/bounded-waits now states that an operation with a deadline that reaches the helpers switches the program to the policy the first context other than the root switches it to, because a program that bounds a wait waits on another party, refusing a helper that retires after that one operation until a program shows the handoff cost; and that a pool `WF_IO_HELPERS` pins grows by one helper when none is free to take such an operation, the waiting thread of a pool pinned at zero leaving it to that helper, because [PRE-2] now produces the outcome once the deadline is reached, which the thread inside the operation cannot bring about. compiler/waiting-contexts and compiler/completion-runtime name the switch where they said only a context started it. language/data-model/opaque-struct says a host function forms every opaque struct its module declares, handles and values such as `Instant` alike, as [TYPE-2] does since v0.83. The other nodes named here are the previous entry's, which this branch also brings to main. This ruling authorizes no merge.

## 2026-09-30 Give programs clocks, deadlines and append-only files

Nodes: language/system-interface/clocks, language/system-interface/deadlines, language/system-interface/writable-directory, language/system-interface/outcome-typing, compiler/waiting-contexts/bounded-waits

Owner-approved: 2026-09-30, the owner ruled Q23 B, Q24 A, Q25 D and Q26 A in the session, then Q27 to Q30 as recommended ("Q27 agreed. Q28 agreed Q29 agreed Q30 agreed", written in Chinese), and approved the handoff's decision cards 1 to 5, one per node named here, with the specification's revisions ("all approved", written in Chinese).

Summary: language/system-interface/clocks gives the entry a monotonic `Clock` and a calendar `WallClock` in `Inputs`, makes a monotonic reading an `Instant`, an opaque copyable struct with one private field that only host functions form, has `now` write its clock so that [HOST-1] orders two reads through it, keeps every `Instant` operation total, and gives `sleep_until` and every deadline an `Instant` and no clock. language/system-interface/deadlines puts `deadline: Option<Instant>` on the six operations that may wait on another party, reported as `DeadlinePassed()` only once the clock has reached it and with nothing transferred, and none on file operations. language/system-interface/writable-directory splits `Inputs.cwd` into a read half and a write half that close separately, so closing the write half weakens it, and admits only appending, with `sync_file` promising the hand-off to the host's durability mechanism and no crash model. language/system-interface/outcome-typing replaces its `IoError` decision so that `DeadlinePassed`, which no host produces, carries no code. compiler/waiting-contexts/bounded-waits keeps each driver's deadlines in a heap only its thread touches, bounds every park and poll by its head, cancels through the route that holds the operation, and routes an operation with a deadline off the driver thread. Grounds: [the design](../research/investigations/io-model/TIME-AND-FILES.md) and its Experiment 8. This ruling authorizes no merge.

## 2026-09-30 Grow the helper pool past its ceiling while every helper waits on a peer

Nodes: compiler/waiting-contexts, compiler/completion-runtime

Owner-approved: 2026-09-30, the owner approved Q22 ("Q22 approved", written in Chinese), whose card recommended the implemented rule, after the handoff that listed the reworded reason of the decision sending operations to helpers once contexts run and the completion-runtime ceiling wording as its other tree edits, and on the same day confirmed the new decision's refused alternative as reworded afterwards, without the effort of porting it per host ("1 confirmed", written in Chinese).

Summary: compiler/waiting-contexts adds the decision that once contexts run a queued request is never left behind a helper pool whose every helper is inside a request that may wait on another context (a socket accept, connect, receive or send, or an unpositioned stream read or write): the pool starts one more helper past the eight-helper ceiling, within records for a provisional 256 helpers, and a program past them or refused a thread stops with a report, because eight such helpers otherwise left the waited-for context's request queued and stopped the program with no report against [WAIT-2], reachable on Windows by eight listeners accepting at once, while [SCOPE-3] lets a runtime resource stop a program. It refuses the fixed ceiling, and a readiness-driven adapter alone, which cannot wait on a standard stream shared with other processes without making it nonblocking under them, and leaves the threads such an adapter would save to `docs/todo.md`. The reason of the decision sending operations to helpers once contexts run no longer names an open, which waits for the host alone, and compiler/completion-runtime says eight bounds the pool's growth on demand rather than helper storage. Grounds and the witness: [the concurrency model, section 10.6](../research/investigations/io-model/CONCURRENCY-MODEL.md#106-a-pool-whose-every-helper-waits-on-a-peer). This ruling authorizes no merge.

## 2026-09-30 Start contexts only at a spawn and close the runtime's progress gaps

Nodes: language/parallelism, language/waiting/shared-objects, compiler/waiting-contexts, compiler/completion-runtime, language/ownership, language/checks-and-proofs, language/checks-and-proofs/requires-entry-contract

Owner-approved: 2026-09-29 and 2026-09-30, the owner ruled Q9 to Q15 on the concurrency model in the session, each as option A (the spawn model; weak fairness; retire mustpar; ghost state later; build spawn in this pull request; keep the handoff bound and the join placement and withdraw which calls start contexts; fix the runtime's gaps here), then approved cards 1 to 6 of the spawn handoff and every other tree edit it listed ("#1 approved, 2 approved, 3 approved, 4 approved, 5 approved, 6 approved. Then approve all the others too", written in Chinese); on 2026-09-30 the owner approved the final handoff ("all approved", written in Chinese), which listed the tree edits made after that ruling: compiler/completion-runtime's two helper decisions now hold until a context other than the root starts, R1 states the `WF_IO_HELPERS` exception, the reap decision cites the echo rates of both measurement sessions, the bound-spawn join criterion is stated as one account with naming the binding, and the `mustpar` refusal says two conformance cases wrote its forms. The last three nodes named here keep the revisions the entries below record.

Summary: language/parallelism replaces the sequential meaning, under which an implementation could run any permitted waiting call as a context, with contexts that start only at a `spawn` of a waiting call and run concurrently with their starter while a call that is not spawned runs in order, because concurrent I/O has programs with no sequential schedule and a sequentially correct poll loop can hang when overlapped unasked; a spawn stands as the call of an expression statement or an ordinary let, takes only value parameters, and is joined when its activation leaves or, for a let, at the first later statement of its block that names the binding or leaves the block. mustpar is refused with a reopening condition, as is a spawn of a callee that does not wait. language/waiting/shared-objects restates progress as weak fairness under the premise that every context keeps reaching waits, refusing strong fairness and the start of calls around a waiting guard. compiler/waiting-contexts lowers spawns and bound spawns to those join points and keeps the promise with three new decisions and a restated one: once a context other than the root starts, operations the ring does not carry run on helper threads (R1); a context yields after 64 waits answered without suspending when another is ready on its driver (R2); a driver reaps after every 64 resumptions as well as when idle (R3); and any idle driver stops a program that can take no step, with a report, counting host waits per driver (R4). The handoff bound's citation moves to [WAIT-2], and the decision on which calls start contexts is withdrawn. compiler/completion-runtime's decisions that keep the helper pool at zero beside a ready ring, and grow it only under measured demand, now hold until a context other than the root starts, after which R1 applies. Evidence: [concurrency model, section 10](../research/investigations/io-model/CONCURRENCY-MODEL.md#10-building-the-model).

## 2026-09-29 Owe unrouted postconditions at propagated exits and restate the type-invariant decisions

Nodes: language/checks-and-proofs, language/checks-and-proofs/requires-entry-contract, language/waiting/shared-objects, language/ownership, language/parallelism, compiler/waiting-contexts

Owner-approved: 2026-09-29, the owner approved decision cards 1, 2 and 3 of the TYPE-11 review as recommended ("cards 1, 2 and 3 all approved, do as recommended", written in Chinese).

Summary: Card 1: language/checks-and-proofs/requires-entry-contract adds the decision that an unrouted postcondition, and so a type invariant over a written reference parameter, holds at every propagated error exit as at every explicit return, because [CALL-6] gives it to the caller on its normal continuation, which a call returning Err reaches; before, [FN-9] left the propagated exit unselected, so a caller could hold an exit-state relation the callee never proved, which the review showed with a subscript past a window. Card 3: language/checks-and-proofs restates two decisions the review found wanting in wording only: the contracts decision's reason now names a callable's own contract and the invariants its parameter and result types declare as the facts crossing a call, and the type-invariant decision is shortened, keeping the construction obligation, its reasons and its refused alternatives while [TYPE-11] lists the hand-off points. Card 2 changed only the specification's failure citation for TYPE-11 and touches no node. Nodes also names the nodes of the earlier entries this branch brings to main, because the newest entry names every node changed against main. This ruling authorizes no merge.

## 2026-09-29 Write a type invariant with an explicit binder

Nodes: language/checks-and-proofs, language/waiting/shared-objects, language/ownership, language/parallelism, compiler/waiting-contexts

Owner-approved: 2026-09-29, the owner approved the explicit binder after comparing it with an implicit `self` or `this` ("agreed on the explicit binder, it is indeed better", written in Chinese).

Summary: language/checks-and-proofs adds the written form of a type invariant, `invariant name(binder): left op right;` after the struct's fields, whose relation is judged as the requirement clause of a function with the binder as its one parameter, because Whitefoot has no receiver and names every value in a clause by a declared name, so the relation reuses the requirement clause's forms, diagnostics and repairs, and the name identifies the invariant as a local invariant's name does. An implicit `self` or `this` binder is refused because no other construct has a receiver, so it would be a reserved word naming a value in one clause, and bare field names because a field name alone is a place in no other clause. The form was chosen while implementing [TYPE-11] and held as an amendment until this ruling. Nodes also names the nodes of the earlier entries this branch brings to main, because the newest entry names every node changed against main. This ruling authorizes no merge.

## 2026-09-29 Hold struct invariants at the declaring module's boundary

Nodes: language/checks-and-proofs, language/waiting/shared-objects, language/ownership, language/parallelism, compiler/waiting-contexts

Owner-approved: 2026-09-29, the owner approved decision card 7 of the concurrency-model investigation ("card 7 approved, build it at the module boundary", written in Chinese), after remarking that an invariant bound to a struct would be most useful if kept for the value's whole life.

Summary: language/checks-and-proofs adds a decision that a struct may declare difference-bound invariants over its own fields, owed at every construction and at every hand-off of the value (a function's exits when it writes the value, each call passing it, a shared object's creation and an atomic block's exits) and assumed at every function's entry, with every field private or public readonly so that only the declaring module writes fields. It reverses the refusal of type-level struct invariants approved with PR #169: that refusal's first reason, that every field write would owe the invariant, no longer holds, because ownership, non-escaping references and no global mutable state make a value unobservable between two writes of one body, so only hand-offs owe it; the refusal is restated as the per-write form, and its second reason becomes its own refusal of invariants relating a value to another value, which stay contracts. The [investigation](../research/investigations/io-model/CONCURRENCY-MODEL.md#56-an-invariant-for-the-whole-life-of-a-value) holds the rule, SPARK's Type_Invariant as precedent and the probes; a shared object's invariant, which the owner chose to declare on the state type, is this one. Nodes also names the nodes of the shared-objects entry below, which this branch brings to main, because the newest entry names every node changed against main. This ruling authorizes no merge.

## 2026-09-29 Add shared objects and promise progress while a guard waits

Nodes: language/waiting/shared-objects, language/ownership, language/parallelism, compiler/waiting-contexts

Owner-approved: The owner approved all four decision cards for PR #173 and the specification revisions ("all decisions approved, the spec revisions approved too", written in Chinese) on 2026-09-29, choosing for the fourth card the recommendation revised after the question about one thread waiting on itself: the language promises progress while a statement waits for its guard.

Summary: Add language/waiting/shared-objects: state that several contexts reach is a `Shared<T>` object changed only in `atomic` statements, which count as waiting calls with no waiting call or atomic statement inside, hold a handle of their own, take an optional `when` guard the block may use as a proved fact (kernel-spec v0.82 ENT-3 S1), release the state with the last handle (STOR-3 now leaves that one release to the count), and provisionally all hold the object exclusively. Per the fourth card, add its progress decision (SHARE-3, WAIT-2): while a statement waits for its guard, each call around it that the permission covers executes as a context and its starter waits for it only at a statement that needs its result or exit, and a statement whose guard stays true takes effect while every context keeps reaching its end or a wait for something not yet there; the reason in its first decision drops the in-order conformance it no longer has, and decision 3's note that STOR-3 awaited a ruling now cites the ruled rule. Correct the channel refusal there: the sharing rule no longer separates channels from shared objects, and a channel whose send waits is a guarded ring over this form, so the refusal rests on expressiveness and cost. Restate language/ownership's global-state decision and language/parallelism's context decision with their reasons, the latter without the amendment's clause that running a call early leaves open whether a statement waiting on a guard completes, which the fourth card reverses, and replace the parallelism refusal of a progress marker with the reason that SHARE-3 promises that progress for every covered call. Add the object layout, the spin-then-park lock that wakes the queue's head to retry, and guard watchers to compiler/waiting-contexts. The [shared-objects record](../research/investigations/io-model/SHARED.md) holds the grounds and Experiment 7. Remove the four accepted amendments; a new amendment to compiler/waiting-contexts, which bounds overtaking and changes which calls start and where a bound start joins to meet the promise, awaits its own ruling. This ruling authorizes no merge.

## 2026-09-29 Admit element-subtree loop accesses and add segmented storage

Nodes: language/parallelism/loop-permission, language/data-model/storage-shapes, compiler/storage-representation, language/data-model, language/data-model/opaque-struct, language/ownership/affine-replacement

Owner-approved: 2026-09-29, the owner selected option C for element-subtree loop writes and the segmented-storage design earlier in the session ("agreed, very clean; do it this way", written in Chinese), then approved PR #186's handoff, decision cards Q1 to Q4 and the listed other tree edits, writing in Chinese "all agreed".

Summary: A counted loop's element family becomes every write, read or borrowed argument at or below one proved affine-mapped element, through fields, payloads, cell contents, subscripts and ranges, because aggregates own their parts and a cell has one owner; element maps on overlapping roots still deny. A fourth storage shape, a run of segments, holds variable-length per-item output in one contiguous buffer whose boundaries only the storage sets, so distinct segments are distinct storage, after one contiguous buffer ran five to eleven times faster than a buffer per item. Q1 keeps its elements copy, Q2 has its construction return nothing when the language-ceiling size predicate fails, Q3 reaches it only through the range references to one segment and to all elements, and Q4 lays it out as one header-first block whose element offset is recomputed, provisionally. The data-model ancestors, the opaque-struct declaration list and the affine-replacement move refusal name the fourth shape; the last now covers every runtime-capacity content, as the specification already did. Refused: an offsets witness type, a proved non-decreasing array fact, a buffer per item, and an element family of direct subscripts only. Evidence: [segmented storage](../research/investigations/segmented-storage/DESIGN.md).

## 2026-09-29 Stop every program a test compiled after 60 s

Nodes: compiler/verification

Owner-approved: 2026-09-29, the owner approved decision card 1 of PR #188, the program deadline, in the session ("#1 approved", written in Chinese).

Summary: compiler/verification gains the decision that every program a test compiled runs as its own process group with both outputs drained and is stopped after 60 s, in the library's and the command-line tool's unit tests, the program suites and the conformance adapter, which reports the stop as a stopped case and never as a verdict, because four backend unit tests whose programs waited without end held a local gate for almost half an hour, while the slowest unit case took 6 s alone and every conformance program exited within about 5 ms. The limit measures no case, unlike the per-case limits the budget decision refuses. Refused: the command deadline alone, and the test harness's report of a long test. Evidence: [program deadline](../research/investigations/test-economy/time-budgets.md#stop-a-program-that-never-finishes).

## 2026-09-29 Hold verification stages to time budgets judged from the change

Nodes: compiler/verification

Owner-approved: 2026-09-29, the owner ruled on PR #187's cards in the session: Q6 option A (Cargo's and the test harness's own processor default), Q7 changed to 1.25 times the slowest run with a judgment on every overrun ("change it to 1.25, and add active judgment"), and Q8 option A (a green hosted gate on the exact revision is its make check), written in Chinese; the handoff also listed the refused lower gate optimization level.

Summary: compiler/verification's local-parallelism decision keeps Cargo's and the test harness's default of every processor available to the process, since the host-wide lock already excludes the commands a reserve of two was for. A new decision gives every labeled stage a wall-time budget per hosted runner class, 1.25 times its slowest recorded run, which CI records without changing the stage's status and fails in a final verdict step; an overrun is judged from the change, fixed or raised with the owner, re-run once when unclear, and reported as runner variance when the change plainly cannot explain it, because seven runs of identical source varied by up to 1.55 times per stage and 3 times for clippy. A new decision makes a green hosted gate on the exact revision to be merged, a head current with main, that revision's make check. Refused: a fixed pool of two, the online processor count, job timeouts alone, timing against the merge base, failing a stage's own command, 1.5 times the slowest run, treating every overrun as a cause or a raise, and a lower gate optimization level. Evidence: [time budgets](../research/investigations/test-economy/time-budgets.md).

## 2026-09-29 Spend the recursion budget only at group calls

Nodes: compiler/parallel-lowering/two-worlds, compiler/parallel-lowering

Owner-approved: 2026-09-29, the owner approved decision card 1 of PR #177, the recursion-budget-at-splits amendment, in the session (written in Chinese).

Summary: Apply the recursion-budget-at-splits amendment unchanged apart from its replacement note. compiler/parallel-lowering/two-worlds replaces the budget decision's "intra-component calls and callbacks decrement it" with a decrement only at calls in an actualized statement group (a published member's callback, the inline member and its refused edge), while any other call into the component passes the budget on, because the budget bounds how deeply offers nest and a call outside every group offers nothing: the per-call decrement spent the default budget on a deep document's one-child descents and held Snowghost's preorder style traversal to 1.04 times at four workers on ecma262 and 2.57 on html5, and the new rule reaches 3.10 and 3.67 (research/investigations/call-offer-grain/DESIGN.md, the recursion budget at splits). Two refused alternatives are recorded: the per-call decrement, and keeping it with a larger default budget. A fixed depth still cannot follow an unbalanced tree (apollo11), recorded in docs/todo.md. Nodes also names compiler/parallel-lowering, the node of this PR's earlier call-grain entry, because the newest entry names every node changed against main. This ruling authorizes no merge.

## 2026-09-29 Offer a call only when its callee recurses or reaches the work unit

Nodes: compiler/parallel-lowering

Owner-approved: 2026-09-29, the owner approved the call-offer-grain amendment of PR #177 in the session ("the improvements above should all go in", written in Chinese).

Summary: Apply the call-offer-grain amendment unchanged apart from its replacement notes. compiler/parallel-lowering replaces the scalar-leaf decision with the call grain: under --par a permitted statement-group call is offered only when its callee belongs to or reaches a cyclic call component or its static work summary reaches the 150,000-unit work unit, `--par-call-grain off` offers every permitted call and `--par-ledger` names each omitted offer, because 99 percent of the first large real program's call offers called callees of static weight at most 100 and made its page setup up to 37 times slower at four workers than at one, while the rule kept every measured page's setup within 5 percent or 10 ms of its one-worker time and left the formal kernels byte-identical (research/investigations/call-offer-grain/DESIGN.md, implementation results). It also replaces the sequential-refusal decision with one that keeps refusal off and records the grain's two known provisional limits and their reopening condition, and adds five refused alternatives: the scalar-leaf limit, pricing without a recursion exemption, offering only callees that reach a loop or recursion, sequential refusal by default, and stopping publication from unprofitable call sites at run time. This ruling authorizes no merge.

## 2026-09-29 Exclude waiting recursions from the budget family and carry Result and Option payload data lazily

Nodes: compiler/parallel-lowering/two-worlds, compiler/checker-facts, language/checks-and-proofs, language/checks-and-proofs/automatic-facts, language/checks-and-proofs/requires-entry-contract, compiler/payload-enum-layout

Owner-approved: 2026-09-29, the owner approved decision cards 1 to 4 for PR #184 (written in Chinese): the waiting-recursion-budget and checker-facts-payload-root amendments and #180's two scope choices.

Summary: Apply the two reviewed amendments unchanged apart from their replacement notes, whose refused prior decision two-worlds now lists as a plain refused alternative. compiler/parallel-lowering/two-worlds adds components with a waiting member to the exclusions from the recursion-budget family, because a waiting function is a resumable frame entered by a transfer with no ordinary signature for a budget variant to stand behind; the offers such a recursion reaches keep their dispatch without a budget, and a budget-carrying frame variant and withdrawing those offers are refused (PR #182). compiler/checker-facts replaces its conditional-Result decision with a private payload root over every integer value or measure a Result or Option success payload supplies, adds that only an integer-payload Result receives its conditional state at every value while other admitted values receive one where evidence first arises, and extends measure placement to integer-field values carried only from already interned terms, because specification v0.80 extends conditional success transport to those payloads and absent states prove the same goals at no closure or join cost (PR #180). The owner also confirmed #180's scope choices recorded in specification v0.80: the `Some` route admits the same payload data as `Ok`, and MSR-3 carries a construction's operand. Nodes also names the nodes of the other entries this merge brings to main (the aggregate-postcondition and payload-enum-layout entries), because the newest entry names every node changed against main. This ruling authorizes no merge.

## 2026-09-29 Admit integer fields of results and payloads, written-parameter exit fields, widening conversions and the Option route

Nodes: language/checks-and-proofs, language/checks-and-proofs/automatic-facts, language/checks-and-proofs/requires-entry-contract, compiler/payload-enum-layout

Owner-approved: the owner approved PR #169's proposal parts A to F together with its list of what must still be refused, and ruled that PR #172's approved Option success route (shape 4) lands with it, since both rewrite FN-9's admission sentence.

Summary: Apply the aggregate-postcondition proposal and shape 4 of writer-lost-facts. checks-and-proofs replaces its decision on measures reached from a result place with one admitting fragment-integer fields of a result or a routed success payload, read at a selected return from the returned place, construction operand or forwarded payload and carried by MSR-3's placements only where the field's source place is already a term, adds the widening-conversion decision (part E), and refuses integer-tuple results, type-level struct invariants, fields without placement transport, carrying every field, getters and, for now, field atoms in loop invariants. automatic-facts replaces its conditional-Result decision with evidence over a Result or an Option whose private payload root carries the payload's integer value or its fields and measures, merging the Option-route revision approved in PR #172 (recovered from d06683c4f) with part D, and refuses a route for every one-payload enum. requires-entry-contract replaces the `Ok(value: name)` decision with the `Ok` or `Some` route over the payload's data, merging the Some-route revision with part A, and extends the exclusive-parameter decision to fragment-integer places (part F). The [aggregate-postcondition investigation](../research/investigations/aggregate-postconditions/DESIGN.md) and the [writer-lost-facts investigation](../research/investigations/writer-lost-facts/DESIGN.md#shape-4-option-results) hold the probes and grounds; specification v0.80 implements them [FN-9, CALL-4, MSR-3, ENT-2, ENT-3, ENT-5, CALL-6, DIAG-1, DIAG-2, TYPE-5, GIVE-1]. Nodes also names compiler/payload-enum-layout, the node of the PR #174 entry this merge brings to main, because the newest entry names every node changed against main. This ruling authorizes no merge.

## 2026-09-29 Deliver value-initializer facts only where the closure cannot derive them

Nodes: compiler/checker-facts, language/checks-and-proofs/obligation-discharge/loop-fact-retention, language/checks-and-proofs/automatic-facts, language/numeric-conversion, compiler/numeric-conversion-lowering, language/surface-form, language/surface-form/text-literals, compiler/diagnostic-repairs

Owner-approved: 2026-09-29, the owner approved the checker-facts-delivery-roots amendment in the session ("approved", written in Chinese).

Summary: Apply the checker-facts-delivery-roots amendment of PR #175 unchanged. compiler/checker-facts adds that value-initializer delivery materializes only relations the continuation's closure cannot derive, and that a literal carrier's given-value equality enters the edge's ordinary closure incrementally, because a literal relates its value to every term of the function: materializing each consequence tripled the retained proof of the wfgrep program, and a full closure per literal edge slowed its check by 29 percent (research/investigations/writer-lost-facts/DESIGN.md, implementation measurements). Three refused alternatives are recorded: materializing every joined consequence under a raised proof-size ceiling, delivering a literal carrier as its equality alone, and a full closure per literal edge. Nodes also names the nodes of the other entries this merge brings to main (PRs #166, #167, #168, #171 and the loop-exit entry of PR #175), because the newest entry names every node changed against main.

## 2026-09-28 Add the total rounding conversion into float formats

Nodes: language/numeric-conversion, compiler/numeric-conversion-lowering, language/surface-form, language/surface-form/text-literals

Owner-approved: 2026-09-28, the owner approved the #171 decision cards (rounding-conversion, rounding-conversion-lowering) in the session handoff

Summary: Apply the two reviewed amendments of PR #171 unchanged. language/numeric-conversion adds `cvt.nearest::<Src, Dst>`, total over the 20 pairs with a float destination, returning the exact conversion's value where its domain holds and otherwise the nearest destination value with ties to even, with no domain obligation and no fact about its input, and records five refused alternatives: a `.strict` suffix, an f64-to-f32 float-table row, a library rounding from the bits, a rounding bare `cvt`, and integer destinations. compiler/numeric-conversion-lowering keeps the rounding mode through checked expressions and IR and emits the exact conversion's float-destination sequence, which rounds to nearest with ties to even in the default floating-point environment compiled programs never leave, refusing a mapping to the exact mode before the IR. The [rounding comparison](../research/investigations/numeric-conversions/DESIGN.md#rounding-conversion-to-float) holds the criterion and candidates. `Nodes:` also names language/surface-form and language/surface-form/text-literals, which the entry below changes for PR #166, on which this pull request is stacked, because the newest entry names every node changed against main. Remove the two accepted amendments and their directory. This ruling authorizes no merge.

## 2026-09-28 Read one spelling per construct and add character and byte-string text literals

Nodes: language/surface-form, language/surface-form/text-literals

Owner-approved: 2026-09-28, the owner approved the #166 decision cards (surface-form, text-literals, tab and carriage-return escapes) in the session handoff

Summary: Apply the two reviewed amendments of PR #166. language/surface-form's first decision now reads the one-spelling principle per construct, so the character literal `'a'_u8` and the numeric literal `97_u8` are each the one spelling of their own construct while every literal keeps one spelling of its interior; the old wording is recorded as replaced because it did not say how two constructs that denote one value are counted. Add language/surface-form/text-literals: a character literal `'C'_TYPE` with suffix `u8` or `u32` is an integer literal of TYPE, a `u8` character at most 0x7F; each Unicode scalar value has one spelling per quote; a STRING is the `cvalue` of an `Array<u8, N>` constant holding its UTF-8 encoding, with N checked and never inferred, and is never an expression; item shape is decided at token classification and value judgments at check time with a repair. With this approval the owner added the escapes `\t` (U+0009) and `\r` (U+000D), so the node's escape decision names five escaped values and `\u{9}` and `\u{d}` become noncanonical; this is the only change from the amendment as shown. The [text-literals investigation](../research/investigations/text-literals/DESIGN.md) holds the evidence and rejected alternatives. Remove the two accepted amendments and their directory. This ruling authorizes no merge.

## 2026-09-28 Locate the target-layout stop at an allocation the target cannot hold

Nodes: compiler/diagnostic-repairs

Owner-approved: 2026-09-28, the owner approved the diagnostic-repairs amendment (located allocation-target stop) in the session handoff

Summary: Apply the remaining part of the reviewed combined amendment for PR #168 unchanged. Add a decision to compiler/diagnostic-repairs: a target-layout stop at a source call whose proved allocation count the selected target cannot hold [STOR-6] is located at the call and lists the count as written, the proved bound, the largest count the target admits and a fix beside the OP-9 repair's words, with the checker handing the call's and the count's coordinates to lowering, because the stop cites no rule and is no rejection [DIAG-1] while the writer still fixes it in source by tightening the proved count. Refuse rendering the stop from the stage value's `Debug` text and a node path the driver resolves again through a side table. The OP-9 decision's reason and its refused ceiling alternative now say the stop comes only when the program is built rather than that it names nothing. Remove the accepted amendment and its directory. This ruling authorizes no merge.

## 2026-09-28 Name a call-formed range's length by its endpoints in repairs

Nodes: compiler/diagnostic-repairs

Owner-approved: 2026-09-28, the owner approved the diagnostic-repairs amendment (range-length repair) in the session handoff

Summary: Apply the reviewed amendment for PR #167 unchanged. The second decision of compiler/diagnostic-repairs now gives the unproved goal over the `len` of a range an argument forms at the call its own routes: the length is written as the difference of the range's endpoints [REF-4], guarded when that difference is one binding, bounded by a width with the exact subtraction and then guarded when it is a subtraction, re-sliced from zero by that width when the goal equates such a subtraction, and preceded by a `let` for an endpoint that is not a binding. Its grounds are that such a range has the length its endpoints give it, so naming it as a value only its occurrence identifies hid the missing bound on the difference, and that a `-wrap` width carries no relation to the endpoints [ENT-3]; the refused occurrence-local classification is added to `Rejected:`. Remove the accepted amendment and its directory. This ruling authorizes no merge.

## 2026-09-28 Keep header conclusions past loop exits and deliver the give carrier equality

Nodes: language/checks-and-proofs/obligation-discharge/loop-fact-retention, language/checks-and-proofs/automatic-facts

Owner-approved: 2026-09-28, the owner approved the writer-lost-facts amendments for loop exits and give carriers in the session handoff ("all the Whitefoot decisions are approved", written in Chinese).

Summary: Apply two of the writer-lost-facts amendments unchanged apart from link depth. loop-fact-retention adds that a proved header invariant conclusion leaves its loop on every exit edge and survives the continuation join as a local invariant conclusion does, while the name still ends with the loop body, because the conclusion is a theorem over the exiting iteration's immutable value images; the removal accounted for 11 of the URL parser's 23 clamp blocks. automatic-facts adds that a `give d;` edge delivers the receiver's equality to d, or to the value of a literal or named-const carrier, beside the existing substitution, because `give length;` otherwise lost the bound `let bound = length; give bound;` delivers. The [investigation](../research/investigations/writer-lost-facts/DESIGN.md) holds the probes, soundness arguments and census. Specification v0.79 implements both [ENT-2, ENT-5, ENT-6, GIVE-1, INV-1, DIAG-2]. The approved `Option` success route lands with PR #169's implementation, which applies it to the tree with its specification text. Remove the accepted loop-exit amendment and the carrier part of the automatic-facts amendment. This ruling authorizes no merge.

## 2026-09-28 Lay out multi-payload enums as unions of variant views

Nodes: compiler/payload-enum-layout

Owner-approved: 2026-09-28, the owner approved the payload-enum-layout amendment and its two representation choices in the session handoff

Summary: Apply the reviewed amendment unchanged as the new node compiler/payload-enum-layout. An enum with at least two payload-carrying variants whose product representation does not fit the return registers of compiler/result-registers is laid out as a union of per-variant views, each the `i32` tag followed by that variant's fields, sized and aligned for the largest and most aligned view, because the specification fixes only the OP-9 ceiling and OWN-7 already treats different variants' payloads as one storage, while the product layout multiplies storage by the number of payload variants. The two representation choices the investigation left to the owner were decided as recommended: such an enum is a memory-only value in the backend (moved by memmove, passed by address, returned through a destination), and its release helper works from an address. Tag-only, single-payload and register-returned enums keep their representation; OP-9 and every checker rule are unchanged. The [enum union layout investigation](../research/investigations/enum-union-layout/DESIGN.md) holds the grounds, measurements and validation criterion. Remove the accepted amendment and the amendment directory. This ruling authorizes no merge.

## 2026-09-28 Bind marked waiting results and run contexts on several drivers

Nodes: language/parallelism, compiler/waiting-contexts

Owner-approved: The owner approved both decision cards for PR #165 ("approve all", written in Chinese) on 2026-09-28.

Summary: Apply the two reviewed amendments unchanged. Add to language/parallelism that a waiting call in a `let` right-hand side whose callee takes only value parameters may execute alongside the statements after it, completing before its binding is next used and before the activation leaves, with `mustpar` asserting that permission (kernel-spec v0.78 WAIT-2, PAR-4). In compiler/waiting-contexts, add the bound start's result slot and its join before the first later statement whose footprint reaches the binding, and replace the decision that every context runs on the entry's thread with several driver threads, each with its own ring and run queue, starts made ready on the starter's driver and idle drivers taking ready contexts; the one-driver alternative and round-robin placement join the rejected list. The [waiting investigation](../research/investigations/io-model/WAITS.md) holds the grounds, Experiments 5 and 6 the measurements. Remove the two accepted amendments and their directory. This ruling authorizes no merge.

## 2026-09-28 Add waiting functions, sequential meaning for contexts and resumable frames

Nodes: language/waiting, language/parallelism, language/system-interface, language/system-interface/handle-factory, compiler/waiting-contexts

Owner-approved: The owner approved all five decision cards for PR #144 ("approve all", written in Chinese), including the rewrites of the first decisions of language/parallelism and language/system-interface, and chose to keep `factory_share` as recommended ("factory_share as you recommend", written in Chinese), on 2026-09-28.

Summary: Apply the five reviewed amendments unchanged apart from one relative link depth. Add language/waiting: waiting is a function kind declared with `waits`, and a waiting function compiles to a resumable frame rather than a stack of its own. Revise language/parallelism: a program means its sequential execution, an implementation may run a waiting call statement with value parameters and a droppable result as a context, `mustpar` asserts the PAR-1, PAR-2 or WAIT-2 permission in every form, and decision 1's refused alternative becomes a keyword that grants overlap. Revise language/system-interface: host functions that may suspend declare `waits`, and host effects are ordered only through shared state. Add `factory_share` to language/system-interface/handle-factory, keeping one budget: a refusal caused by another context's acquisitions is one more outcome of an acquisition the host may already refuse, where a fixed split would move one credit per accepted connection out of a server's budget for good. Add compiler/waiting-contexts for the one-driver runtime, coroutine lowering, host-region memory, start and finish, and the readiness route. The [waiting investigation](../research/investigations/io-model/WAITS.md) holds the grounds and Experiments 1 to 3. Remove the five accepted amendments and their directory. This ruling authorizes no merge.

## 2026-09-28 Approve runtime hashing and retain draft module imports

Nodes: compiler, compiler/diagnostic-rendering, compiler/incremental-compilation

Owner-approved: The owner agreed to all three PR #160 decision-card recommendations ("all agreed", written in Chinese): adopt the runtime SHA choice, correct the diagnostic dependency ground, and keep module-product import in Draft without merging while its cost condition remains unmet.

Summary: Apply the reviewed runtime hashing decision to compiler and the reviewed diagnostic-rendering node revision unchanged, adjusting only the hashing evidence link for its live-node location. Runtime digests use the maintained safe SHA-256 API with locked dependency provisioning and the independent constant-evaluation specification identity retained; exhaustive handwritten diagnostic rendering stays selected on its actual schema-maintenance ground. Remove those two accepted amendments. The [paired cost evidence](../research/experiments/modular-build-cost/RESULTS.md#final-current-main-qualification) still does not establish the module-import cost condition, and the later catalogue screens select no new compiler change. Keep compiler/incremental-compilation unchanged and its import amendment pending under the owner's Draft disposition; this is neither adoption nor permanent rejection of that proposal. This tree update changes no language rule or compiler behavior and authorizes no merge.

## 2026-09-27 Use postfix caret for explicit reference access

Nodes: language/ownership/reference-validity, language/surface-form/borrow-lexicon, language/data-model, compiler/checker-facts, compiler/rejection-payloads, language/ownership, language/surface-form/result-propagation

Owner-approved: The owner selected the complete postfix `^` proposal for PR #107 ("use ^", written in Chinese), including whole access and field/index composition, after the C-like, prefix and postfix comparison.

Summary: Replace the pending prefix-star/arrow proposal with the approved `p^`, `p^.field` and `p^[i]` family, and synchronize the four dependent spelling clauses while preserving Box `.inner`, reference validity and the typed place renderer. Remove the resolved amendment. The [caret comparison](../research/investigations/contract-surface/OWNERSHIP.md#selected-postfix-caret) records the one-step composition ground, alternatives and token-grammar limits. The node list also covers the earlier consumption and named-constant rulings on this branch. Coordinated specification/compiler/conformance implementation remains the follow-up in docs/todo.md; this research PR changes no accepted source syntax and this ruling authorizes no merge.

## 2026-09-27 Mark consuming owned places explicitly and include named constant roots

Nodes: language/ownership, language/ownership/reference-validity, language/surface-form/result-propagation

Owner-approved: The owner accepted decision cards 1 and 3 for PR #107, and requested an arrow comparison before ruling on card 2, on 2026-09-27.

Summary: Add the approved rule requiring `move` for consuming uses of existing noncopy owned places, including match and propagation, with its refusal of implicit whole-owner consumption; remove the consumption-spelling amendment and retire the result-propagation node's conflicting implicit-consumption decision under the same ruling. Include named constants in the reference-validity root list and synchronize its ancestor summary and the pending spelling amendment with that same correction to match REF-1. The [ownership investigation](../research/investigations/contract-surface/OWNERSHIP.md#consumption-spelling) supplies the consumption comparison. The reference-access spelling remains pending; implementing the approved consumption rule and the selected access spelling together remains the follow-up recorded in docs/todo.md. This research change does not amend the specification or implement either syntax change.

## 2026-09-26 Share validation identities, typed syntax views and structured emission

Nodes: compiler/generic-validation-scope, compiler/typed-syntax-access, compiler/structured-emission

Owner-approved: The owner approved all four decision cards on PR #148 ("all approved", written in Chinese): P2.3, P3.4, P4.2 and the review finding adding named type definitions, their transitive dependencies and attribute-group uses to P4.2.

Summary: Apply the three reviewed amendments. Replace generic-validation-scope's scratch-inventory decision and identity-discard refusal with one structurally keyed, grow-only inventory and validation views, retaining all mandatory symbolic and concrete judgments and admitting reuse only with equal substitution, checking context and consumed callee claims. Add typed-syntax-access for shared typed views over owned syntax, with source identity and semantic-stage authority retained. Add structured-emission for a module model shared by printing and fragment construction, including the approved named-type and attribute-group dependencies; the LLVM, ABI and fragment contracts remain unchanged. The [architecture investigation](../research/investigations/compiler-architecture/DESIGN.md#approved-architectural-decisions) holds the grounds, alternatives and validation criteria. Remove the three accepted amendments and their directory. These decisions remain to be implemented beyond the P2.2 component checkpoint; approval selects their design, not completed implementation or a merge.

## 2026-09-26 Add total integer wrapping conversion

Nodes: language/numeric-conversion, compiler/numeric-conversion-lowering

Owner-approved: The owner approved both PR #109 decision cards ("all approved", written in Chinese), 2026-09-26.

Summary: Apply the two reviewed amendments unchanged: integer `cvt.wrap` uses the destination-width modular value rule for every integer width and sign pair, and an explicit conversion mode reuses the shared integer cast with source-signed extension while retaining modular goal identity without exact input equality. This provides uniform low-bit extraction and modular signedness changes without a second conversion pipeline or a domain check. Existing decisions remain unchanged. Remove both accepted amendments and their directory. This ruling does not authorize a merge.

## 2026-09-26 Name a captured offset by its binding only until a write of the binding reaches the reference

Nodes: compiler/checker-facts, language/ownership, language/ownership/range-reference

Owner-approved: The owner agreed to decision card 3 on PR #145 ("all agreed", written in Chinese), 2026-09-26.

Summary: The completion review of PR #141 found a requirement stated through a reference instantiated with its offset binding's current value: after `let wr = &rows[k];` and `set k = 1_u64;`, facts about `rows[1_u64]` discharged a call's requirement through `wr` while `wr` still named `rows[0_u64]`, and the review's program read an unfilled slot of a one-element row and segfaulted. compiler/checker-facts's decision on measure terms and goals gave terms over named offsets canonical current-place identity but did not say when an offset a reference captured from a binding stops being named by it. The decision now adds that such an offset is named by the binding only until a write of that binding reaches the reference, on any path including a loop's backedge; from then on it retains its occurrence identity and depends on no binding, and a call passing the reference still instantiates at its resolved referent, because the binding's spelling then names another value while the reference still selects the storage it captured (REF-1). Instantiating that call at the reference holder, the pull request's first fix, is a rejected alternative: FN-8 and ENT-2 instantiate a reference formal at its resolved referent, and a guard written through the holder would prove the call's requirement only after the index binding was written, while the same guard stays refused when it is not. No specification rule changes. `Nodes:` also names language/ownership and language/ownership/range-reference, which the entries below change for PR #141, on which this pull request is stacked, because the newest entry names every node changed against main. Remove the accepted amendment and the amendment directory. This ruling does not authorize a merge.

## 2026-09-26 Word the last-slot rule as the separations it keeps

Nodes: language/ownership, language/ownership/range-reference

Owner-approved: The owner agreed to decision cards 1 and 2 on PR #141 ("all agreed", written in Chinese), 2026-09-26.

Summary: The second completion review of PR #141 found language/ownership's window-part decision still opening with a separation "from the window's append slot, its free slots or its last filled slot only where" the index is proved below the length, before saying the index is never separated from the last filled slot. The decision now opens with the append slot and the free slots only and links the [one-argument rows investigation](../research/investigations/one-argument-rows/DESIGN.md#the-last-filled-slot)'s account of the last filled slot, and its rejected alternative drops the specification version and pull request it named, since a node holds no history; no decision changes. The same ruling rewords two rules of kernel-spec v0.74. OWN-7 compares two ranges, or an index and a range, under containing paths that are identical step for step or differ only in index steps, the relation the checker implements, since an index is an absolute coordinate. WIN-2 states overlap as fixed data rather than as derived from the part definitions, since the last filled slot's row follows from EFF-2's covering. `Nodes:` also names language/ownership/range-reference, which the entries below change for this pull request, because the newest entry names every node changed against main. This ruling does not authorize a merge.

## 2026-09-26 Overlap every index and range with a window's last filled slot

Nodes: language/ownership/range-reference, language/ownership

Owner-approved: The owner agreed to card 1 of PR #141's completion review ("agreed", written in Chinese), 2026-09-26.

Summary: The completion review of PR #141 found the separation of an index or a range from a window's last filled slot, proved at call entry, unsound: one `writes(r.last)` entry covers every `take_back` a body makes, so a row's `last` stands for every slot the callee's successive take-backs reach, and the review's probes miscompiled, a callee taking back twice through one argument reading the slot another argument named, and a caller's reference kept across a double take-back reading a released cell. language/ownership/range-reference's second decision, approved earlier the same day, now separates a range only from a window's append slot or free slots and overlaps the last filled slot, and its option-(a) rejection is narrowed to an index, the append slot or the free slots beside a range, pairs some values do separate. language/ownership's window-part decision adds that an indexed position is never separated from the last filled slot, and the specification's earlier separation where `i != r.len - 1` is proved becomes a rejected alternative. The settled wording is in kernel-spec v0.74 rules WIN-2 and EFF-5, which list an index or range position beside `.last` among the pairs that overlap at every position; the [one-argument rows investigation](../research/investigations/one-argument-rows/DESIGN.md#follow-up-an-index-or-a-window-part-beside-a-range) records the probes. This ruling does not authorize a merge.

## 2026-09-26 Separate a range from an index, and from a window part it ends before

Nodes: language/ownership/range-reference

Owner-approved: The owner approved PR #141's range-reference amendment ("approved", written in Chinese), 2026-09-26, after choosing option (b) for the one-argument pairs every call refused ("I choose b", written in Chinese).

Summary: language/ownership/range-reference's second decision names every separation a range has under the judgment all paths share: different roots, another range or an index proved apart from it, and a window's append slot, free slots or last filled slot it is proved empty or to end before in the state where the two places are compared, as an indexed position is; a proved separation of a range separates everything below it. The replaced clause, that different roots and indices or ranges proved distinct are a range's only separations, is rejected because it gave an index or a window part beside a range no family, so a row such as `reads(values[start..end]), writes(values[slot])` was refused at every call and a write through a range killed every fact beside it. Option (a), classing such pairs with those that overlap at every position so that no call compares them, is rejected because some values separate such a pair, so it would admit a call whose read range holds the written slot while every caller fact below the range still died at each write beside it. The [one-argument rows investigation](../research/investigations/one-argument-rows/DESIGN.md#follow-up-an-index-or-a-window-part-beside-a-range) supplies the soundness argument and the cases; the settled wording is in kernel-spec v0.74 rules OWN-7, WIN-2 and EFF-5. Remove the accepted amendment and the amendment directory. This ruling does not authorize a merge.

## 2026-09-26 Leave the opaque-struct refusals' words to the compiler and move the host handles' home

Nodes: language/data-model/opaque-struct, language/system-interface/opaque-scalar-types, language, compiler/diagnostic-repairs, language/checks-and-proofs/automatic-facts, language/effects, language/effects/call-site-check, compiler/rejection-payloads, compiler/result-registers

Owner-approved: The owner approved PR #139's opaque-struct and opaque-scalar-types amendments ("all approved", written in Chinese), 2026-09-26.

Summary: language/data-model/opaque-struct no longer fixes the words of TYPE-2's two refusals: a constructor call and a destructuring binding naming an opaque struct are both rejected, and the replaced clause, which gave both "the same instruction to build the value with a construction function", is rejected because a construction function forms only the prelude's storage shapes and cell, so that instruction cannot be carried out for a host handle, for a program's own opaque struct or for any value taken apart, while DIAG-1 leaves a repair's words to the compiler (compiler/diagnostic-repairs). Its built-in-nominal decision now has the standard library module that owns each host handle declare it, as language/system-interface/declaration-home has since the host declarations moved into the standard library, and its third decision derives that a program's own opaque struct never has a value from the build supplying no function a program declares, since host functions do return host handles; each replaced clause is rejected with that reason. language/system-interface/opaque-scalar-types says its types are declared by their standard library module rather than the prelude, for the same move. Remove both accepted amendments and the amendment directory. `Nodes:` also names the nodes the entries below change for #124, #125, #126 and #127, because one stacked merge carries them into main with this change and the newest entry names every node changed against it. This ruling does not authorize a merge.

## 2026-09-26 Record incremental gate builds, acceptance records and engine components

Nodes: compiler/verification, compiler/acceptance-records, compiler/engine-components, compiler/incremental-compilation

Owner-approved: After the handoff for PR #128 at 7271a131, whose decision cards 1 to 3 presented the compiler-incremental-gate, compiler-acceptance-records and compiler-engine-components amendments, linked their files and recommended approving each, the owner approved all four of that handoff's cards on 2026-09-26.

Summary: compiler/verification gains the decision that local builds of the gate profile compile incrementally while hosted CI builds it with incremental compilation off, for the measured edit latency and the cost incremental state adds to a fresh checkout. The new compiler/acceptance-records node records that the checker forms every mandatory obligation as a record the engine answers, and that a function is accepted exactly when every record is discharged, failing closed. The new compiler/engine-components node records dividing the flow's analyzer along its writers into typed sub-contexts and then modules, keeping the one prove dispatcher, the one ledger, the walker's event order and the fact states single. The same handoff's fourth card accepted that P1.1 shares only the classification of how an expression names caller storage; whether the consumers read the checker's point-current call facts stays open in docs/todo.md. The measurements and findings are in research/investigations/compiler-architecture/DESIGN.md. Remove the three accepted amendments and the amendment directory. This entry also names compiler/incremental-compilation, which the same PR changed under the ruling of the entry below, so that the newest entry names every node the PR changes.

## 2026-09-26 Leave repair words to the compiler under stated conditions

Nodes: language, compiler/diagnostic-repairs

Owner-approved: The owner approved PR #125's repair-scope and diagnostic-repairs amendments ("125 approved", written in Chinese), 2026-09-26.

Summary: Add to the language root the decision that the specification fixes a rejection's rule, location and payload, which rejections carry a repair and what every alternative of a repair must do (let the rejected judgment succeed at that construct in a state that is not contradictory when carried out as it directs, state any condition the checker has neither established nor refuted, and write nothing a rule rejects), leaving the words to the toolchain [DIAG-1], with its four rejected alternatives. Add the node compiler/diagnostic-repairs with its four decisions: the compiler owns the words in one module; a refuted goal's repair changes what reaches the construct, and an unproved goal's routes follow what it reads, with the requirement route taken per path and the callee route only for results of functions outside the prelude; OP-9's ceiling is named as the language's limit and never offered as the bound to write; and every repair is pinned by its rejected source and a repaired source per alternative, accepted without a contradictory state and, for an allocation, built. It lists seven rejected alternatives. The [repair-wording investigation](../research/investigations/repair-wording/DESIGN.md) holds the inventory, the probes and the pairs. The settled wording is in kernel-spec rules DIAG-1 and MSR-4 and the per-rule references to a repair. Remove both accepted amendments and the amendment directory. This ruling does not authorize a merge.

## 2026-09-25 Derive every integer operation row's facts from one table

Nodes: language/checks-and-proofs/automatic-facts

Owner-approved: The owner approved PR #127's operation-fact-table amendment ("127 approved", written in Chinese), 2026-09-25.

Summary: Replace the automatic-facts decision that published only an admitted nonconstant multiplication's proved interval with the approved decision, as the amendment reads: every integer operation row other than a conversion publishes on the value it binds the interval one fixed table computes from its operands' closed intervals, rows bounded by an operand publish that order, additive rows publish their offset, and a checked row's success payload receives the same facts, because rows added one proof pattern at a time forced proof-only masks, guards and checked conversions at every one of the 21 natural integer idioms of the idiom sweep. The replaced decision becomes the table's multiplication row rather than a rejected alternative. Add the amendment's five rejected alternatives: one more row per demanded idiom, intervals read from operand types and literals alone, closed intervals without operand relations, the difference interval of every result against every operand, and exact affine images for wrap forms that cannot wrap and for shifts that lose no bits, the last with its reopening condition. Only the evidence link is corrected for the node's location, and the amendment's clause naming the replaced decision is recorded in this entry instead of the node, which holds only the live decision. The [operation-fact investigation](../research/investigations/automatic-operation-facts/DESIGN.md) supplies the sweep, the table's soundness argument and the measurements. The settled wording is in kernel-spec v0.73 rules ENT-3.S7, ENT-5, ENT-6, ENT-2 and DIAG-2, with ENT-3.S14 deleted. Remove the accepted amendment and the amendment directory. This ruling does not authorize a merge.

## 2026-09-25 Refuse a read entry below another read of its row

Nodes: language/effects, language/effects/call-site-check, compiler/rejection-payloads

Owner-approved: The owner confirmed PR #126's covered-read-entries amendment ("126 ok"), 2026-09-25.

Summary: Replace the language/effects decision that a row lists no entry at or below the path of another of its `writes` entries, which admitted a read below another read, with the confirmed decision: a row lists no entry that another of its entries covers, a `writes` entry covering every entry at or below its path and a `reads` entry every `reads` entry below its path, so `reads(p.x)` beside `reads(p)` is an EFF-1 rejection at that entry as `reads(p)`, `reads(p.x)` and `writes(p.x)` beside `writes(p)` are, carrying the entry that covers it. The owner ruled on PR #126 that such a read is refused as well, because `reads(stats), reads(stats.count)` and `reads(stats)` are two admitted rows for one body where FORM-1 asks for one spelling, although a read pair is never compared at a call and kills nothing. Add the rejected alternative admitting a read below another read, and rename the rejected alternative "Placing the rejection at the covering `writes` entry or at the whole row" to "Placing the rejection at the covering entry or at the whole row", since the covering entry can now be a `reads` entry. The amendment's sentences naming the replaced decision and alternative are recorded here instead. The settled wording is in kernel-spec v0.73 rule EFF-1; the [one-argument rows investigation](../research/investigations/one-argument-rows/DESIGN.md#results) records the case `eff1-neg-read-below-read-path` and the one maintained row the ruling changed. The other two nodes named here are unchanged by this entry and carry the ruling below; they are listed because this PR changes them. Remove the accepted amendment and the amendment directory. This ruling does not authorize a merge.

## 2026-09-25 Keep the standard library in lib/std and move the containers into it

Nodes: language/standard-library, language/name-resolution, language/system-interface/declaration-home

Owner-approved: After the handoff for PR #129 at 5373afcc, whose first decision card showed the standard-library amendment (the library's source in lib/std, embedded in the compiler; the containers as std::collections) with its reasons in Chinese, the owner approved that card.

Summary: Add the amendment's two decisions and its rejected alternative to language/standard-library unchanged: the standard library's source lives in lib/std as one package with its own graph and the compiler carries its records from its own build, so a program is always checked against the library its compiler ships, and the container libraries become the library's first Whitefoot modules under std::collections, because a module program can reach no source outside its package root and binding other packages stays deferred. Remove the accepted amendment. The other nodes named here are unchanged by this entry and carry the earlier ruling below; they are listed because this PR changes them. The same handoff's second card asked whether std::process keeps Inputs beside ExitStatus, which makes a program that names only ExitStatus read the std::io, std::text and std::fs interfaces; the owner chose to keep that layout and fix the checker's nominal passes instead, which changes no node. This ruling does not authorize a merge.

## 2026-09-25 Return small stored results in registers behind an entry

Nodes: compiler/result-registers

Owner-approved: The owner approved PR #124's result-registers amendment, 2026-09-25.

Summary: Add the node with its two decisions and ten rejected alternatives unchanged. A stored aggregate result returns as its LLVM first-class value when every scalar leaf of its representation gets its own return register on every admitted target, at most three integer-class words and two floating leaves, and a larger one keeps the caller's destination, because beyond that budget LLVM returns through a hidden pointer anyway or, for a third floating leaf on x86-64, through the x87 stack, which quiets a signaling NaN. A register-returned definition keeps its unchanged destination-form body under an internal symbol behind a public entry that returns the value, so the host optimizes the body as a destination-form definition before inlining it, while joined or per-exit value returns folded `records`' exit test into a select and lost its threaded ASCII loop. The measured gain is the call boundary's, and the merged form's faster hash-map trace came from inlining, not from the register return. The [result-register investigation](../research/investigations/result-registers/DESIGN.md) holds the demotion probe, the lowering comparison and the measurements. Remove the accepted amendment and the amendments directory. No specification rule or conformance evidence changes; this ruling does not authorize a merge.

## 2026-09-25 Build the owned representation before composition queries

Nodes: compiler/incremental-compilation

Owner-approved: After the handoff for PR #128 at cb418781, which summarized the compiler-composition-staging amendment in a decision card, linked its file and recommended approving it, the owner agreed to all of that handoff's recommendations, this approval among them.

Summary: Replace the first compiler/incremental-compilation decision so that the representation finer composition queries need, owned syntax, declaration keys minted by resolution and an owned checked program that holds no borrow of the resolved unit, is built now, module build units follow it, and instance units and fact-based entry checks wait for an edit-build measurement or a consumer. The owner said the earlier deferral weighed build cost only; the [compiler-architecture investigation](../research/investigations/compiler-architecture/DESIGN.md#f3-identity-is-positional-and-borrowed) records the structural grounds, and the standard library on modules needs a library module checked once and reused by every program that names it. The replaced decision joins the node's rejected list; its query families, identity rules, whole-closure rerun and refusal of hash-selected reuse remain in force. Remove the resolved amendment and its directory.

## 2026-09-25 Move the host declarations into a standard library

Nodes: language/standard-library, language/name-resolution, language/system-interface/declaration-home

Owner-approved: After the handoff for PR #129 at 715b05dd, which showed the std-qualifier, host-declarations-in-std and standard-library amendments with a Chinese summary, the owner approved all three, answering that ExitStatus goes into std and that rewriting tests is no cost, and asked where std lives and whether the containers belong in it.

Summary: The prelude keeps only the declarations a language rule names, and every host declaration, ExitStatus and Inputs included, becomes an ordinary public declaration of a standard library module interface whose definition the build supplies, because no rule names them and injecting them into every check costs 36 to 62 percent of a check's instructions ([library-modules E1](../research/investigations/library-modules/DESIGN.md#measurement-e1-what-the-host-rows-cost-every-check)). A fixed std qualifier names the toolchain's standard library beside pkg; a graph row lists the standard library modules its module may name and a source bundle may name any of them; a check or composition reads a standard library module only then; and the specification keeps the exact interface text of the modules whose definitions the build supplies. Binding other external packages stays deferred. The container decision of the standard-library amendment is not applied: the owner asked about it, so it stays an amendment with a proposed home for the library's source.

## 2026-09-25 Compare one argument's row entries only where positions decide their overlap

Nodes: language/effects/call-site-check, language/effects, compiler/rejection-payloads

Owner-approved: The owner approved PR #126's three amendments as recommended on 2026-09-25.

Summary: Replace the call-site-check decision that a call rejects any pair with a write, whose comparison of every pair admitted a row reading a whole parameter and writing part of it at its declaration and refused it at every call, with the approved decision: a call compares every two entries that different arguments supply and every two entries one argument supplies whose overlap depends on position values, so `reads(p), writes(p.x)` is callable and kills only what its narrower write reaches; add its three rejected alternatives. Add the language/effects decision that a row lists no entry at or below another `writes` entry, refused at that entry and carrying the covering write, with its two rejected alternatives. Replace compiler/rejection-payloads' suggestion decision, whose merge could suggest a write wider than the body's (review item O2), with the exact suggestion, and replace its first two rejected alternatives. The amendments' sentences naming the replaced decisions are recorded here instead, and the call-site-check evidence link is corrected for its node location. The [one-argument rows investigation](../research/investigations/one-argument-rows/DESIGN.md) supplies the soundness argument and the probes; the settled wording is in kernel-spec v0.73 rules EFF-1, EFF-5, OWN-7 and OWN-9. The owner also ruled that a read at or below another read is refused; that revision of the language/effects decision is a new pending amendment. Remove the three accepted amendments. This ruling does not authorize a merge.

## 2026-09-25 Form requirement places at body entry and separate window parts only from live indices

Nodes: language/checks-and-proofs/requires-entry-contract, language/ownership, language/checks-and-proofs

Owner-approved: The owner approved PR #118's clause-place-formation and window-part-liveness amendments as recommended, 2026-09-25.

Summary: Add the requires-entry-contract decision that a requirement's places are formed at the callee's body entry in the state holding the requirements written before its clause, and a definition's places in the first requirement whose expansion reaches them, so every subscript in such a place owes its bounds obligation there, with its two rejected alternatives: forming the place in each caller's instantiated goal, and leaving clause subscripts unjudged. Add the ownership decision that an indexed position of a window is separated from its append slot, free slots or last filled slot only where the compared state proves the index below the window's length, with its three rejected alternatives: assuming every indexed position live, never separating an indexed position from the append slot, and treating an effect row's index as never live. Both close the gap review probe p50 exposed, a requirement over an element not yet appended whose fact survived the append; the [readonly-field term investigation](../research/investigations/readonly-field-terms/DESIGN.md#soundness-every-change-is-an-overlapping-write) records the probe and the cases. The node language/checks-and-proofs is named because this PR's earlier ruling, the entry below, changed it; this ruling leaves it as that ruling set it. The settled wording is in kernel-spec v0.71 rules ENT-2 and WIN-2. Where an `ensures` place is formed stays open, recorded in the maintained TODO for later. Remove both amendments and the amendment directory. This ruling does not authorize a merge.

## 2026-09-25 Admit readonly fields below subscripts as fact-language terms

Nodes: language/checks-and-proofs

Owner-approved: The owner approved the readonly-field-terms amendment as shown on PR #118 on 2026-09-25.

Summary: Replace the checks-and-proofs decision that admitted a subscripted place as a term exactly when its last step selects a readonly field, whose ground covered only the storage measures, with the approved decision: such a place is a term exactly when its last step selects a readonly integer field, prelude measure or writer-declared alike, and each offset is itself a tracked place or a constant, because a readonly field changes only through a write to a place containing it and such an offset only through a write to its own support, so the ordinary overlap kill ends every fact about the term. Add its three rejected alternatives: only the prelude's measures, a let-bound copy instead of a term, and any offset with unrepresentable ones reported as a compiler limit. The node keeps the decision and its evidence link; the amendment's sentence naming the replaced decision is recorded here instead. The [readonly-field term investigation](../research/investigations/readonly-field-terms/DESIGN.md) supplies the killing events, the offset rule and the evidence. The settled wording is in kernel-spec v0.71 rules ENT-2, MSR-1, ENT-5 and FN-8. Remove the accepted amendment and its directory. This ruling does not authorize a merge.

## 2026-09-25 Name source constructs in rejection payloads as written

Nodes: compiler/rejection-payloads

Owner-approved: The owner approved PR #123's rejection-payloads amendment as shown on 2026-09-25, having set the criterion that a diagnostic is chosen by how fast an agent understands and locates the problem.

Summary: Add the node with its two decisions and three rejected alternatives unchanged: every payload string that names a place, function or type instance, or literal prints it in canonical source spelling through one checker renderer per kind, and EFF-2's suggested row is one EFF-1, EFF-2 and EFF-5 admit wherever it is applied, because an agent repairs the source it wrote and applies a suggestion literally. The review's remaining items O1 and O2 (where EFF-1 places the subsumed-read rejection, and a merged suggestion wider than the body's writes) belong to the EFF-5 one-argument amendment the owner selected the same day, which will present any change to this node's second decision for its own ruling. Remove the accepted amendment and its directory. No specification rule changes; this ruling does not authorize a merge.

## 2026-09-25 Stage the dependency-recording decision

Nodes: compiler/incremental-compilation, language/name-resolution, language/checks-and-proofs, language, language/effects, language/data-model/readonly-field, compiler

Owner-approved: After the handoff for PR #85 at 39e5ce12, which showed the compiler-composition-staging amendment with a Chinese translation, and an explanation that offered to state its reopening condition without a time figure, the owner chose that wording and approved the amendment.

Summary: Replace the first compiler/incremental-compilation decision with the reviewed staged decision, its reopening condition worded as the owner chose. Module verdicts, which record the graph facts and the declarations of other interfaces their checks read, and function proof analyses, which record their canonical inputs as receipts, are the dependency-recording queries now; an entry's composition reruns its whole closure whenever that closure's records change, a check reading interface records by their declarations and a build every record by its bytes, and gains persistent formation, lookup, instance, summary and lowering queries of its own when edit-build measurements show that rerun to limit a current experiment. No time figure decides anything in the compiler: the condition reopens engineering work, as the node's ThinLTO planning decision does. The whole-closure keys decide only whether a composition reruns, never whether a module verdict, a proof analysis or an object is reused, which answers the design review's finding about them. The replaced decision becomes a rejected entry. The [composition staging](../research/investigations/modular-compilation/DESIGN.md#composition-staging) records the stages and their measurements. Remove the accepted amendment and the amendments directory. The other nodes named here are unchanged by this entry and carry the earlier rulings below; they are listed because this PR changes them. The specification is unchanged; this ruling does not authorize a merge.

## 2026-09-25 Keep place bases and constant terms unqualified

Nodes: language/name-resolution, compiler/incremental-compilation, language/checks-and-proofs, language, language/effects, language/data-model/readonly-field, compiler

Owner-approved: After the handoff for PR #85 at 6ce90ec5, which showed the unqualified-place-bases amendment and recommended approving it, the owner explicitly agreed to all four recommendations, this approval among them.

Summary: Add the reviewed decision and its rejected alternative unchanged. A qualified path names a type, a group, a callee or a constructor, while a place base, a `const` term and a `cvalue` reference stay single identifiers, so another module's constant is read in a value position through a file-local alias; qualified place bases factored through a shared operand prefix would give `place` a second shape across MSR-1, ENT-2, SET-1 and EFF-1. The specification v0.70 already writes this grammar. Remove the accepted amendment. The other nodes named here are unchanged by this entry and carry the earlier rulings below; they are listed because this PR changes them. The same answer confirmed the qualified-group fix `7043aa3d`, kept the FN-6/FN-9 graph decision as it stands, and directed a staging of the dependency-recording decision whose text is a new amendment awaiting its own ruling. The specification is unchanged; this ruling does not authorize a merge.

## 2026-09-25 Render compiler stops as labeled records

Nodes: compiler/diagnostic-rendering

Owner-approved: The owner approved the diagnostic-rendering amendment on PR #117, 2026-09-25.

Summary: Add the node as shown, with both decisions and six rejected alternatives unchanged: every compiler stop is one labeled record rendered without `Debug` text for source rejections and capability stops, as lean text by default (a `file:line:column: error[RULE]: Kind` summary line, the marked source line, then one `label: value` line per payload field) and as one complete JSON object per line on `--diagnostic-format json`; payload fields and the classifications they name are listed by exhaustive destructuring, and a node a payload names carries its coordinate from the checker that holds the tree. The text default stays provisional until the writer trial in the maintained TODO compares compile rounds to a fix. The [readable-diagnostics investigation](../research/investigations/readable-diagnostics/DESIGN.md) holds the field inventory, measurements and rejected rendering paths. Remove the accepted amendment and the now-empty amendment directory. No specification rule or conformance evidence changes; this ruling does not authorize a merge.

## 2026-09-24 Adopt retained component evidence, the legacy bundle entry and per-module summary publication

Nodes: compiler/incremental-compilation, language/checks-and-proofs, language, language/name-resolution, language/effects, language/data-model/readonly-field, compiler

Owner-approved: After the handoff for PR #85 at c7696ff1 that showed the exact text of the three amendments with a Chinese translation, the owner explicitly approved all three.

Summary: Add the three reviewed decisions unchanged. compiler/incremental-compilation retains checked evidence in per-component fragments assembled into a receipt that alone grants lowering authority, with unrelated valid fragments surviving a failed build, and keeps a legacy source-bundle entry during integration as one synthetic module checked by the same checker, retired only as an explained interface change that keeps conformance coverage. language/checks-and-proofs publishes the summaries of the members a module's own check verifies once all of them verify, while composition still requires every member of a recursive component to verify, so a module's verdict never waits for another module's instance. The [cache publication design](../research/investigations/modular-compilation/DESIGN.md#cache-authority-and-publication), the [implementation slices](../research/investigations/modular-compilation/DESIGN.md#ordered-implementation-slices-and-completion-evidence) and the [module-verdict rule](../research/investigations/modular-compilation/LANGUAGE.md#module-verdicts-and-proof-availability) supply the grounds. The other nodes named here are unchanged by this entry and carry the earlier modular ruling below; they are listed because this PR changes them. Remove the resolved amendments and their directory. The specification and compiler are unchanged; this ruling does not authorize a merge.

## 2026-09-24 Adopt modular compilation for large projects and parallel agent work

Nodes: language, language/name-resolution, language/checks-and-proofs, language/effects, language/data-model/readonly-field, compiler, compiler/incremental-compilation

Owner-approved: After the DCR handoff for PR #85 at c2d8a37d, the owner explicitly agreed to all seven pending amendments and to the recommended responses to all four review findings, including removing the duplicate upper-bound rejection from the effects amendment.

Summary: Apply the seven reviewed amendments unchanged apart from that removal and relative links corrected for their live-node locations. A program becomes an explicit ordered graph of interface-defined modules whose source verdicts depend only on their dependencies' interfaces, while composition checks concrete instances and target requirements and reports each failure at its source. `module.wfm` interfaces carry complete public contracts under one visibility rule for code and annotations, with exact declaration correspondence and type-owned variants. `readonly` becomes module-relative, ensures clauses may name result measures through owned descendant projections, cross-module components treat a called generic instance as calling its supplied actuals, and effect rows name accessible paths. The compiler keeps one checker over version-private persistent results, and the new incremental-compilation node records its query, evidence, instance, optimization and workflow decisions. The replaced decisions move to rejected lists with their reasons: the closed-unit decision, the program-wide readonly decision, the first compiler decision, and in name-resolution both the whole-unit function-visibility decision and the decision that resolution starts from one complete declaration inventory, which the amendment's one replaced-decisions entry covers. The [modular-compilation design](../research/investigations/modular-compilation/DESIGN.md) and its [language boundary](../research/investigations/modular-compilation/LANGUAGE.md) supply the grounds. The other recommended responses, recording the retained-evidence rule and the legacy source-bundle entry in compiler/incremental-compilation and per-module summary publication in language/checks-and-proofs, add decision text the owner has not yet seen, so they remain amendments awaiting their own ruling. The specification and compiler are unchanged; this ruling does not authorize a merge.

## 2026-09-24 Pass range references as pointer and count with their facts

Nodes: compiler/backend-facts

Owner-approved: The owner explicitly approved PR #112's range-reference-facts amendment as written and agreed to leave the compute-bench research adapters unchanged.

Summary: Add the decision that a range-reference parameter crosses every call boundary as its element pointer and count, the pointer carrying the reference facts except `dereferenceable`, with its three rejected alternatives: scoped alias metadata, a `separate_storage` assumption, and an aggregate wrapper around a split body. The [range-reference fact investigation](../research/investigations/range-reference-facts/DESIGN.md#alternatives) supplies the derivation, prototypes and target ABI check. Remove the accepted amendment. No specification rule changes; this ruling does not authorize a merge.

## 2026-09-23 Adopt the measured priority queue and ordered-map baselines

Nodes: language/data-model/priority-queue-storage, language/data-model/ordered-map-storage

Owner-approved: The owner explicitly accepted the recommendations for PRs #102, #103 and #104, including the exact priority-queue and ordered-map amendments.

Summary: Apply the three priority-queue decisions and the ordered-map decision with its rejected alternatives unchanged. Retain the owning boxed heap, distinct ordered draining and physical cleanup, and shared plain/indexed sift core under the recorded maintenance and measurement qualifications. Retain bundled boxed B-tree nodes as the reusable measured ordered-map baseline, with both exact insertion candidates rejected and no default-tree or native-parity claim. The [priority comparison](../research/experiments/container-representation/priority-library/RESULTS.md), [indexed comparison](../research/experiments/container-representation/indexed-library/RESULTS.md#measured-result) and [ordered comparison](../research/experiments/container-representation/ordered-library/RESULTS.md) supply the grounds. Remove the two accepted amendments and correct only relative evidence links for their live-node locations. No specification rule changes; this ruling does not authorize a merge.

## 2026-09-23 Decline inactive-payload destination initialization

Nodes: compiler/storage-representation

Summary: The owner accepted the recommendation to reject PR #101's inactive-payload initialization amendment. Its [retained same-source comparison](https://github.com/mbbill/Whitefoot/blob/055ec61d12b781712de1ee3bce73e35e29bb9d70/research/experiments/container-representation/map-library/RESULTS.md#completed-comparison-gains-with-unresolved-regressions) fails the prospective selection criterion: wide-map rebuild gains accompany repeated normal wide replacement and retained scalar Slab lookup regressions. Retain the experimental evidence and the existing compiler storage-representation decisions; do not adopt the proposed omission of inactive-payload clearing. This refusal selects the existing lowering without changing source-language rules.

## 2026-09-23 Adopt uniform exact numeric conversions

Nodes: language/numeric-conversion, compiler/numeric-conversion-lowering

Owner-approved: After the final PR #99 handoff and clean DCR at 5d29d4665, the owner explicitly agreed to the revisions: adopt the complete language and compiler proposals, retaining the independent modular-conversion proposal for later work.

Summary: Apply the two reviewed proposal bodies unchanged: uniform exact, checked and domain-query interfaces, same-type bit copies, captured integer Result equality, explicit conversion modes, direct proved lowering and positive-only sufficient bounds within the existing proof machinery. Name the compiler node numeric-conversion-lowering to preserve globally unique node names. The [conversion comparison](../research/investigations/numeric-conversions/DESIGN.md#design-alternatives) records the alternatives and grounds. Defer integer `cvt.wrap` to the maintained TODO because it selects a separate result policy beyond this exact-conversion scope; do not adopt it into the language or this implementation. Remove all three resolved amendments and their directory. The specification and implementation are unchanged by this ruling; it does not authorize a merge.

## 2026-09-23 Fit aggregate loop captures to the selected target

Nodes: compiler/parallel-lowering/two-worlds

Owner-approved: After the final handoff for PR #105 at 55e88e418829aafa8b0b707eda6f07ce7a7f6e6f and PR #100 at 6be774329ca7e585cdcd4a4f82a8efd53830c34e, the owner explicitly approved all three proposals, including this complete PR #105 amendment.

Summary: Apply the reviewed decision and two rejected alternatives unchanged: after needed-capture selection, use shared selected-target layout to rescue a conservatively oversized loop whose transported frame fits, preserving already-fitting paths and direct CFG reuse on real refusal. The [target-fitting investigation](../research/investigations/compute-model/DESIGN.md#selected-target-loop-frame-fitting) supplies the consumer, qualification and limits. Remove the accepted amendment and its directory. The compiler implementation and specification are unchanged by this ruling; it does not authorize a merge.

## 2026-09-23 Defer call-group bridges and DONE-before-help after the cost-control failure

Nodes: compiler/parallel-lowering, compiler/parallel-lowering/parallel-runtime

Owner-approved: The owner explicitly agreed to all three proposals in the final Chinese handoff, including both complete PR #100 rejection additions at revision 6be774329. This entry applies only those two additions.

Summary: Apply the reviewed rejection additions unchanged, preserving every existing Decision. Recovered overlap, passing correctness and the deterministic completed-target benefit leave workload cost unqualified after the [identical-image control](../research/investigations/compute-model/DESIGN.md#amended-cost-result-identical-image-control-failure) failed before candidate or runtime-only timing. Defer both adoptions until a new prospectively qualified cost comparison, without inferring a compiler or runtime regression. Remove the two resolved amendments and their empty directory. The specification and implementation are unchanged by this ruling; it does not authorize a merge.

## 2026-09-23 State the precise checking ground for named operands

Nodes: language/surface-form, language/surface-form/construction-form

Owner-approved: After the DCR handoff clarified that proposal 3 was only a wording correction, the owner explicitly instructed applying it alongside the already approved removal of signature `own` in proposal 1.

Summary: Apply the reviewed construction-form replacement unchanged: labels and declared order detect label/order mismatches, while same-typed values exchanged under otherwise correct labels remain undetected. Retain every operand rule and the approved surface-form replacement below. This ruling resolves the DCR question about the third amendment's disposition and removes its now-resolved TODO; the [boundary comparison](../research/investigations/contract-surface/CALL-BOUNDARY.md#named-operands-remain-independent) supplies the counterexample and evidence. This ruling does not authorize a merge.

## 2026-09-23 Remove written ownership qualifiers from callable signatures

Nodes: language/surface-form

Owner-approved: After reviewing PR #98 and the three proposed node replacements, the owner selected only the first proposal and instructed implementation: remove signature `own`, retaining result names and named operands.

Summary: Apply the reviewed surface-form replacement unchanged. Value parameters write their type, reference parameters retain `&T` or `&[T]`, and result types remain explicitly owned without a written qualifier. Keep result names beside their types and keep ownership transfer, capabilities, effects and proofs unchanged. The [boundary study](../research/investigations/contract-surface/CALL-BOUNDARY.md) records the comparisons and the rejected result-alias alternative. This ruling does not authorize a merge.

## 2026-09-23 Retain result names in signatures

Nodes: language/checks-and-proofs/requires-entry-contract

Summary: Do not adopt the contract-local `results(...)` replacement: it separates result types and names into two ordered lists that must be maintained together, while the existing named result binding keeps name, type and ordinal in one declaration. Remove the refused amendment. The DCR formatting finding concerned only the discarded result-name declaration, so that new production and its proposed formatting are not introduced.

## 2026-09-23 Adopt the owning HashMap storage and result protocol

Nodes: language/data-model/hash-map-storage

Owner-approved: The owner explicitly adopted both complete PR #95 decisions after the Chinese handoff and clean DCR for revision 623eeebd, replying that they were adopted.

Summary: Apply the reviewed decisions and rejected alternatives unchanged. Select enum buckets with occupancy-only migration through one local pending-owner window and the shared exchange helper, and a shared returned-pair payload with a replacement/refusal reason. Preserve the double-backing peak, dense wide-growth advantage, zero-sized-result cost and remaining transfer qualifications. The [matched map comparison](../research/experiments/container-representation/map-library/RESULTS.md#constant-interface-comparison-and-selected-helper-body) and [compact result control](../research/experiments/container-representation/map-library/RESULTS.md#compact-result-boundary-control) supply the selection grounds. Remove the accepted amendment and its directory. The specification and implementation are unchanged by this ruling; it does not authorize a merge.

## 2026-09-23 Retain splitter entry after the zero-budget dispatch comparison

Nodes: compiler/parallel-lowering

Owner-approved: The owner explicitly accepted the complete PR #89 amendment after the reviewed handoff at 2e9db016a4b69346a287cd800e23e09d4a011ee9, replying that it was accepted. This ruling does not authorize a merge.

Summary: Apply the reviewed decision unchanged: retain the existing runtime query and splitter entry because the general caller branch lacks demonstrated general benefit and retains a qualified regression. A replacement must demonstrate benefit and qualify both worlds while caller and placement effects remain unresolved. Remove the accepted amendment and its directory. The implementation, tests and specification are unchanged by this ruling.

## 2026-09-22 Keep design decisions concise and link their supporting detail

Nodes: compiler/checker-facts, compiler/closure-row-dominance, compiler/completion-runtime, compiler/incremental-closure, compiler/parallel-lowering/parallel-runtime, compiler/parallel-lowering/two-worlds, compiler/parallel-lowering, compiler/proof-query-context, compiler/tag-only-lowering, language/checks-and-proofs/obligation-discharge/loop-fact-retention, language/checks-and-proofs, language/contracts, language/data-model/kernel-minimality, language/data-model/storage-shapes, language/data-model, language/effects/call-site-check, language/effects, language/generics, language/ownership/no-stored-references, language/ownership/reference-rebinding, language/ownership, language/parallelism/loop-permission, language/parallelism/permission-judgment, language/parallelism, language/system-interface/declaration-home, language/system-interface/directory-enumeration, language/system-interface/handle-factory, language/system-interface

Owner-approved: The owner explicitly approved applying all 28 complete replacements in PR #92 at revision 4c6f91c50d7c2bbc9f9bc2c70c24ed5e50435166 unchanged and removing the four resolved design-clarity TODO groups.

Summary: Apply the reviewed editorial replacements unchanged: remove settled-proposal narration, keep shared grounds at their conceptual owner, and move experimental and mechanism detail behind precise research links. Preserve the selected designs, correctness qualifications, meaningful alternatives and policy constants, including the limits of historical evidence. Remove the accepted amendments and their directory and the four resolved TODO groups. The specification and implementation are unchanged by this ruling; it does not authorize a merge.

## 2026-09-22 Reuse the structural checker's resolved reference origins

Nodes: compiler/checker-facts

Owner-approved: The owner explicitly accepted the complete PR #94 amendment and the unused-import cleanup after the DCR handoff for 5002e290, replying that both were agreed. This ruling does not authorize a merge.

Summary: Apply the reviewed addition unchanged. Publish the final structural traversal's complete resolved reference-origin inventory and consume it directly in place summaries, preserving parameter entry roots and all observed alternatives without a second origin fixed point, recursive holder lookup or depth cutoff. Keep the inventory conservative rather than treating it as point-current proof authority. The [reference-summary investigation](../research/investigations/consistency-followups/DESIGN.md#reference-summary-roots-and-expansion-depth) records the source counterexamples, replacement-test evidence and validation criteria. Remove the resolved amendment and its directory, and apply the directed unused-import cleanup. The language specification is unchanged.

## 2026-09-22 Rescue oversized loop frames without repeated lowering

Nodes: compiler/parallel-lowering/two-worlds

Owner-approved: The owner explicitly accepted the complete PR #78 amendment after the reviewed handoff at 37fb6336, replying that the amendment was agreed.

Summary: Apply the two reviewed decisions and rejected alternatives unchanged. Select needed captures only to rescue a frame above the existing lane bound, preserving already-fitting interfaces and helper order. Reuse a still-oversized candidate's completed CFG to avoid exponential nested reconstruction without adding a fallback call, preserving original storage and nested parallel opportunities. Remove the accepted amendment and its directory. The compiler implementation and specification are unchanged; this ruling does not authorize a merge.

## 2026-09-22 Reuse completed numeric closure during Result transport

Nodes: compiler/checker-facts

Owner-approved: The owner explicitly accepted the complete Result closure-reuse supplement after the Chinese PR #92 handoff and clean independent review of revision 11208959.

Summary: Apply the reviewed decision and refused alternative unchanged. Reuse the larger completed ordinary numeric core, share ordinary snapshot preparation at one flow point, and preserve the unaffected core during payload substitution, while retaining isolated contexts, complete candidate sets and ordinary fallbacks. Core size chooses reuse rather than derivability or a work limit; equal-bound witnesses may change. The [Result cost investigation](../research/investigations/result-proof-transport/DESIGN.md#selected-cost-result) provides the matched measurements, correspondence argument and remaining scaling limits. Remove the accepted amendment and its directory. The language specification is unchanged by this ruling; it does not authorize a merge.

## 2026-09-22 Qualify empty window storage and retain the payload-address fact

Nodes: compiler/storage-representation, compiler/backend-facts

Owner-approved: The owner explicitly accepted both complete PR #93 amendments and the provisional performance tradeoff after the post-DCR handoff for 3ad6b293, replying that they were accepted and work should continue.

Summary: Apply both reviewed additions unchanged. Omit nonexistent element alignment from constant-capacity zero Array, Slots and Ring payloads while retaining the window descriptors. Publish the signed nonnegativity of the qualified, normalized physical payload index through portable `llvm.assume`, without changing acceptance, target qualification, logical coordinates or wrapping arithmetic. Retain that fact provisionally for its repeatable inline-path benefit while accepting the unexplained retained-reverse cost; the original selection criterion remains unmet and the reopening conditions remain in force. The [Ring address investigation](../research/investigations/containers-and-resources/X1-LIBRARY.md#ring-payload-address-qualification) and [paired Deque comparison](../research/experiments/container-representation/deque-library/RESULTS.md) supply the contract, measurements, alternatives and limitations. Preserve the existing decisions and rejections, remove the two resolved amendments and their directory, and update the affected investigation and TODO status. The specification is unchanged; this ruling does not authorize a merge.

## 2026-09-22 Align counted-loop value-name reservation

Nodes: language/name-resolution

Owner-approved: The owner explicitly approved the complete counted-binder amendment presented after PR #90's independent review at be149728. This ruling does not authorize a merge.

Summary: Apply the reviewed addition and its refused alternative unchanged. Counted-loop binders follow ordinary let bindings in the operation and mode-word reservation because both introduce ordinary value names; the proof-only invariant domain stays separate. OP-1 now includes the counted binder explicitly, matching DIAG-1 and the existing resolver. The [follow-up investigation](../research/investigations/consistency-followups/DESIGN.md#reserved-names-and-declaration-roles) records the alternatives and boundary cases. Remove the accepted amendment and its directory.

## 2026-09-22 Adopt ordinary Slab and Deque library boundaries

Nodes: compiler/checker-facts, language/data-model/storage-shapes, language/ownership/range-reference, language/data-model/slab-storage, language/data-model/deque-rebase

Owner-approved: The owner explicitly adopted all five revisions presented for PR #86 at dcbfdc0f and directed both DCR responses: maintained multi-vacancy Slab coverage and correction plus verification of the integrated-emission evidence.

Summary: Apply the five reviewed amendments unchanged. Retain a symbolic integer constant's declaration identity and exact source type through the shared read-only inventory. Correct the storage-versus-range wording and qualify source Ring growth without promising a native copy count. Retain REF-4's Ring-range exclusion as a fresh ruling, not a recovered historical decision, leaving proved-contiguous and two-span admission open to a concrete consumer. Select the ordinary one-slot Slab representation with its measured storage and transfer costs, and direct boxed Ring endpoints with an explicit consuming rebase, without claiming universal native parity or automatic reference-based growth. The [library investigation](../research/investigations/containers-and-resources/X1-LIBRARY.md#slab-and-deque-trial-over-v063), [Slab controls](../research/experiments/container-representation/slab-library/RESULTS.md) and [Deque controls](../research/experiments/container-representation/deque-library/RESULTS.md) supply the grounds and alternatives. Remove the resolved amendments and their directory. The specification is unchanged; this ruling does not authorize a merge.

## 2026-09-22 Carry Result evidence through ordinary local value flow

Nodes: language/checks-and-proofs/automatic-facts, compiler/checker-facts

Owner-approved: The owner explicitly directed correction of all five review findings and accepted both complete Result proof-transport amendments after the Chinese PR #87 handoff for ba876003.

Summary: Apply the two reviewed amendments unchanged. Local own Results with integer payloads carry isolated conditional evidence through ordinary transfers and read it only under their own success condition. Reuse the existing weakest-bound joins, support invalidation and continuing-backedge rules, with a private child of the ordinary entailment flow owning evidence operations and the walker retaining event order. The [Result investigation](../research/investigations/result-proof-transport/DESIGN.md) records the composition failures, alternatives, finite representation argument and measured costs behind these choices. Retain the sharing/projection and broader storage questions in TODO, remove the accepted amendments and their directory, and preserve the existing live decisions. This ruling does not authorize a merge.

## 2026-09-22 Resolve source input, zero-stride addressing and proof-name boundaries

Nodes: compiler/prelude-records, compiler/storage-representation, language/name-resolution

Owner-approved: The owner explicitly accepted all three reviewed amendments and both DCR wording corrections after the complete PR #88 handoff at 86e048de, replying that all were agreed. This ruling does not authorize a merge.

Summary: Apply the three reviewed additions unchanged: require caller source records before public prelude injection while preserving the internal transport and complete resource accounting; canonicalize only zero-stride element-address operands while retaining logical coordinates and all layout obligations; and admit invariant IDENT spellings in their separate proof domain without additional operation-name reservation. STOR-6 defines the zero-stride length-bound case, and OP-1/DIAG-1 consistently exclude invariant declarations from that reservation. The [follow-up investigation](../research/investigations/consistency-followups/DESIGN.md) records the discriminating examples, alternatives and remaining validation tasks. Narrow the conformance result-binding explanation and correct the PR's runtime-check claim as reviewed. Remove the three accepted amendments and their directory.

## 2026-09-22 Retain Array extents through read-only Box helpers

Nodes: compiler/parallel-lowering

Owner-approved: The owner accepted the reviewed PR #80 contents at 1d8f838b, including its unchanged Array-reference work amendment.

Summary: Apply the reviewed extension and its rejected alternatives unchanged. Preserve runtime Array-length observations through original read-only reference formals and exact direct captures, using checker-owned validity and ordinary typed header projection. Keep mutable, rebound, local-owner and unsupported projection cases on the static estimate. The [matched helper trial](../research/investigations/compute-model/DESIGN.md#matched-helper-result-2026-09-22-utc) retains the measured benefit, CPU costs and validation limits. Remove the resolved amendment and its directory. No specification or compiler implementation changes accompany this ruling; it does not authorize a merge.

## 2026-09-22 Preserve references through event-site separation proofs

Nodes: compiler/checker-facts

Owner-approved: The owner explicitly approved the complete reference-preservation amendment and the accompanying D3 TODO wording correction after the detailed PR #84 explanation of all eight repairs and both requested rulings.

Summary: Apply the reviewed amendment unchanged. Retain finite conjunctive preservation questions across reference copies, joins and loop dependencies, demand them only at reference uses, and discharge them at the original write through the existing proof ledger. Preserve assignment targets captured before right-hand-side evaluation while judging preservation at commit; failed preservation reports REF-2 without suppressing the write's effects. Record the reviewed alternatives, remove the accepted amendment and its directory, and remove the stale bystander cross-reference from the still-open joined-reference precision task. The language specification is unchanged; this ruling does not authorize a merge.

## 2026-09-22 Carry owned descendant measures and reduce Vector transfer costs

Nodes: compiler/checker-facts, compiler/storage-placement, language/data-model/vector-consumption

Owner-approved: The owner replied that all presented revisions were accepted after the PR #82 handoff at 29516a39, approving the ENT-2/MSR-3 clarification, all three tree amendments including the measured scalar tradeoff, and both DCR responses. This ruling does not authorize a merge.

Summary: Record finite measure placement through exact owned fields, payloads and Box content, keeping current-state invalidation and distinguishing descendant covers from exact identity. ENT-2 and MSR-3 explicitly carry those descendants at their existing within-body naming events and include the descendant projection in datum identity; ordinary cross-function contracts and implicit-window-slot limits remain. Record independent stack allocations only after complete target qualification permits a uniform, padding-free layout, and complete takes that capture the old element address before updating the descriptor and transferring the element. Replace the separate-reversal Vector baseline with take-first local exchange and original-order consumption, preserving the ownership and O(removed), constant-auxiliary-space contract. The [Box investigation](../research/investigations/containers-and-resources/X1-LIBRARY.md#box-placement-and-vector-consumption-follow-up) and [paired measurements](../research/experiments/container-representation/vector-library/RESULTS.md#paired-v062-source-measurements) supply the grounds and alternatives. Accept the measured large-record benefit with the short-scalar regression and remaining optimizer costs retained in TODO; claim neither uniform improvement nor native parity. Remove the three resolved amendments and their directory.

## 2026-09-21 Select eligible ordinary self calls for tail lowering

Nodes: compiler/self-tail-lowering, language/self-tail-calls

Owner-approved: The owner explicitly approved the presented compiler/self-tail-lowering replacement after the detailed PR #75 explanation and clean independent review of revision b05ee4be. The language/self-tail-calls node retains the earlier explicit approval recorded below. These rulings do not authorize a merge.

Summary: Apply the reviewed compiler replacement unchanged. Separate the written musttail obligation from the checked lowering selection, and select an unmarked direct self call when the shared position, reference-root and release conditions permit activation replacement. An unavailable condition retains an ordinary unmarked call and produces an FN-10 rejection only for a written marker. Both forms preserve ordinary call and proof checking and share argument capture, checked cleanup and the parameterized entry jump, avoiding duplicate semantics or a new source acceptance condition. Remove the resolved amendment and its directory. The language guarantee is unchanged.

## 2026-09-21 Guarantee direct self-tail transfers

Nodes: language/self-tail-calls, compiler/self-tail-lowering

Owner-approved: The owner explicitly approved both presented self-tail amendments after the detailed PR #75 design explanation and completed independent review of revision dc0def24. This applies that exact proposed revision; it does not authorize a merge.

Summary: Add a call-site guarantee for sole-return direct self calls with incoming-reference-rooted actuals and no retained cleanup. Permit ordinary derived releases before the transfer when no live valid reference names the released owner. Preserve ordinary call and proof checking, capture every argument before cleanup and simultaneous parameter replacement, and lower the transfer to a parameterized body-entry jump using existing frame storage. These choices make the guarantee independent of optimizer decisions and inter-function tail-call ABIs while retaining the source ownership boundary. Mutual transfers and termination proofs remain deferred. Apply the reviewed amendments unchanged and remove them.

## 2026-09-21 Admit finite descendant summaries for owned-link cursors

Nodes: compiler/checker-facts, language/effects, language/ownership, language/ownership/exchange, language/ownership/reference-rebinding, language/ownership/reference-validity

Owner-approved: The owner explicitly approved all six amendments presented at e5ac601e in the work line C conversation, after the complete Chinese explanation, independent DCR and owner-directed effects companion follow-up.

Summary: Apply the approved revisions together: retain finite per-root descendant covers separately from current-target identity, preserve selected payload storage beyond match exit, apply ordinary invalidation to every call actual, and exclude possible ancestor exchanges while preserving equal-target exchange. The ordinary typed walk grows finite loop summaries to completion without an acceptance budget. The [wildcard-path investigation](../research/investigations/wildcard-path/DESIGN.md) records the representation, alternatives, executable list/tree/cursor evidence and measured checking-cost limits. Update the affected refused alternatives and remove all six accepted amendments.

## 2026-09-21 Adopt the measured Vector baseline and qualify kernel composition costs

Nodes: language/data-model/vector-consumption, language/data-model/kernel-minimality

Owner-approved: The owner accepted both presented amendments after the PR #79 implementation, measurements and independent DCR handoff, replying that both revisions were acceptable.

Summary: Apply both reviewed amendments unchanged. Record synchronous original-order Vector consumption by suffix reversal and back consumption as the current O(n), no-allocation baseline, with performance-critical consumers reopening the representation or operation choice. Retain the kernel operation inventory while replacing the blanket zero-extra-cost promise and its corresponding refusal ground with comparison under the same native operation contract. The [Vector measurements](../research/experiments/container-representation/vector-library/RESULTS.md) separate extra source-composition transfers from lowering costs and retain the remaining gaps. Remove the accepted amendments. This ruling changes no language rule and does not authorize a merge.

## 2026-09-21 Reuse the affine index within entering proof contexts

Nodes: compiler/proof-query-context

Owner-approved: The owner explicitly approved the presented proof-query-context replacement after the PR #76 explanation, measured alternatives and clean DCR were presented.

Summary: Apply the reviewed amendment unchanged: reuse the ordered affine L0 index alongside the ordinary closure across certificate-premise queries over the same entering facts and value images. Term or goal revisions invalidate the prepared views, and candidate and diagnostic-parent traversal retain their order. The [post-x1 cost study](../research/investigations/proof-certificate-architecture/CHECKING-COST.md#post-x1-selection) attributes repeated index construction and independently measures index reuse and the existing fixed word hasher. The ordinary-fallback projection misses its recorded selection criterion and remains rejected research. Remove the resolved amendment; this ruling changes no language rule and does not authorize a merge.

## 2026-09-21 Apply the approved access-effects compiler dispositions

Nodes: compiler, compiler/backend-facts, compiler/checker-facts, compiler/cleanup-traversal, compiler/generic-validation-scope, compiler/parallel-lowering, compiler/parallel-lowering/two-worlds, compiler/prelude-records, compiler/resource-exhaustion-floor, compiler/storage-placement, compiler/storage-representation, compiler/verification, compiler/view-loans, compiler/wide-probe-lowering, language, language/checks-and-proofs, language/checks-and-proofs/automatic-facts, language/checks-and-proofs/requires-entry-contract, language/contracts, language/data-model, language/data-model/kernel-minimality, language/data-model/opaque-struct, language/data-model/readonly-field, language/data-model/storage-shapes, language/effects, language/effects/call-site-check, language/generics, language/ownership, language/ownership/affine-replacement, language/ownership/copy-classification, language/ownership/exchange, language/ownership/linearity, language/ownership/multi-target-commit, language/ownership/no-reborrow, language/ownership/no-stored-references, language/ownership/pools-and-arenas, language/ownership/range-reference, language/ownership/reference-rebinding, language/ownership/reference-validity, language/ownership/region-elision, language/ownership/slice-result-provenance, language/parallelism, language/parallelism/loop-permission, language/parallelism/permission-judgment, language/surface-form/borrow-lexicon, language/surface-form/construction-form, language/surface-form/in-place-update-form, language/surface-form/measure-spelling, language/system-interface, language/system-interface/declaration-home, language/system-interface/directory-enumeration, language/system-interface/handle-factory, language/system-interface/opaque-scalar-types

Owner-approved: The owner approved the presented 69-item DCR disposition, including its three implementation repairs, consolidation and research deferrals, and explicitly reconfirmed that approval when the consolidated amendments were still present. This applies the same dispositions as 16 resulting-node revisions; it does not authorize a merge. Nodes carried forward from the prior newest entry retain the approvals recorded below.

Summary: Normalize the approved compiler choices into common owners for typed target and capture facts, generic validation, backend promises, prelude bodies and storage representation. Preserve complete possible targets, formation-time identity and flow-local retained proof; route mandatory call separation through the existing entailment engine. Owned Box-content extraction carries a checked selected path and ordinary residual cleanup rather than a read flag. Preserve the approved parallel grouping and borrowed pointer capture choices with their measured limitations, current resource-exhaustion boundary and supported byte-probe scope. Verification uses ordinary source-semantic outcomes and each revision's corresponding formal performance workload. Retire compiler/view-loans in favor of compiler/checker-facts, record interface/binding and explicit header imports, and fold fieldless capability modifiers into structural classification. The general bounded-stack cleanup replacement (#47) is not adopted: recursive cleanup remains, while its research and limitations stay in docs/todo.md. The current Box/window layout (#62), loop-capture abstraction (#12/#45) and pair-scoped parallel proof (#29) remain selected; their precision and performance investigations are deferred, not their required source semantics. The unused EmptyRun scaffolding remains deletion debt, not a future implicit-release promise. The earlier approved language revisions named in Nodes remain governed by their entries below.

## 2026-09-20 Capability bounds and modifiers, structural copy, and proved facts for the backend

Nodes: language, language/checks-and-proofs, language/checks-and-proofs/automatic-facts, language/checks-and-proofs/requires-entry-contract, language/contracts, language/data-model, language/data-model/kernel-minimality, language/data-model/opaque-struct, language/data-model/readonly-field, language/data-model/storage-shapes, language/effects, language/effects/call-site-check, language/generics, language/ownership, language/ownership/affine-replacement, language/ownership/copy-classification, language/ownership/exchange, language/ownership/linearity, language/ownership/multi-target-commit, language/ownership/no-reborrow, language/ownership/no-stored-references, language/ownership/pools-and-arenas, language/ownership/range-reference, language/ownership/reference-rebinding, language/ownership/reference-validity, language/ownership/region-elision, language/ownership/slice-result-provenance, language/parallelism, language/parallelism/loop-permission, language/parallelism/permission-judgment, language/surface-form/borrow-lexicon, language/surface-form/construction-form, language/surface-form/in-place-update-form, language/surface-form/measure-spelling, language/system-interface, language/system-interface/declaration-home, language/system-interface/directory-enumeration, language/system-interface/handle-factory, language/system-interface/opaque-scalar-types

Owner-approved: The owner ruled each decision below explicitly today, after the rulings of the entry below, while settling the kernel specification's generic bounds, declaration modifiers, copy rule, dead-binding write and backend fact supply. This ruling changed language, language/generics, language/ownership/copy-classification, language/ownership/linearity, language/ownership/affine-replacement, language/data-model/opaque-struct and language/system-interface/declaration-home; the other nodes named above are named because the newest entry must cover every live-tree node this branch changed relative to main, and their rulings are the entries below.

Summary: A generic bound is a capability filter, read as what the argument must be able to do: `<T>` requires nothing, admits every type, and obliges the body to consume a value of T exactly once, `<T: drop>` requires a droppable argument and `<T: copy>` a copyable one, and the bound is optional and never inferred. The owner's ground is that a bound after a type parameter naturally reads as what the argument must be able to do, so the type with the fewest capabilities writes nothing, where the class-named `T: linear` read as "T must be linear" while it accepted every class; keeping `T: linear` and `T: affine` was refused as reading backwards, and a word for the no-capability case such as `T: any` was refused because absence already says it. This closes the bound-spelling search the entry below recorded, and the prelude heads return to `Box<T>`, `Option<T>` and `Result<T, E>`, so language/system-interface/declaration-home retires its decision that prelude generic heads write the widest bound, an unbounded head now being exactly what a source writer writes. A declaration removes a capability with a modifier on the same word root as the bound that asks for it, `nodrop`, which replaces the modifier `linear`, and the new `nocopy`, at most one per declaration, `nodrop` removing copy with drop; the owner chose `drop` and `nodrop` over `discard` and `nodiscard` because the root parallels Rust, nothing being destroyed by default and a consuming function having to be written, and refused `release` and `norelease`, which reads as never released, and `forget`, which means a leak in Rust. Copy is structural, a coloring in the manner of Rust's auto traits: a type has a capability exactly when every part it owns has it and its declaration does not remove it, so a struct of copy fields and a tag-only enum are copy, the prelude declares `Box`, `Slots`, `Ring` and the fourteen host handles `nocopy` or `nodrop`, and an `Array` follows its element. The rule this replaces, only primitives and tag-only enums copy, had been chosen at the start for simplicity; small value structs must be copyable, a declaration being able to remove drop while copy could be neither removed nor obtained was an unprincipled asymmetry, and no cost is hidden because a move of an inline value is the same byte copy. `move` on a copy value stays a hard error, because `move` then marks in the source exactly the objects that are not copyable. The class names copy, affine and linear stay as prose terms defined once over the two capabilities, and retiring them from the specification's prose is a follow-up recorded in docs/todo.md. A dead binding may be reinitialized by a `set` whose target is the complete binding, while a place projected, dereferenced or subscripted from a dead root is never writable: the loop rule already admits a body that moves an outer binding and reinitializes it before the backedge, a fallible step inside a loop cannot use the atomic update form, and a wholly dead binding is not a hole. Every fact the checker has proved may be supplied to the backend, as attributes, instruction flags, metadata or assumptions, covering disjointness, independence, reference validity and extent, discharged subscript bounds, and discharged integer-domain obligations as no-wrap flags, because the project pursues performance on top of correctness and a proved fact is correct to state; only a discharged fact is supplied, never one a writer states, and no runtime behavior changes. The language root records only that the specification permits this supply; which facts the compiler emits and in what form is a compiler-tree subject, where the pending amendment for compiler/backend-facts still forbids an assumption and awaits its own ruling. In the same session the owner ruled that the conformance system has one status, `runnable`, the `xfail` and `pending` statuses being removed as back doors; this is a test-system decision belonging to compiler/verification, no language node owns it, and no node here records it. Four directions the owner approved for after the merge are recorded in docs/todo.md and are not tree decisions: the wildcard path, whose recorded design an independent study found incomplete, the call-site `musttail` marker, the contract-fact widenings, and the header-plus-tail block, which is undecided. The settled wording is in kernel-spec rules GRAM-2, TYPE-2, TYPE-9, OWN-1, PROV-6, FN-2, SET-1, OWN-11, DIAG-2 and the PRE-1 declarations.

## 2026-09-20 Readonly fields, the storage shapes declared, and bare effect paths

Nodes: language/checks-and-proofs, language/checks-and-proofs/automatic-facts, language/checks-and-proofs/requires-entry-contract, language/contracts, language/data-model, language/data-model/kernel-minimality, language/data-model/opaque-struct, language/data-model/readonly-field, language/data-model/storage-shapes, language/effects, language/effects/call-site-check, language/generics, language/ownership, language/ownership/affine-replacement, language/ownership/copy-classification, language/ownership/exchange, language/ownership/linearity, language/ownership/multi-target-commit, language/ownership/no-reborrow, language/ownership/no-stored-references, language/ownership/pools-and-arenas, language/ownership/range-reference, language/ownership/reference-rebinding, language/ownership/reference-validity, language/ownership/region-elision, language/ownership/slice-result-provenance, language/parallelism, language/parallelism/loop-permission, language/parallelism/permission-judgment, language/surface-form/borrow-lexicon, language/surface-form/construction-form, language/surface-form/in-place-update-form, language/surface-form/measure-spelling, language/system-interface, language/system-interface/declaration-home, language/system-interface/directory-enumeration, language/system-interface/handle-factory, language/system-interface/opaque-scalar-types

Owner-approved: The owner ruled each decision below explicitly today while settling the kernel specification's field modifier, storage-shape declarations, measure words, name reservation and effect-path root, and approved this revision including its reversal of yesterday's ruling that `Array`, `Slots` and `Ring` stay declared by no source item. This ruling changed language/data-model/readonly-field, language/data-model/opaque-struct, language/data-model/storage-shapes, language/surface-form/measure-spelling, language/effects, language/checks-and-proofs, language/checks-and-proofs/automatic-facts, language/checks-and-proofs/requires-entry-contract and language/system-interface/declaration-home; the other nodes named above are named because the newest entry must cover every live-tree node this branch changed relative to main, and their rulings are the entries below.

Summary: A struct field may carry the modifier `readonly`, in any struct the prelude or a writer declares. A path that ends at or passes through such a field is never the target of a `set` and is never the argument at a reference parameter whose callee row writes that parameter; construction gives the field its value like any other, a whole-value assignment replaces it together with its owner, and it otherwise changes only through an operation whose declared row carries `writes` of it, a declared row being free to name it because a row reports every change its callees make. The modifier says the field is not assignable, not that its value is constant, and the owner kept the familiar word rather than inventing one that could not be misread, because a read-only member whose value changes under its owner's own operations is what most readers already mean by it. The modifier exists so that the members the compiler maintains are declared like any field instead of being enumerated in the specification's prose, and the owner therefore reversed yesterday's ruling: `Array`, `Slots` and `Ring` are now prelude opaque structs, each written with a const capacity parameter and carrying its measures as readonly fields, an array a length, a prefix window a length and a capacity, and a ring window a length, a capacity and a head, while the form written by omitting the capacity argument remains a rule of the type system over that one declaration. Yesterday's ground fell on inspection: an opaque struct's fields describe the visible interface and not the layout, the cell's own field `inner` already standing for content that lives in a separate heap object, so elements that are slots rather than fields were never an obstacle to declaring a shape, and the two capacity forms are a type rule rather than a second declaration one head would have to carry. The owner accepts the result as inelegant, element storage, placement and the omitted-capacity form still living in the type rules while a constant-capacity `cap` is a field whose value is a type constant, and recorded the revisit in docs/todo.md. The `room` measure is deleted: it was only the capacity minus the length, it gave the prover nothing those two words already give, and it forced a special rule coupling a write of the length to facts about it, so the stored words are `len`, `cap` and `head`, a row entry naming one word kills that word's facts alone while an entry naming the whole window kills all three, and a contract that needs free space writes `len < cap`. The reservation of the eight names `len`, `cap`, `room`, `head`, `next`, `last`, `filled` and `free` from every declaration role is deleted: it entered the specification draft without an owner ruling, its ground that a selection would otherwise carry two meanings does not hold because member selection is decided by the type of the place, and it forbade natural names such as a list node's `next`; the window parts stay effect-row vocabulary selected by the window type and reserve nothing. An effect row names its reference parameter bare, `writes(cell)` and `reads(cell.inner.len)`, the `deref` form leaving effect paths entirely, because an effect path is rooted at a reference parameter by rule, so the step carried no information and one meaning must have one spelling. The two operations that move a whole run between storages publish only what one datum on a contract side admits, that the source is emptied or left at the index and that the destination's length is at least its entry length, the exact sum being a recorded follow-up rather than a reason to widen a contract side to two data today, whose effect on the determinism and termination of the fixed families would have to be argued first. A place carrying subscripts is a term exactly when its last step selects a readonly field, generalizing to every integer place remaining a follow-up pending a measurement of what it does to closure size. A `let` of a measure is the ordinary copy equality and the separate measure-binding fact row is deleted as redundant. Prelude generic declarations write their bounds, `Box<T: linear>`, `Option<T: linear>` and `Result<T: linear, E: linear>`, so that every prelude item obeys the grammar every declaration obeys; the owner finds the bound spelling backwards, `T: linear` being the bound that accepts every class, and recorded the search for a better spelling in docs/todo.md. The `len` of a range reference and the four window part names stay specification vocabulary, neither having anything to be a field of, and are revisited later. The same session's ruling that the conformance system's `xfail` status is removed once no case carries it is a test-system decision belonging to compiler/verification rather than to the language tree, and no node here records it. The settled wording is in kernel-spec rules TYPE-2, TYPE-9, TYPE-10, MSR-1, MSR-2, ENT-2, ENT-3.S6, EFF-1, OP-15 and the PRE-1 declarations and rows.

## 2026-09-19 A cell's content is its field inner, and the opaque struct modifier

Nodes: language/checks-and-proofs, language/contracts, language/data-model, language/data-model/kernel-minimality, language/data-model/opaque-struct, language/data-model/storage-shapes, language/effects, language/effects/call-site-check, language/generics, language/ownership, language/ownership/affine-replacement, language/ownership/copy-classification, language/ownership/exchange, language/ownership/linearity, language/ownership/multi-target-commit, language/ownership/no-reborrow, language/ownership/no-stored-references, language/ownership/pools-and-arenas, language/ownership/range-reference, language/ownership/reference-rebinding, language/ownership/reference-validity, language/ownership/region-elision, language/ownership/slice-result-provenance, language/parallelism, language/parallelism/loop-permission, language/parallelism/permission-judgment, language/surface-form/borrow-lexicon, language/surface-form/construction-form, language/surface-form/in-place-update-form, language/surface-form/measure-spelling, language/system-interface, language/system-interface/declaration-home, language/system-interface/directory-enumeration, language/system-interface/handle-factory, language/system-interface/opaque-scalar-types

Owner-approved: The owner ruled both revisions today while settling the kernel specification's cell and declaration wording, approving, first, that a heap cell's content is its field `inner`, reached by the ordinary field step and never by `deref`, with the unbox written as the move of that field, and, second, the `opaque` struct modifier with the constructor call and the destructuring binding both refused, the prelude declaring `Box<T>` and the fourteen host handles with it while `Array`, `Slots` and `Ring` stay declared by no source item. This ruling changed language/data-model, language/data-model/opaque-struct, language/data-model/storage-shapes, language/surface-form/borrow-lexicon, language/system-interface/declaration-home, language/system-interface/opaque-scalar-types, and the dependent wording of language/ownership/linearity, language/ownership/reference-validity and language/ownership/affine-replacement; the other nodes named above are named because the newest entry must cover every live-tree node this branch changed relative to main, and their ruling is the entry below.

Summary: A cell is a value its owner holds, not a name for storage it does not own, so reaching its content no longer borrows the reference spelling: the prelude declares `opaque struct Box<T> { inner: T; }`, a program reads `b.inner`, writes `set b.inner = v;`, measures `b.inner.len`, reaches content through a reference to the cell as `deref(cell).inner`, and unboxes only with `let n = move b.inner;`, which consumes the cell and frees its heap object, while `deref` admits a reference alone, `&T` or `&[T]`, so writing it on a cell is refused and the refusal names the field. The dereference form was dropped because `set deref(b) = v;` read as either the rebinding of a name or a write of the content, and the name `inner` was chosen over `value`, `item` and `data` because `value` is already the payload field of `Option` and `Result`, which a path such as `n.left.Some.value.inner.key` passes through in the same breath. A runtime-capacity window is never moved out of its cell and is reclaimed by the cell's release at scope exit or, earlier, by emptying it and calling `free_empty(move b)` under a contract requiring `window.inner.len == 0`; a boxed window's boundary operations take a reference to the content, `place_back(&b.inner, move v)`, while the growth that replaces the cell keeps `&Box<Slots<T>>`. The second ruling adds the struct modifier `opaque`, written before `linear`, giving a type ordinary fields and no usable constructor: a constructor call and a destructuring binding are both refused with the instruction to build the value with a construction function, the destructuring refusal being required because `let TcpSend() = move s;` would otherwise discharge a linear host handle's must-consume obligation without closing the resource. The prelude now declares the cell and the fourteen host handles in that one source form, which replaces the specification's former table of opaque nominal types written as notation no source item could state, on the same principle that the prelude's rows are written in the contract form a writer uses; the three storage shapes keep no declaration because one struct head can state neither both capacity forms of one shape nor elements that are slots rather than fields, the modifier is a struct modifier with no opaque enum beside it, and a source writer may use it although no value of a source-declared opaque struct is ever formed. The settled wording is in kernel-spec rules TYPE-2, TYPE-7, TYPE-9 and PRE-1.

## 2026-09-19 Adopt candidate x1: references as names, storage as windows

Nodes: language/checks-and-proofs, language/ownership/multi-target-commit, language/contracts, language/data-model, language/data-model/kernel-minimality, language/data-model/storage-shapes, language/effects, language/effects/call-site-check, language/generics, language/ownership, language/ownership/affine-replacement, language/ownership/copy-classification, language/ownership/exchange, language/ownership/linearity, language/ownership/no-reborrow, language/ownership/no-stored-references, language/ownership/pools-and-arenas, language/ownership/range-reference, language/ownership/reference-rebinding, language/ownership/reference-validity, language/ownership/region-elision, language/ownership/slice-result-provenance, language/parallelism, language/parallelism/loop-permission, language/parallelism/permission-judgment, language/surface-form/borrow-lexicon, language/surface-form/construction-form, language/surface-form/in-place-update-form, language/surface-form/measure-spelling, language/system-interface, language/system-interface/directory-enumeration, language/system-interface/handle-factory

Owner-approved: The owner ruled on every amendment node by node in the PR #70 conversation after reading the Chinese explanation of the complete proposed revision, approving each as written or with the stated changes: retirement notes added to language/ownership, release restricted to moving an affine value into an ending block, replace retired in favour of swap, the multi-target set and let-replace statements retired, allocation total in the source with heap exhaustion terminating the program and an opt-out of the heap, totality of the in-place update read as the absence of a failure exit, and the value-semantics closure kept under language/ownership. In a later ruling of the same conversation the owner refined the overlap decision so that two payload paths through different variants of one enum overlap while two fields of one variant are disjoint, removed the block statement and any release operation (an affine value is released early by moving it into a consuming function), and removed the word tuple, the kernel having no tuples.

Summary: Apply the research result recorded in research/investigations/access-effects/CANDIDATE-X1.md to the language tree: references are local names for paths that are never stored or returned, validity is a fact, effect rows are declared only on reference parameters and checked pairwise at the call, there is one heap with an affine Box and no store brands or regions, storage has three shapes with a compiler-maintained window whose measures and parts are ordinary path vocabulary, linearity is a type property, pools and arenas are usage, and overlap permission is judged on adjacent statements by path disjointness. Retired nodes: language/ownership/no-reborrow, language/ownership/region-elision, language/ownership/slice-result-provenance; language/ownership/multi-target-commit is renamed language/ownership/exchange.

## 2026-09-17 Adopt incremental closure and retained-proof boundaries

Nodes: compiler/incremental-closure, compiler/closure-row-dominance, compiler/closure-evaluation, compiler/fact-map-hashing, compiler/proof-query-context, compiler/generic-validation-scope

Owner-approved: The owner explicitly accepted all five closure revisions after their individual explanations and DCR result in the PR #69 conversation. The inherited generic-validation-scope node retains the separate PR #68 approval recorded below.

Summary: Apply the five amendments unchanged, including incremental repair and complete fallbacks, dense remembered views, and different valid equal-bound witnesses subject to independently live join conclusions, ordinary delivery fallbacks and neutral contradiction dependencies. The [incremental closure study](../research/investigations/proof-certificate-architecture/INCREMENTAL-CLOSURE.md) records the measured benefit, retained-proof repairs, alternatives and bounded evidence; the dependent traversal, hashing and query decisions now state the same choices. Remove the accepted amendments. The unchanged generic-validation-scope node is named here to cover the branch's inherited tree change relative to main; this ruling changes no language rule or authorization to merge.

## 2026-09-17 Scope symbolic generic validation to judged instances

Nodes: compiler/generic-validation-scope

Owner-approved: The owner explicitly approved the generic-validation-scope amendment after its complete text, explanation and DCR result were presented in the PR #68 conversation.

Summary: Apply the amendment unchanged as a new compiler node. Symbolic generic validation analyzes entailment only for canonical generic instances and the functions their calls reach, because judged bodies read other analyses only through callee postcondition summaries and the concrete phase repeats the analysis of every other body. The [flow-analysis follow-up](../research/investigations/proof-certificate-architecture/CHECKING-COST.md#flow-analysis-closure-follow-up) records the halved fixed-run compilation and the fixture exception. The accepted amendment is removed; language rules and authorization to merge into main are unchanged.

## 2026-09-16 Consolidate build inputs and verification ownership

Nodes: compiler/build-inputs, compiler/verification

Owner-approved: The owner explicitly accepted both proposed revisions, including the shared local/CI inventory decision, after their explanations and DCR results in the PR #66 conversation.

Summary: Apply both amendments unchanged as new compiler nodes: derive specification identity and grammar tables during construction, check independent document properties without a Rust tool, and give verification explicit ownership, construction reuse, bounded host execution, test admission and separate performance responsibilities. One Makefile inventory supplies local and hosted correctness selection. The [test-system investigation](../research/investigations/test-economy/redesign.md) records the duplication and coverage grounds, rejected alternatives and remaining performance uncertainty. Remove the accepted amendments; this ruling changes neither implementation nor language rules.

## 2026-09-15 Admit proof-directed dynamic target separation

Nodes: language/ownership, language/ownership/linearity

Owner-approved: The owner reviewed the complete proof-directed index-overlap revision after its candidate-fact soundness repair and explicitly approved it; the branch's accompanying language/ownership/linearity revision retains the owner's separate 2026-09-14 PROV-6 approval recorded immediately below.

Summary: Within one LIV-2 target list, corresponding runtime integer indices separate complete target paths only when the fixed ENT-6 family proves one strict order in the state after target formation. The permission does not extend to candidate index pairs, cross-combined paths, loans, whole-place accesses, or later statements; an undischarged pair remains overlapping. This lets generic container algorithms exchange runtime-selected elements without an uninitialized hole, extra run mutation, allocation, or a container-specific kernel swap. The accepted amendment is removed. The separately approved proved-empty-run decision under language/ownership/linearity is unchanged; it is named here because this newest entry covers every live-tree node changed by the branch relative to main.

## 2026-09-15 Skip provably dominated closure products

Nodes: compiler/closure-row-dominance

Owner-approved: The owner explicitly approved the closure-row-dominance revision after its complete proposal and review results were presented in the PR #65 conversation.

Summary: Apply the approved amendment unchanged: skip a transitive candidate product only when conservative numeric and proof-depth row bounds prove that no candidate can improve a fully populated destination row, retaining the original traversal for undecided products and equal-depth ties. The [entering-context cost study](../research/investigations/proof-certificate-architecture/CHECKING-COST.md#entering-context-follow-up) attributes the redundant traversal and compares the selected optimization with unchanged scalar checks. This adds to query-preparation reuse without a cross-flow cache or a different witness-selection algorithm. The accepted amendment is removed; the language rules and authorization to merge into main are unchanged.

## 2026-09-14 Admit proved-empty run release

Nodes: language/ownership/linearity

Owner-approved: The owner reaffirmed the previously approved PROV-6 direction after reviewing the exact empty-run revision and authorized updating the specification, tree, and log.

Summary: A direct FixedVector or Vector proved empty at a release edge omits its element edge for that release while retaining consumption, loan, backing, provider, and effect obligations. This lets a source-defined growable container reclaim its emptied old backing without requiring providers for elements that do not exist. The ordinary release walk remains the only runtime mechanism; an unchecked backing-only operation remains rejected.

## 2026-09-14 Reuse proof-query preparation within one entering context

Nodes: compiler/proof-query-context

Owner-approved: The owner reviewed the proof-query-context amendment presented in the PR #62 conversation and explicitly accepted it after confirming the distinction between amendments and live-tree edits.

Summary: Apply the approved amendment unchanged: reuse the entering L0 closure across certificate premise queries and atom endpoints within one affine candidate traversal, invalidate a reused closure when term or goal information changes, and preserve candidate and diagnostic-parent order. The [source-certificate cost study](../research/investigations/proof-certificate-architecture/CHECKING-COST.md) attributes the repeated preparation and isolates the benefit of reuse. Repeated preparation, live-fact materialization and cross-flow caching remain the refused alternatives. The accepted amendment is removed; this ruling changes neither the language rules nor authorization to merge into main.

## 2026-09-13 Retain compute facts and provisional extent pricing

Nodes: language/checks-and-proofs/automatic-facts, compiler/parallel-lowering, compiler/parallel-lowering/parallel-runtime

Owner-approved: The owner's LGTM on the four compute-model amendments and DCR corrections after their explanation in the compute-model conversation.

Summary: After discussing the compute-model PR's implementation, specification, performance and DCR findings, the owner approved the four tree revisions and directed the DCR corrections. Automatic-facts gains captured unsigned quotient/product consequences, immutable measure observations and established affine ordering requirements, for the runtime partition and recursive merge needs documented in the [investigation](../research/investigations/compute-model/DESIGN.md). Parallel-runtime keeps its constants and adds the adverse global-floor evidence with the corrected source anchor. Parallel-lowering retains captured-extent pricing provisionally; the [first trial's protected-case failure and CPU costs](../research/investigations/compute-model/DESIGN.md#runtime-extent-trial-result) remain grounds against treating it as a broadly suitable policy. The owner deferred that larger policy question, including runtime profiles and PGO, to a dedicated study tracked in `docs/todo.md`. This ruling does not turn the failed trial into a passing performance result. The four accepted amendments are removed.

## 2026-09-13 Separate the helper startup policies and retain a provisional ceiling

Nodes: compiler/completion-runtime

Summary: The owner accepted the full-PR DCR recommendation to preserve the runtime policy and correct its mixed historical description. A ready native ring has zero initial helpers and a zero default cap; the fallback starts empty and grows on measured wait and demand, or a peer-bound request, within eight helpers. The owner selected eight as a provisional implementation ceiling, not an operation bound or a universally optimal width. The [warm Linux comparison](../research/investigations/io-model/RESULTS.md#workload-1-many-independent-files) supports avoiding helper handoff on that workload, and the [three-CPU macOS comparisons](../research/investigations/io-model/RESULTS.md#darwin-helper-path-cost-batch-0096-2026-08-28) support useful width beyond the CPU count; neither is a new measurement of the ordinary-host runtime or a universal latency claim. The tree and policy/test commentary now distinguish both paths. Runtime constants, branches and the specification are unchanged. This closes the helper-pool correspondence finding rather than changing scheduling policy.

## 2026-09-13 Reconcile brand spelling and retire the gated source family

Nodes: language/ownership/region-elision, language/gated-family

Summary: The owner accepted these full-PR correspondence findings and directed their correction. Region spelling now records the selected FORM-8 distinction between invariant type brands and loan regions: omitting a generic brand may select a concrete store, and a short loan must not change type identity. The gated-family node is retired because the ordinary-host-values amendment removes its source declaration family, qualification boundary and per-fact ledger; ordinary prelude declarations and the linked-definition trusted computing base now own that boundary. Retaining the former family as a live decision would preserve a rejected second source model. These corrections add no source acceptance rule. The helper-pool finding remains under historical review rather than being resolved by this ruling.

## 2026-09-13 Preserve continuing view loans and reuse consumed result storage

Nodes: compiler/view-loans, compiler/storage-placement

Summary: The owner accepted both pending implementation amendments in the PR #30 pre-merge assessment handoff. A continuing view loan retains its own identity and protected place through descriptor transport because storage origins alone lose a live child of an incoming view. A consumed aggregate may reuse a whole result or one consuming result field only while preserving complete-parent and sibling interference, because the retained priority helper exposed avoidable whole-run transfers and field reuse must not overwrite live siblings. These choices preserve ordinary source ownership without a language guarantee of same-place calls; the accepted amendment files are removed.

## 2026-09-13 Reconcile container contracts and ordinary host values

Nodes: compiler, compiler/completion-runtime, compiler/parallel-lowering, compiler/parallel-lowering/parallel-runtime, compiler/parallel-lowering/two-worlds, compiler/resource-exhaustion-floor, compiler/target-qualification, language/checks-and-proofs/automatic-facts, language/checks-and-proofs/requires-entry-contract, language/contracts, language/data-model, language/data-model/kernel-minimality, language/effects, language/generics, language/ownership, language/ownership/no-reborrow, language/ownership/slice-result-provenance, language/parallelism, language/parallelism/staged-permission, language/system-interface, language/system-interface/completion-policy, language/system-interface/declaration-home, language/system-interface/directory-enumeration, language/system-interface/handle-factory, language/system-interface/host-string-lease, language/system-interface/opaque-scalar-types, language/system-interface/outcome-typing, language/system-interface/qualification-guarantees, language/system-interface/single-attempt-transfer

Summary: The owner accepted this revision in the PR #30 pre-merge assessment handoff and directed its application. It records the owner's selected D5, D7 and C2 rules in the live tree: exclusive run mutation with entry and exit contracts, explicit formal/actual behavior with authoritative formal rows and ordinary function bindings, owned full arrays, and an ordinary prelude boundary for host values and functions. The ordinary-host-values DESIGN and DECISIONS retain the interface alternatives and grounds; the container investigation retains the transfer and sparse-layout experiments. Retired nodes for staged source permission, completion policies and native qualification lose their implementations under C2 and their refusals move to the surviving ancestors. Dependent records for generic instantiation, kernel minimality, automatic endpoint facts, explicit factory accounting, invocation backing, directory multi-results, empty opaque drop, ordinary entry calls and native call lifetimes follow the same selections. Main's unrelated decisions and native-runtime measurement grounds remain. C2-RESULTS and the backend witnesses supply revision-specific evidence, not a general performance or safety certification. This tree ruling does not settle the recorded acyclic-instantiation cost conflict or certify the remaining performance evidence.

## 2026-09-13 Clarify child-view origin preservation

Nodes: language/ownership/slice-result-provenance

Summary: The owner approved the precise wording proposed in the main-integration DCR handoff: direct storage formation creates a singleton, while formation over a parent view preserves every parent origin and appends the child's relative range. The earlier unqualified formation sentence was broader than [OWN-5] and the implemented child-view path, which must preserve both possible origins when a returned view can refer to either input. This corrects the record without changing the specification, compiler or conformance expectations; the separate ordinary-host tree proposal retains the same correction.

## 2026-09-13 Admit proved compute range loans

Nodes: language/ownership, language/ownership/no-reborrow, language/parallelism/loop-permission, compiler

Summary: The owner approved the range-loan revision after the conversation explained the three amendments, the v0.54-to-v0.55 specification changes, and DCR-1's omitted no-reborrow commitment. Ownership gains proved half-open extents and captured endpoints; no-reborrow explicitly admits shared and exclusive subrange children with parent suspension and restoration while preserving the existing holder and result-origin boundaries; counted-loop permission gains the finite adjacent-range family with runtime stride and base while retaining its accumulator and element-map conditions. The compiler records mandatory flow obligations, finite checked-value decomposition, and formal-view origin anchors. These choices let runtime-width rows and uneven recursive subdivisions use contiguous storage and ordinary helpers without runtime overlap tests or a second alias solver; the mechanism, alternatives, correctness evidence, and measured limits are in [the range-loan investigation](../research/investigations/range-loans/DESIGN.md). The three accepted amendment files are removed. This records the owner's design ruling, not approval to merge a revision into main.

## 2026-09-13 Recover the specification's own decisions into the language tree

Nodes: language, language/grammar, language/generics, language/dispatch, language/gated-family, language/data-model, language/data-model/kernel-minimality, language/ownership, language/ownership/linearity, language/ownership/region-elision, language/ownership/multi-target-commit, language/ownership/affine-replacement, language/ownership/no-reborrow, language/effects, language/checks-and-proofs, language/checks-and-proofs/automatic-facts, language/surface-form, language/surface-form/canonical-style, language/surface-form/match-form, language/surface-form/multi-result-list, language/parallelism/loop-permission, language/parallelism/staged-permission, language/system-interface, language/system-interface/host-string-lease, language/system-interface/qualification-guarantees, language/system-interface/completion-policy, language/system-interface/outcome-typing, language/system-interface/single-attempt-transfer, language/system-interface/handle-factory, language/system-interface/opaque-scalar-types, compiler

Summary: Six audits read every rule of the specification against the tree, the reverse of the module audits: 92 rules were already recorded, 52 have one viable way and record nothing, and 43 embodied a choice with no node. The owner ruled on each. Recorded from recovered reasons: the closed compilation unit, the parsing paradigm, monomorphization-only generics with the syntactic polymorphic-recursion rule, no function values or dynamic dispatch, the one gated family with its ledger, Bool as a prelude enum and the fixed primitive set, the Box cell, kernel minimality, no writer-registered finalizers, no global mutable state, scope-relative linearity with dispose, region elision, the multi-target set commit, the ambient heap against the visible arena, the 4096 ceilings, the two automatic facts, the literal suffix, the canonical style bytes, no wildcard arms, the multi-result list, the counted-loop and staged permissions, and the eight system-interface decisions on struct-of-parts resources, the host-string lease, guarantee-gated qualification, the completion-policy vocabulary, per-operation outcome types with inline error detail, single-attempt transfers, the handle factory, and opaque scalar types. The owner supplied the reasons the record lacked: everything in the specification is the specification; no globals because a function that reached one could not be pure and parallel permission would collapse, a global passed as a parameter is an ordinary root object, and with no shared-memory threads there is nothing a lock would guard; the 4096 ceilings are arbitrary but the specification must name a number; the literal suffix and the LL(2) grammar follow the language's aim of being explicit, simple, and fast to compile. Errors as values rather than exceptions or effect handlers is recorded as a decision the audit had called forced. Four drifts are repaired: the compiler root now says only the order across distinct nodes is outside the language, no-reborrow names the candidate-position child the migration had dropped, the swap rejection moves to the commit node with its mechanism corrected, and the S10 family fact, whose reason lived only in this log, has its node. Left open in docs/todo.md at the owner's request: the unique-parameter container refusal, the view-valued join, the automatic-fact menu, and the two-premise cutoff. Left undecided for now: the contiguous-view premise and the four measure terms, the latter pending the container redesign. The diagnostic attribution patterns are implementation and record nothing.

## 2026-09-13 Merge main's asymmetric-core window rule and IOCP wake repair

Nodes: compiler/parallel-lowering/parallel-runtime, compiler/completion-runtime

Summary: `main` merged the asymmetric-core rule for the idle window, the IOCP wake repair with the io_uring reference repairs, and the io-model handover after this branch's last merge; the compiler README stays retired and its new paragraph is carried here. parallel-runtime's idle-window decision now withholds the window on a machine whose CPUs are not of one performance level, exactly as on an oversubscribed pool, with the owner's own Apple M1 Pro reading as the ground. completion-runtime gains the Windows wake decision: one packet per previously unnotified waiter and a newcomer parked until the notified cohort drains, in place of a count-sized wake that let a newer park take an older sleeper's packet. The io_uring reference repairs, the concurrency catalog, and the handover are research records and decide nothing here.

## 2026-09-13 Give the rules-not-shapes decision its test

Nodes: compiler

Summary: The owner asked what the compiler root's second decision prevents and whether a future agent could recognize the case. The case is real: on 2026-07-11 the proof tier's first elision mechanism was a recognizer for the base64 loop's 3:4 capacity relation and induction, correct on all 27 sites and replaced the same day by obligations derived from the body. The decision now states the test an agent can apply instead of a prohibition: a mechanism's domain is defined by a rule, never by a program; every acceptance or discharge names its rule and, on failure, the first missing fact or failed premise; a mechanism that can only answer matched or not matched is a recognizer whatever it matches; and lowering may select a faster form by shape as long as every shape has a correct lowering and acceptance is untouched. The recognizer is recorded as a rejected alternative for future comparison, and the candidate-era clause about conformance cases, staging plans, and profiles is dropped.

## 2026-09-13 Record the audits' rulings and amend the specification to v0.54

Nodes: compiler, compiler/completion-runtime, compiler/target-qualification, compiler/parallel-lowering, compiler/parallel-lowering/two-worlds, compiler/parallel-lowering/parallel-runtime, compiler/resource-exhaustion-floor, language/data-model, language/parallelism/permission-judgment, language/system-interface

Summary: The eleven module audits, run in a temporary recall workspace since deleted, listed every choice the code embodies without a node, and the owner ruled on each; the rulings are this entry and the tree. Two new compiler nodes: completion-runtime, with the record-in-frame contract, the startup-fallback against post-acceptance fail-stop asymmetry, the 160-byte record, demand-driven helpers, the `fstat` open verdict, the hard link requirement, `TCP_NODELAY` on every socket, the measured tuning constants, and the provisional two-slot staged loop pipeline; and target-qualification, with the hand-checked version tripwire. The compiler root records that the linked runtime is hand-reviewed C outside the safe-Rust guarantee. parallel-lowering gains the permission-ledger notice policy; two-worlds the lane-before-frame order; parallel-runtime the newest-first join order and the one-gibibyte lane stack; resource-exhaustion-floor the stack ledger's post-codegen measurement and the descriptor floor. data-model drops the copy-struct tier its array-of-structs reason cited, which neither the specification nor the compiler has, and records the region axis of nominal identity. permission-judgment admits a scrutinee call as a window member, and the specification is amended to v0.54 to say so in [PAR-1] and to name the whole [SYS-8] family in [ENT-3.S10], which the compiler already derived; the outgoing v0.53 bytes are archived. system-interface records the owner's ruling that a resource's state is carried by its type at the API boundary and that no result-state origin is derived from callee bodies, which the current `result_state_origin.rs` contradicts and `docs/todo.md` now tracks. Selection ground for the amendment: [PAR-1] follows the owner's performance-first rule, since narrowing the compiler would lose a real overlap; [ENT-3.S10] follows [SYS-8]'s own text, which already treats the eight operations as one family.

## 2026-09-12 Merge main's compute-runtime work and delete the inventory switches

Nodes: compiler, compiler/parallel-lowering, compiler/parallel-lowering/two-worlds, compiler/parallel-lowering/parallel-runtime

Summary: `main` merged the compute scoreboard, the recursion budget family, the wait-path and split-grain work, the idle window, and the compute regression check after this branch started, and the merge keeps the compiler README retired, so its new paragraphs are carried here. two-worlds replaces the `N`-layer recursive frontier with the budget-carrying clone family and the runtime-derived budget that is its default, `--par-recursive-frontier auto|N|off` being the one control over that starting value, keeps the refusal decision on its own, and records the `N`-layer frontier as rejected. parallel-lowering drops the frontier from its off-by-default decision and records the rejected alignment flags. parallel-runtime gains the idle window in time with the 1,024-round bound as its resolution, the split grain of 150,000 with the cap of 16, and the rejected wake-path change for the hosted runner class's cadence loss. The compiler root records two rejected alternatives from the owner's rulings of this day: hardening and re-verification inside this research compiler, and superseded system-inventory states kept behind compile-time switches, which the same change deletes from the resolver. The main-side entries are recovered from `mcts_mem/whitefoot/parallelism.md`.

## 2026-09-12 Retire the derivation ledger

Nodes: language

Summary: The specification is amended to v0.53: [META-6], which required a rule-to-ground index at `spec/derivation/derivation-ledger.md`, is removed and the outgoing v0.52 bytes are archived. The ledger and its v0.2 predecessor are deleted, and the Featherweight-Rust reconciliation memo that shared their directory moves to `research/notes`. The `whitefoot-spec` gate keeps its identity, unique-rule-id, and cross-reference checks and drops the index coverage checks; the META-6 conformance manifest row goes with the rule. Guidance that pointed at the index now points at the design trees, and the language root records the ruling. Selection ground: the owner ruled that the specification and the design tree are the two records and must be consistent with each other, so a third record that nothing consumes only drifts.

## 2026-09-12 Review the system-interface subtree with the owner

Nodes: language/system-interface, language/system-interface/declaration-home, language/system-interface/directory-enumeration, language/system-interface/program-entry-form, language/checks-and-proofs/requires-entry-contract

Summary: The system-interface root's ownership decision is strengthened at the owner's request: every system object is an ordinary owned object to the language, no language mechanism is invented to express system state, and a system object that lacks a capability is redesigned as a better ownership relation, such as a factory that hands out owned resources, never patched with interior mutability or a new feature, because agents have repeatedly tried to repair an interface's shape with language capabilities and a mechanism added for one interface becomes a permanent hole in the ownership model; its four rejected alternatives stay. The effect-row decision is dropped as effects already owns it, and the io_uring rejection is dropped as a runtime measurement that is not a language decision. program-entry-form's decision merges with the entry decision that requires-entry-contract carried into one decision here, the one uncontracted uncallable `command fn main`, and program-entry-form is deleted with its restating rejection; requires-entry-contract loses that decision and its wrapper rejection. declaration-home's decision line is shortened while its three rejected alternatives keep their own reasons. directory-enumeration loses the rejected item that restated its first decision. This completes the language tree review.

## 2026-09-12 Review the surface-form subtree with the owner

Nodes: language/surface-form, language/surface-form/binding-annotation, language/surface-form/borrow-lexicon, language/surface-form/construction-form, language/surface-form/iteration-forms, language/surface-form/match-form, language/surface-form/operation-spelling, language/surface-form/result-propagation

Summary: The surface-form root drops its two evidence-policy decisions, that a writer model's habits and internal corpus counts are not grounds, since the language root's merits-not-cost decision now states them, and absorbs the single decisions of binding-annotation, body binders derive their mode and type while signature positions stay written, and iteration-forms, the two loop forms; both nodes are deleted. Every other decision in the subtree was confirmed. Rejected lists that only restated their decision's refused alternative and reason are dropped from borrow-lexicon, match-form, and result-propagation, and from operation-spelling except the four-token lookahead alternative, which stands on its own; construction-form's rejected item loses a trailing observation about a limit of the form, which is not a reason.

## 2026-09-12 Review the parallelism subtree and pattern-doctrine with the owner

Nodes: language, language/parallelism, language/parallelism/loop-permission, language/parallelism/permission-judgment, language/pattern-doctrine

Summary: parallelism keeps permission-from-proofs with a reason that no longer leans on optimizer facts, keeps the separation of permission from actualization, drops the no-scheduling-edge decision as a restatement of the root's erasure rule, and drops the decision that automatic discovery of parallelism is not a direction, which the owner ruled out of date, together with its duplicate rejection. loop-permission's one language-level sentence, that a counted loop is a permission site in its own right, moves into parallelism; its remaining reasons were about how the specification text reads, so the node is deleted. permission-judgment is unchanged. pattern-doctrine keeps the closed catalog, the accessible-alternative rule, and the performance-first revision rule; its writer-trial decision folds into the language root's merits-not-cost decision, and its rejected alternative, a duplicate of the first decision's refused alternative, is dropped.

## 2026-09-12 Review the law decision and the ownership subtree with the owner

Nodes: language/contracts, language/ownership, language/ownership/affine-replacement, language/ownership/copy-classification, language/ownership/no-reborrow, language/ownership/no-reborrow/control-header-temporary-loans, language/ownership/slice-result-provenance

Summary: The contracts law decision now says what it meant: a conformance that carries laws must discharge every law before the source is accepted, and a law is used only where a specification rule names it, such as the permission for a parallel reduction, because a law proved anywhere else would be a second proof path outside the checker. The ownership subtree was confirmed as real, measured decisions throughout; affine-replacement's slice-and-arena decision loses its clause about a future slice-rebinding design, and control-header-temporary-loans, one decision with one rejected alternative, folds into no-reborrow and is deleted. The shared reason between no-reborrow's call-result provenance and slice-result-provenance stays in both, since they govern different constructs.

## 2026-09-12 Review contracts, data-model, effects, and name-resolution with the owner

Nodes: language/contracts, language/data-model, language/data-model/container-representation, language/data-model/tag-only-equality, language/effects, language/name-resolution

Summary: contracts loses the effect-subtyping rejection, whose reason restated the decision; its law decision is still under discussion. data-model keeps the struct-of-arrays default, restates stable identity so that only the append-only contract is claimed to exist, generalizes the relocation rule to any operation that moves owners between slots instead of naming five operations the specification does not have, drops the corpus-as-evidence decision the root now states, and absorbs the two data-model decisions of container-representation, the array states and the independence of signature modes from representation; container-representation is deleted, its aggregate-representation decision being implementation and its library-representation decision a plan for something that does not exist. tag-only-equality loses its optimizer-fact clause. effects gives the exactness decision a reason that does not lean on optimizer facts and gains the decision that `pure` promises nothing about termination, which the specification states and the tree lacked. name-resolution is unchanged.

## 2026-09-12 Review the checks-and-proofs children with the owner

Nodes: language/checks-and-proofs/certificate-fold, language/checks-and-proofs/obligation-discharge, language/checks-and-proofs/obligation-discharge/goal-decomposition, language/checks-and-proofs/obligation-discharge/loop-fact-retention, language/checks-and-proofs/obligation-discharge/writer-trap-surface, language/checks-and-proofs/requires-entry-contract, language/checks-and-proofs/requires-entry-contract/requirement-enforcement

Summary: certificate-fold keeps its four decisions and loses two rejected alternatives, a compiler-internal dead end and a duplicate of the unsigned-multiplicity decision. obligation-discharge loses the compile-time-rejection decision and the assume-without-check rejection, both restatements of the roots, and absorbs writer-trap-surface's two decisions, the typed-outcome rule against impossible-case branches and the host-resource boundary; writer-trap-surface is deleted with its four claim-era rejected alternatives, which the language root's no-trap rule already covers. goal-decomposition and loop-fact-retention are unchanged. requires-entry-contract's contradictory-requirements decision gets the owner's reason: such an instance is harmless dead code, and rejecting it would require the checker to detect every contradiction, which it cannot promise, whereas allowing it keeps the checker simple. It absorbs requirement-enforcement: call-site proof with no callee prologue merges into the call-site clause decision, the uncontracted entry becomes its own decision, the future-foreign-boundary decision is dropped as design for something that does not exist, and both rejected alternatives move over; requirement-enforcement is deleted. The base64 recognizer rejection goes, covered by the compiler root's rule-not-shape decision.

## 2026-09-12 Review the language root and checks-and-proofs with the owner

Nodes: language, language/checks-and-proofs

Summary: The language root keeps its four decisions. The one-behavior decision is restated in general terms at the owner's request: an accepted program has one observable behavior fixed by the language, and debug against release is only the example; the migration-cost decision widens, also at the owner's request, into the rule that a language choice is made on its merits, never on migration cost, on how often the current corpus shows something, or on the effort a change would take, since the corpus was written to exercise the compiler and not to represent real programs. In checks-and-proofs the no-SMT decision moves to the first line as the most important one; the fact-source decision keeps its list and its refused alternative and drops the reason the root already gives; the runtime-fallback decision is removed as a restatement of the root; and the second rejected alternative is reworded plainly.

## 2026-09-12 Review the remaining compiler leaves with the owner

Nodes: compiler/resource-exhaustion-floor, compiler/tag-only-lowering, compiler/wide-probe-lowering

Summary: The owner confirmed all three leaves as real decisions with their evidence: the exhaustion abort record and the stack-probing choice, the one-bit and 32-bit tag lowering with its measured 34 percent penalty, and the wide-probe fast path with its preregistered vectorizer control. The exhaustion decision is reworded for length and no longer says trusted computing base; its content is unchanged. This completes the compiler tree review: 8 nodes and 23 decisions remain of the 10 nodes and 35 decisions the migration produced.

## 2026-09-12 Review the parallel-lowering subtree with the owner

Nodes: compiler/parallel-lowering, compiler/parallel-lowering/two-worlds, compiler/parallel-lowering/parallel-runtime, compiler/parallel-lowering/lane-stack

Summary: The owner ruled that the default-off decision for compute actualization does not belong in the tree: `--par` is an implementation choice that does not affect a program's correctness, and parallel lowering may become the default later, so the decision is removed. The Windows and startup decision is shortened to its content, fail loudly on a broken runtime or configuration while fewer workers than asked is not a broken configuration. In two-worlds the clone-set decision no longer repeats the root's rule-not-shape reason and states its own, that only functions able to reach a hand-out differ between the worlds. In parallel-runtime the I/O-join decision merges into the current-stack runtime decision it belonged to, and lane-stack's one decision and its rejected alternative move in as well, so lane-stack is deleted. Everything else in the subtree was confirmed as a real, measured decision.

## 2026-09-12 Review cleanup-traversal and derived-totality with the owner

Nodes: compiler/cleanup-traversal, compiler/derived-totality

Summary: cleanup-traversal keeps the owner's ruling on cyclic release graphs and its two rejected alternatives; its second decision, one generated release loop per buffer or run, described the code rather than deciding anything and is removed. derived-totality is deleted whole: its first decision was the optimizer-facts rule the owner has withdrawn, its second designed a totality fact that does not exist, and the one durable fact behind it, that `pure` is not termination so the compiler must never promise `willreturn`, is pinned by the emitted-attribute test and belongs to the language, to be checked under effects in the language pass. The roadmap's link to the deleted node is dropped.

## 2026-09-12 Review the compiler root with the owner

Nodes: compiler, language

Summary: The owner and the agent went through the compiler root decision by decision. Removed: the two optimizer-fact decisions, because the owner's intent was never a facts-on and facts-off pair of builds but the absence of any behavior-changing build mode, and what the compiler hands LLVM, such as aliasing attributes or inlining, is an implementation detail the language never sees and needs no rule; the checker-as-trusted-computing-base decision, a tautology whose only content, fix the compiler rather than the conformance verdict, is already a rule in the agent instructions; the serialization-and-replay and later-hardening decisions, which only negated an architecture nobody proposes and are now one rejected alternative under the research-instrument decision; the Python reference-model rejection, historical; and the ripgrep umbrella target, a project direction that now lives in the research experiments index. Merged: the one-crate decision became the research-instrument decision and absorbed simple implementations and safe Rust, whose reason the agent supplied; the conformance-is-evidence and staging-is-not-a-profile decisions became one rule-not-shape decision; the deterministic rejection decision absorbed the no-timeout, no-budget, no-hash-order rule. The language root's optimizer-facts decision became the one-source-one-program decision in the owner's words, to be re-read in the language pass. The agent instructions' compiler-rules section now points at this tree, and its two repository rules moved to the hygiene section, because the owner ruled that implementation rules belong to the tree that is checked, not to the instructions.

## 2026-09-11 Apply the pull-request check findings to the compiler tree

Nodes: compiler, compiler/cleanup-traversal, compiler/tag-only-lowering, compiler/resource-exhaustion-floor, compiler/parallel-lowering, compiler/parallel-lowering/lane-stack, compiler/parallel-lowering/parallel-runtime

Summary: The procedure's pull-request checks ran over the whole compiler tree against the code. One real drift, for the owner to confirm: cleanup-traversal had been migrated from a memory record describing an explicit worklist decided by strongly connected components, but the emitter dropped that worklist and the cycle refusal it worked around under the owner's ruling of 2026-09-04, before this branch started, and now emits one release action per node type that calls itself where the release graph closes, with the stack ledger reporting the self-call as a cycle row; the node is rewritten from the emitter's recorded ruling, the worklist and the cycle refusal move to its rejected list with the ruling's reasons, and the buffer decision now states the one generated release loop the code has. Wording repairs by the agent, meaning unchanged: the root's partition sentence no longer says semantic slicing; tag-only-lowering says what the word-width penalty did to the vectorizer; parallel-runtime defines the coarse-grain ceiling and the skew shape where it first uses them; parallel-lowering's startup decision names the parallel lowering and its sequential clone instead of the world and the clone; lane-stack states the entry-stack fact it relied on; and resource-exhaustion-floor now says that its abort covers the stack and the heap while an unavailable compute worker is a refused offer handled by the ordinary-call fallback. Every other compiler decision was found implemented, with the file and function cited in the review record kept outside the repository.

## 2026-09-11 Apply the pull-request check findings to the language tree

Nodes: language, language/checks-and-proofs/certificate-fold, language/checks-and-proofs/obligation-discharge, language/checks-and-proofs/obligation-discharge/goal-decomposition, language/checks-and-proofs/obligation-discharge/loop-fact-retention, language/checks-and-proofs/obligation-discharge/writer-trap-surface, language/checks-and-proofs/requires-entry-contract, language/contracts, language/ownership/no-reborrow, language/system-interface, language/system-interface/directory-enumeration, language/data-model/container-representation, language/pattern-doctrine

Summary: The procedure's pull-request checks ran over the whole language tree against the specification: the decision test, the consistency scan, and the unsupported-node check. Applied by the agent, each a wording or leanness repair whose meaning comes from the source record or the specification: the flaw list in the system-interface root was paired with its alternatives in the wrong order and is reordered; terms that needed the old record to be understood are spelled out, namely an operand's known value in certificate-fold, the DEFLATE decoder's 5 of 29 proved sites in loop-fact-retention, the two guard shapes in goal-decomposition, owned-value threading in no-reborrow, the trap-everything compilation mode in obligation-discharge, the writer trial in pattern-doctrine, and the deferred library representation authority in container-representation; the requires-and-ensures block and the trait-like contract are told apart in the two nodes that both used the word contract; the unfiltered self and parent entries in directory-enumeration now carry the specification's own reason; and two restatements of rules the root already states are removed, the trap principle repeated in writer-trap-surface and the single-authority rule repeated in obligation-discharge, with the refused claim forms kept under writer-trap-surface with their own reasons. Left to the owner, unchanged: the struct-of-arrays default in data-model is supported by the patterns catalog and not by the specification; data-model's recyclable stable identity reads as realized while the specification keeps slot-recycling collections blocked; data-model's relocation operations, rehash, compaction, drain repair, shifts, and encoded-string removal, appear nowhere in the specification; and pattern-doctrine as a whole and surface-form's two evidence-policy decisions are grounded in the constitution rather than in specification text, so the owner decides whether they belong in this tree.

## 2026-09-11 Bring the compiler tree up to the current-stack runtime and the grain controls

Nodes: compiler/parallel-lowering, compiler/parallel-lowering/two-worlds, compiler/parallel-lowering/parallel-runtime

Summary: `main` merged four runtime changes after this branch started: compute tasks moved to persistent native threads and ordinary stacks, the park-on-miss scheduler and its schedule enumerator were retired, and three opt-in `--par` grain controls landed with a provisional scalar-leaf default of 16. Their records were new entries in `mcts_mem/whitefoot/parallelism.md`, `parallelism/two-worlds.md`, and `system-interface.md` and new paragraphs in the compiler README that this branch retires; they become six decisions and one rejected alternative here. One reason is assembled by the agent rather than transcribed and needs the owner's confirmation: the current-stack runtime's reason joins the 2026-09-06 park-cost measurement with the owner's runtime-only split direction. The startup-fallback reason in `compiler/parallel-lowering` is transcribed from the emitter's recorded rationale. The connection-concurrency gap and the inert `WF_STACKS` setting go to `docs/todo.md`, the new flags to the root README, and the scalar-leaf remeasurement protocol to the proof-derived-parallelism investigation. The Windows worker-count qualification entries are measurements owned by `research/investigations/io-model/RESULTS.md` and add no decision.

## 2026-09-11 Migrate the remaining memory subtrees and retire the compiler README

Nodes: language, language/checks-and-proofs, language/checks-and-proofs/certificate-fold, language/checks-and-proofs/obligation-discharge, language/checks-and-proofs/obligation-discharge/goal-decomposition, language/checks-and-proofs/obligation-discharge/loop-fact-retention, language/checks-and-proofs/obligation-discharge/writer-trap-surface, language/checks-and-proofs/requires-entry-contract, language/checks-and-proofs/requires-entry-contract/requirement-enforcement, language/contracts, language/data-model, language/data-model/container-representation, language/data-model/tag-only-equality, language/effects, language/name-resolution, language/ownership, language/ownership/affine-replacement, language/ownership/copy-classification, language/ownership/no-reborrow, language/ownership/no-reborrow/control-header-temporary-loans, language/ownership/slice-result-provenance, language/parallelism, language/parallelism/loop-permission, language/parallelism/permission-judgment, language/pattern-doctrine, language/surface-form, language/surface-form/binding-annotation, language/surface-form/borrow-lexicon, language/surface-form/construction-form, language/surface-form/iteration-forms, language/surface-form/match-form, language/surface-form/operation-spelling, language/surface-form/result-propagation, language/system-interface, language/system-interface/declaration-home, language/system-interface/directory-enumeration, language/system-interface/program-entry-form, compiler, compiler/cleanup-traversal, compiler/derived-totality, compiler/parallel-lowering, compiler/parallel-lowering/lane-stack, compiler/parallel-lowering/parallel-runtime, compiler/parallel-lowering/two-worlds, compiler/resource-exhaustion-floor, compiler/tag-only-lowering, compiler/wide-probe-lowering
Summary: The rest of `mcts_mem/` moved into the two trees under the plain-language rule, with reasons taken from each record's replacement entries and recorded rationale and no restatement of specification semantics. Language: surface-form with seven children, ownership with four children and one grandchild, data-model with two children, system-interface with three children, parallelism with two children, effects, name-resolution, contracts, and pattern-doctrine. Compiler: cleanup-traversal, resource-exhaustion-floor, wide-probe-lowering, tag-only-lowering, derived-totality, and parallel-lowering with two-worlds, parallel-runtime, and lane-stack, plus two root decisions taken from the retired compiler README and the owner's project rulings: unsupported source is reported as unsupported and never as invalid, and ripgrep with a fair two-times objective is the umbrella target with performance first. Folded by normalize-upward: the spelling rule into the surface-form root and operand consumption into result propagation. Not carried: the development-workflow subtree, whose content is process and whose owner is CLAUDE.md; rejected alternatives about the retired claim and trap surface under permission-judgment, since the surface they argued about no longer exists; and dated measurements, whose owners are the results records. Reasons for container-representation are transcribed from dense owner corrections and should be read closely. `compiler/README.md` is retired: its run instructions are in the root README, its known defects in `docs/todo.md`, its architecture decisions in `design/compiler`, and its implemented-surface inventory dropped in favor of the conformance report; every live reference was repointed. `mcts_mem/` stays in place, frozen, until the owner deletes it.

## 2026-09-11 Split into a language tree and a compiler tree

Nodes: language, compiler, language/checks-and-proofs, language/checks-and-proofs/obligation-discharge, language/checks-and-proofs/obligation-discharge/goal-decomposition, language/checks-and-proofs/obligation-discharge/loop-fact-retention, language/checks-and-proofs/obligation-discharge/writer-trap-surface, language/checks-and-proofs/certificate-fold, language/checks-and-proofs/requires-entry-contract, language/checks-and-proofs/requires-entry-contract/requirement-enforcement
Summary: The owner separated language decisions from compiler decisions: a language decision is checked against the specification, a compiler decision against the code, so they are two trees. The pilot subtree moved under `language`, and every language decision that restated a rule's semantics was cut to the decision itself, since the specification owns the semantics and a second copy has no rule keeping it current. The rule that the checker is part of the trusted computing base moved from obligation-discharge to the compiler root, and the behavior half of the optimizer-facts rule sits at the compiler root with the acceptance half at the language root, each naming the other. The compiler root was seeded from the toolchain and fact-channels memory nodes with reasons taken from their replacement records: one mutable safe-Rust crate, in-memory checked state as the sole lowering authority, hardening deferred, conformance as evidence not authority, no profile-gated acceptance, deterministic rule-citing rejection without a portable first-error order, and fact families admitted only after facts-off attribution and hostile tests; the Python reference-model gate is its first rejected alternative. The guidance files no longer direct decisions into `mcts_mem/`, which stays frozen until its content is moved. The derivation ledger is not yet deleted: the active specification's META-6 requires it and the `whitefoot-spec` gate reads it, so its retirement is a specification amendment the owner has not yet approved.

## 2026-09-11 Apply the no-maintainer rule to the rest of the skill

Nodes: tree, tree/checks-and-proofs, tree/checks-and-proofs/obligation-discharge, tree/checks-and-proofs/obligation-discharge/goal-decomposition, tree/checks-and-proofs/obligation-discharge/loop-fact-retention, tree/checks-and-proofs/obligation-discharge/writer-trap-surface, tree/checks-and-proofs/certificate-fold, tree/checks-and-proofs/requires-entry-contract, tree/checks-and-proofs/requires-entry-contract/requirement-enforcement
Summary: The owner's rule: anything with no rule that maintains it will rot and should not exist. Applied to everything the agent had added. Node title lines duplicated the file name and are gone; a node is now its decision lines and its rejected lines. The `; lapses when` clause on rejected lines had nothing checking it and is gone. The add/change/remove prefixes on `Nodes:` lines were derivable from git and are gone. `design/README.md` restated the tree's state and carried a plan; it is gone and the root README names the directory. The templates were a second copy of the format the lint enforces; gone. The check prompts moved into the procedure so there is one file. Three descriptions of what the lint checks collapsed to the lint's own messages. The lint is now a `make check` and `make static` stage, since a gate target outside the gate has no maintainer. The bootstrapping section was a one-time procedure and is gone. The root node no longer restates the constitution's principles; the four concrete decisions the constitution carried (no runtime trap as a language feature, no bypass of required proof, no exponential checking work, migration cost not a ground before real users) now live here with their reasons, and the constitution keeps purpose, objectives, and priorities only. No other decision content changed.

## 2026-09-11 Remove the Scope field

Nodes: tree, tree/checks-and-proofs, tree/checks-and-proofs/obligation-discharge, tree/checks-and-proofs/obligation-discharge/goal-decomposition, tree/checks-and-proofs/obligation-discharge/loop-fact-retention, tree/checks-and-proofs/obligation-discharge/writer-trap-surface, tree/checks-and-proofs/certificate-fold, tree/checks-and-proofs/requires-entry-contract, tree/checks-and-proofs/requires-entry-contract/requirement-enforcement
Summary: The owner removed `Scope:` under a general rule: a field with no rule that maintains it will rot and should not exist. Scope restated what the node's title and position already imply and nothing updated it. The line was deleted from every node, the lint no longer requires or orders it, and the procedure and template no longer mention it. No decision content changed.

## 2026-09-11 Write decisions for a reader who has not seen the record

Nodes: tree/checks-and-proofs/requires-entry-contract
Summary: The owner could not read the contract-block decision: its reason was compressed from the memory record's terms of art (pseudo-runtime, erased status, unnamed result convention, alpha-expanded, symbolic whole-result datum, narrow integer relation carrier). All five decisions and both rejected lines of the node were rewritten in plain words with no change in content. The owner made this a standing rule: a decision is written for a reader who has not seen the record it came from, and a reader who must open the source to understand the reason has found a defect in the node. The rule was added to the procedure's node-format section, to the bootstrapping step, and to design-gate check G1. The remaining subtrees are to be migrated under this rule and the other pilot nodes swept for the same defect.

## 2026-09-11 Node layout: scope first, blank lines between fields, reasoned rejections

Nodes: tree, tree/checks-and-proofs, tree/checks-and-proofs/obligation-discharge, tree/checks-and-proofs/obligation-discharge/goal-decomposition, tree/checks-and-proofs/obligation-discharge/loop-fact-retention, tree/checks-and-proofs/obligation-discharge/writer-trap-surface, tree/checks-and-proofs/certificate-fold, tree/checks-and-proofs/requires-entry-contract, tree/checks-and-proofs/requires-entry-contract/requirement-enforcement
Summary: Format only; no decision content changed. The owner asked for three things after reading the rendered tree: fields separated by blank lines so each renders as its own paragraph; `Scope:` placed directly under the title because it says what the node governs and the reviewer needs it before the decisions; and every `Rejected:` line carrying its reason behind the same `because` marker a decision uses, since a refusal without a reason is not a record. The template, procedure, check prompt G1, and the lint were updated together and every node was converted mechanically.

## 2026-09-11 Name what the acceptance half of the optimizer-facts rule constrains

Nodes: tree
Summary: The owner found the acceptance half of the optional-optimizer-facts decision unclear about whom it constrains, while the behavior half was clear and testable. The line now names its subjects and its testable form: the compiler accepts the same programs with the same verdicts with facts on or off, so the checker's fact sources are closed to optimizer output and no language rule makes acceptance depend on whether an optional fact is derivable. Its reasons are that acceptance would otherwise depend on an optimizer's version, target, or pass order, and that a program accepted only with facts on would have no facts-off reference for the behavior rule. The two existing instances stay out of the root by normalize-upward and belong to their subtrees when migrated: a par whose independence is not proved lowers sequentially rather than rejecting (parallelism), and a declared law is checked for acceptance whether or not any optimizer consumes it (fact-channels).

## 2026-09-11 State the real reasons for optional optimizer facts

Nodes: tree
Summary: The owner questioned the root decision that optional optimizer facts never change acceptance or semantics; its migrated reason restated the rule instead of justifying it. The recorded rationale was recovered from the 2026-07 bootstrap plan, where a facts-off fixpoint was frozen as the oracle for the facts-on compiler, and from the fact-channels and parallelism nodes. The decision is now two lines with the four actual reasons: acceptance must not depend on an optimizer's version, target, or pass order; an emitted attribute is trusted by the backend without re-checking, so only a correct facts-off reference can expose a wrong one; each fact family's gain is attributed against that reference; and a behavioral difference between facts-on and facts-off would reintroduce the debug-versus-release split. The owner confirmed the decision stays. The near-duplicate sentence in the parallelism memory node is to be dropped when that subtree migrates, per normalize-upward.

## 2026-09-11 Migrate the root and the checks-and-proofs subtree

Nodes: tree, tree/checks-and-proofs, tree/checks-and-proofs/obligation-discharge, tree/checks-and-proofs/obligation-discharge/goal-decomposition, tree/checks-and-proofs/obligation-discharge/loop-fact-retention, tree/checks-and-proofs/obligation-discharge/writer-trap-surface, tree/checks-and-proofs/certificate-fold, tree/checks-and-proofs/requires-entry-contract, tree/checks-and-proofs/requires-entry-contract/requirement-enforcement
Summary: Pilot migration from `mcts_mem/whitefoot.md` and `mcts_mem/whitefoot/checks-and-proofs/` at commit 3016842. Live summary bullets became decisions; `.alt` nodes and `replaced` moves became `Rejected:` lines with their recorded reasons; dated facts, measurements, and pitfalls were dropped, since their owners are the results records and `compiler/README.md`. One dated statement was carried as a decision because no live bullet stated it: an integer-typed named const is an affine atom. One dated statement was not carried because the active PRF-1 redundancy rule contradicts it: the 2026-07-11 principle that an unused explicit check is never a hard failure; it appears as a rejected alternative instead. Where a live bullet carried no recorded reason, the reason was taken from the nearest recorded rationale and should be confirmed. The pilot exists to calibrate the leanness filters before the remaining twelve subtrees are migrated. This entry transcribes; it decides nothing new. The owner reviews it as a tree diff.
