# Verification

How Whitefoot itself is checked: local heavy commands, the tests and what each owns, time budgets, the hosted gate and when it runs, and the paired performance comparison.

### decision heavy-commands-share-one-host-lock
Local heavy verification runs under one host-wide lock across worktrees, with every available processor unless the caller names fewer, visible phase accounting and a command deadline.
- replaced: Each agent's heavy commands spending the whole host independently was on main; the owner changed it, because overlapping optimized builds and suites made an ordinary build take minutes with no test progress (data: `research/investigations/test-economy/build-and-test.md`).
- replaced: A fixed pool of two processes for local verification was on main; the owner changed it, because the host-wide lock already excludes the commands the pool kept room for, so it only left half of a four-core host idle (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: an agent proposed setting the pool from the host's online processor count; the owner rejected it, because Cargo's and the test harness's defaults already use every processor available to the process and honor a container's quota, which that count ignores.

### decision test-programs-stop-after-sixty-seconds
Every program a test compiled runs as its own process group with both outputs drained and is stopped after 60 s; the conformance adapter reports such a stop as a stopped case, never as a verdict.
- rejected: an agent proposed the command deadline alone for a program that never finishes; the owner rejected it, because it stops the whole command only after 30 minutes, before the stuck suite's summary is written (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: an agent proposed the test harness's report of a long test; the owner rejected it, because stable libtest only reports a test running past 60 s and never stops it.

### decision a-timing-run-is-judged-less-the-host-delay
On Linux a test whose program reports its own lateness judges it less the time the host held up its threads and timed input; a run so excused does not count, and 250 ms or more is never excused.
- rejected: an agent proposed raising the limit past 100 ms; the architect rejected it for the owner, because every machine would pass smaller real faults, such as 88 to 90 ms (data: `research/investigations/timing-test-flakes/README.md`).
- rejected: an agent proposed running the timing tests alone on the build machine; the architect rejected it for the owner, because each batch takes about 70 s longer and a failure still shows no cause.
- rejected: an agent proposed tolerating a few late runs in each case; the architect rejected it for the owner, because it hides a real fault that shows only now and then, on any machine.

### decision tests-reuse-immutable-build-products
Tests reuse immutable native objects and dependency-tracked example executables, rerun every assertion, and keep distinct compiler modes and macro-interposed builds apart.
- replaced: Rebuilding every support unit for each case was on main; the owner changed it, because repeated compilation of identical support code checks no new behavior.
- rejected: an agent proposed caching test verdicts, shared between the unit tests and the native conformance adapter; the owner rejected it, because the adapter must still reach each verdict through its own ordinary compilation path.

### decision verification-builds-the-gate-profile
Compiler-backed verification uses the optimized `gate` Cargo profile with debug assertions and overflow checks kept; dev builds of the compiler are only for debugging its Rust code.
- rejected: an agent proposed building and running an extra unoptimized compiler for verification; the owner rejected it, because unoptimized proof analysis makes real-source tests much slower and adds no assertion coverage over this profile.
- rejected: an agent proposed a lower optimization level for the `gate` profile; the owner rejected it, because level 1 built 19% faster but ran the cases 9 to 15% slower, and level 2 saved 1.4%, against a 20% criterion (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: the owner proposed building the fast check's `whitefoot` crate at optimization level 0; the owner rejected it, because a request read 5.9% slower, not 20% faster, and its build no shorter (data: `research/investigations/test-economy/fast-check.md`).

### decision stage-budgets-follow-each-cpu-model
A Linux stage budgets each CPU model with 20+ exit-0 runs at 1.1 × max + (max − median) over up to 50 latest, up to 5 s, 10 s floor, largest for unmapped; a scaled row applies it to normalized runs.
- replaced: One budget per runner class at 1.25 times the slowest recorded run was on main; the owner changed it, because Linux runners differ by up to 1.6 times by CPU model, so slow ones tripped on noise and fast ones hid growth (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: an agent proposed one Linux budget recomputed at the observed maximum plus 10%; the owner rejected it, because a test could slow by 50% on a fast runner without tripping it.
- rejected: an agent proposed 1.5 times the slowest recorded run; the owner rejected it, because on identical source a typical Ubuntu unit run could then grow by 57%, and the fastest of seven runs by more than double, before its stage tripped.
- rejected: an agent proposed a 20% margin instead of 10% when the table is recomputed; the owner rejected it, because it gives up catching slowdowns under 30%, while recomputing at 10% already cuts false overruns to about 1%.
- rejected: an agent proposed budgets taken from the main line's recent stage times per model; the owner rejected it, because two models lack enough main-line runs, so it cannot replace the table, and small steps of growth would be absorbed unseen.
- rejected: an agent proposed timing every push's gate against its merge base; the owner rejected it, because it doubles every job's builds and cases to detect growth that a fixed budget detects beyond a stage's headroom.
- replaced: The rule over every row's own seconds was on main; the architect changed it for the owner, because the seconds of a restored Lean build follow its rebuild's size, so its row takes seconds normalized to its estimate (data: `research/investigations/test-economy/lean-stage-budgets.md`).
- rejected: an agent proposed recomputing a row at once from 50 readings mixing runs before and after self-tests joined its stage; the architect rejected it for the owner, because the margin then counted the growth itself (data: `research/investigations/test-economy/time-budgets.md`).

### decision a-class-budget-margin-follows-its-own-spread
A class's margin grows with its own spread above its median: the unit group's quiet classes keep +26% to +42% headroom, under the 57% once refused, and EPYC 9V74, whose runs vary most, +74%.
- replaced: A margin of 10% over the maximum was on main; the owner changed it, because the gate's first attempt on main turned red in 22 jobs of 20 runs on overruns of at most 1.108 times the budget, every test passing (data: `research/investigations/test-economy/time-budgets.md`).
- replaced: Refusing headroom past 57% (1.5 times the slowest run) and a 20% margin, as 10% cut false overruns to about 1%, was on main; the owner changed it, because 22 jobs went red at under 1.11 times, and only EPYC 9V74 passes 57% (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: an agent proposed a fixed 30% over the maximum; the owner rejected it, because it leaves a quiet class +40% to +50% before it trips and sees a 30% slowdown of every stage in 42 of 756 replayed jobs against 362 (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: an agent proposed a fixed 25% over the maximum; the owner rejected it, because it sees that slowdown in 118 of 756 replayed jobs against 362, with the same single red job with no slowdown (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: an agent proposed keeping 10% and rerunning an overrun stage once; the owner rejected it, because a stale table fails reruns too (6 of 18 red again) and a real slowdown goes red a gate later (data: `research/investigations/test-economy/time-budgets.md`).

### decision new-budget-rows-are-set-from-the-runs-they-have
A new row sets each Linux class once by the budget rule from its runs, a class with none taking the row's largest, and keeps it to 20 runs; a scaled row with a shared estimate takes that row's cells.
- rejected: an agent proposed setting a new row at 1.5 times its longest run, as the proof and sanitizer rows are; the owner rejected it, because it reports growth only past half, wider than the budget rule's 26% to 74% headroom (decision a-class-budget-margin-follows-its-own-spread).
- rejected: an agent proposed sampling a new row until each class has 20 runs before writing it; the owner rejected it, because that needs about 80 more cold builds, 3 hours of shared runner time, for a stage that never fails a job (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: an agent proposed setting a row whose timed content a change altered once from the new content's runs; the architect rejected it for the owner, because the old cells until 20 post-change runs show a slowdown sooner (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: a reviewer agent proposed the cold row's cells from its six readings, 140 to 155 s; the architect rejected it for the owner, because they have no estimate and one model's estimate ranged 34% across hosts (data: `research/investigations/test-economy/lean-stage-budgets.md`).

### decision owner-added-columns-take-the-larger-value
A Linux column the owner adds for a model with fewer than 20 runs of a stage takes the larger of the row's largest recomputed class budget and the model's own runs by the budget rule.
- rejected: an agent proposed that the recompute script leave such columns untouched for hand edits; the owner rejected it, because those cells would fall behind as other models rise, bringing back false overruns unless someone remembered to edit them.
- rejected: an agent proposed dropping the owner-added column and using the unmapped-model fallback; the owner rejected it, because it undoes the column the owner chose, and the fallback ignores the model's own runs where they need more.
- rejected: an agent proposed setting the Xeon 8573C column of the candidate-compiler build row from that model's own few runs alone; the owner rejected it, because the row's largest value must not be lowered by a model with few runs, as for every other owner-added column.

### decision the-xeon-6975p-has-a-budget-column
The budget table has a column for the Xeon 6975P-C, which took 56% of the sampled hosted jobs; it is an owner column whose cells started at each row's largest Linux value.
- rejected: an agent proposed no column for it, leaving it on each row's largest class value; the owner rejected it, because the candidate-build cell would then not tighten for most runs (data: `research/investigations/test-economy/time-budgets.md`).

### decision overruns-are-judged-by-the-engine-before-a-merge
CI lists overruns and fails only on missing budget rows or an unreadable table. The engine reports those of a work's hosted checks and blocks nothing. The machine's check of a batch reports none.
- replaced: Failing a Linux or Windows overrun only on main (a push, the nightly run) was on main; the architect changed it for the owner, because five of the seven nightly workflow runs reviewed for the change failed solely on budget overruns.
- replaced: Failing the verdict on a Linux or Windows overrun in the check before a merge was on main; the owner changed it, because 9 of 82 full checks of 12-06 and 12-07 went red only from a stage 1.6% to 25% over its budget (data: `research/investigations/test-economy/time-budgets.md`).
- replaced: Failing the verdict on a macOS overrun was on main; the owner changed it, because one macOS runner model varied 1.8 times between runs, so any fixed budget fails often or misses real slowdowns, which Linux catches (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: an agent proposed failing a stage's own command when it exceeds its budget; the owner rejected it, because a step that reads its command's status would mistake or hide the overrun, and the first overrun would stop the job's later stages.
- rejected: an agent proposed job timeouts sized to the budgets as the only time bound; the owner rejected it, because they stop a job mid-stage and throw away its results and its ranking of slowest cases.
- rejected: an agent proposed re-running a job automatically when only a budget turned it red; the owner rejected it, because a real slowdown would then need two overruns to show, and a stale budget trips on both attempts.
- rejected: an agent proposed re-running an overrun stage at once before a merge and failing only on two overruns; the owner rejected it, because a re-run on a slow machine often overruns again and costs another stage's time (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: an agent proposed declaring the gate, sanitizers and I/O workflows to the engine so it reads their latest run on main; the owner rejected it, because it could not be shown that a red main would not hold other works there, which would let an occasional overrun block merges.

### decision overruns-are-judged-from-the-change
The architect judges overruns from the change, fixes causes where possible, decides warranted raises, reruns once when unclear and reports runner variance when the change cannot explain it.
- replaced: Requiring the owner to decide budget raises was on main; the owner changed it, because the architect is authorized to handle slow checks, timeouts and budget recomputation under the existing rules.
- rejected: an agent proposed treating every overrun as a cause to fix or a raise for the owner; the owner rejected it, because clippy's threefold spread on identical source would bring the owner runner noise that the change itself shows to be noise.
- rejected: an agent proposed shortening repeated schedules or removing normative cases because they are slow; the owner rejected it, because that removes the behavior evidence the gate is meant to keep.

### decision windows-raises-add-ten-seconds
A Windows budget raise adds 10 s to the stage over its budget and to the group stage that contains it, if any.
- replaced: Requiring the owner's approval for Windows raises was on main; the owner changed it, because Windows raises follow the same delegated process as other raises (decision overruns-are-judged-from-the-change).
- replaced: Recomputing one and a quarter times the slowest run at each raise was on main; the owner changed it, because a fixed step keeps every raise small and alike, while the recomputed margin grows with every slower run it absorbs.

### decision fast-builds-are-incremental
Fast checks reuse incremental Rust builds on GitHub, while the full gate builds from scratch.
- rejected: an agent proposed one construction for local and hosted builds; the owner rejected it, because an edit took 83 s and 141 s to rebuild without it and 10 to 25 s with it, while a fresh CI checkout ran 3 to 9% slower with it (data: `research/investigations/compiler-architecture/DESIGN.md`).

### decision a-direct-request-takes-the-time-it-is-given
The build machine finishes every request of the batch item, however wide, within the seconds the request gives, and hands none to a hosted workflow.
- replaced: Handing a build too wide or longer than five minutes to the hosted workflow was on main; the owner changed it, because a repair tried in one environment and judged in another fails again and costs one more round, and the machine now serves the batch item alone.

### decision direct-checks-reuse-the-build-of-one-work
Each sandbox reuses the batch item's build. Direct proof defers importers. Whitefoot is public, so works share Git objects and run their own scripts as hosted CI does.
- replaced: Hosting all fast checks on GitHub was on main; the owner changed it, because sending each edit there lost the work's own build and made the writer wait for every importer.
- replaced: Running every fast check on the 14900K was on main; the owner changed it, because 14 or more works waited there up to 5 minutes a request while its processor was the limit, at a load of 60 to 72 on 32 threads, and hosted runs of the public repository cost nothing.

### decision the-build-machine-answers-the-merge-queue-alone
The machine reached over ssh runs the checks of the batch item. Every work's own checks run on GitHub.
- replaced: Answering every work's named and reach checks there was on main; the owner changed it, because one machine cannot carry dozens of works at once, and an answer in a minute or two from GitHub lets more of them run side by side.

### decision a-batch-is-checked-whole-on-the-build-machine
Every Linux check of a batch runs on the build machine as hosted, but for the tests of the measurement lock, proof memory limit and fast box, and with clang 22 for all I/O. Without it the batch waits.
- replaced: Running only `proof.yml` there and the other workflows on GitHub was on main; the owner changed it, because a repair tried in one environment and judged in another fails again and costs one more round.
- replaced: Running the hosted workflows where the machine gave no verdict was on main; the owner changed it, because works check on GitHub and a batch on the machine, and a verdict from the other environment fails a repair that passed where it was tried.

### decision the-machine-fetches-what-a-batch-pins
Before the sandbox starts, the command fetches the toolchains, crates and `design/skill` a batch pins. It reads the pins as data and runs no code or setting of the project.
- replaced: Giving no verdict on a batch whose submodule or toolchain differed from main's was on main; the owner changed it, because a batch is checked nowhere else and would wait until an operator built main with it.

### decision a-batch-item-has-one-build
The mender's checks and the whole check share one tree and build. A request that runs anything withdraws the last pass, so only the build that passed can be promoted to main.
- replaced: Keeping the whole check's build apart from the build of the mender's requests was on main; the owner changed it, because a repair tried in one environment and judged in another fails again and costs one more round.

### decision fast-builds-reuse-mains-cache
The fast workflow builds only the programs that hold the named tests, with the crate's ThinLTO off, and restores separate test and lint builds from main.
- replaced: Building each work at its own path, the cache off under CI=true, the crate's ThinLTO on and every test program for any name was on main; the owner changed it, because one request of a changed line cost 410 processor seconds (data: `research/investigations/test-economy/fast-check.md`).

### decision fast-checks-never-run-a-whole-walk
Fast checks skip each name in `.github/fast-whole-walks.txt` (a walk or a test over 10 s) before building. A `conformance/<id>` that its commit's adapter cannot select fails.
- replaced: Recording a refused whole walk or long test as a failed test was on main; the architect changed it for the owner, because the merge check re-runs each failed test commit by commit, so a refusal failed on every commit and blamed the first one.
- rejected: an agent proposed leaving the draft test off the list; the architect rejected it for the owner, because an occasional timeout makes the merge check blame the wrong work, which costs more than one more full check (data: `research/investigations/test-economy/fast-check.md`).
- rejected: an agent proposed only writing in the tests' naming text that the whole walks are not named; the owner rejected it, because they were still named 132 times in 1,712 requests though it said the corpus walk takes some minutes (data: `research/investigations/test-economy/fast-check.md`).
- rejected: an agent proposed no list, only reported test times, the engine's one-test limit and the naming text; the owner rejected it, because a long test could still be named and seen only afterwards, as the whole walks were (data: `research/investigations/test-economy/fast-check.md`).

### decision one-make-inventory-drives-local-and-ci
Local correctness checks and the hosted correctness jobs use one Makefile group inventory and its recipes; CI derives its matrix from it and keeps only host setup and scheduling.
- replaced: A CI command list written apart from the local one was on main; the owner changed it, because separately written workflow commands can drop a local check or add an unreported extra even when both call Make targets (data: `research/investigations/test-economy/redesign.md`).

### decision a-green-hosted-gate-is-make-check
A hosted gate requires its path-selected groups on the exact head and base for engine and PR checks and the full `make check` otherwise; a local run reproduces a failure or stands in when CI is down.
- replaced: Running the full inventory in every hosted gate was on main; the architect changed it for the owner, because both kinds of automatic pre-merge check can save CI work and authors can keep their full manual check.
- rejected: an agent proposed scoping engine checks alone; the architect rejected it for the owner, because automatic PR checks would still run the full inventory.
- rejected: an agent proposed scoping author runs by default with a separate full-check setting; the architect rejected it for the owner, because authors would have to opt in to the full check.
- rejected: an agent proposed that every author run the full gate locally before handing work back; the owner rejected it, because the hosted jobs run the same Makefile groups and recipes, while a local run repeats them on one host at the author's cost.

### decision tool-self-tests-run-in-every-static-group
The self-tests of the CI tools run in `repository-invariants` of every static group, and their processor time is cut in the tests, not by running them only when the tools change.
- rejected: an agent proposed a gate group of its own, chosen by paths changed; the architect rejected it for the owner, because it saves 45 to 69 CPU s only on merges touching no tool and costs a job, budget rows, weekly-only detection (data: `research/investigations/test-economy/time-budgets.md`).

### decision design-log-is-archived
The design tree's older change log is frozen in `archive/design-log.md`, and `make design-ready` fails while `design/log.md` exists.
- replaced: Keeping the frozen log beside the tree as `design/log.md`, with no check on it and its header and workflows still saying new entries go first, was on main; the architect changed it for the owner, because agents kept adding entries to it, about 26 in December.
- rejected: an agent proposed leaving the file in place and correcting only the comments and header; the architect rejected it for the owner, because the file would stay where agents write and nothing would notice an entry added again.

### decision branch-checks-share-one-merge-base
The gate pins the shared base (merge base of origin/main and HEAD for branches, verified manifest base for lots and batches) and checks the specification at each merge landing and any final mend.
- replaced: Requiring every entry to have its recorded head as a second parent was on main; the overseer changed it for the owner, because a batch mend has one parent and still needs its own specification comparison.
- replaced: Taking the specification archives' and the README translation's merge base with the local branch main was on main; the owner changed it, because a stale local main charged a branch that had merged newer origin/main with archives and log entries it never added.
- replaced: Comparing the specification's readiness with origin/main's latest commit was on main; the owner changed it, because main's later changes then read as the branch's own and asked it for log entries it did not owe.
- rejected: an agent proposed taking the local origin/main as it stands and naming the base in the output; the owner rejected it, because a stale origin/main puts the base before the fork point once the branch has merged newer main, so the same false reports stay and the base can differ from CI's.

### decision works-are-merged-in-lots-the-declaration-sizes
The wf-agents engine can take a single ready work or a larger lot up to the declared limit and merges a lot only after its last commit passes the full check.
- replaced: Checking and merging one work at a time was on main; the architect changed it for the owner, because serial full checks limited merge throughput below what the working slots needed.
- rejected: an agent proposed a merge queue that pre-runs several works at once, each on main plus those before it; the architect rejected it for the owner, because as the number of working slots grew the simultaneous jobs would exceed GitHub's concurrency limit.
- rejected: an agent proposed first running real lots in a repository apart from main and raising the lot size to 4 only once unrelated failures stayed under 3%; the owner rejected it, because that repository needed the owner's separate authorization, which was never given.

### decision waiting-works-are-prechecked-by-proof-yml
[ci.full] precheck runs proof.yml on each waiting work before its turn, at most eight at once (precheck_most); a pass never stands in for the merge check and saves no build or timings.
- rejected: an agent proposed two prechecks, then eight after three batches; the architect rejected it for the owner, because the budget and former 30 GB cap allowed eight to report failures sooner (data: `research/investigations/test-economy/proof-build-cache.md`).
- rejected: an agent proposed four works checked at once, to fit a 20-job limit; the architect rejected it for the owner, because about 16 jobs at eight works fit the standard-runner cap of 120 (a GitHub support letter, not in the repository), and eight returns failing works sooner.
- rejected: an agent proposed keeping passed precheck builds and timings; the architect rejected it for the owner, because 815 MB saves could evict builds at the old 30 GB cap (data: `research/investigations/test-economy/lean-build-starts.md`; `research/investigations/lean-cache-size/README.md`).

### decision research-stays-out-of-daily-ci
The correctness gate and the paired performance checks depend on no research program, script, fixture or dataset; what they need is moved into formal tests, and research runs only when asked.
- replaced: Experimental models, repeated measurements and shared research inputs wired into ordinary verification was on main; the owner changed it, because they had no permanent-test grounds of their own (data: `research/investigations/test-economy/redesign.md`).
- rejected: an agent proposed relying only on manual review, or withholding research inputs from CI, to keep the boundary; the owner rejected it, because light reference checks catch accidental dependencies with normal complete checkouts.
- rejected: an agent proposed exempting temporary measurement workflows from the research-input check, so a push-started run could read the research instruments it times; the owner rejected it, because the check stays strict for every workflow and such runs are started by hand.
- rejected: an agent proposed merging the hosted entries unrun and starting each by hand afterwards; the owner rejected it, because a broken entry would reach main first; a push-started trial was run once as an exception.
- rejected: an agent proposed neither trying the hosted entries before the merge nor running them until someone needs one; the owner rejected it, because a broken entry would go unnoticed and block the work that needs it.

### decision research-tool-self-tests-run-in-their-manual-workflow
A research tool's self-tests run as a step of the manual workflow that uses the tool, after the step that extracts what they read, and no gate group runs them.
- rejected: an agent proposed a gate group that extracts the prototype commit and runs the self-tests each check; the owner rejected it, because the gate stays free of research programs, and the group would tie it to one commit's reachability and add a stage for tools only a manual workflow uses.

### decision manual-workflows-reach-their-prototype-through-a-retention-tag
A prototype commit that a manual workflow extracts from and tree links name is kept by a retention tag outside the `wf-` prefix; the workflow reaches it only through that tag and checks the commit id.
- rejected: an agent proposed restoring the prototype's research directory into main so the workflow reads it from the repository; the owner rejected it, because it adds about 40 files and their tests as a copy that only convention keeps unedited, and the tree links naming the commit still need it.

### decision assertions-live-with-their-contract
A verification assertion lives with the contract it checks: specification requirements in conformance, whole-program behavior in programs, other compiler obligations in compiler tests.
- rejected: an agent proposed assigning WF wrappers to Rust unit tests by fixture language; the owner rejected it, because a useful property is placed by what it checks, apart from its fixture language and executable packaging (data: `research/investigations/test-economy/redesign.md`).

### decision new-compile-tests-name-their-gap
A new test that compiles WF or runs its output names the missing coverage and the extra build or run it needs, and prefers an existing case or a more direct assertion with the same evidence.
- rejected: an agent proposed treating every WF fragment as grounds for another compile-and-run case; the owner rejected it, because repeated end-to-end construction adds up across the suite, and future compiler speedups do not justify redundant cases now.

### decision receipt-keys-are-checked-across-the-corpus
Tests check every accepted case a second time under other display paths with only the first check's receipts, and require no analysis to run afresh.
- rejected: an agent proposed only targeted tests of key spelling and path independence, keeping the gate's time; the owner rejected it, because they cover only the shapes written into them, so another function with no key or a moving key stays unseen until a downstream is measured.

### decision reverse-receipt-walk-overlaps-preparation
The shared receipt test prepares reverse-walk single-source cases concurrently and lets each access the cache only after its predecessor completes.
- replaced: Serial reverse checking was on main; the architect changed it for the owner, because ordered cache access preserved the checks while overlapping preparation shortened the test in both trials (data: `research/investigations/test-economy/unit-and-receipt-job-costs.md`).

### decision paired-timing-builds-each-revisions-workload
Each side of a paired measurement compiles its own commit's version of this repository's workload with its own compiler, after its kernels, oracle interface and oracle names match the candidate's.
- rejected: an agent proposed compiling the current sources with both revisions' compilers; the owner rejected it, because a syntax or ABI change can leave the merge-base compiler unable to build an equivalent workload, giving no comparison at all.
- rejected: an agent proposed silently skipping a mismatched or unbuildable workload; the owner rejected it, because the absence of comparable evidence is not a passing regression result.
- rejected: an agent proposed running the code-placement control on every measured comparison; the owner rejected it, because that adds a campaign to each run, while the emitter's own test already fails on a definition without the alignment (data: `research/investigations/code-placement/DESIGN.md`).

### decision paired-timing-times-byte-identical-images
Every side builds its runtime, runner and oracle with one source-path prefix map, and a program whose linked images are byte-identical is timed like any other, its ratio reading near 1.
- replaced: A program whose two linked images were byte-identical being neither verified nor timed and passing was on main; the owner changed it, because the engine times every piece of every side and judges its ratio against the twin's, so no program needs an exemption.
- replaced: Timing all five programs behind one host control was on main; the owner changed it, because the arms' images differed in every retained run through the embedded checkout path, so unchanged programs were timed and failed (data: `research/investigations/identical-code-noise/README.md`).

### decision conformance-cases-are-only-runnable
Conformance has only the `runnable` manifest status and pass or fail outcomes. An unexpected unsupported stop fails the case.
- rejected: an agent proposed pending or xfail statuses, or a third outcome for a gap that does not fail; the owner rejected it, because a capability gap is a compiler defect, not grounds to suspend a normative case.
- rejected: an agent proposed failing the verdict ledger's check on each unsupported stop under the draft's rules; the owner rejected it, because the walk still fails every manifest case on one, and a check red on each case the draft's rules cannot yet judge could not be in the gate.

### decision conformance-verdicts-come-from-the-front-end
Accept and reject cases take their verdict from the front-end continuation full compilation uses; an accept case's generation is judged beside it, and run cases go on to execution.
- rejected: an agent proposed requiring every source-only verdict to produce a native image; the owner rejected it, because STOR-6 begins after source acceptance, and an incidental host address domain cannot replace the source verdict.

### decision accept-cases-are-generated-in-the-walk
The conformance walk generates each accept case with an entry [MOD-9], overlap off and on, verifies its LLVM and reports failures.
- replaced: Checking accept cases without generating code for them was on main; the architect changed it for the owner, because the gate could then miss an accepted program that stops in generation.

### decision conformance-rejections-pin-their-span
A single-source conformance rejection may assert a half-open byte span, and the ordinary and cached adapters compare its source, span and cited rule from the same rejection.
- replaced: Comparing only the cited rule was on main; the owner changed it, because a rule match alone missed a report marked at a type argument where PROV-6 selects the whole call [DIAG-1].

### decision reference-table-pairs-paths-orders-and-forms
`tests/conformance/reference-table.jsonl` pairs an event's path spelling with the reference's, a statement's own take or write with its later uses, and lists each event and use form once.
- rejected: an agent proposed one table of statement forms by reference forms; the architect rejected it for the owner, because the known misses lie in how two paths relate and in the order within a statement, which it cannot show (data: `research/investigations/reference-validity-table/README.md`).
- rejected: an agent proposed keeping that table beside the three; the architect rejected it for the owner, because it has the most cases, each new form is added in two places, and one shared function decides the extra cells, so they find nothing new.

### decision gate-linux-uses-one-pinned-llvm
The gate's Linux jobs on GitHub's hosted x86-64 runners use one LLVM major from apt.llvm.org, pinned in `.github/llvm-major` for the gate and the releases; raising the pin is its own change.
- replaced: Ubuntu's default clang was on main; the owner changed it, because the owner wants a recent clang held at one version, and under Ubuntu 24.04's clang 18 no gate job reached the `preserve_none` dispatch path (data: `research/investigations/match-dispatch/DESIGN.md`).
- rejected: an agent proposed a floating latest LLVM version; the owner rejected it, because a new LLVM release would change the probed forms and generated code under a revision that had passed.

### decision linux-llvm-installs-have-no-recommended-packages
Linux jobs that install the pinned LLVM take it from apt.llvm.org without recommended packages, so no lldb or clangd is installed.
- replaced: The apt.llvm.org installer's full package set, with lldb, clangd and their recommended packages, was on main; the owner changed it, because the owner reported one job of a full check failing to install libipt2, which liblldb-22 needs, while six jobs with the same step passed.
- rejected: an agent proposed retrying the apt install on failure; the owner rejected it, because a retry can hide a real error, and the failure's cause is unconfirmed.
- rejected: an agent proposed writing the sanitizer's install command in its own workflow file; the owner rejected it, because the version logic would then be written in two places, and the self-test would not cover the sanitizer install command.

### decision gate-runs-where-a-merge-is-decided
Gate and I/O hosts check a ready pull request's openings, reopenings and pushes, ready events and manual runs, never trial pushes; main pushes follow decision main-pushes-reuse-verified-batch-checks.
- replaced: Running the gate for every push was on main; the owner changed it, because about a third of the gate runs for branch pushes were for a branch with no open pull request, whose results nobody uses (data: `research/investigations/test-economy/time-budgets.md`).
- replaced: Running the gate for every push of a draft pull request was on main; the owner changed it, because pushes to a draft check revisions the author is still changing, up to 10 runs on one branch (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: an agent proposed skipping branches by name, such as `research/`; the owner rejected it, because research and code work share `claude/` branch names, and a research branch with an open pull request still needs its gate.
- rejected: an agent proposed triggering on pull request events alone; the owner rejected it, because GitHub sends no pull request event while it conflicts with its base, so pushes to a conflicting branch would go unchecked.

### decision main-pushes-reuse-verified-batch-checks
Main verifies the App's push record, digest, full workflow order and hosted receipts before reuse and takes a batch's workflows of `ci.full.whole` only from the configured SSH alias.
- replaced: Accepting a machine result for `proof.yml` alone was on main; the owner changed it, because a repair tried in one environment and judged in another fails again and costs one more round, so the machine now judges every Linux check of a batch.
- replaced: Requiring publication in an earlier second was on main; the owner changed it, because the engine publishes and pushes in succession and the record still has to match the exact base and tip.
- replaced: Repeating design readiness on every push was on main; the overseer changed it for the owner, because the verified record already covers the exact tip, including mends.
- replaced: Recognizing engine merges by a two-parent commit that kept its second parent's tree and a merged work-branch pull request was on main; the architect changed it for the owner, because the App's record ties the push's base and head to the successful workflow attempts used.
- replaced: Running Gate and I/O hosts for every push to main was on main; the owner changed it, because the engine had already checked the merged commit by hand, and the push repeated the whole check for the same tree.

### decision io-hosts-and-sanitizers-check-what-a-change-touches
A selected I/O host or sanitizer run checks a revision on main whole outside batch dispatches, including the weekly run, and scopes other checks to paths their jobs read.
- replaced: Running both whole for every push to main, the engine's merges included, was on main; the owner changed it, because the engine had already checked the merged commit by hand, so the push repeated that work (data: `research/investigations/test-economy/main-push-runs.md`).
- replaced: Checking every revision the gate checks, whatever its change touched, was on main; the owner changed it, because in 38 merge checks the sanitizers never failed, each check spent 6 to 7 minutes on each of the two workflows, and two of three merges changed no compiler code.

### decision windows-io-checks-share-one-runner
The Windows I/O job builds native images first, then runs native checks alongside program builds, tests and link checks on one runner.
- replaced: Running the stages in series was on main; the architect changed it for the owner, because the one-runner trials finished 56 to 68 s sooner through upload than the serial control on another CPU model (data: `research/investigations/test-economy/windows-io.md`).
- rejected: an agent proposed two runners; the architect rejected it for the owner, because both elapsed and runner time had to fall including setup, and on 9V74 the split took 43 to 55 s longer and used 137 to 148 more runner seconds (data: `research/investigations/test-economy/windows-io.md`).

### decision main-is-checked-whole-each-week
`weekly.yml` calls the full gate, the I/O host checks, the sanitizers and the runtime's model check on main's head; the engine starts it every 7 days and reads its runs as main's state.
- replaced: A nightly run started by GitHub's schedule was on main; the owner changed it, because the schedule started it 14 to 16 hours late.
- replaced: Calling only the I/O host checks and the sanitizers was on main; the architect changed it for the owner, because the gate now selects its groups from the changed paths before a merge, so the groups it leaves out need a periodic whole run.
- rejected: an agent proposed running the full gate on main every day in a periodic check of its own; the architect rejected it for the owner, because it adds seven full gate runs a week and a separate periodic check to maintain.
- rejected: an agent proposed deleting the scheduled whole check; the architect rejected it for the owner, because engine merges would lose the periodic full I/O host and sanitizer checks that cover path-list omissions and runner image changes.
- rejected: an agent proposed a run every 6 hours; the owner rejected it, because a red would be known within 6 hours but the checks would cost about four times a nightly run, and the engine's merges were already checked before they landed.
- rejected: an agent proposed a whole run after every few merges; the owner rejected it, because the red window would be counted in merges but the push would have to count merges and find the last whole run, a new state, and the engine could no longer judge the workflow's pace by a fixed gap.

### decision runtime-protocols-are-model-checked-from-their-source
A model checker, GenMC, checks the runtime's map and shared-object protocols from their C source in small clients, each week and on request, never as a condition of a merge.
- rejected: an agent proposed checking a separate abstract model, such as one in TLA+; the architect rejected it for the owner, because the model can differ from the code, shows no C11 memory-order error and must follow every change of the code.
- rejected: an agent proposed running it only when someone starts it; the architect rejected it for the owner, because a protocol change whose author forgets to run it gets no warning, and a check left unused may no longer run when it is needed.

### decision pull-request-openings-run-in-their-own-group
A pull request's opening or reopening runs in a concurrency group of its own; an opening skips if the head has moved by the time it decides, and a ready pull request's reopening always runs.
- rejected: an agent proposed letting the opening's run share the push group; the owner rejected it, because it could cancel the run of a newer head pushed right after the opening and leave that head unchecked.
- rejected: an agent proposed checking the opening's head even after a newer push replaced it; the owner rejected it, because the newer head is checked by its own push run.

### decision final-gate-job-skips-cancelled-runs
The final job "Gate on both platforms" runs on `!cancelled()`, so a run that a later push supersedes leaves no result.
- replaced: Running the final job on `always()` was on main; the owner changed it, because the red result of a superseded run would sit beside the run that replaced it and be misread.

### decision failed-scope-query-fails-the-run
A failed GitHub scope query fails the run unless it returns HTTP 404 or 410 for a named batch attempt or receipt, which makes the push run its checks.
- rejected: an agent proposed skipping the checks when the query fails; the owner rejected it, because a silent skip would leave a mergeable revision unchecked.

### decision macos-joins-only-hand-started-gates
The gate runs its selected groups on Linux; a manual run started with its `macos` input runs every group on macOS too, and a release needs such a run on its commit.
- replaced: Running every group on both platforms in every push was on main; the owner changed it, because macOS jobs waited far longer than Linux jobs for hosted runners, and nothing could make sessions push less (data: `research/investigations/test-economy/time-budgets.md`).
- replaced: Running both platforms in every run that checks a revision was on main; the owner changed it, because the hosted macOS runners take five jobs at a time, and a run's macOS jobs waited about 43 minutes while each ran under 10 minutes, holding merges back.
- rejected: an agent proposed running macOS on each push to the main line; the owner rejected it, because the queue moves behind the merge, every main commit spends four macOS jobs though few are released, and a macOS-only fault turns the main line red.
- rejected: an agent proposed running one macOS group for each ready pull request; the owner rejected it, because each ready pull request still takes a macOS runner, so ten at once would still queue.
- rejected: an agent proposed releasing from a gate run without macOS jobs; the owner rejected it, because the released macOS compiler would have run only one smoke program on macOS and none of the gate's groups.
- rejected: an agent proposed a release workflow that runs the gate's groups on macOS itself; the owner rejected it, because the result would sit in the release run, not a gate run of the commit, so the release lookup and the final job would read different records.
- rejected: an agent proposed a daily scheduled macOS run of the main line as well; the owner rejected it, because the scheduled commit is seldom the one a downstream needs, so it cannot replace the release run, and its failures need someone to watch them.

### decision slowest-gate-groups-run-in-parts-on-linux
A selected unit group runs as five Linux parts and corpus as four, each building for itself; macOS and local runs run groups whole, and the verdict requires every selected matrix job.
- replaced: Running four unit and five corpus parts was on main; the architect changed it for the owner, because a merge waits for the slowest job, a unit part, and a walk job moved to unit shortens it (data: `research/investigations/test-economy/corpus-walk-and-unit-part-balance.md`).
- replaced: Running each group whole on Linux was on main; the owner changed it, because the corpus group took 438 s and the unit group 402 s in a recorded gate run, so the slowest group kept the push-to-result time over six minutes (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: an agent proposed building once and sharing the test binaries as an artifact that the part jobs download; the owner rejected it, because the build job, the upload and the download would all lie on the critical path, and the build is most of a part's time.
- rejected: an agent proposed caching the Cargo dependencies, the build directory and LLVM between pushes; the owner rejected it, because a cold run took 228 s and a warm one 225 s, which saves nothing (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: an agent proposed cargo-nextest to divide the unit tests; the owner rejected it, because it adds a tool and runs each test in a process of its own, which changes how the existing tests share process state.
- rejected: an agent proposed hashing test names into parts; the owner rejected it, because hashing can leave uneven test counts, while round robin over sorted names balances them.

### decision unit-parts-keep-readers-of-shared-results-together
Linux unit parts require and group shared readers, place slow ordinary tests longest first on the lightest eligible part by recorded time, and cycle the rest by name.
- replaced: Cycling all ordinary tests by sorted name was on main; the architect changed it for the owner, because the repair part exceeded five minutes when it also received slow ordinary tests (data: `research/investigations/test-economy/corpus-walk-and-unit-part-balance.md`).
- rejected: an agent proposed cycling ordinary tests only through parts 3 and 4; the architect rejected it for the owner, because the extra work could put them past the corpus readers on slow hosts (data: `research/investigations/test-economy/corpus-walk-and-unit-part-balance.md`).
- replaced: Round robin over all sorted test names was on main; the architect changed it for the owner, because separate processes repeated setup and grouping the readers cut both the longest part and total machine time (data: `research/investigations/test-economy/merge-jobs.md`).

### decision final-gate-job-retries-github-queries
When an ordinary Gate's matrix did not succeed, its final job retries a failed GitHub run query five times and lists again up to four times while an expected job is missing.
- replaced: A single listing of the revision's runs and jobs was on main; the owner changed it, because on one pull request with every group green it failed four times in a row, twice on HTTP 502 or 504 and twice on listings that lacked passed jobs.
- replaced: Counting a cancelled job as its result was on main; the owner changed it, because a cancelled job belongs to a superseded or stopped run, and a duplicate run cancelled one second after its twin finished a job let that cancellation decide it.
- rejected: an agent proposed listing again after any conclusion other than success too; the owner rejected it, because a failed job is already final for its run, and waiting for it to change only delays a red verdict.

### decision final-gate-job-takes-its-own-runs-success
An ordinary Gate accepts its own green matrix and otherwise reads the revision's runs, while an engine-requested Gate requires its own green matrix and both timing CSVs per job in the merged artifact.
- replaced: Judging every run by the revision's job listing was on main; the owner changed it, because GitHub recorded finished group jobs as complete minutes late, so a passed group read as absent (data: `research/investigations/test-economy/time-budgets.md`).
- rejected: an agent proposed keeping the listing and counting a group it lacks as the run's success; the owner rejected it, because the final job would still need GitHub's answer, so repeated HTTP 502 would still turn a green run red, and a failure already listed would still decide.
- rejected: an agent proposed dropping the listing and judging only by the run's own groups, deleting the summary script, its self-test and the Makefile line; the owner rejected it, because the listing still decides where a later success of another run settles a run whose groups did not succeed.

### decision result-artifacts-are-awaited-before-they-are-collected
Results jobs wait up to 75 s for latest starts' artifacts (by name in Gate and fast.yml, else folder), failing if a passed job or proof.yml's failed part lacks one; fast `proof` for Lean parts too.
- replaced: Downloading the run's `stages-*` artifacts with `actions/download-artifact` and a pattern, which lists once and never retries, was on main; the architect changed it for the owner, because a listing can lag the upload (data: `research/investigations/test-economy/gate-result-download.md`).
- replaced: Merging `junit-*` in fast.yml with no check of which jobs were merged was on main; the architect changed it for the owner, because a lagging listing drops a job's results with no failed step, and a merge cannot be redone.
- rejected: an agent proposed only a warning in fast.yml when a successful job's results are never listed; the architect rejected it for the owner, because a result missing only from a warning stays unseen unless someone reads the log.
- replaced: Merging `junit-*` in gate.yml and fast.yml by `upload-artifact/merge`, the highest ID of a name, was on main; the architect changed it for the owner, because IDs do not follow creation in 2 of 4 readable reruns (data: `research/investigations/test-economy/gate-result-download.md`).
- replaced: Taking each `junit-*` name's latest-created artifact was on main; the architect changed it for the owner, because a rerun's unlisted new artifact left the old one as latest, and fast.yml's wait passed on its name (data: `research/investigations/test-economy/gate-result-download.md`).
- replaced: Taking each `stages-*` name's latest-created artifact was on main; the architect changed it for the owner, because a rerun's unlisted new artifact left the old one as latest and the stage check passed on it (data: `research/investigations/test-economy/gate-result-download.md`).

### decision ready-event-reuses-a-manual-run
Marking a pull request ready skips the I/O host checks when its head has a successful manual run, and the gate only when that run reviewed this head and base and ran every job of a full gate.
- rejected: an agent proposed running the checks at every ready event; the owner rejected it, because a head the author already checked by hand would be checked again on both platforms, about 6 to 7 minutes each, for the same result.
- rejected: an agent proposed checking only by hand, with no ready trigger; the owner rejected it, because a pull request marked ready without a manual run would reach the merge unchecked, and a merge made around the merge check would put a broken revision on main.

### decision performance-comparison-is-named-before-the-merge
An agent requests compute-regression before merge only when the task needs fresh timings of the compute kernels' execution.
- replaced: Requiring the comparison for every change under a listed path was on main; the owner changed it, because even a compiler test that leaves generated code untouched could hold the timing machine and delay regression checks.
- replaced: Running the comparison on every pull request push was on main; the owner changed it, because it times two compilers and may first build the baseline compiler, for up to 20 minutes, which every push of a draft would repeat.
- replaced: Running the comparison for a ready pull request, its later pushes and by hand, with a draft shown skipped, was on main; the owner changed it, because measurements run on the owner's NUC through the engine, where an agent names one before the merge and reports it in the pull request.

### decision emitted-llvm-is-verified-explicitly
The backend tests of indexed marks and fields and the conformance walk's accept cases run the host clang's LLVM verifier on emitted modules through one shared helper, not only the link.
- rejected: an agent proposed dropping the explicit verifier calls and relying on clang rejecting invalid IR when it builds the executable; the owner rejected it, because that coverage depends on how the host clang was built and its message is cut from the CI result.

### decision actions-cache-holds-120-gigabytes
The organization and Whitefoot limit the Actions cache to 120 GB with a monthly budget of 5 USD.
- replaced: A 60 GB limit was on main; the owner changed it, because the move to another GitHub plan had reset it to 10 GB and it had to be set anew.
- replaced: A 30 GB limit was on main; the owner changed it, because a divided Lean check could lose its starting build before the last job restored it and spend about 50 minutes rebuilding modules (data: `research/investigations/lean-cache-size/README.md`).

### decision verified-proofs-fill-the-hosted-cache
Only a batch that built the proof can supply its build. A job without a checkout handles the draft. A read-only job verifies the machine receipt and all default Lake targets before saving the formal cache. A verified hosted check still fills a missing build on push.
- replaced: Filling a missing build on GitHub after a machine check was on main; the owner changed it, because the batch had built the same commit and works taking main rebuilt it while they waited.
- replaced: Running every proof stage and the cleanup test again on a push was on main; the overseer changed it for the owner, because the machine already judged the tip but its build is unavailable to hosted checks.

### decision lake-traces-files-read-during-elaboration
Lake includes each module's file inputs in that module's build trace. The direct check uses the same list to select the readers of a changed file.
- replaced: Tracking only Lean sources and imports was on main; the overseer changed it for the owner, because changing a program read by `include_str` left a passing fixture in a kept build even when a fresh build failed.
- rejected: an agent proposed adding the files to the library's dependencies; the overseer rejected it for the owner, because it would rebuild the whole model for a change to one fixture.

### decision kept-lean-builds-share-an-anchor
Lean checks can reuse whole builds alongside differences from a shared anchor, which a formal save creates when it has no anchor or its difference exceeds 600 MB.
- replaced: Keeping every build whole was on main; the owner changed it, because fifty whole work builds alone would fill the cache (data: `research/investigations/lean-cache-size/README.md`).
- rejected: an agent proposed keeping a difference from each work's own starting build of main; the overseer rejected it for the owner, because 26 whole builds and 50 differences would take about 104 GB (data: `research/investigations/lean-cache-size/README.md`).

### decision lean-builds-start-from-the-closest-history
Hosted checks minimize rebuilds from history, else main, with work builds only for fast checks and a copy for a later join when part zero restores the chosen difference.
- replaced: Restoring the start from cache alone was on main; the overseer changed it for the owner, because three joins rebuilt thousands of modules after eviction (data: `research/investigations/lean-cache-size/README.md`).
- replaced: Reusing the initial candidates at a fast join was on main; the architect changed it for the owner, because they may omit main and the selected build can disappear while parts run (data: `research/investigations/lean-cache-size/README.md`).
- replaced: Trying exact main, exact work, the work's newest, then main's newest build in fast checks was on main; the architect changed it for the owner, because a check rebuilt for 1,799 s what main's own build already held (data: `research/investigations/test-economy/lean-build-starts.md`).
- replaced: Saving no build of the engine's merge check was on main; the architect changed it for the owner, because works that merged main rebuilt the same tree for about an hour until a check of main saved one (data: `research/investigations/test-economy/lean-build-starts.md`).
- rejected: an agent proposed saving the merge check's build but keeping the fixed order; the architect rejected it for the owner, because a work that merged main would still pick its own older build and rebuild main's changes (data: `research/investigations/test-economy/lean-build-starts.md`).
- replaced: Discarding a failed build was on main; the owner changed it, because the next check rebuilt the modules that had passed, and a replay with failed builds kept rebuilt up to 39% less (data: `research/investigations/test-economy/lean-build-starts.md`).
- rejected: an agent proposed staying at 10 GB of cache and keeping only the builds of `proof.yml`; the owner rejected it, because it saves about 4% of the rebuilding and each work would restart from main's build (data: `research/investigations/test-economy/lean-build-starts.md`).
- replaced: Keeping the first successful cold or broad build per work and configuration was on main; the architect changed it for the owner, because an old entry repeatedly rebuilt hundreds of modules (data: `research/investigations/test-economy/lean-rebuilds.md`).
- replaced: Keeping one failed build per tree, a small one never, was on main; the architect changed it for the owner, because a second stop on the same sources lost its progress and a stopped build has to resume.
- replaced: Keeping no small passed fast build, one resumed from a failed build included, was on main; the architect changed it for the owner, because every later check started from the failed one and built the rest again.
- replaced: Saving Lean builds only from main was on main; the owner changed it, because fast checks rebuilt the same modules when a work changed a common import (data: `research/investigations/test-economy/proof-build-cache.md`).
- replaced: Keeping every wide fast build until eviction was on main; the architect changed it for the owner, because newer ones of the same work made most useless while they filled a cache then limited to 30 GB and 5 USD a month (data: `research/investigations/lean-cache-size/README.md`).
- rejected: an agent proposed keeping no passed fast build, needing no token that deletes; the architect rejected it for the owner, because it rebuilds more and a work returning hours later has no build of its own (data: `research/investigations/lean-cache-size/README.md`).
- rejected: an agent proposed both deleting superseded builds and keeping no passed fast one; the architect rejected it for the owner, because it loses passed builds too, for fewer saves (data: `research/investigations/lean-cache-size/README.md`).

### decision wide-lean-checks-build-on-eight-machines
A formal Lean check estimated at 300 s or more builds on eight machines; a last job judges it unless Lean rejects a part in an engine run; a smaller one uses one.
- replaced: Building a waiting work's early check on one machine was on main; the overseer changed it for the owner, because a wide one took 61 minutes, and 500 machines now leave room for the parts.
- replaced: Building every formal Lean check on one machine was on main; the architect changed it for the owner, because a whole check is estimated at about 690 s on eight machines against 1,120 s (data: `research/investigations/test-economy/lean-split-build.md`).
- rejected: an agent proposed a machine of their own for the test fixtures; the architect rejected it for the owner, because it still builds 82% to 90% of the work, 850 s against 960 s undivided (data: `research/investigations/test-economy/lean-split-build.md`).
- rejected: an agent proposed four machines; the architect rejected it for the owner, because the whole check is estimated at about 810 s against 690 s on eight, with the same parts to maintain (data: `research/investigations/test-economy/lean-split-build.md`).
- rejected: an agent proposed not dividing until the slow modules are faster and fewer are rebuilt; the architect rejected it for the owner, because large rebuilds would stay at about 1,120 s until then (data: `research/investigations/test-economy/lean-split-build.md`).
- replaced: Running the last job after every failed part was on main; the architect changed it for the owner, because the engine searches only once the run ends, and the job took 261 to 265 s (data: `research/investigations/test-economy/lean-split-build.md`).
- rejected: a reviewer agent proposed GitHub's `fail-fast` to stop the other parts; the architect rejected it for the owner, because a download or machine fault would stop them too and lose what they built (data: `research/investigations/test-economy/lean-split-build.md`).
- rejected: an agent proposed cancelling the other parts only on a Lean rejection; the architect rejected it for the owner, because the job running checked code would need write access to cancel the run (data: `research/investigations/test-economy/lean-split-build.md`).

### decision formal-lean-parts-make-each-module-once
Each module of a divided Lean build, formal or fast, is given to one machine; the others' `lean` waits for its files through the run's artifacts, or compiles it where that machine is given up.
- replaced: Building on each machine all that its targets import, with targets grouped by shared imports, was on main; the owner changed it, because the complete check must end as soon as it can (data: `research/investigations/test-economy/lean-build-once.md`).
- rejected: an agent proposed tuning only target order and single moves; the architect rejected it for the owner, because moving one target can leave its dependencies on both machines, and the replay showed a gain for grouping (data: `research/investigations/test-economy/lean-formal-load.md`).

### decision divided-lean-builds-follow-measured-speeds
Each machine of a divided Lean build times the same small modules, and machine 0 divides the modules by these speeds for all; a machine that gets no division fails.
- replaced: Dividing as if all machines were equally fast was on main; the architect changed it for the owner, because slow machines queued, and the build was forecast at about 1,180 s instead of 1,600 s (data: `research/investigations/test-economy/lean-machine-speeds.md`).
- rejected: an agent proposed a table of processor models; the architect rejected it for the owner, because machines of one model differ by about 30% and each new model would need an entry (data: `research/investigations/test-economy/lean-machine-speeds.md`).
- rejected: an agent proposed that each machine works out the division itself; the architect rejected it for the owner, because machines that saw different speeds could then follow two divisions.
- rejected: an agent proposed only spreading the exchange of products over the build; the architect rejected it for the owner, because it was forecast to save about 30 s and slow machines would still queue (data: `research/investigations/test-economy/lean-machine-speeds.md`).

### decision a-red-lean-check-goes-on-while-it-finds-errors
A red fast Lean check compiles what imports its failed modules until none more had an error for 300 s, at most 1,800 s.
- replaced: Stopping after 300 s was on main; the overseer changed it for the owner, because it cut off checks that were still finding errors, each costing one check more (data: `research/investigations/test-economy/lean-past-failures.md`).

### decision the-last-lean-job-starts-with-the-parts
The job that joins a divided fast Lean build starts with the parts, restores the kept build meanwhile and then waits for them.
- replaced: Starting it once all parts had ended was on main; the overseer changed it for the owner, because it then prepared for 142 s in the median before it could join anything, though a machine now waits with the parts (data: `research/investigations/test-economy/lean-split-fast.md`).

### decision wide-fast-lean-checks-build-on-the-machines-that-are-free
A fast Lean build estimated at 600 s or more is divided over sixteen machines, eight if its first job waited 15 s for one, and three from 300 s on.
- replaced: One machine from a wait of 300 s on was on main; the overseer changed it for the owner, because four checks whose first job waited just over 300 s in a rush then ran 50 to 61 minutes and had not ended (data: `research/investigations/test-economy/lean-split-fast.md`).
- replaced: Sixteen whenever the wait was under 300 s was on main; the overseer changed it for the owner, because 81 jobs then waited, the median 121 s, while 176 ran, and eight machines take a quarter less machine time (data: `research/investigations/test-economy/lean-split-fast.md`).
- replaced: Fewer machines and then one from 300 fast jobs on was on main; the overseer changed it for the owner, because it kept three builds on one machine for over 34 minutes while no job waited 81 s (data: `research/investigations/test-economy/lean-split-fast.md`).
- replaced: Trying eight machines first was on main; the overseer changed it for the owner, because one rebuild compiled in 1,074 s on eight and 718 s on sixteen with the same exchange (data: `research/investigations/test-economy/lean-machine-speeds.md`).
- replaced: Trying six machines first was on main; the overseer changed it for the owner, because with each module made once three real checks are estimated at 806, 698 and 893 s on eight against 911, 790 and 1,032 s on six.
- rejected: an agent proposed twelve machines; the overseer rejected it for the owner, because a run lists 1,000 artifacts, and after 51 pieces each of twelve machines sent one only every 200 s.
- replaced: A limit of 96 fast jobs was on main; the overseer changed it for the owner, because it left five checks of 11,000 to 20,300 s of work on one machine when fifteen works began at once, while GitHub gave 136 machines at once within 17 s.
- replaced: Leaving a check that waited 30 s to one machine was on main; the overseer changed it for the owner, because in a six-minute rush with waits of up to 90 s it did so to seven checks, and one machine takes 65 to 76 minutes where eight take 18 to 31.
- replaced: A limit of 81 fast jobs was on main; the architect changed it for the owner, because in half a day it left 45 of 108 checks longer than 30 minutes on one machine, while the median minute used 77 of 120 machines (data: `research/investigations/test-economy/lean-split-fast.md`).
- replaced: A limit of 72 fast jobs was on main; the architect changed it for the owner, because it kept 47 long checks on one machine in two hours and the replay at 81 with 84 for the switch divided nine more (data: `research/investigations/test-economy/lean-split-fast.md`).
- replaced: A limit of 84 for the engine's kernel switch and 81 for the rest was on main; the architect changed it for the owner, because the exception was to end with the switch, which has merged (data: `research/investigations/test-economy/lean-split-fast.md`).
- rejected: an agent proposed 84 for every request; the architect rejected it for the owner, because four more checks divided in the replay but only 36 places remained at admission against 35 possible formal jobs (data: `research/investigations/test-economy/lean-split-fast.md`).
- rejected: an agent proposed 96 for every request; the architect rejected it for the owner, because the remaining 24 places fell short of the 35 jobs the formal workflows can start together (data: `research/investigations/test-economy/lean-split-fast.md`).
- replaced: Building every fast Lean check on one machine was on main; the architect changed it for the owner, because a check of 1,710 s is estimated to take 1,070 s on six (data: `research/investigations/test-economy/lean-split-fast.md`).
- rejected: an agent proposed four machines with fourteen checks divided at once; the architect rejected it for the owner, because a check saves less, closer to the 20% it must save to merge (data: `research/investigations/test-economy/lean-split-fast.md`).
- rejected: an agent proposed eight machines with six checks divided at once; the architect rejected it for the owner, because it saves about as much time as six with more jobs over the 120 GitHub runs at once (data: `research/investigations/test-economy/lean-split-fast.md`).
- replaced: At most eight divided checks at once, six machines or one, was on main; the architect changed it for the owner, because 73 of 80 long checks met the limit while GitHub's machines were mostly free (data: `research/investigations/test-economy/lean-split-fast.md`).

### decision fast-checks-build-named-lean-files
A named Lean test builds its module and missing imports, reports errors per file and keeps a build, partial even on success, unless it ended and was estimated at 125 s or less.
- replaced: Offering Lean only as the whole check was on main; the owner changed it, because an agent checking a few files waited for their importers and for the stages that judge the whole model.

### decision a-lone-fast-proof-check-publishes-its-own-results
A fast check of `proof` alone chooses its start in one job and publishes its results from the job `proof`; the job `results` runs only where that one published none.
- rejected: an agent proposed one job that chooses and checks; the architect rejected it for the owner, because it saves only about 0.4% of the machine time more and would have to wait for a change of the engine (data: `research/investigations/test-economy/lean-machine-costs.md`).

### decision a-fast-lean-check-builds-nothing-after-a-failed-part
Where a part of a divided fast Lean check did not pass, its last job builds nothing more and reports every part's errors and the modules that are not built.
- replaced: Building what was left after a failed part was on main; the architect changed it for the owner, because the check had already failed and the step took 43 s at the median and up to 54 minutes in 323 failed checks (data: `research/investigations/test-economy/lean-split-fast.md`).

### decision lean-compiles-each-module-with-one-thread
Every Lean build compiles each module with one thread, so that two machines make the same bytes for a module; Lake still compiles several modules at once.
- replaced: Compiling each module with Lean's default threads was on main; the architect changed it for the owner, because one module's file differed between machines and the last job rebuilt what imports it, 553 s against 37 s (data: `research/investigations/test-economy/lean-split-build.md`).
- rejected: an agent proposed rewriting only the one module known to differ; the architect rejected it for the owner, because the rewrite was untried and another module could differ later (data: `research/investigations/test-economy/lean-split-build.md`).

### decision fast-lean-build-has-its-own-time-limit
Lean stops at max(21 fast or 30 formal min, 60 a part from nothing, budget + 5), 90 fast or 40 cold formal unestimated, within job caps (formal 90/100 part, 75/90 single or join); no stage follows.
- replaced: A 21-minute restored or 40-minute cold fast limit without estimates was on main; the architect changed it for the owner, because a restore needed 2,476 modules and stopped without a located error (data: `research/investigations/test-economy/lean-fast-deadlines.md`).
- rejected: an agent proposed 40 minutes for every unestimated fast build; the architect rejected it for the owner, because a whole model estimate reached 85 minutes (data: `research/investigations/test-economy/lean-fast-deadlines.md`).
- replaced: A cutoff at minute 50 of 60 for formal parts was on main; the architect changed it for the owner, because preparation cut a 4,707 s allowance to 2,947 s and stopped the build (data: `research/investigations/test-economy/lean-formal-load.md`).
- rejected: an agent proposed minute 70 of 80 for formal parts; the architect rejected it for the owner, because preparation and the slow CPU's allowed 78 minutes could exceed it (data: `research/investigations/test-economy/lean-formal-load.md`).
- replaced: A build stop with no upper bound from the job's limit was on main; the architect changed it for the owner, because builds stopped late left no time to save, and the job was cancelled with every built module lost.
- replaced: Running the later stages after a stopped build, to build what it had left, was on main; the architect changed it for the owner, because each spent its own limit on the same modules until the job was cancelled.
- replaced: One 15-minute limit for every Lean command in a 20-minute job was on main; the owner changed it, because a broad rebuild was stopped at 900 s with no module failing on AMD EPYC 7763 hosts and took 617 to 801 s on others (data: `research/investigations/test-economy/proof-build-cache.md`).
- replaced: A fixed 21-minute stop for the fast check's build in a job of 24 was on main; the architect changed it for the owner, because budgets reach 2,850 s and a build within its budget ran 33 s short of the stop (data: `research/investigations/test-economy/proof-build-cache.md`).
- rejected: an agent proposed a fixed 50-minute stop instead; the architect rejected it for the owner, because budgets would pass it after about 5% more model and false stops would return (data: `research/investigations/test-economy/proof-build-cache.md`).
- replaced: Stopping a fast build with nothing to restore and no estimate at 21 minutes was on main; the architect changed it for the owner, because one was stopped at 1260 s (data: `research/investigations/test-economy/ci-check-reporting.md`).

### decision workflow-waits-cover-the-serial-lean-jobs
The engine allows 215 minutes full and 435 fast, with fast queue time excludable and fast build/job caps of 150/160 minutes per part, 225/240 for a single build and 350 for a join.
- replaced: A 50/60-minute part, 75/90-minute proof and 170-minute fast wait was on main; the architect changed it for the owner, because 62 stopped commands could use more of their allowance (data: `research/investigations/test-economy/lean-fast-deadlines.md`).
- rejected: an agent proposed 120 minutes for parts, 180 for proof and 360 overall; the architect rejected it for the owner, because 15 commands would still stop short of their allowance (data: `research/investigations/test-economy/lean-fast-deadlines.md`).
- replaced: A 170-minute wait for full workflows was on main; the architect changed it for the owner, because the formal Lean jobs now allow 205 minutes in sequence, before queues.
- rejected: an agent proposed 195 minutes with an 80-minute part; the architect rejected it for the owner, because that part cuts off a budgeted build on a slow host (data: `research/investigations/test-economy/lean-formal-load.md`).
- replaced: A wait of 100 minutes for each full workflow was on main; the architect changed it for the owner, because the parts and the last job run one after another and their limits add up (data: `research/investigations/test-economy/lean-split-build.md`).
- replaced: A wait of 95 minutes for a fast check was on main; the architect changed it for the owner, because a divided Lean check runs four jobs one after another and their limits add up (data: `research/investigations/test-economy/lean-split-fast.md`).
- rejected: an agent proposed keeping 100 minutes with two jobs of 40 to 50; the architect rejected it for the owner, because a wide rebuild's own stop can reach about 52 minutes on a slow machine (data: `research/investigations/test-economy/lean-split-build.md`).

### decision lean-build-budget-follows-rebuild-size
Restored builds, a machine's part, and cold builds with main's kept timings have scaled rows: the cell times their estimate plus 30 s over 100 s; builds with no estimate have a row of seconds.
- replaced: Holding a wide restore to the cold row was on main; the architect changed it for the owner, because the model grew about 2.8 times in 12 days and that row, recomputed from cold builds only, can never reach 20 readings (data: `research/investigations/test-economy/lean-stage-budgets.md`).
- rejected: an agent proposed raising each CPU model's cold cell now from its few cold readings; the architect rejected it for the owner, because the earlier ruling keeps cells until 20 readings exist (data: `research/investigations/test-economy/lean-stage-budgets.md`).
- replaced: Using only the one-third thresholds was on main; the architect changed it for the owner, because forecasts already above the narrow budget could still select it as the model grew (data: `research/investigations/test-economy/lean-stage-budgets.md`).
- rejected: an agent proposed the CPU model's narrow budget as the threshold; the architect rejected it for the owner, because it would move four more within-budget builds to wide and reclassify builds when budgets change (data: `research/investigations/test-economy/lean-stage-budgets.md`).
- replaced: Classifying a restore solely by module count was on main; the architect changed it for the owner, because a small set of costly modules overran the narrow budget (data: `research/investigations/test-economy/proof-build-cache.md`).
- rejected: an agent proposed using the longest dependency chain alone; the architect rejected it for the owner, because historical reconstruction predicts a wider budget for an ordinary edit and the estimate can miss parallel work (data: `research/investigations/test-economy/proof-build-cache.md`).
- replaced: One cached row of seconds for every restored build was on main; the owner changed it, because a change to files most modules import rebuilds most of the model and reddened main with no real slowdown (data: `research/investigations/test-economy/proof-build-cache.md`).
- rejected: an agent proposed one budget row for cold and cached builds, recomputed from all runs; the owner rejected it, because cold runs stay in the sample, the budget stays near 115 s and the speed-up does not tighten it (data: `research/investigations/test-economy/proof-build-cache.md`).
- rejected: an agent proposed raising the one cached row to fit a change that rebuilds most modules; the owner rejected it, because a usual change would then trip it only past 150 s more (data: `research/investigations/test-economy/proof-build-cache.md`).
- rejected: an agent proposed a build from nothing in each push to main; the owner rejected it, because a push needs 2 to 3 minutes more, merge checks still list base-module overruns and a usual change trips only 20 to 70 s later (data: `research/investigations/test-economy/proof-build-cache.md`).
- rejected: an agent proposed 15 more hosted replay jobs so more classes had 20 runs first; the owner rejected it, because they cost 3 to 4 hours of shared runner time, while main's runs, now naming the CPU, bring each class to 20 (data: `research/investigations/test-economy/proof-build-cache.md`).
- replaced: A narrow and a wide row of seconds was on main; the architect changed it for the owner, because the wide cell was 2.2 to 3.9 times its class's median and a scaled row is not reddened by a large rebuild (data: `research/investigations/test-economy/lean-stage-budgets.md`).
- rejected: an agent proposed scaled cells with a row each for narrow and wide restores; the architect rejected it for the owner, because replays reported 2% to 4% of unslowed builds and narrow had 3 to 13 readings per model (data: `research/investigations/test-economy/lean-stage-budgets.md`).
- rejected: an agent proposed scaling only the wide row; the architect rejected it for the owner, because narrow builds on the slower CPU models would still pass the narrow cell and the 125 s line (data: `research/investigations/test-economy/lean-stage-budgets.md`).
- rejected: an agent proposed four rows of seconds for wide restores by the size of the estimate; the architect rejected it for the owner, because replays reported up to 12% of builds that had not slowed as the model grew (data: `research/investigations/test-economy/lean-stage-budgets.md`).
- replaced: A row of seconds for cold builds was on main; the architect changed it for the owner, because the model grew 2.8 times in 12 days and its six readings in 25 hours ran 3 to 4 times over the cells (data: `research/investigations/test-economy/lean-stage-budgets.md`).
- rejected: an agent proposed scaling the cold budget by module count or source bytes; the architect rejected it for the owner, because time grew 5.5 times against 2.8 times the modules, so heavier proofs read as slowness (data: `research/investigations/test-economy/lean-stage-budgets.md`).
