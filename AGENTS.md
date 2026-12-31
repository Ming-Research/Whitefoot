# Whitefoot — agent instructions

Whitefoot is a programming language designed as a harness for AI agents.
Accepted programs make memory corruption, data races, uninitialized reads,
silent overflow and every other unproved partial operation unrepresentable:
each partial operation is admitted only after machine proof of its domain,
with no writer-accessible unsafe escape or runtime trap. Acceptance uses no
SMT; automatic derivation is specification-fixed, deterministic and
terminating, and no timeout, machine speed, solver state or work budget
selects acceptance. Harder proofs arrive as explicit finite `use` steps inside
a local `invariant`, checked as written. Proofs are erased before lowering and
may authorize check removal, optimization and parallel independence without
adding runtime branches, locks, dependencies or scheduling edges.

## Project goal

A serious research compiler: general enough to implement the real language,
clean enough to evolve, and able to compile nontrivial programs so semantics
and performance ideas can be tested quickly; not an untrusted-input service or
a stable LLVM-scale product. That means one general implementation path,
compiler-independent correctness tests where they help, useful diagnostics,
an executable backend, and real programs that expose language and compiler
weaknesses.

First priorities: reach the next meaningful end-to-end language or
performance experiment, then preserve semantic correctness and required
safety checks. Work that does not help compile a real program, test a
language rule, measure a compiler idea or remove the immediate blocker to one
of those is probably not the next work.

## Authority and reading

The active specification, `spec/kernel-spec.md` followed by
`spec/kernel-appendix.md` ([specification and test
integrity](#specification-and-test-integrity)), including its normative worked
example, defines the language and toolchain judgments, and the conformance
results state what the compiler implements. Compiler behavior, tests, the
Lean model under `proof/`, archived code and design prose do not define the
language.
`design/constitution.md` owns purpose, objectives, tradeoffs and conditional
design principles.

The research record is `research/investigations/<name>/` and
`research/experiments/`. A claim cites the specification, a conformance case,
a measurement under `research/experiments/`, a design under
`research/investigations/`, or a design-tree decision where the
[citation boundaries](#citation-boundaries) permit. `archive/` keeps
superseded material frozen; `archive/done/` is not written to or cited.
Words such as *validation* or *ratification* in language and design artifacts
describe evidence, not a workflow step.

## How work proceeds

- Before a material choice, also read the relevant constitutional aims; the
  constitution's
  [compatibility clause](design/constitution.md#article-6-evolve-everything-here-may-change-as-the-grounds-change)
  decides when compatibility starts to count.
- `research/README.md` holds the method for attributing a performance loss or
  proof cost and for agent writer trials.
- If you change the parameters of a shared definition or theorem, after the
  usual merge of `main` before review, search the entire revision of `main` you
  just merged for every use of each affected name (including its old spelling
  if renamed). Check each use in the merged result against the new parameters,
  especially in files added to `main` since the branch was created, even if
  they merged without conflicts. Fix all known omissions together before
  requesting the usual checks. This adds no merge or round of checks.
- The completion report also shows every specification change rule by rule,
  with its before and after behavior and the card that selected it or why it
  needed none.
- A change that makes some form pass or fail changes that entry of the manual
  (`docs/manual/`) in the same change, and the completion report names the
  entries changed (review item V4).
- Programs in this repository were written to exercise the compiler
  (decision `language-choices-are-made-on-merits` in
  `design/decisions/language.md`): a program that fails still witnesses a
  gap, and measuring a change's effect on them is still evidence.
- **Fix or record what you notice**, and list each item in the PR's *Found
  along the way* section. `make static` requires every Rust source file under
  `compiler/src/` over 4,000 lines to be listed in
  `.github/oversized-sources.txt` with the key of the status board item that
  records its split.
- `make design-ready` also requires a new `spec/log.md` entry for a
  changed specification.

## Branch and main boundary

Whitefoot's extra merge preconditions:

1. The gate draws its groups from the root `make check` inventory: the compiler build, Rust type/lint
   checks, maintained compiler/runtime/program tests, specification and
   guidance checks, conformance structure and coverage, and the full native
   conformance adapter. Formatting and Rust API documentation are authoring
   commands, performance comparison is the measurements of `measure.yml`, and
   research is never a gate dependency. `make check-groups` lists the groups and
   [Checks](#checks) says where each runs. The pre-merge gate runs static and
   the groups selected by changed paths for engine and automatic PR
   checks. It judges the exact candidate and its recorded merge base.
   The weekly run on main runs the whole inventory, which covers the groups
   an engine merge left out.
2. Each specification change is recorded in `spec/log.md`.
3. When the merge changes the concurrent map's runtime or its test,
   `map-sanitizers.yml` passes on the exact revision being merged.
4. `sanitizers.yml` and `io-hosts.yml` pass on the exact revision being
   merged wherever its change from its merge base with `main` touches a path
   their jobs read; `.github/change-scope.sh` names those paths and decides,
   and a run whose change touches none passes saying so. The sanitizers
   report nothing on an accepted program
   ([sanitized builds](design/decisions/compiler/command-line/sanitized-builds.md), decision
   `sanitizers-run-in-their-own-workflow`). Both run whole on each push to
   `main` that is not an engine merge and every week in `weekly.yml`, which the
   engine starts and which covers an engine merge, since the engine checked its
   commit by hand before merging it. The owner decided the narrowing on
   2026-11-26, because the sanitizers had failed in none of 38 merge checks,
   each check spent 6 to 7 minutes on each of the two workflows, and two of
   every three merges changed no compiler code.
5. If the merge changes the active specification or conformance evidence, the
   pull request states what changed and its selection ground, answered
   against the exact revision being merged. The specification's bytes are its
   identity, the released archives are immutable, and git is the history.
6. When the merge changes the specification, `proof/`, the conformance
   cases, `lib/std/process/module.wfm` or either program whose bytes the Lean model states
   (`tests/programs/bound_context_block_end.wf` and `tests/programs/heap_run.wf`), `proof.yml` passes on the exact revision being merged.

**Conformance evidence** is `tests/conformance` case source and manifest
content, its runner and adapter, gate-integrity tests, and any collection or
invocation wiring that can change which cases run or how their results are
read.

## Specification and test integrity

- The active specification is `spec/kernel-spec.md` followed by its appendix
  file `spec/kernel-appendix.md`. Its bytes are the two files' concatenation. It is
  editable on a work branch; released `spec/kernel-spec-vN.md` archives are
  immutable, and `compiler/build.rs` derives the active identity from those
  bytes. Neither file carries a version and an amendment adds no archive, so
  two branches never write the same line to claim a version. A branch's
  amendment lands as one change:
  1. Edit the rules under the bullets below.
  2. In the same change, add the `spec/log.md` entry at the top, headed
     `## <date> <title>` with no version, naming every rule added, changed or
     retired. Existing entries stay as written, and merging `main` keeps both
     branches' entries (`spec/log.md` merges with git's union driver), the
     branch's first.

  An entry's version is derived from its place in the log:
  `sh .github/spec-version.sh` prints the active version and `--list` every
  entry's, counting up from the nearest entry below that names one (an entry
  names a version only to start a major version such as `v1.0`). Cite a new
  amendment by its date and title until it merges and by its version after.
  A milestone is archived by a separate change that edits no rule and adds
  `spec/kernel-spec-<version>.md`, a copy of the active specification's bytes.

  `make static` verifies the title, the log's entries and the archives, and
  `make design-ready` requires the new entry. A spec/compiler discrepancy is
  a technical defect; implementation convenience never selects language
  behavior.
- State each normative fact once; use rule-ID cross-references elsewhere.
  Rule IDs have one definition and bracketed references resolve. Express
  conditions as total positive rules or table data, without exception clauses.
- Surface names label checked invariants. Do not borrow backend terms naming
  lowering consequences; borrow another language's convention only after
  comparing and recording semantic differences, and only when meanings match.
- When the spec changes, bring everything derived from it to the newest version
  in the same work: conformance cases and verdicts, the lexer/parser and
  generated syntax data, tests and docs, and the Lean model under `proof/` with
  its coverage list and proofs.
- Conformance verdicts and evidence change only with the specification;
  editing a verdict or regenerating evidence to go green is a governance
  breach. A compiler limitation, internal error, timeout or unimplemented
  feature is not a source-language rejection.
- A language gap is stated as its minimal semantic witness, apart from the
  compiler that exposed it. A project-local issue is fixed in the project, not
  by generalizing the language or compiler. A soundness defect is a
  correctness issue whatever the plan says.
- Specification requirements go in
  `tests/conformance/`, whole-program behavior in `tests/programs/`, and other
  implementation obligations in compiler or runtime tests. Formal tests never
  import `research/`; research may consume formal fixtures.
- Every Lean file under `proof/Whitefoot/` starts with `module`, imports with
  `public import`, and holds its text under `@[expose] public section`, so a
  change inside a proof rebuilds only its own file. A check that unfolds a
  definition of Lean's library, such as `decide` on strings, needs
  `import all` of the module that defines it. Without it the check can run on
  until memory is full instead of failing.

## Repository structure and hygiene

- Check the Rust compiler with `cargo test`, `cargo clippy` and the workspace
  `forbid(unsafe_code)` lint, never with a Python script that re-implements
  them or a script forked per spec version; Python belongs only to genuinely
  compiler-independent tooling.
- No active source, build, test or tool depends on `archive/`.
- `README.zh-CN.md` is the owner's Chinese translation of `README.md`: a
  change to either changes the other in the same change, and `make static`
  refuses a branch that changes only one.

### Document roles

- `README.md`: introduction and navigation; points to the user guide.
- `docs/guide/`: user documents for readers outside the project;
  `docs/guide/README.md` indexes the guides and owns the checked example
  convention.
- `AGENTS.md`: Whitefoot's goal, authority, process additions, approval and
  merge rules, integrity rules, checks and review.
- `docs/review-checklist.md`: the items a reviewer answers from the diff.
- `design/constitution.md`: complete statements of purpose, objectives,
  obligations, prohibitions, tradeoffs and their conditions; not
  conversations, progress, maintenance instructions, abbreviated labels,
  per-clause usage checklists or a selected mechanism presented as an
  inevitable consequence of the purpose.
- `spec/kernel-spec.md`: normative syntax, semantics, judgments, boundaries
  and examples; not compiler convenience presented as law or editing history.
  `spec/log.md` holds its change log.
- `docs/manual/`: the language manual, which says what Whitefoot code may and
  may not be written and shows each boundary with an accepted and a rejected
  program the gate checks; for the owner reviewing a change and for agents
  writing Whitefoot programs. It is in Chinese, the owner's one exception to
  English repository artifacts, under ASCII file names; it is the only such
  manual, and `docs/manual/README.md` indexes it and gives an entry's shape.
- `docs/safety-claims.md`: each safety claim with the specification rules and
  conformance cases it rests on, what the specification does not promise, and
  the trusted base; not a claim the specification does not state.
- `docs/ideas.md` and `docs/why-whitefoot.md`: candidate mechanisms and
  explanatory essays; not a work queue or invented measurements.
- `docs/articles/`: one idea each for readers outside the project, every
  program accepted or rejected as shown by the compiler revision the article
  names.
- `research/` and `governance/spec-evolution/`: questions, alternatives,
  designs, experiments, results and limitations; not a proposal presented as
  an implemented rule, or daily test implementations and inputs.
- `archive/`: superseded material kept frozen.

### Citation boundaries

- Technical claims point to the specification, source and cases, a relevant
  design, or reproducible evidence.
- The constitution, specification and essays stand without
  the design tree's decisions: they do not link to `design/decisions/` or use
  it as authority.
- Maintainer navigation (README, this file, the research index) may point to
  the design tree. Research records and PRs may cite decisions as historical
  rationale, not as language definitions or proof of an empirical claim.
- Historical references may name their historical versions; current guidance
  uses the active specification's stable path.

## Compiler rules

The compiler's implementation rules are its design decisions under
`design/decisions/compiler/` and `design/decisions/runtime/`. Exploratory
timing runs only when requested; measure build time apart from test and
program execution.

## Checks

- `make static`, run by the static group of `gate.yml`, which adds the
  conformance structure, the performance instrument and the compiler's
  lint check: repository invariants, the specification
  archives and rule form, the grammar and type tables, the host records,
  the table of cases showing which events end a reference against the
  specification and the manifest, the README and its translation changed together, prose
  integrity, guidance references, the manual's size limits (an example of 20
  lines, a file of 16 KiB, the whole of 160 KiB; the owner raises them), Rust
  sources under `compiler/src/` over
  4,000 lines listed in `.github/oversized-sources.txt`, the safety claims
  page against the specification and the conformance manifest, and the
  `design/skill` submodule's own tests. The wf-agents engine checks the design
  tree's form before it merges a work.
- `make check`, on the revision to merge: the static group plus the compiler
  build, tests, the conformance adapter and the runtime. Its corpus group
  compiles the example programs in `docs/guide/`, `docs/manual/` and both
  READMEs under the
  [guide's convention](docs/guide/README.md#writing-examples). `make check-groups`
  lists the groups. On a push to `main`, `.github/lot-check.py` verifies the
  successful `wf-agents check` the App identified by `WF_AGENTS_APP_ID`
  completed in the same second as the push or earlier. Lots publish it with
  `ci.full.publish_runs` enabled and batches always publish it. Each landing has the preceding
  commit and the recorded work head as its parents. A batch can end with
  one mend whose head and sole parent are the last landing. Reuse requires the push base
  and tip, manifest digest, ordered full workflow list and every hosted
  attempt's receipt to agree. Version 1 is all hosted. In version 2 only
  `proof.yml` may run on a machine, when declared in `ci.full.whole.workflows`
  and its SSH alias matches the repository variable `WF_AGENTS_PROOF_MACHINE`.
  Missing evidence makes the push run the checks.
  `gate.yml` and `io-hosts.yml` check a push to `main` without a verified record, a
  push to a branch with an open ready pull request, the opening or reopening
  of a ready pull request, the event of marking one ready and a manual run;
  any other push, a draft pull request's included, skips their checks, and
  marking a pull request ready reuses a successful manual run of the same
  workflow for its head. A push to one of the engine's trial branches
  (`wf-try/**`) starts none of the three. The gate also requires the same
  merge base with main. `gate.yml` runs the selected groups
  on Linux only while macOS is off (wf-gate-no-macos), and on macOS as well in
  a manual run started with `-f macos=true`, which a compiler release requires
  of its commit. Author dispatches, checked main pushes, the weekly run and releases
  run all groups. Its job `Gate on both platforms` requires every selected job
  to pass. The job `No temporary workflow` fails while a `tmp-` workflow file
  exists in the checked head, and while it fails the correctness groups and
  `Gate on both platforms` do not run. The result applies to merging the
  recorded revision at its recorded base. Rerun the gate if that base moves.
  On a full run, the success of `Gate on both platforms` is that
  revision's `make check`. It needs `python3`, `jq` and LLD on Linux
  (`ld.lld`).
- A push to a draft pull request skips the full check. While writing, use the
  focused checks below. After review passes, remove any `tmp-` workflow files
  before the full check. For a merge outside the engine, merge `main` into
  the branch, push, and start the full check on that exact head with the
  following commands.
  `gh workflow run gate.yml --ref <branch>`, `gh workflow run io-hosts.yml
  --ref <branch>` and `gh workflow run sanitizers.yml --ref <branch>`. Green
  on that head and review base is reused when marking the pull request ready. If a full check
  fails, verify the fix with a focused check as needed, have it reviewed, and
  run the full check on the new head. Each new head needs its own full check.
- When a task calls for a performance measurement, use the affected build
  or check's own timings for compiler or CI speed. If the task needs fresh
  timings of generated programs on the compute kernels, request
  `compute-regression` through `run_tests` before merge and report the result
  in the pull request.
- `make design-ready` runs in `design-readiness.yml`, which reuses a verified
  result on a push to `main`.
- CI only: `io-hosts.yml` (Linux io_uring and Windows IOCP) and
  `sanitizers.yml` (the corpus target's programs and running conformance
  cases, the cases also with `--par`, under AddressSanitizer with
  UndefinedBehaviorSanitizer and under ThreadSanitizer; any report fails it),
  each on the same revisions as the gate where the change touches a path its
  jobs read (`.github/change-scope.sh`), and whole on each push to `main`
  that is not an engine merge and in `weekly.yml`, which calls `gate.yml`
  (all groups, on Linux), `io-hosts.yml`, `sanitizers.yml` and
  `runtime-model.yml` on `main`'s head
  and which the engine starts once a week (`start_every` of `ci.nightly` in
  `wf-agents.toml`); the engine reads its runs and says `main` is red while
  the latest fails,
  `runtime-model.yml` in `weekly.yml` and on request, never a check of a merge
  (GenMC, a model checker, over every execution of small clients of the
  concurrent map and the shared objects; its header says what a failure means,
  and a branch that changes those protocols runs it from a `tmp-` workflow whose
  job `uses: ./.github/workflows/runtime-model.yml`),
  `map-sanitizers.yml` on every push to a PR that changes the concurrent map's
  runtime or its test (that test under AddressSanitizer and ThreadSanitizer, on
  the PR's head),
  `proof.yml` on every push to a PR that changes the specification, `proof/`,
  the conformance cases, `lib/std/process/module.wfm`, `tests/programs/bound_context_block_end.wf`,
  `tests/programs/heap_run.wf`, that
  workflow or its scripts for proof checking and cache cleanup, drafts included,
  and on such a push to `main` without a verified result (the Lean model's sentence coverage, proofs,
  theorem check, execution of cases in its fragment, grammar data against the
  specification's fences, lexical, grammar and GIVE-1 judgments against the
  manifest, and the restored-cache regression with Lake artifacts on the PR's head),
  the measurements `[ci.measure.<name>]` of `wf-agents.toml`
  (`compiler-compare`, `compare-firn`, `compute-placement`,
  `compute-regression`, `fast-check`, `firn-build`, `firn-bytes`,
  `firn-check-time`, `handoff-latency`, `hash-map-bench` and
  `interpreter-compare`: paired
  timing, run by `measure.yml` on the engine-only NUC when an agent or the
  owner names one, never on a push or a pull request; each is the file
  `measure/<name>`, and a compiler it builds is kept by
  `.github/measure-build-cache.sh`), and
  `io-bench.yml`,
  `compute-bench.yml` and `par-default-accept.yml` on request, on hosted
  machines, which are experiments and never a gate; their seconds carry the
  runner's noise. A comparison of a change against its base is a measurement
  the engine runs on the NUC.
- While an agent writes, the engine can send named tests and checks to
  the builder's installed copy of `.github/direct-check` over ssh.
  Each work keeps its own build. Direct `proof`
  checks the Lean modules changed since its last pass or the base and
  their imports. List the files a fixture reads during elaboration in
  `proof/fixture-inputs`, one repository path followed by its readers under
  `Fixtures`. Lake traces their bytes. A change to one counts as a change
  to its readers. Direct proof reports how many importers it deferred. It
  hands a build too wide for the machine to the hosted workflow.
  Before review the engine asks for `reach` from the base. It runs static,
  the other groups the gate selects and, when the change touches an input
  of the proof workflow, all five proof stages. Direct `static` names the
  script self-tests it leaves out when their inputs are unchanged. `reach`
  runs those tests too. Both leave the measurement lock and memory group
  tests to hosted CI. The hosted fallback for `reach` runs `static`,
  `runtime` and `proof` in `fast.yml`. Measurements, workflows,
  requests for job logs and checks before a merge stay hosted.
- For hosted requests the wf-agents engine (`wf-agents.toml`) starts `fast.yml` by hand to run
  the Rust tests and conformance cases an agent names, and the `static` and
  `runtime` groups and the Lean check `proof` (the stages of `proof.yml`, run
  on GitHub's machine and, where one fails, listing each Lean error's file,
  line and column) when named; a request names the commit to check, so an
  earlier commit of a branch is checked by a request of its own. GitHub restores
  separate test and lint builds that `fast-state.yml` saves on each push to `main`.
  A Lean check, fast or formal, starts from the kept build with the least left
  to rebuild among those of the checked commit's history, or else of main's.
  Fast checks keep their cold or broad builds, a failed one with the modules it
  finished, a stopped one of any size, and a passed one that started from a
  failed one; a newer one deletes those of the same work that it supersedes.
  `proof.yml` keeps a passed build of a run on main's ref, the check of a commit
  to merge included, but not a check before its turn. Formal checks start only
  from builds `proof.yml` kept. After a verified hosted or machine check,
  a push selected by `proof.yml` fills a missing hosted build on one runner
  with only `lake build --wfail` and keeps the build and module timings.
  A hosted save can fail with only a warning. Machine promotion is separate.
  A formal Lean check whose build is estimated at 300 s or more on one machine
  builds on eight; one last job puts their products together, runs the whole
  build and every other stage, and is the check's verdict. In a run the engine
  asked for, Lean's rejection of the code in one of the eight ends the check
  without that job. A waiting work's
  check before its turn builds on one machine, to leave runners to the lots.
  A fast one estimated at 600 s or more builds on six or three, by the jobs the
  runs of `fast.yml` hold, and its job `proof` joins the products and judges
  it. Where one of those machines did not pass, `proof` builds nothing more and
  reports the errors of all of them and the modules that are not built.
  The engine tells each full workflow the kind of its run in the input `kind`
  (`check`, `precheck` or `ahead`; `check` by default, so a run by hand is one),
  which `fast.yml` and the runs of `run_tests` never carry. `proof.yml` tells a
  check before a work's turn by it.
  Before a merge the engine checks the lot or assembled batch with `gate.yml`, `io-hosts.yml`,
  `sanitizers.yml`, `proof.yml`, `map-sanitizers.yml` and
  `design-readiness.yml` on the commit to merge. Each such run reports
  its results as JUnit XML; each file's header says how. It also starts
  `fast.yml` with the check `static` on that commit beside them
  (`first_checks` of `[ci.full]`), and a failure of that check cancels the
  runs still going. The engine may also start `proof.yml` early on the next
  queued lot's commit while the lot before it is checked; that run is never a
  pass. The lot's own check waits for it only when it was made on the same main
  tree and on works and heads that begin what is checked, and can then start
  from the build it kept; other early runs are cancelled. As a lot's check
  begins, the engine also starts the workflows that `earlier_commits` names in
  `[ci.full]` on each of the lot's commits before the last, so that the search
  for the work at fault finds them under way. While a work waits,
  the engine also runs the workflows that `precheck` names in `[ci.full]` on a
  throw-away commit before its turn; a pass there never replaces the check on
  the commit to merge, and such a run keeps no Lean build or module timings.
- Compiler releases: `compiler-release.yml`, dispatched when a downstream
  project needs a main commit that has a successful gate run with macOS jobs
  (started by `gh workflow run gate.yml --ref <branch whose tip is the commit>
  -f macos=true`), publishes that commit's compiler as release
  `wf-<12 hex digits>`, with `bundle_toolchain` as
  `wf-<12 hex digits>-bundled`, which carries clang and lld, or an unmerged
  commit's as experiment release `wf-exp-<12 hex digits>`, and
  `compiler-release-cleanup.yml` removes releases older than 30 days each
  week, keeping the newest lightweight release of main, every bundled
  release of main and each release `.github/compiler-release-keep.txt` names;
  each file's header gives the commands and contents
  ([downstream releases](design/decisions/development/releases.md), decisions
  `releases-are-made-by-hand-and-expire`, `bundled-main-releases-never-expire`
  and `pinned-releases-are-kept-by-name`).
Use the engine for direct checks and CI for all other builds, checks,
tests and measurements. Use the existing named
tests, checks and measurements where they give the result, including the
`proof` check for the Lean model. For a focused result they cannot give,
such as a compiler probe over a set of cases, commit a
`.github/workflows/tmp-<name>.yml` file with a push trigger that matches the
engine's trial branches.

```yaml
on:
  push:
    branches: ['wf-try/**']
```

A temporary workflow that runs compiled programs on Linux first runs
`sudo sysctl -w kernel.core_pattern=core`, as the gate does: the runner's
image pipes core dumps, which a core file limit of zero does not stop.

Name the file in `run_tests`, for example `{"workflows":["tmp-example.yml"]}`.
GitHub starts matching workflows when the engine pushes the commit to a
trial branch covered by the filter above. The request names which results
the engine reads. A matching push can start the workflow even if the request
omits its name.
The engine returns the first attempt's conclusion, job and step durations,
and printed logs. Print what the work needs to the log, including anything
also written to `$GITHUB_STEP_SUMMARY`.

Run heavy commands in the temporary workflow under
`perl .github/run-check.pl`, for
example `perl .github/run-check.pl <label> cargo test --manifest-path
compiler/Cargo.toml --profile gate --locked --offline --lib <filter>`.

CI runs heavy commands under `perl .github/run-check.pl <label> <command> ...`,
as the `make` targets do. It holds one host-wide lock,
leaves Cargo and the test harness at every available processor unless
`CARGO_BUILD_JOBS` or `RUST_TEST_THREADS` names fewer, prints the wall time
every 30 seconds and when the command ends, with the command's user and system
time on Linux and macOS, and stops a command after 30 minutes unless
`WHITEFOOT_CHECK_TIMEOUT` gives another limit in seconds, and where
`WHITEFOOT_CHECK_TIMEOUT_OVER_BUDGET` is set, as for the Lean build, no
earlier than that many seconds past the stage's budget, unless the Lean job's
deadline comes first (`.github/proof-check.sh`). It compares each
labeled stage with its budget in `.github/time-budgets.txt` without changing
the command's status. For each Linux stage and CPU model, count only runs of
that stage on that model that ended with `exit 0`. Once at least 20 such runs
are recorded, use the latest 50 or all available if fewer. Add 1.1 times the
maximum to its distance above the median, round up to 5 s, and apply a 10 s floor.
Models with fewer than 20 eligible runs have no column unless the owner adds
one. Unknown models use the stage's largest Linux budget, with a note.
No overrun fails a job. Windows rows keep their rule.
CI lists overruns in the budget step log. Gate also includes them in its job
summary. A missing row, an unreadable table or a timing collection error
fails the job. In a check requested by the engine, each stage job uploads
its stage seconds and budgets (`.github/junit.py stages`). The engine reports
overruns against the work before merge. Those reports do not block a merge.
On a self-hosted runner, inspect an existing lock owner's PID
instead of starting another heavy command, and after an uncatchable stop
inspect the recorded PID and command before removing a stale lock.
On a measurement host, hold the measurement guard's transition `flock` for
both the inspection and the manual removal of its host lock. The file is
`${lock}.measure/transition`, where `lock` is the check lock directory. If
`${lock}.measure` does not exist, create it with mode `0700` as the runner
user before taking the lock. Keep the transition file in place so that
guards and operators always lock the same inode. A measurement reservation
can outlive its recorded PID. Before removing it manually, confirm that its
writers have exited and that the directory still belongs to that reservation.
The measurement lock is a symbolic link to `${lock}.measure/active`; remove
the confirmed link itself. The guard checks and cleans up the detached record.

The architect is authorized to handle slow checks, timeouts and budget
changes under these rules. Examine what the change adds to the stage, the
job's slowest cases and its host. Fix any cause you can, and re-run once when
the cause is unclear. Report an overrun as runner variance when the change
plainly cannot account for it. Raise a budget only when the evidence justifies
the new value, and keep actual slowdowns visible. Recompute Linux values from
the recorded runs by the rule above. Windows raises add 10 s to the stage
and its group, if any. Lower a budget when a change makes its stage much
faster, and give a new labeled stage a budget.

The `gate` Cargo profile builds the Rust compiler
with optimization, debug assertions and overflow checks; it does not change
how WF source is compiled. `WHITEFOOT_TEST_TIMINGS=<scratch TSV>`
records the phases of the shared test helpers for a slow compiler test.

## Review

The completion review checks every applicable group of
[the review checklist](docs/review-checklist.md) for a change to code, tests,
the specification, gate wiring, the design tree or agent guidance, and
groups A, D and V when only research records or other prose changed. The released archives
`spec/kernel-spec-v*.md` are mechanically checked copies left out of the
reviewed diff.

Review changes to Lean definitions more closely than changes to proofs. For each change, compare the old and new definitions, quantifiers, acceptance conditions, trusted assumptions, reachable executions and conclusions with the specification. Give positive and negative examples that distinguish the two versions. Never weaken a definition, narrow its scope or make its assumptions impossible to satisfy just to complete a proof. Passing compilation and axiom checks cannot replace this review.
