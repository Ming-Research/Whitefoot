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
  along the way* section.

## Branch and main boundary

Whitefoot's extra merge preconditions:

1. Each specification change is recorded in `spec/log.md`.
2. If the merge changes the active specification or conformance evidence, the
   pull request states what changed and its selection ground, answered
   against the exact revision being merged. The specification's bytes are its
   identity, the released archives are immutable, and git is the history.

**Conformance evidence** is `tests/conformance` case source and manifest
content, its runner and adapter, gate-integrity tests, and any collection or
invocation wiring that can change which cases run or how their results are
read.

## Specification and test integrity

- The active specification is `spec/kernel-spec.md` followed by its appendix
  file `spec/kernel-appendix.md`. It is editable on a work branch; released
  `spec/kernel-spec-vN.md` archives are immutable. The change that amends it
  adds an entry at the top of `spec/log.md`, whose head says how. A
  spec/compiler discrepancy is a technical defect; implementation convenience
  never selects language behavior.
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

Use the named tests, checks and measurements of `run_tests` where they give
the result. For a focused result they cannot give, such as a compiler probe
over a set of cases, commit `.github/workflows/tmp-<name>.yml` with this
trigger and name it in `run_tests`, as in `{"workflows":["tmp-example.yml"]}`:

```yaml
on:
  push:
    branches: ['wf-try/**']
```

Print what you need to the log. Run heavy commands in it under
`perl .github/run-check.pl <label> <command>`, for example `cargo test
--manifest-path compiler/Cargo.toml --profile gate --locked --offline --lib
<filter>`; it stops a command after 30 minutes unless `WHITEFOOT_CHECK_TIMEOUT`
gives another limit in seconds. If it runs compiled programs on Linux, first
run `sudo sysctl -w kernel.core_pattern=core`. Remove the file before the full
check, which fails while one exists.

- If the task needs fresh timings of generated programs on the compute
  kernels, request `compute-regression` through `run_tests` and report the
  result in the pull request.
- A change to the protocols of the concurrent map or the shared objects runs
  the model checker from a temporary workflow whose job
  `uses: ./.github/workflows/runtime-model.yml`; no check of a merge runs it.
- List the files a Lean fixture reads during elaboration in
  `proof/fixture-inputs`, one repository path followed by its readers under
  `Fixtures`.

The `gate` Cargo profile builds the Rust compiler with optimization, debug
assertions and overflow checks; it does not change how WF source is compiled.
`WHITEFOOT_TEST_TIMINGS=<scratch TSV>` records the phases of the shared test
helpers for a slow compiler test.

## Review

The completion review checks every applicable group of
[the review checklist](docs/review-checklist.md) for a change to code, tests,
the specification, gate wiring, the design tree or agent guidance, and
groups A, D and V when only research records or other prose changed. The released archives
`spec/kernel-spec-v*.md` are mechanically checked copies left out of the
reviewed diff.

Review changes to Lean definitions more closely than changes to proofs. For each change, compare the old and new definitions, quantifiers, acceptance conditions, trusted assumptions, reachable executions and conclusions with the specification. Give positive and negative examples that distinguish the two versions. Never weaken a definition, narrow its scope or make its assumptions impossible to satisfy just to complete a proof. Passing compilation and axiom checks cannot replace this review.
