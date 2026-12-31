# Task completion review

Whitefoot's review items. The reviewer applies them together with the
owner-wide review procedure and checks; [AGENTS.md](../AGENTS.md#review) says
which groups a change gets, and merge conditions are in its
[branch and main boundary](../AGENTS.md#branch-and-main-boundary).

## How to review

Read the relevant [document roles](../AGENTS.md#document-roles) and the
definitions, callers or cases the change directly affects.

## A. Repository — every change

Source: [repository hygiene](../AGENTS.md#repository-structure-and-hygiene).

- [ ] **A4 — Whitefoot layout.** `AGENTS.md` is this repository's agent
  instruction file. The Rust compiler is checked with its native tools. No
  active source, build, test or tool depends on `archive/`. `README.md` and
  `README.zh-CN.md` change together.

## D. Documentation — changed Markdown, comments or examples

- [ ] **D1 — Constitution.** A constitutional change states complete clauses
  with their obligations and conditions; a chosen prohibition is not merely a
  report of current implementation behavior.
- [ ] **D2 — Citation boundaries.** Changed references obey the
  [citation boundaries](../AGENTS.md#citation-boundaries).

## C. Code and cases — changes under `compiler/`, `lib/` or `tests/`

Source: [compiler rules](../AGENTS.md#compiler-rules) and
[test integrity](../AGENTS.md#specification-and-test-integrity).

- [ ] **C4 — Safety boundary.** Inspect changed acceptance and proof paths for
  added Rust `unsafe`, weakened contracts, runtime substitutes for required
  proof, impossible-case returns, and timeout/fuel/heuristic acceptance limits.
  Changes to optimization facts retain acceptance and behavior with facts off;
  relevant evidence is supplied when those paths change. Flag a semantic
  safety question that local inspection and cases cannot settle for deeper
  review.

## L. Proofs — changes under `proof/`

- [ ] **L1 — Definitions and assumptions.** A changed definition, statement or
  assumption still says what the specification says. None was loosened,
  narrowed or made impossible to meet so that a proof passes: no check catches
  that.

## T. Specification and checks — changes to `spec/kernel-spec.md`, `spec/kernel-appendix.md`, `tests/`, the conformance adapter under `compiler/tests/conformance/` and its wiring in `compiler/tests/corpus.rs`, a Makefile or `.github/`

Source: [specification and test integrity](../AGENTS.md#specification-and-test-integrity).

- [ ] **T1 — Language evidence.** A specification amendment follows the
  steps in [AGENTS.md](../AGENTS.md#specification-and-test-integrity), whose
  title, change log entries and archives `make static` checks mechanically. The change declares
  its specification delta (rules, tokens, spellings, exceptions) and
  evidence/minimality selection ground. Affected cases/verdicts,
  generated syntax, compiler and documentation follow the amendment. For
  conformance changes, the PR explains the normative expectation and how the
  changed evidence tests it. The conformance runner checks unique rule IDs
  and resolving references; inspect semantic duplication, exception clauses,
  and whether non-authoritative review inventories match their normative
  definitions. An implementation gap, crash, timeout or unsupported feature
  has not been relabeled as normative source rejection.
- [ ] **T4 — Case admission and home.** Identify each added or changed case's
  protected property, meaningful failure and owning group. The home follows
  the property: normative requirements in conformance, complete program
  behavior in programs, additional implementation obligations in
  compiler/runtime tests. A WF fragment wrapped in `#[test]` or a new
  executable does not justify another case. Merge checks with the same
  observations.
- [ ] **T5 — Construction and execution.** Identify what each selected path
  builds and runs: compiler/profile, Rust/C test executable, WF compilation,
  native program, or other tool. Additional native builds/runs, configurations
  and repetitions protect a named observation; compatible construction is
  shared. A correctness invocation contains no exploratory timing protocol.
- [ ] **T6 — Research boundary.** Daily CI and the canonical gate have no
  direct or indirect dependency on research programs, scripts, fixtures or
  datasets. Inspect callers, imports, generated inputs and shared helpers,
  not only job names. Useful cases and necessary oracles are extracted into
  formal test ownership; the remaining research stays explicitly invoked.
  Moving a wrapper or copying a whole experiment is not sufficient.
  Check automated dependency-check coverage for changed executable paths;
  inspect dynamic or indirect paths it cannot resolve. Changed checking needs
  representative forbidden-dependency and allowed-citation controls. Keep
  normal complete checkouts; hiding or removing research is not enforcement.
- [ ] **T7 — Local/CI correspondence.** Ordinary correctness CI derives its
  groups from the same Makefile inventory and recipes as local `make check`;
  inspect changed selection, filters and callers for omissions or extra checks.
  Platform qualification and paired performance remain explicit separate
  responsibilities. Report the tested revision and actual groups; matching
  group names alone do not establish matching test selection.
- [ ] **T8 — Time budgets.** A new labeled CI stage has a row in
  `.github/time-budgets.txt` for each host it runs on. For each Linux stage
  and CPU model, count only recorded runs of that stage on that model that
  ended with `exit 0`. Once there are at least 20 such runs, use the latest
  50 or all available if fewer. The budget is 1.1 times the maximum plus its
  distance above the median, rounded up to 5 s, with a 10 s floor.
  Models with fewer than 20 eligible runs have no column unless the owner adds
  one. Unknown models use the stage's largest Linux value with a recorded note.
  CI lists overruns, and the engine reports them against the work before
  merge. A missing row, unreadable table or timing collection failure fails
  the verdict. Check that the architect justified each raise with evidence and
  followed the budget rules at the head of `.github/time-budgets.txt`. A change that
  makes a stage much faster lowers its budget.
  An overrun reported as runner variance names what the change adds to that
  stage and why it cannot account for the time. A stage kept within its budget
  by removing coverage is a weakened check.

## V. Validation and report — every change

Source: [branch and main boundary](../AGENTS.md#branch-and-main-boundary).

- [ ] **V3 — Specification delivery.** For specification revisions, the
  report shows the affected rules, their before/after behavior and the
  decision card that selected each or why it needed none. Conformance changes
  explain what changed and their selection ground. A PR marked ready has the
  owner's approval of every specification change it carries and a
  `spec/log.md` entry naming its rules.
- [ ] **V4 — Manual.** A change that makes some form pass or fail changes the
  entry of [the manual](manual/README.md) that states that boundary in the same
  change, and the completion report names the entries changed or says the
  manual does not state the form.

Existing checks: `git diff --check` for patch whitespace; `make static` for
repository invariants, the specification's title, change log entries and
archives (immutability and amendment shape), live spec references, cited review items, entry-document paths and
design-tree form; the gate's compiler groups and any
[focused CI step](../AGENTS.md#checks) for code. `make static`
does not check document purpose, anchors or the truth of a claim. The root
[Makefile](../Makefile) owns the full gate inventory.
