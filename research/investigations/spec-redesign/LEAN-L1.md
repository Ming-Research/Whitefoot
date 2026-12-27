# Part L1 of the Lean model: the machine of chapter 2

This record is no longer appended to and its tables are not updated: new
work writes `LEAN-L1/<item>.md` beside it. `proof/Whitefoot/theorems.txt`,
which it names, is removed; `proof/Whitefoot/open/` and `lake exe theorems`
say which statements are proved (#1802).

Item 489 (L1) began the Lean model of the redesigned specification: the
library `Whitefoot` in `proof/`, namespace `Kernel`, beside the model of the
active specification, `WhitefootProof`. It models chapter 2 of
`spec/next/kernel-spec.md`, the execution machine, and its interpreter. This
note records what the work kept of the older model, how the machine is run
on conformance cases before the tables have rows, and how large the model
came out per line of the specification, which serves the estimate of the
whole model. It is a design record and a measurement on the day it names; it
is deleted with `spec/next/` at the switch (C13).

## What of the older model is kept

```mermaid
graph LR
  K[kept and extended: the coverage check, the axiom check, the conformance comparison] --> N[Whitefoot]
  T[borrowed: the older lexer, parser and integer operations, as a provisional front end] -.L2 and L5 take over.-> N
  R[retired at the switch: the older interpreter, the checker model and its proofs] --> X[deleted with the active rules]
```

- `Coverage.lean` checks both models in two passes. The second reads the
  draft, cuts the data rows of the construct table and of the operation table
  into blocks of their own (`TABLE.construct`, `TABLE.operation`), and needs
  exactly one entry for every block in `proof/Whitefoot/coverage.txt`. While
  the model was being written an entry could be `pending ID Lk`; the check now
  takes only `rule`.
- `StandardAxioms.lean` checks the declarations of both libraries and of
  `Fixtures`, and fails when one of the three contributes none.
- `Theorems.lean`, new, checks `proof/Whitefoot/theorems.txt` against the
  built library: every closed `Prop` definition is a statement listed once,
  with its part, and a `proved` line names a theorem whose type is exactly the
  statement.
- `Runs.lean`, new, runs the new machine on the conformance cases of the
  older fragment. Since part L2 (`LEAN-L2.md`) it reads each case through
  L2's front end and runs the construct table's rows
  (`Whitefoot/Rows.lean`) under the provisional parameters of
  `Fixtures/FragmentRelations.lean`.

## How the machine runs before the tables have rows

Chapter 2 gives one step to each row of the construct table and computes
each value by a row of the operation table; the construct table has no rows
yet, and the grammar is chapter 3's and 4's. The machine is therefore generic
in its code: a program is any type with an instance of `Code`, which gives
its entry and the row at each of its points, and a row is a program over its
own accesses that does not see the store. The machine runs a program over the
program's own points and translates it into no other form.

Two kinds of code drive it, both outside the library in `MachineFixtures`:

- `Fixtures/Examples.lean`: scripts whose rows are probes, accesses and
  values written out, for the sample S1 of `SKELETON.md` and the worked cases
  of `CHAPTERS-1-2.md`. Each outcome is a `#guard`, so a wrong outcome fails
  the build. `Fixtures/Orders.lean` holds scripts of the same kind on the
  orders of an execution: which steps are shared effects, when an atomic
  statement counts as a handle, and which of several ends executes first.
- `Fixtures/OldFragment.lean` held provisional rows for the syntax tree of
  the older model's parser, computing integers with the older model's
  operations. Part L2 replaced it: the rows are now the construct table's
  (`Whitefoot/Rows.lean`), over L2's derivation tree, and
  `Fixtures/Provisional.lean` keeps only the parameters parts L4, L5 and L13
  will give, the older model's integer operations among them.

Run with `lake exe runs`, the machine takes every `run` case of
`proof/fragment-cases.txt` to its expected exit status and every `accept`
case to no stuck stop: on 2026-12-06, at the work's commit 96342aeab, 47 of
47 run cases and 43 of 43 accept cases, in 15.7 s on GitHub's Linux runner.
The other 823 run cases of the manifest wait for the parts whose rows and
grammar they need, as `SKELETON.md` plans.

## Three readings the machine makes

Where the text does not say how one of its sentences meets the machine's
steps, the machine takes a reading, stated in the doc comment of the
definition that makes it.

- **Where an atomic statement's one point falls.** SHARE-3 makes a statement
  one shared effect, taking effect at one point at which its reads and writes
  of the state take effect, while its guard and block execute in several
  steps. The machine takes effect at the step that ends the statement's wait
  (WAIT-2), which takes one place in the order of shared effects; the
  completion takes none. It makes the block's accesses of the state in the
  steps that follow, while no other statement holds the object, so
  happens-before puts a statement's completion before the next statement on
  the same object takes effect (`direct` in `Execution.lean`). A claim of
  another strand that executes between a statement's point and its
  completion comes after the statement and does not come before what follows
  the completion (`claimInsideStatement` in `Fixtures/Orders.lean`). Neither
  SHARE-3 nor EXEC-4 says which steps of a statement its point orders; the
  item that owns chapter 12 may state it.
- **Exhaustion stops the whole execution.** EXEC-8 lists meeting exhaustion
  as one strand's stop, and STOR-8 line 3 says exhaustion of the heap ends
  the program. Once the trusted base says that the next step of some strand
  that has not completed meets exhaustion, no strand takes a further step
  (`stepStrand`, `AllocationTotal`), so no other context can end the
  execution with a status after it (`exhaustBesideAnEnd`).
- **A return leaves no value whose release does work.** A handle ends only
  when a close or a release consumes it (EXEC-2, EXEC-3), and chapter 2
  states no step that ends a handle left in a binding of an activation that
  returns, or in a result no destination receives. The machine takes such a
  return as not defined (`applyControl`). The construct table's return row,
  which part L2 executes (`sourceRowOf` in `Whitefoot/Rows.lean`), gives a return
  no access beyond its expressions' and makes the releases of the scopes it
  leaves before its edge to the return sink; which places those are is the
  release parameter that STOR-3 and LIV-1 (part L4) give. Part L4's
  `releaseParam` builds it from its analysis, but nothing reads a body and
  its analysis off L2's derivation tree yet, so the cases run under the
  provisional parameter, which releases nothing, and the reading stands for
  a binding whose release does work; the return that ends the execution is
  not checked (EXEC-8).

## Density

Measured on 2026-12-06 over the library as the work's head has it. A Lean
line is a line of
`proof/Whitefoot.lean` and `proof/Whitefoot/*.lean` that is neither blank
nor only comment, doc comments included in the comments; a specification
line is a counted line of a block as `Coverage.lean` cuts it.

| Quantity | Value |
| --- | --- |
| Lean lines of the library | 886 |
| counted lines of chapter 2 (10 rules) | 51, of which 10 are `Rejection: none.` |
| Lean lines per counted line of chapter 2 | 17.4 (21.6 per line that states behavior) |
| Lean lines per rule of chapter 2 | 89 |
| statements of part L1 | 7, 58 lines with their one proof and the definitions they use |
| fixture and tool lines beside the library (`Fixtures/`, `Theorems.lean`, `Runs.lean`) | 875 |

For comparison, the older model formalizes 679 lines of 34 rules (1,183
counted, 504 listed outside) in 13,053 Lean lines counted the same way, about
7,500 of them in the proof files.

The estimate of the whole model is not a measurement. Chapter 2 carries the
machine every later part reuses (the store, strands, scheduler and
interpreter), so its density is an upper figure for the definitions of the
other chapters; the older model's definitions, about 8 Lean lines per
formalized line, are a lower one. The active specification has 4,068 counted
lines in 165 blocks; the draft has 2,030 in 136 blocks today, 873 of them in
the appendices' three rules, mostly declaration records. If the redesigned
specification ends near the active one's size, its definitions take between
about 33,000 and 71,000 Lean lines, and the proofs come on top: in the older
model they were about 1.4 times its definitions.

## What EXEC-7 line 3 leaves out

EXEC-7 line 3 said that two executions that receive the same inputs in the
same order execute every context identically. As written it is false in
three ways, and the statement `InputsDetermineContexts` was written to close
each gap:

- Of an execution with a race it is false, since two writes of one place by
  different strands are ordered by no input; for an accepted program SAFE-3
  excludes races. The statement took the absence of a race in both
  executions as a premise.
- Exhaustion is not among EXEC-7's inputs (SCOPE-3). The statement took one
  and the same trusted base for both.
- When one context ends the execution while another has steps left, how far
  the other has got is fixed by no input (EXEC-7 line 2, EXEC-8 line 2). The
  statement concludes that each context's steps in one execution are a prefix
  of its steps in the other, the same where it completed in both, and that
  the observable behavior is the same.

The first two premises do not close their gaps, and the machine needed two
changes before any premise could: `research/investigations/l1-determinism/`
gives the scripts that show it and the statement and rules that replaced
these premises.

That last part holds because the step that ends the execution is a host
execution event: it takes its turn in the order of host effects, so the
inputs fix where the end falls among other contexts' host calls (the script
`endCutsShort` shows both orders). The model's orders are finite lists that
the interpreter may run past, so the statement also takes as a premise that
the inputs name every ordered effect of both executions (`OrdersCover`).

Whether the sentence should state these premises and the prefix was left to
the item that owns chapter 2; this work changed no rule.
