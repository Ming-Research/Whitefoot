# Part L2 of the Lean model: the lexical structure, the grammar and the construct table

This record is no longer appended to and its tables are not updated: new
work writes `LEAN-L2/<item>.md` beside it. `proof/Whitefoot/theorems.txt`,
which it names, is removed; `proof/Whitefoot/open/` and `lake exe theorems`
say which statements are proved (#1802).

Item 490 (L2) models chapters 3 and 4 of `spec/next/kernel-spec.md` and the
worked example EX-1 in the library `Whitefoot` (`proof/`, namespace
`Kernel`), and states part L2's statements. This note records the gaps of the
draft the work filled, the readings the model takes, how each disagreement
between the model and the conformance cases was resolved, the ledger lines
that wait for the draft front end, what exercises each construct row, how
large the model came out, and what item 504 measured before the statements'
proofs and how it proposes to split them. It is a design record and a
measurement on the day it names; it is deleted with `spec/next/` at the
switch (C13).

## What the part holds

```mermaid
graph LR
  B[bytes] --> S[Segments.lean]
  S --> L[Lexer.lean, Literals.lean, Terminals.lean]
  L --> D[Grammar.lean, Analysis.lean, Derive.lean]
  D --> R[Render.lean]
  R --> G[Delivery.lean: GIVE-1]
  D --> F[Forms.lean: the judgments that need a context]
  D --> C[Constructs.lean, Rows.lean: the construct table on L1's machine]
```

- `Front.lean` judges a record by its segments, then derives it whole
  (`judgeRecord`); `Render.lean` gives the canonical rendering it is compared
  with byte for byte.
- `SyntaxStatements.lean` holds the original eighteen statements and the
  twelve statements added to join the proof pieces. `Whitefoot/theorems.txt`
  records all thirty as proved.
- `lake exe syntax` (`proof/Syntax.lean`) compares the grammar data with the
  draft's fences, checks strong LL(2) and judges every case of the overlay
  that `.github/check-spec-next.py --overlay` writes. `Overlay.load`
  (`proof/Overlay.lean`) has the script write it and reads it, for this
  program and for `lake exe runs` alike. The stage `proof-syntax` of
  `.github/proof-check.sh` runs it, in `proof.yml` and in the fast
  workflow's check `proof`.
- `Fixtures/Syntax.lean` probes each lexical defect kind, the literal
  judgments, EX-1 and the context judgments; `Fixtures/Rows.lean` runs
  programs through the construct rows; `Fixtures/Provisional.lean` holds the
  parameters parts L4, L5 and L13 will give.

## Reading an infix operand through a reference

`Whitefoot/ReferentOperand.lean` states three further results for the
construct rows (#1257), proved in `Whitefoot/SyntaxProof/ReferentOperand.lean`.
`InfixReadsReferent` follows `withExpr` on `a op x^` [GRAM-13, TYPE-7].
Either evaluation stops before the operation with a different reason
from any Domain error, or running `a` alone with `finishAtom` gives the
first operand and the store in which two reads supply the second operand.
The induction pairs two continuations of the same atom, place or path.
Both receive the same value, store and events, including after a move.
The first read selects the binding of `x`, the second the place
it names. Each goes through the executing member's copies [WAIT-2].
`atomKeepsStore` checks for consumption in the first atom, including in
subscript offsets. When it holds, the reads see the initial store.

`StepStuckAtDomain` follows a ready strand at a phase-zero `set` with
that right side, a first atom that keeps the store and an operation
implemented by `tableOperation`. The first operand is the value obtained
by `firstOperandAt` from the source at the running frame's point. That
evaluation leaves the initial store intact. With no copies, the second operand is
`rootHeld` at the binding's referent root [STATE-1]. A stop with the
operation's Domain error implies the selected row's Domain is false there,
since neither writing the target nor taking the assignment's edge can
report that error. Other statement continuations are outside this result.
`DivisionStuckOnlyAtZero` specializes it to division. An unsigned referent
known to be nonzero thus rules out this stop without a premise about the
whole run. [Part L5](LEAN-L5.md#domain-failures) gives the signed case.

`Whitefoot/FirstCaseProof/DivisorRead.lean` checks the site at the started
context's assignment in the guarded division variant and its absence in
the original program. In the unguarded variant it derives a zero divisor
from the stop on `divisionStuckSchedule` and compares it with a direct
read of the same root.

## The draft's gaps the work filled

The owner's answer draft-defects (option 1) filled the draft's gaps by the
active specification's meaning:

- FORM-5's literal table gained the `unit` literal.
- Chapter 6 gained CONST-1 with its `const` fence, which GRAM-3's `targ`
  uses; the chapter 6 rules item (PR663) then wrote the rule's text in full
  with the same fence, and the merge takes its text. Its `"[0-9]+"` keeps
  GRAM-1's sentence on the grammar's one pattern predicate, which chapter 11
  had dropped with `proof_use`'s decimal multiplicity.
- GRAM-5 gained `truth_apply`, the code form that applies `band`, `bor`,
  `bxor` or `bnot` to atoms, with its construct row and GRAM-9's forbidden
  start.
- GRAM-9's table lost its `range_binder` row: chapter 10 made a range
  binder's endpoints affine expressions.
- REL-1's `clause_op` takes the six comparisons through `compare_op`, as the
  active specification's does. Written out again, they escaped FORM-2's
  spacing of a `<` or `>` that `compare_op` selects, so `requires i < n;`
  rendered as `requires i<n;`, and every case whose relation writes either
  differed in its rendering (tmp-l2 run 47810229755).

## Readings the model takes

- Attribution is outside. Which rule a rejection cites, its place, payload
  and expected terminals, which of several defects comes first, and the
  stage that judges it change no verdict and no run; they are listed
  `outside` with that reason (#352's conclusion leaves diagnostics outside the
  proof's target; the owner's answer diagnostic-attribution, option 1). The
  model reports, for a failing record, the class of the judgment that failed:
  raw formation, terminal membership, literal value, derivation or rendering
  (`SyntaxClass`).
- GRAM-6, GRAM-8, GRAM-12, GRAM-14 and GIVE-2 need facts of later parts: the
  class of a condition's type, what a callee resolves to, a named const's
  value, an integer bound, a delivery's mode and type. They are judged under a
  `Context` (`Forms.lean`) whose fields name the part that gives them, and
  probed under contexts written by hand; their 36 cases wait for parts L3
  and L13.
- The construct rows run on L1's machine with the later parts' facts as
  parameters (`RowParams`; the owner's answer executable-construct-rows,
  option 1): an operation row's value (L5), a callee's resolution (L13), the
  places an edge releases with each one's walk and a field's path step (L4),
  and a propagated value's outcome (L6, ERR-3). The provisional parameters
  first computed integers with the older model's operations and `==` and
  `!=` by part L3's value equality (`eqValue`, OP-16); part L5 (item 493),
  which merged later, replaced the operations by its table's rows
  (`tableOperation`), and part L6 (item 494), which merged later, gives a
  propagated value's outcome by its reading `forwardOutcome`, with the
  prelude's `Result` tags until parts L3 and L13 resolve the enum. They
  still resolve the callees the fragment's cases call, release nothing and
  give no field a step, until parts L13 and L4 give theirs.
- Part L4 (item 492) changed L1's machine in three places (decision
  machine-records-what-ownership-reads), and this work, which merged second,
  fitted the rows to them, as the owner directed. An edge that leaves scopes
  is a `scopeExit` naming every binding of those scopes, which the machine
  records as leaving scope, with the releases the parameter gives, each with
  its walk; a return makes its releases the same way and names no binding,
  since the return itself records the activation's bindings. A row that
  writes a reference to a binding needs nothing more: the machine records the
  places it selects. A referent step reads through what the variable holds
  by L4's `derefStep`: a plain reference's place, or a range reference's
  element at the offset of the subscript that must follow it. L4's
  `releaseParam` (`Interface/Constructs.lean`) builds the release parameter
  from its analysis; what reads a body, its analysis points and the scopes an
  edge leaves off L2's derivation tree is not written, so the cases still run
  under the provisional parameters. A borrow whose place ends in a range
  forms a range reference (`withRun`): of the elements L4's subscript cell
  places in the storage, or of another run's own elements [REF-4].
- An `invariant_stmt` and its proof uses are erased: control passes over
  them (`firstRunnable`).
- A `set` is an in-place update when its right side calls with the target
  place as first argument (`isInPlaceUpdate`); both rows execute alike, and
  OP-12 judges the update's result condition.

## Disagreements with the cases and their resolution

Each class `lake exe syntax` found, on the overlay of the day:

| Class | Cases | Resolution |
| --- | --- | --- |
| a relation's `<` or `>` rendered attached | every case that writes one | the draft: `clause_op` takes `compare_op` (above) |
| `-1_u8` judged as having no literal shape (FORM-5) while the case cites FORM-7, which the active specification and the compiler give | 1 | the draft: FORM-5's integer sentence restated FORM-7's sign and range conditions; it now leaves them to FORM-7, and the model's integer shape admits a `-` for every suffix (tmp-l2 run 47835641885 showed the difference) |
| a tab rejected as FORM-8's control byte, the ledger citing FORM-2 | 1 | the ledger: `x-form-form2-tab-indent` targets FORM-8, which FORM-2's first line merges into |
| a std::snapshot capture rejected by HOLD-1, which retires whole | 4 | the ledger: removed, `capability-retired`, as T8-HANDOFFS proposed; `t3.jsonl` of the T3 ledger (PR661) holds these four, and this work's 19 rows of the held clauses (the owner's answer retired-syntax-ledger) beside them, as its record `T3-TARGETS.md` section 8 expects |
| a contract definition `a *wrap 3_u64`, which no relation derives | 1 | the ledger: `x-base64-rfc-vectors-run` is replaced by a copy writing the exact product, which the draft front end accepts |
| a contract definition `x / 2_u64`, which no relation derives, while the T3 ledger (PR661) targeted REL-5 | 1 | the ledger: `fn8-neg-requires-partial-op` targets REL-1, a destination of the FN-8 it cites |
| a reserved name as a binder or field, TYPE-6's under OP-7 | 3 | ready lines below |
| a bare value as a range guard, or a call as a range endpoint, REL-5's | 5 | ready lines below |
| a certificate step chapter 11 retires (a decimal multiplicity, a bare name or a multiplied name), which `proof_use` does not derive | 30 | waiting for the switch: `CHAPTER-11.md` lists them among the sources that change with it |

Six further cases write a retired step and already expect a rejection whose
rules admit a failed derivation: the two `gram4-neg-*` cases of a
multiplicity, three `inv1-neg-*` cases and
`fn8-neg-grow-vector-free-after-push`.

The reserved-name and REL-5 classes are rejections the draft's text moves
from a syntactic rule to a later stage, which the draft front end does not
reach yet: the ledger test reached FORM-3, GRAM-5 and GRAM-9 on them (fast run 47814223214).
The ledger holds an entry only where the draft front end reaches its target,
so their lines wait here, and `proof/Whitefoot/waiting.txt` lists the cases
with the rule the draft's text cites, which `lake exe syntax` compares them
with. The retired steps' cases are listed there with GRAM-4, the rule of
`proof_use`, until their sources change at the switch: 21 of them, since the
T3 ledger (PR661) removed nine `prf1-*` cases, each replaced by a case that
writes the comparison step, which the draft front end derives.

### Ready lines

Each moves into the ledger file named when the draft front end judges the
named rule as the draft's text does, and its line in
`proof/Whitefoot/waiting.txt` goes with it.

In `tests/conformance/next/ledger/t5.jsonl`, replacing the entries there,
when the draft front end judges reserved names in TYPE-6's inventory [OP-7]:

```
{"id": "form3-neg-counted-operation-name", "target": {"kind": "reject", "rule": "TYPE-6"}, "rules": ["TYPE-6", "OP-7"], "class": "renumbered", "why": "Only the cited rule changes, the verdict stays reject: OP-1 splits among OP-17 and OP-7, and OP-7 holds the reservation; `cvt` is a reserved name, the dotless spelling of an operation family [OP-7], and a loop binding is a covered role, so TYPE-6's inventory rejects it [OP-7]; as a lower word it satisfies IDENT, so it derives and no FORM-3 condition fails."}
{"id": "form3-neg-counted-mode-name", "target": {"kind": "reject", "rule": "TYPE-6"}, "rules": ["TYPE-6", "OP-7"], "class": "renumbered", "why": "Only the cited rule changes, the verdict stays reject: OP-1 splits among OP-17 and OP-7, and OP-7 holds the reservation; `checked` is a reserved name, a mode word [OP-7], and a loop binding is a covered role, so TYPE-6's inventory rejects it [OP-7]; as a lower word it satisfies IDENT, so it derives and no FORM-3 condition fails."}
```

In `tests/conformance/next/ledger/t8.jsonl`, replacing the entry there, at
the same time:

```
{"id": "form3-neg-nearest-field", "target": {"kind": "reject", "rule": "TYPE-6"}, "rules": ["TYPE-6", "OP-7"], "class": "renumbered", "why": "Only the cited rule changes, the verdict stays reject: `nearest` is a reserved name, a mode word [OP-7], and a field is a covered role, so TYPE-6's inventory rejects it [OP-7]; as a lower word it satisfies IDENT, so it derives and no FORM-3 condition fails."}
```

In `tests/conformance/next/ledger/t8.jsonl`, the first replacing the entry
there, when the draft front end derives relations by chapter 10's grammar and
judges REL-5:

```
{"id": "gram9-neg-range-binder-call", "target": {"kind": "reject", "rule": "REL-5"}, "rules": ["REL-5", "REL-1", "REL-2"], "class": "renumbered", "why": "Only the cited rule changes, the verdict stays reject: a range binder's endpoints are affine expressions, which admit a call [REL-1], and GRAM-9 restricts neither endpoint, so the source derives; a function's result is no value REL-2 admits, so REL-5's first condition rejects the call in the semantic stage."}
{"id": "range1-neg-bool-guard-integer", "target": {"kind": "reject", "rule": "REL-5"}, "rules": ["REL-5", "REL-1"], "class": "renumbered", "why": "Only the cited rule changes, the verdict stays reject: a guard is a relation, and a relation may be one affine expression alone, so the source derives [REL-1]; an integer read alone is no atom REL-1 admits, so REL-5's first condition rejects it in the semantic stage."}
{"id": "range1-neg-bool-guard-reference", "target": {"kind": "reject", "rule": "REL-5"}, "rules": ["REL-5", "REL-1"], "class": "renumbered", "why": "Only the cited rule changes, the verdict stays reject: a guard is a relation, and a relation may be one affine expression alone, so the source derives [REL-1]; a Bool read alone is no atom REL-1 admits, so REL-5's first condition rejects it in the semantic stage."}
{"id": "range1-neg-bool-guard-compound", "target": {"kind": "reject", "rule": "REL-5"}, "rules": ["REL-5", "REL-1"], "class": "renumbered", "why": "Only the cited rule changes, the verdict stays reject: a guard is a relation, and a relation may be one affine expression alone, so the source derives [REL-1]; an integer sum alone is no atom REL-1 admits, so REL-5's first condition rejects it in the semantic stage."}
{"id": "range1-neg-bool-guard-bare-bool", "target": {"kind": "reject", "rule": "REL-5"}, "rules": ["REL-5", "REL-1"], "class": "renumbered", "why": "Only the cited rule changes, the verdict stays reject: a guard is a relation, and a relation may be one affine expression alone, so the source derives [REL-1]; a Bool read alone is no atom REL-1 admits, so REL-5's first condition rejects it in the semantic stage."}
```

## What exercises each construct row

`lake exe runs` runs the 47 run and 44 accept cases of the older fragment
through these rows; `Fixtures/Rows.lean` runs a program for each row the
fragment's cases leave out, and its `#guard` checks the program's exit
status, which depends on the row's step.

The same run evaluates part L7's relations on these rows. `RelRead.lean`
reads each requirement, postcondition, loop header invariant and invariant
statement off the derivation tree as L7's tree, and the rows' walk carries
the loop headers and invariant statements a transfer passes (`Passed`,
`sourceRowWith`), so that L7's monitor knows at each step what is owed.
LEAN-L7.md records what it evaluates. A monitor that finds every instance
true cannot tell a reading that weakens a relation from a right one, so
`Fixtures/RelRead.lean` reads each form REL-1 derives through the front end
and compares what `RelRead` gives with L7's tree written by hand.

| Row | Exercised by, or the part it waits for |
| --- | --- |
| `ordinary_let_rhs`, `return_stmt`, `literal`, `place` | every run case |
| `propagate_let_rhs` | the propagation probe, on success and on failure |
| `value_if` | the value conditional chain probe |
| `value_match`, `give_stmt` | the value match probe |
| `let_stmt` result list | the result list probe |
| `let_stmt` destructuring | the struct destructuring probe |
| `set_stmt` | the counted loop probe |
| `set_stmt` in-place update | the in-place update probe, `set x = ineg.wrap(x);` |
| `expr_stmt` | the exchange probe, `swap(...)` as a statement |
| `if_stmt`, `continue_stmt`, `for_stmt`, `infix_tail` | the counted loop probe |
| `match_stmt` | the integer match probe, a literal arm and the else arm |
| `loop_stmt`, `break_stmt` | the ordinary loop probe |
| `invariant_stmt`, `proof_use` | erased: the ordinary loop probe runs past one with a proof block |
| `atomic_stmt` | part L12 |
| `atom` move | the in-place update probe, `let kept = move code;` |
| `borrow_expr`, `psuffix` referent | the borrow probe |
| `psuffix` field, `psuffix` payload | part L4, the path step of a field |
| `psuffix` field that names a measure | `Fixtures/MissingStepsTesting.lean`, by `RowParams.measure`: an array's length, a run's, and words a struct stores |
| `psuffix` subscript | the array probe, `a[2_u64]` |
| `psuffix` subscript with a range tail | `Fixtures/PartEdges.lean`, runs formed from an array and from another run |
| `psuffix` subscript of a range step | `Fixtures/MissingStepsTesting.lean`, `v[lo..hi][i]` read, written and borrowed |
| `expr_stmt`, `return_stmt` result list that makes a handle | `Fixtures/UnboundHandlesTesting.lean` |
| `return_stmt` result list that holds a call | `Fixtures/CallForms.lean` |
| `call` of a function | the propagation probe |
| `call` of a supplied or host function | `Fixtures/CallForms.lean` |
| `call` of an operation row | the in-place update and array probes |
| `truth_apply` | the in-place update probe, `band(negated, small)` |
| `call` construction | the value match probe |
| `call` exchange | the exchange probe |
| `call` with `musttail` | `Fixtures/CallForms.lean`, tail calls that exchange parameters, forward a reference and join first |
| `call` with `spawn` | part L12, the strand start |

A float literal's value waited for part L5, which now encodes the float
FORM-5's `floatDenotes` gives (`floatLiteralValue?`), so the machine and
L2's statements read one rounding (`roundBinary`); `0_T` and `1_T` and an arm naming a const wait for part L3,
and an entry place for part L4.

## Density

Measured on 2026-12-07 at commit 0127465fd, counted as `LEAN-L1.md` counts.

| Quantity | Value |
| --- | --- |
| Lean lines of part L2 in the library (15 files) | 2,500 |
| counted lines of chapters 3 and 4 (22 rules) | 357, of which 3 are `Rejection: none.` |
| construct table rows | 36 |
| counted lines of EX-1 | 48 |
| Lean lines per counted line | 5.7 |
| statements of part L2 | 18, in 236 Lean lines with the definitions they use (at 145fac3f0: `FloatCanonicalIsLeast` was stated after the other rows were measured, when the file held 17 in 226) |
| tool and fixture lines (`Syntax.lean`, `Fixtures/Syntax.lean`, `Fixtures/Rows.lean`, `Fixtures/Provisional.lean`) | 616 |

The rows (`Rows.lean`, 710 lines) are the largest file: they read a program
off its derivation tree, which part L13's resolution will take over.

The fixtures' `#guard`s evaluate the grammar analysis (FIRST_2 and FOLLOW_2
over 289 nonterminals) and the machine. Interpreted, `Fixtures/Syntax.lean`
took 44 to 62 s to build and `Fixtures/Rows.lean` 30 to 43 s (tmp-l2 runs
47814209906, 47818200155 and 47819669701), and the proof build took 101 s in
run 47818200155, over its 95 s budget. Built in the same job of run
47819669701 over a copy whose `Whitefoot` library precompiles its modules,
they took 0.6 s and 0.4 s, and the library's own build 17 s from nothing, so
`proof/lakefile.lean` precompiles it.

## The proofs

Before any proof, item 504 checked each statement natively, measured what
Lean's kernel can evaluate of the model, and worked out a split of the
proofs into pieces; its work then corrected the statements found wrong,
wrote the joints between the pieces and proved
`ConditionalFormsNeverCompete`, and the pieces prove the rest ("The pieces
of the proofs"). The measurements are of 2026-12-07, on GitHub's hosted
machines through the check `proof` of the fast workflow;
`l2-proof-probes/` holds the files and names each run. A theorem may use no
axiom beyond Lean's three, so a computation is evidence only where the
kernel itself runs it (`decide +kernel`); `native_decide` is not used.

### What the kernel evaluates

| What `decide +kernel` ran | Time |
| --- | --- |
| `ConditionalFormsNeverCompete`, as stated | 0.35 s |
| `atomOnlyAreAtoms = true` | 0.21 s |
| raw formation of a short literal byte list; one literal's legality | 0.04 s; 0.03 s |
| raw formation of one line of EX-1 from literal bytes; of all 1,148 bytes | 0.04 s; 0.71 s |
| `fixedAtoms`; `reservedWords`; `grammarTerms` (each a string-keyed list of the grammar) | 2.8 s; 3.2 s; 3.1 s |
| `ntNames`; `iRules` | 10.5 s; 38.2 s |
| the 564 lowered rules' left sides compared with literal strings; one token formed for each of the 114 fixed atoms | 0.87 s; 0.55 s |
| `tokSats` of the 9 tokens of one line | 9.5 s |
| `workedExample` (built from strings) equal to its literal bytes; raw formation of the string-built example | 642 s; 539 s |
| the model's `firstStep` once, `first2?`, `follow2?`, `overlapMasks`, `strongLL2 = true`, the worked example's judgment | none finished: cancelled at 25 minutes, or the runner stopped |
| a mirror of the analysis over packed numbers, with lazy lists and structures | did not finish |
| the strict check of certified tables below: `FIRST_2` closed; `FOLLOW_2` closed; no two arms meet | 6.4 s; 9.0 s; 9.1 s |
| item 878, each a whole module's build as Lake times it, the kernel's check and the module's elaboration (below): the literal data alone, with no check (`WorkedData`) | 1.0 s; 2.7 s |
| `reservedWords` and `grammarTerms` equal to literal lists (`WorkedTables`) | 8.9 s; 12 s |
| EX-1's 50 lines equal to literal character lists, and `workedExample` to its literal bytes through them (`WorkedBytes`) | 2.6 s; 3.7 s |
| each token of EX-1's tree shaped, satisfying a terminal predicate and legal in value, with the literal tables (`WorkedTokens`) | 8.8 s; 10 s |
| each item of EX-1's tree a derivation of `item`, by a checker of trees (`WorkedShapes`) | 3.8 s; 4.0 s |
| EX-1's lines sorted by the lower word they begin with, its segment starts for each of the 8 choices of which of `alias`, `enum` and `fn` start one, raw formation of the 12 segments those choices give, and the runs of items each choice cuts (`WorkedSegments`) | 6.8 s; 9.1 s |
| the canonical rendering of EX-1's tree equal to its lines (`WorkedRender`) | 17 s; 22 s |
| `giveFailures` of EX-1's tree empty (`WorkedGive`) | 1.0 s; 2.7 s |

What the times show of the kernel's evaluation:

- An argument is evaluated again at each use. A value used twice is reduced
  to a numeral first (`match n with | 0 => k 0 | m + 1 => k (m + 1)`), and a
  computation is written with continuations so that each step's result is
  forced before the next.
- A comparison of two strings costs about 130 µs, so no string-keyed lookup
  sits in a loop: names are compared once with a literal list, and the rest
  runs on indices.
- A constant is evaluated again wherever it is unfolded. A check that needs
  `reservedWords` or the lowered rules takes them as an argument, and the
  theorem passes a literal proved equal to them once.
- Literal numbers are fast: the strict check works on 14,884-bit numbers.
- A proof that names the line test `isStart .source` can start evaluating
  the FIRST set of `item`, which does not finish: a module whose proof named
  it with the record kind `.source` built no further before the runner
  stopped (runs 48533114620 and 48539895636), and the same proof for a
  record kind that is a variable built (run 48541154230). Which step started
  the evaluation was not found. Item 878 keeps the line test a variable.
- The same holds of the recognizer. A proof that rewrote `parseFence` of the
  prelude's function fence in place exhausted a 16 GB runner, alone in its
  module (run 51287245121). `Prelude/ReadProof.lean` states the steps of the
  parse of variables instead.

The prelude's function fence (item 515, 47 items, 2,167 tokens, 7,194 bytes)
is read the same way, from literal items. Its bytes and their raw formation
(`Prelude/ReadBytes`), the legality of its spellings (`Prelude/ReadTokens`)
and its items' derivations (`Prelude/ReadItems`) are modules of their own, so
that no process holds the memory of all three. Lake timed them at
19 to 24 s, 16 to 20 s and 15 to 20 s, built side by side (run 51287245121,
2026-12-23). Lexing nine of its lines with the model's own functions took
8.75 s, and lexing the whole text did not finish (run 51271231971).

Item 878's rows are of 2026-12-10, runs 48539895636 and 48537524558 of the
check `proof` of the fast workflow, at commits whose checks are those
merged; the two runs give each module's time in that order.

Since item #1192, the worked example's proof goes through lemmas that hold
of any literal source record (`SyntaxProof/LiteralRecord.lean`, `LitFacts`),
shared with the two programs of the first concurrent case
(`FirstCaseProof/`). `WorkedSegments` now checks the lines by the words
they begin with and the segments of each choice as `segsBy` gives them,
where item 878's sorted lines into word classes and compared the starts of
each choice with a literal; its row above is item 878's. The first case's
modules have no row: their times were not read. The whole `proof` job of
the fast workflow, with a restored cache, took 159 s on commit `ec849a0a9`
(run 49488449945) and 212 s on commits `9cbdc2a98` and `1f915e2eb` (runs
49489266961 and 49489893016).

The literal tables are not kept as files. A term elaborator (`nats%`, first
in `l2-proof-probes/L2Ms.lean`) evaluates a term of type `List Nat` natively
as the file is elaborated and inserts its value as a literal; the kernel then
checks every property the proof needs of the literal, so the evaluation is
trusted for nothing. It adds no axiom to a theorem. The elaborators `nats%`
and `strs%` are `proof/Whitefoot/Embed.lean`, in the library `Whitefoot`,
whose every declaration `StandardAxioms` checks: a library of their own, as
commit 29ce32ffb first had it, changes `proof/lakefile.lean`, which is part of
the name of the Lake build directory a run of the proofs restores, so that
the next run builds every module from nothing.
`SyntaxProof/Embedded.lean` embeds the lowered grammar and its tables with
them.

### The route for GRAM-1's analysis

`GrammarStrongLL2` is `strongLL2 = true`, which the kernel cannot run. The
route measured:

1. The fuel of `first2?` and `follow2?` is the height of the tables,
   `ntNames.length * (1 + nLa + nLa * nLa) + 1`, so that they settle by
   counting: a round that changes a table adds a string to it. The
   computation settles in 15 and 5 rounds, so nothing it gives changed:
   with the height as fuel, `lake exe syntax` prints `strongLL2 = true`,
   3,361 cases judged with none differing, and `no differences` (stage
   `proof-syntax` of run 48005993446, commit e3faeb142).
2. The tables the model computes are embedded as literals and checked by the
   kernel to be closed under every lowered rule and under the start
   productions' `SOURCE_END`. A table closed under the rules holds the least
   one, so the model's tables lie below the literals without being run.
3. The kernel checks that no two arms of one nonterminal have `SELECT_2`
   rows that one pair of tokens can match, over the literals. Rows grow with
   the tables, so the model's `conflicts` is empty.
4. The lowered rules by index are tied to the model's by comparing each name
   once (0.87 s for the left sides), not by evaluating `iRules` (38 s).

The prototype of steps 2 and 3 is `l2-proof-probes/L2Strict.lean`: natively
it accepts the model's tables and rejects a table with a `FIRST_2` or
`FOLLOW_2` string removed, a start production's `SOURCE_END` removed, and a
doubled arm; it finds the arms `"unit"` and `literal` in conflict only when
given the pairs of distinct terminals that overlap, which are those two (run
47993774119; a seventh table, with `stmt`'s one-token strings cleared, was
accepted, presumably because `stmt` has none to clear). In the kernel it
takes 24.5 s. It trusts two helper fields of each set and walks a list for
each table lookup.

Item 870's `SyntaxProof/TablesCert.lean` spreads the one-symbol bits to
the starts of their rows, so multiplying by a mask that fits a row copies
that mask without carries. It also collects the indices of nonempty rows.
The overlap pairs come from a literal checked against every overlap mask.
The model's two statements read only the grammar. Their native run is the same for
every case. In `proof/Fixtures/`, `Syntax.lean:19` checks `strongLL2`,
`SyntaxStatementChecks.lean:98` checks that both computations settle, and
lines 69–70 check equality with both literal tables, which implies inclusion.

The comparison for item 870 times each kernel check with asynchronous
elaboration off. Checking every earlier arm with the same left side avoids
a premise about the order of rules. Keep that traversal if it takes at most
2 s more than checking contiguous runs and verifying their order on the
same machine. Split a check if it takes more than about 15 s. Compare main
and the change from nothing on one machine, and time the change over main's
build separately. A build from nothing (`proof-build`) has 170 to 235 s
by CPU model. A restored build that rebuilds at most a third of the modules
(`proof-build-cached`) has 75 to 100 s. A wider rebuild or a restored build
without a source record (`proof-build-cached-wide`) uses the
`proof-build` row of `.github/time-budgets.txt`.

The first comparison (commit `3a2d48178`, run 48962043759, Xeon 8573C)
used `#ms` in `Fixtures/TablesChecks.lean`, with `Elab.async` off. Computing
the helpers at every position in every check took 49.657 s for the whole
FIRST check, 109.849 s for FOLLOW, 113.550 s for arms in contiguous runs
and 130.443 s for arms against every earlier rule. The last cost 16.893 s
more, so the check verifies nondecreasing left sides and keeps just the
current run. The same run's deliberately inverted guard failed on removing
`literal` from `atom`. Run 48962046170 passed with the ordinary guards.

The second comparison kept separate checks for the helpers only if FIRST
became faster including the cost of checking its helpers. Each helper
check reconstructs both one-symbol masks from the listed symbols, checks
that every listed row is nonempty and that filling those rows with ones
covers all the pairs. `Kernel.TablesProof.verifyAux_sound` in
`TablesAux.lean` proves that reading the checked numbers
gives exactly the sets obtained by computing them at every position.

Commit `cc2ac9c7f`, run 48964091005, EPYC 9V45, `#ms` with `Elab.async`
off in `TablesFirstCheck.lean`. Times in milliseconds. The command reports
each reading as a Lean error, so each subsequent stage that needs the
module builds it again. The dense control computes both helpers anew for
FIRST. The five other columns time the five `decide +kernel` theorems.

| Stage | Dense FIRST | FIRST helpers | FIRST | FOLLOW helpers | FOLLOW | Arms |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| proof-build-cached | 30277 | 228 | 6523 | 308 | 8284 | 11611 |
| proof-theorems | 29193 | 214 | 6195 | 244 | 7605 | 11112 |
| proof-runs | 28545 | 196 | 6024 | 230 | 7763 | 9476 |
| proof-syntax | 28870 | 188 | 6067 | 219 | 7398 | 9732 |

FIRST including its helpers took 6.220 to 6.751 s against 28.545 to
30.277 s for the control. Each individual check took less than 15 s.
These readings time commands within one module. A complete build can
schedule the five modules together.

The first successful build of both implications on EPYC 9V74
(run 48965487119) rebuilt 60 of 301 modules in 85.1 s on a restored
directory, above that model's 75 s. Lake reported 21 s for `TablesModel`,
19 s for `TablesArmsCheck` and 9.3 s for `Tables`. Two comparisons ask how
much of the time the proofs need.

- In run 48965489883 (Xeon 6973P-C), timestamps between commands with
  asynchronous elaboration off put 16.271 s in `missing_lt_fuel`, 2.840 s
  in `eofIndex_lt`, 2.794 s in `width_pos` and 5.548 s in `certificate`.
  Compare the same declarations after replacing arithmetic on the closed
  grammar sizes by applications of general inequalities. Keep the change
  for speed only if the affected declarations together take less time.
- Each lookup in a packed table walks the list from its head. Time the
  same kernel check for FIRST on one machine with the original lookup,
  with a list drop, with a walk eight positions at a time and with an
  index of every sixteenth suffix built once. Prefer a plain list drop
  if as fast as the walk. Require at least a factor of two over the
  simpler lookups to justify building an index.

In run 48966129179 (EPYC 9V45, commit `c8396b0ac`) the four FIRST
checks took 7.613, 1.984, 4.776 and 1.181 s respectively with `#ms`
and `Elab.async` off. The index saves less than half the time of
`List.drop`. The three checks now use `List.drop` and pass the first
remaining set to the continuation, or the empty set if none remains.

In that run the revised declarations took 15.166, 3.551, 0.008 and
0.024 s respectively, with 2.567 s in the new `last_symbol`. Together
they took 21.316 s against 27.453 s on the Xeon. These runs on different
machines do not isolate the effect. The restored build without probes on
EPYC 9V74 (run 48966126681) still took 86.8 s for 61 of 301 modules.
To test whether working with the concrete grammar sizes is expensive,
compare the inequality for the same table height proved with variable
sizes and then instantiated, including the time for the equations that
expose the sizes. Keep this separation only if the sum falls.

Run 48966744482 (`a6330d1f0`, EPYC 9V45) timed both forms in the
same modules, again with `Elab.async` off. The previous `missing_lt_fuel`,
`eofIndex_lt` and `last_symbol` took 14,394, 3,160 and 2,270 ms (19.824 s
in all). The general inequality took 11 ms, `fuel_eq` and `width_eq`
10,831 and 2,339 ms, and the three proofs using them 14, 8 and 8 ms
(13.211 s in all). The separation stays. In the same run `#ms` in
`TablesFirstCheck.lean` timed the five kernel checks with `List.drop`.

| FIRST helpers | FIRST | FOLLOW helpers | FOLLOW | Arms |
| ---: | ---: | ---: | ---: | ---: |
| 315 ms | 2,861 ms | 386 ms | 4,457 ms | 9,030 ms |

Run 48966746761 without instrumentation (EPYC 7763) rebuilt 60 of
301 modules in 95.1 s of 100 s. To compare whole builds on the same
machine, time main from nothing and then either the branch twice from
independent copies of that build or the branch from nothing. Compare
the largest added time from nothing and the largest total over main's
build with each CPU column, scaling both by the ratio of recorded
main times from nothing. Add only the former to the column's slowest
recorded build from nothing. A projected overrun in either row goes
to the owner.

Item 870's paired builds on 2026-12-12 used main at `410202edb` and
the change at `43f2c840c`. A temporary addition to the syntax driver
in the fast check verified the two copies of `proof/` by their Git
tree IDs (`7d4bd38f8` for main, `566aa885a` for the branch), excluding
the timing code itself. It timed only Lake's build of the default
targets in the same path for each copy. For a cached reading it first
restored a fresh copy of the directory left by main. Each reading
printed on completion. Times in seconds, with the last column giving
the entire temporary `proof-syntax` stage against the 900 s timeout.

| Run | CPU | Main from nothing | Branch over main | Branch from nothing | Stage |
| --- | --- | ---: | ---: | ---: | ---: |
| 48967364575 | EPYC 7763 | 396.386 | 90.872, 89.837 | — | 585.16 |
| 48967370074 | Xeon 8370C | 357.896 | 83.386, 82.510 | — | 531.19 |
| 48967373970 | EPYC 9V45 | 228.206 | — | 239.341 | 472.27 |
| 48967367340 | Xeon 8573C | 350.189 | — | stopped | 700.73 |
| 48969050030 | EPYC 7763 | 389.705 | — | stopped | 700.77 |

The last two runs reached the probe's 700 s stop (exit 124). Only
their main readings count. The completed pair on EPYC 9V45 added
11.135 s. Lake reported 759 jobs on main and 790 on the branch, with
97 built jobs in each of the four cached readings. The Xeon 8370C
has no column and uses the largest Linux limits (235 and 100 s).
All five builds of main alone exceeded their limits. The 10 s budget
for the syntax comparison does not cover the temporary builds. The
ordinary stage took 4.61 s in run 48966746761.

For the five columns, let H be the slowest build from nothing in the
December 8 records for each CPU. The sources are the comments on
`proof-build` in `.github/time-budgets.txt` and the cold rows in
[`proof-build-rebuilds-2026-12-08.tsv`](../test-economy/proof-build-rebuilds-2026-12-08.tsv).
Use the same historical ratios throughout, since the new readings
do not cover every CPU. Scale the added seconds by H / 150.1 and
add them to the slower of H and that CPU's new main readings. For
the Xeon 6975P-C the latter come from item 869's run 48963843126
below (251.93 and 257.32 s on main at `4640f1df1`). For a restored
build, scale the largest paired reading of the whole rebuild by
H / 220.9. That reading already includes rebuilding the importers.
All values below are in seconds, rounded after scaling.

| CPU | H | Added | From nothing using H | From nothing including new readings / limit | Over main's build / limit |
| --- | ---: | ---: | ---: | ---: | ---: |
| EPYC 7763 | 220.9 | 16.4 | 237.3 | 412.8 / 235 | 90.9 / 100 |
| EPYC 9V74 | 180.3 | 13.4 | 193.7 | 193.7 / 205 | 74.2 / 75 |
| EPYC 9V45 | 150.1 | 11.1 | 161.2 | 239.3 / 170 | 61.7 / 75 |
| Xeon 8573C | 222.8 | 16.5 | 239.3 | 366.7 / 235 | 91.7 / 100 |
| Xeon 6975P | 147.0 | 10.9 | 157.9 | 268.2 / 205 | 60.5 / 100 |

The builds from nothing on the EPYC 7763, EPYC 9V45 and both Xeons
call for a budget increase. Only the EPYC 9V45 has a measured time
from nothing for this branch. There is no new main reading on the
EPYC 9V74, so the one estimate below its limit still uses the smaller
December 8 model. The comparison predates the merge of item 869.

Ordinary restored builds can include other changes since the saved
build. These fast checks used the same table proofs and fixture,
without the timing code. The module counts are the rebuild predictions
the check used to select the cached row.

| Run | CPU | Modules | Cached build / limit (s) |
| --- | --- | ---: | ---: |
| 48966746761 | EPYC 7763 | 60 of 301 | 95.11 / 100 |
| 48969047024 | Xeon 6975P-C | 63 of 305 | 68.25 / 100 |
| 48970723467 | EPYC 9V45 | 78 of 305 | 72.58 / 75 |
| 48971042588 | EPYC 9V74 | 60 of 305 | 75.79 / 75 |
| 48971426245 | EPYC 7763 | 60 of 305 | 96.89 / 100 |
| 48971855458 | EPYC 7763 | 60 of 306 | 105.64 / 100 |

All five cached projections fit. The measured times take precedence
on the two CPUs that exceeded their limits. The EPYC 9V74 ran 0.79 s
over. The repeat on the identical `proof/` tree (48971426245) ran on a
different CPU, so it leaves the spread on the EPYC 9V74 unknown.
On the EPYC 7763 the last build, after the merge of item 869, ran
5.64 s over. The differing inputs and hosts prevent attributing the
change in time to that merge. The fast checks reported both overruns
and passed. On main an overrun fails the check.

A change to the shared files below the statements rebuilds most of the
library with the cache restored. Item 504's change edits `Analysis.lean` and
`Delivery.lean`, which much of the library imports; its first form edited
`Literals.lean` as well. That first form's build was timed on one machine at
a time, in the stage `proof-syntax` of a throwaway commit's run of the fast
check, 2026-12-08: main's `proof/` from nothing (main at e27f3c7bb), the
branch's over that build, as a run that restores main's kept directory
builds it, and the branch's from nothing (the branch at 2a0e01a47), twice
and alternately. Seconds:

| Run | CPU model | Main from nothing | Branch over main's build | Branch from nothing |
| --- | --- | --- | --- | --- |
| 48026846218 | Xeon 6975P-C | 114.2, 116.1 | not timed | 130.7, 130.8 |
| 48026839526 | EPYC 9V45 | 109.6, 104.3 | not timed | 121.1, 117.4 |
| 48028950484 | EPYC 9V45 | 102.5, 104.1 | 49.7, 49.6 | 121.5, 120.0 |
| 48028936306 | EPYC 9V45 | 116.8, 109.1 | 54.6, 49.6 | 129.9, 120.6 |
| 48028941926 | EPYC 9V74 | 131.2, 130.3 | 59.6, 59.3 | 149.5, 149.9 |

From nothing the branch builds 496 jobs to main's 441 and takes 12.3 to
19.0 s more than main on the same machine, 11 to 17 % (the mean of each
run's two pairs: 15.6 s; 12.3, 17.5 and 12.3 s; 19.0 s, in the order of
the table). Main alone takes 102 to 131 s, so the 115 s of a build from
nothing is already short on the EPYC 9V74, and the branch is over it on
every model timed. Over main's build the branch rebuilds 161 modules and
object files, in 49.6 to 54.6 s on the EPYC 9V45 and 59.3 to 59.6 s on the
EPYC 9V74, over the 35 and 45 s those classes had that day; on the Xeon
6975P-C the same change, timed in the stage itself with main's kept
directory, took 49.9, 50.5 and 53.6 s of its 75 s (runs 48023713675,
48023725017 and 48023719622, the branch at b6298f01c). The cause is the
change, and a later piece that edits a shared file pays the same. Two
earlier builds from nothing in the stage, on different models, say nothing
of what the change adds: main at ef43320e4 took 123.3 s on an EPYC 9V74 (run
48021003167), and the branch at 7dd2a9fc7 167.1 s on a Xeon Platinum 8370C
(run 48021009961), a model with no column of its own, held to the row's
largest budget, 115 s.

Those runs on the Xeon 6975P-C rebuilt `Whitefoot.OpStatements` of part L5
(8.6 to 9.6 s), because it imports `Literals.lean`, as 106 of main's 234
modules do (at e41e8aa0b). The branch then kept `Literals.lean` as main has
it and states the rounding interval in `SyntaxProof/FloatInterval.lean`
(319977c48). The check before the merge at 3c429668a, the first form over
main at f6e317858 with main's kept directory restored, took 96.5 s in
`proof-build-cached` against the 75 s of its CPU class (run 48052458860; its
log, which names the model, needs the repository's credentials to read; the
classes at 75 s were the EPYC 7763, the Xeon 8573C, the Xeon 6975P-C and
any model with no column). Over a build of main at 7d2b357c2, timed again on
one machine at a time, the branch with main merged (a623fb243) against the
same with `Literals.lean` changed as before (a2002144a), twice each and
alternately:

| Run | CPU model | Main from nothing | With `Literals.lean` changed, over main's build | Branch over main's build |
| --- | --- | --- | --- | --- |
| 48108905115 | EPYC 9V45 | 141.5 | 71.2, 69.6 | 62.4, 59.8 |
| 48108896858 | EPYC 9V45 | 117.4 | 59.2, 59.3 | 51.0, 51.0 |
| 48108887985 | Xeon 6975P-C | 137.7 | 67.0, 65.7 | 55.2, 55.8 |
| 48108914156 | Xeon 6975P-C | 138.4 | 66.3, 65.5 | 56.4, 55.4 |

The edit of `Literals.lean` built 191 jobs to the branch's 165 and cost 8.3
to 10.9 s on the same machine, 13 to 16 % of that build (each run's means).
Then the branch alone, twice in each run, with the seconds the build log
gives each job summed apart for the jobs of modules the work adds
(`SyntaxProof/`, `Embed`, the fixture) and for main's; a sum of job seconds
in a build of four processes, not wall time:

| Run | CPU model | Main from nothing | Branch over main's build | The work's 58 jobs | Main's 107 jobs |
| --- | --- | --- | --- | --- | --- |
| 48114631125 | EPYC 7763 | 220.9 | 87.4, 87.2 | 44.7, 43.9 | 239.6, 239.4 |
| 48112521563 | EPYC 9V74 | 156.8 | 64.3, 64.3 | 33.2, 35.2 | 172.9, 172.8 |
| 48114647820 | EPYC 9V74 | 160.4 | 66.2, 66.2 | 34.8, 34.6 | 178.5, 177.1 |
| 48112534314 | EPYC 9V45 | 124.4 | 53.6, 54.1 | 29.0, 29.3 | 142.1, 148.4 |
| 48114613124 | EPYC 9V45 | 137.3 | 58.6, 59.1 | 31.2, 31.3 | 157.9, 160.8 |
| 48112539090 | Xeon 6975P-C | 135.8 | 54.2, 54.3 | 28.1, 28.1 | 145.9, 146.2 |
| 48112514645 | Xeon 6975P-C | 135.6 | 53.8, 53.9 | 27.8, 28.4 | 146.3, 149.0 |
| 48112505223 | Xeon 6975P-C | 135.5 | 53.7, 54.1 | 27.8, 27.8 | 149.6, 148.1 |
| 48112527519 | Xeon 6975P-C | 135.2 | 54.4, 54.8 | 28.3, 28.1 | 148.5, 149.2 |
| 48114662397 | Xeon 6975P-C | 137.0 | 54.8, 54.8 | 28.5, 28.4 | 150.1, 149.4 |
| 48114622162 | Xeon 6975P-C | 135.7 | 53.8, 54.4 | 28.1, 28.4 | 147.1, 147.9 |
| 48114638591 | Xeon 6975P-C | 136.5 | 54.7, 55.1 | 28.8, 28.3 | 148.5, 150.4 |
| 48114654846 | Xeon 6975P-C | 137.6 | 56.1, 55.5 | 29.0, 28.6 | 150.5, 150.6 |
| 48114605203 | Xeon 6975P-C | 139.4 | 56.8, 57.3 | 29.6, 30.1 | 156.5, 157.4 |

The 107 jobs are of main's modules, their object files and the
executables; main has 68 modules under `Analysis.lean` at 7d2b357c2 and at
e41e8aa0b, the two root modules, whose imports the work extends, among them.
In runs 48112539090, 48112514645, 48112521563, 48112534314, 48112505223 and
48112527519, main with one comment line appended to `Analysis.lean`, built
in the same way, built 1 job in 0.7 to 0.9 s, so an edit that leaves a
module's compiled form as it was rebuilds none of its importers; that the
107 jobs follow from the changed `first2?` and `follow2?`, which item 3 of
the item's background requires, and from the definitions moved into
`Delivery.lean`, which imports `Analysis.lean`, is inferred and was not
timed apart.

The owner raised both rows from these readings by the budget rule on
2026-12-08. `proof-build-cached`, first raised to 70 s on the EPYC 9V74 and
the EPYC 9V45 from the first table's readings, was set after that check from
the second table's: 100 s on the EPYC 7763, 75 s on the EPYC 9V74 and the
EPYC 9V45, and 100 s on the Xeon 8573C, which has no reading, and the Xeon
6975P-C, whose own readings give 70 s: both are owner-added columns and take
the row's largest. At that point `proof-build` was 155 s on the EPYC 9V45
and 170 s on the other four. The rule gave 170 s on the EPYC 9V74, the EPYC 7763 and the
Xeon 8573C had no reading and take the row's largest, and the Xeon 6975P-C,
whose own readings give 145 s, is an owner-added column and takes the larger
of that and the row's largest. Each class is short of the rule's 20 runs of
main. That row was set from main's content at e27f3c7bb; main alone at
7d2b357c2 took 220.9 s from nothing on the EPYC 7763 and 156.8 and 160.4 s on
the EPYC 9V74, near or over that earlier budget. The later limits above
include item 912's increase (`.github/time-budgets.txt`).

Time by module. No run timed a module in the branch's build from nothing, so
that the 12.3 to 19.0 s it adds are the build of what the work adds is a
guess. Over main's build the work's own jobs are 15 to 17 % of the summed
job seconds (second table). The slowest jobs are main's fixtures:
`Fixtures.DerivationOrderTesting` 8.5 to 16 s, `Fixtures.DerivationTesting`
5.0 to 11 s and the object file of `Fixtures.Lowering` 4.0 to 8.6 s; of the
work's, only `Fixtures/SyntaxStatementChecks` is among the eight slowest of a
build, 4.5 to 8.7 s, under a fifth of the work's own job seconds in each
build, so no guard's sample was cut.

### Statements and definitions the probes found wrong

Each is a statement or a definition of the model, not a rule of the draft,
except where it says so. Item 504's work corrected each statement in
`proof/Whitefoot/SyntaxStatements.lean` as said here, and
`proof/Fixtures/SyntaxStatementChecks.lean` keeps the witness against each
earlier form. Item 868 corrected `canonicalFloat` in `Literals.lean`.

- **Tokens that raw formation never gives.** `satisfies` reads a token's
  shape and text, and `laOverlap` assumes a token's shape is its bytes'. The
  token of shape `upper` and text `copy` satisfies both `"copy"` and TYPEID,
  which `laOverlap` calls disjoint (`O1`). `GrammarUnambiguous`, the
  completeness half of `RecognitionExact` and the second half of
  `AtomOnlyPositionsDeriveNoCall` quantify over every `Tok`, so they need
  tokens whose shape is the one raw formation gives their bytes.
- **`RecognitionExact` off the start productions.** `derive "expr" [x]`
  fails with no row, `x` deriving from `expr`: the recognizer selects by
  `FOLLOW_2`, and `SOURCE_END` follows only a start production (`R1`). And
  `derive "program#" …` succeeds with an `item` node, `program#` being a
  decision's name and no production (`R2`). Completeness holds of the start
  productions, soundness of a production's name.
- **A float that rounds to zero.** `1.0e-400_f64` denotes the bits
  `m = 0`, whose canonical spelling `0.0` denotes a zero and no bits (`Z1`),
  so `FloatCanonicalIsLeast` needs `b.m ≠ 0`.
- **`canonicalFloat` missed FORM-5's least spelling.** It compared the candidates
  with the fewest significant digits and with one more. For
  `2^52 + 14`, `4503599627370510.0` has 15 digits and
  `4503599627370509.5`, which has 17, as many bytes and comes first; the
  old model judged the first legal and the second illegal (`F1`), and so for 27
  of the 300 values `2^52 + j`, 20 of 200 `2^53 + 2j` and 20 of 200
  `10^16 + 2j` (`W1` to `W3`; none of the `f32` families of `W4`). The
  active compiler accepts the second and rejects the first (run
  47989583779). The conformance cases `form7-pos-float-tie-below-integer-tens`
  and `form7-neg-float-integer-tens-above-tie` now require those verdicts.
  The corrected model searches by byte length. At each length it tries
  every position of the decimal point in a plain spelling and every
  scientific exponent between the decimal exponents of the interval's
  ends. Each layout fixes the widths of both digit strings, so its least
  coefficient in the interval also gives its lexicographically least bytes.
- **The compiler, on the other side.** It searches at most 17 significant
  digits for `f64` (`compiler/src/semantic/check/floats.rs`), so it rejects
  `10000000000000001.1_f64` for `10000000000000002.0_f64`, which has as
  many bytes and comes later. The model selects the first, as FORM-5 reads.
  This is a defect of the compiler or a rule to amend, reported apart.
- **`DeliveryRecursionExact`.** The recursion reads a chained value
  conditional as one initializer (`initBranches`), while the statement's
  path judgment counted the else-position `value_if` as an initializer of
  its own and, inside `stmtPaths`, took a nested chain's first two blocks
  only; and its fuel does not bound a tree no source derives (`D1`). With
  the initializers being the value forms bindings hold, a binding's paths
  taken over `initBranches`, the two judgments agree on all 4,742 reachable
  programs of the 9,352 generated, where the statement as written differs on
  191 (`D2`, `D3`). The statement also takes a derived tree. Item 875's
  review found it still false over tokens whose text is not their shape's:
  IDENT admits a `lower` token of any text that is not a reserved word, so
  an atomic statement whose two binding names are spelled `{` and `}` has
  its first place as its first braced block. The path judgment reads that
  block, while `breaksTo` and `deliveries` read every child, so the two
  judgments differ both ways (`braceLoop` and `braceGive` in the fixture).
  The statement now takes tokens raw formation gives, as `RenderLexes` does.
- **A field step named by a mode word.** `let y = x .wrap;` derives, and
  its rendering `x.wrap` forms one OPNAME token and does not (`P1`). FORM-3
  reserves the six mode words from field binding, so a later stage rejects
  such a source; the first half of `RenderParseInverse` takes sources with
  no lower word followed by `.` and a mode word.

Checked and not found wrong: `LexLossless`, `LexDeterministic`,
`SegmentsPartition` and `SegmentLocal` on 111,151 byte strings and 22,621
strings of token pieces (`S1` to `S3`); `IntegerMatchSelectsOne` on every arm
list of at most five arms (`M1`).

For `RecognitionExact`'s fuel: the lowered grammar has 564 rules over 289
nonterminals and 122 lookahead symbols, a right side of at most 12 symbols,
no left-corner cycle (the longest chain has 12 nonterminals) and an empty
derivation of at most 4 steps, which bounds the recognizer at 554 steps a
token against the 4,096 it is given (`G1`); EX-1's 254 tokens take 1,008
steps (`E1`). Every nonterminal's `FOLLOW_2` is nonempty (`G2`).

## The pieces of the proofs

The statements' proofs are split into fourteen pieces and a composition,
each an item, so that the pieces can be written at the same time. Each piece
proves its statements in its own file under `proof/Whitefoot/SyntaxProof/`,
and takes another piece's statement only as a premise, written as an
implication (`ArmChoiceExact → LoweringExact → … → RecognitionExact`), so no
piece had to wait for another to merge. In `Whitefoot/theorems.txt`, each
group names the item and file that proved its statements. The statements
whose proofs needed another piece's theorem stayed open in item 864's
group until the composition supplied those proofs. Items 879 and 880
deliver the lexical pieces 865 to 868 and the grammar pieces 869 to 874
together.

```mermaid
graph LR
  P865[865 Lexer] --> P876[876 RenderLex]
  P865 --> P877[877 RenderInverse]
  P867[867 Rounding] --> P868[868 FloatLeast]
  P869[869 GrammarData] --> P870[870 Tables]
  P869 --> P871[871 Shape]
  P869 --> P876
  P870 --> P871
  P870 --> P872[872 Select]
  P870 --> P876
  P872 --> P871
  P872 --> P874[874 Recognize]
  P872 --> P876
  P871 --> P874
  P873[873 Lowering] --> P874
  P873 --> P876
  P874 --> P866[866 Spelling]
  P874 --> P877
  P874 --> P878[878 Worked]
  P876 --> P877
  P866 --> P864[864 Compose]
  P868 --> P864
  P875[875 Delivery] --> P864
  P877 --> P864
  P878 --> P864
```

The arrows record the dependencies planned for the split. The table gives
estimates in Lean lines alongside the actual sizes recorded after delivery.

| Item | File | Proves | May take as premises | First, beyond the conformance cases | A route | Size |
| --- | --- | --- | --- | --- | --- | --- |
| 865 | `Lexer.lean` | `LexLossless`, `LexDeterministic`, `LexShaped`, `SegmentsPartition`, `SegmentLocal` | none | nothing: the probes ran them on 111,151 byte strings | induction along `formTokens`; a form reads only bytes from its cursor on | 1,800 to 2,400 |
| 866 | `Spelling.lean` | `IntegerSpellingUnique`, `TextItemSpellingUnique`, `FloatSpellingUnique`, `IntegerMatchSelectsOne`, `ConstructTableTotal` and `AtomOnlyPositionsDeriveNoCall` as `atomOnlyPositionsDeriveNoCall_of_grammarUnambiguous` | `GrammarUnambiguous` | the six probes below | recover numeric text from its shape, compare integer digits from the units end and check the construct selectors in table order. Distinct alternatives of `expr` give different trees on the same tokens | 531 actual |
| 867 | `Rounding.lean` | `RoundBinaryExact` | none | the statement on a dense sample | `roundBinary` gives nonzero bits exactly on their rounding interval | 1,200 to 1,800 |
| 868 | `FloatLeast.lean` | `FloatCanonicalIsLeast` as an implication, with `canonicalFloat` corrected and two conformance cases for the tie at the lower end of the interval of `2^52 + 14` | `RoundBinaryExact` | compare with the probe's `canonicalWide` through three extra significant digits on the families of `W1` to `W4` | the exact decimal bounds the search, each candidate belongs to a plain or scientific layout (shorten `e-0` to `e0`), and the first nonempty length gives the least of the layout minima | 2,000 to 3,000 |
| 869 | `GrammarData.lean` | `GrammarDataLiteral` | none | the kernel's time for the name comparisons (0.87 s for the left sides) | names compared once; a first-occurrence argument for `eraseDups` and `listIndex` | 600 to 900 |
| 870 | `Tables.lean` | `GrammarTablesBounded`, `GrammarStrongLL2`, as implications | `GrammarDataLiteral` | five kernel checks of the table certificate and its helpers, timed in "The route for GRAM-1's analysis" | the model settles by counting, and smaller rows preserve disjointness | 2,500 to 3,000 |
| 871 | `Shape.lean` | `DerivationStepsBounded`, `GrammarFollowsInhabited`, as implications | `GrammarDataLiteral`, `GrammarTablesBounded`, `TablesClosed` | the rank and witness lists checked natively | a rank on the positions whose other positions derive no token and a bound on empty derivations; a `FIRST_2` and a `FOLLOW_2` string of each nonterminal, in the order the rules and the start productions reach them ("Item 871's certificates") | 1,000 to 1,400 |
| 872 | `Select.lean` | `TablesClosed`; `FirstSound`, `FollowSound`, `ArmChoiceExact`, as implications | `GrammarStrongLL2`, `GrammarTablesBounded` | nothing beyond item 504's run | a settled table is closed under each rule; a derivation's lookahead lies in its arm's rows and in no other arm's; a shaped token's symbols overlap pairwise | 1,800 to 2,200 |
| 873 | `Lowering.lean`, `LoweringNames.lean` | `LoweringExact` | none | all 564 rules by place, then `decide +kernel` on distinct names (1.259 s) and separators (1.723 s). All six proof stages fit their budgets with the temporary checks removed (below) | a decision's name determines its place, so its rules are its arms | 1,200 to 1,600 |
| 874 | `Recognize.lean` | `RecognitionExact`, `GrammarUnambiguous`, as implications | `ArmChoiceExact`, `LoweringExact`, `DerivationStepsBounded`, `GrammarFollowsInhabited` | nothing beyond the joints' | the stack machine follows any lowered tree, so two trees of one sequence are both its output | 2,000 to 2,500 |
| 875 | `Delivery.lean` | `DeliveryRecursionExact` | none | the generated families of `D2` and `D3` whole | induction on the tree, the fuel bounded by the tokens; a path list keeps each outcome once (`eraseDups`) | 1,800 to 2,500 |
| 876 | `RenderLex.lean`, `RenderLexTables.lean` | `RenderLexes` as an implication | `LexShaped`, `GrammarDataLiteral`, `GrammarTablesBounded`, `FirstSound`, `FollowSound`, `LoweringExact`. The proof takes the four named below | the token pairs the layout joins without a space and the grammar can place side by side | LAST and the first-terminal exclusions at each cut, then raw formation across each kind of gap | 2,500 to 3,500 |
| 877 | `RenderInverse.lean`, with four `RenderInverse*.lean` files ("Item 877's proof") | `RenderParseInverse` as an implication | `RenderLexes`, `LexShaped`, `LexDeterministic`, `SegmentsPartition`, `RecognitionExact`, `GrammarUnambiguous`; the proof takes all six | both halves over the conformance cases ("Item 877's proof") | a rendering's segments are its items; a token's range changes no judgment | 1,500 to 2,000; 3,569 delivered |
| 878 | `Worked.lean` | `WorkedExampleCanonical` as an implication | `RecognitionExact`, `GrammarUnambiguous` | the kernel's time for a Boolean `Shapes` check and for the rendering on the literal tree, with literal constants (lexing EX-1 is 0.71 s) | literal bytes and a literal tree, checked by the kernel with literal constants | 800 to 1,200 |
| 864 | `Compose.lean` | the fourteen statements whose proofs took other pieces' statements as premises | the proved statements of the pieces | | direct applications of the piece theorems | 62 actual |

`Compose.lean` uses literal grammar data to prove the table bounds,
strong LL(2), and the derivation step bound. The table proofs give the
FIRST₂ and FOLLOW₂ results and exact arm choice. Together with lowering,
the step bound gives exact recognition and the FOLLOW₂ witnesses give
unambiguity. These results support the atom-only restriction, both
rendering theorems and EX-1. The float spelling proof takes exact rounding
directly.

### The joints

Each is a closed `Prop` of `SyntaxStatements.lean` with a row of its own,
proved by one piece and taken by others only as a premise.

- `LexShaped`: every token raw formation gives has the shape and text that
  raw formation gives its own bytes (`Tok.shaped`).
- `RoundBinaryExact`: a positive ratio rounds to nonzero bits of a format
  exactly when they are bits of the format of its sign and it lies in their
  rounding interval, closed where the significand is even
  (`FloatBits.valid`, `FloatBits.holds`). Part L5's `RoundIsRounding`
  (item 859) states the same function, `roundBinary`, otherwise: neither
  item's proof changes it without the other's.
- `GrammarDataLiteral`: the lowered rules by index, the nonterminals' names,
  which of them are productions, the start productions' indices, the number
  of lookahead symbols and the overlap masks are the literals
  `SyntaxProof/Embedded.lean` embeds.
- `GrammarTablesBounded`: `FIRST_2` and `FOLLOW_2` settle, and each set lies
  in the literal table's.
- `TablesClosed`: a settled table holds each lowered rule's contribution,
  and `FOLLOW_2` holds `SOURCE_END` twice for each start production.
- `FirstSound`: the first two terminals of a lowered tree lie in its
  symbol's `FIRST_2`.
- `FollowSound`: at a node of a lowered tree, the terminals of the children
  after a nonterminal child, then a string of the node's `FOLLOW_2`, begin
  with a string of the child's.
- `ArmChoiceExact`: where `admissible` holds of the sets that follow a node,
  `chooseArm` gives the node's rule at it, over shaped tokens, and
  `admissible` holds of what follows each nonterminal child; `SOURCE_END`
  may follow each start production. It is stated over lookahead sets, so a
  continuation needs no token. `admissible a las` asks that the symbols of
  each of the first two sets of `las`, the two `chooseArm` reads, overlap
  pairwise, and that a pair of them is a string of `FOLLOW_2(a)`. The
  pairwise overlap is needed: `laOverlap` is false of two distinct external
  predicates and `strongLL2` excludes two arms only where their rows meet on
  symbols `laOverlap` relates, so under the sets of every symbol `chooseArm`
  takes an optional's consuming arm at a tree of its exit arm (the
  fixture's guard after `optDecision`). The sets a record gives overlap
  pairwise: a shaped token satisfies at most one external predicate, and the
  one token its fixed atom forms satisfies what it does; item 872 proves it
  inside `ArmChoiceExact`.
- `LoweringExact`: a production's derivation trees are the flattenings of
  the lowered grammar's trees of it, a decision's children joining its
  production's node.
- `DerivationStepsBounded`: the recognizer's steps on a lowered tree are
  fewer than `(tokens + 1) * 4096`.
- `GrammarFollowsInhabited`: every nonterminal's `FOLLOW_2` holds a string.
- `RenderLexes`: the rendering of a start production's tree over shaped
  tokens, with no lower word followed by `.` and a mode word
  (`modeStepFree`), forms its tokens again.

### The shared files

The shared files are `Grammar.lean` to `Constructs.lean` of
`proof/Whitefoot/` along their imports (`Lexer`, `Literals`, `Terminals`,
`Analysis`, `Derive`, `Segments`, `Front`, `Render`, `Delivery`) and
`Example.lean`; `SyntaxStatements.lean`; `SyntaxProof/FloatInterval.lean`,
the test for a nonzero finite bit pattern (`FloatBits.valid`);
`SyntaxProof/Lowered.lean`, the definitions
the joints share; `SyntaxProof/Embedded.lean`, the literals;
`SyntaxProof/Shared.lean`, the lemmas more than one piece needs
(`derives_iff_shapes`, `LTree.tokens_flatten`, `satisfies_of_shape_text`,
`shaped_of_shape_text`) and the proof of `ConditionalFormsNeverCompete`;
`Embed.lean`, the elaborators; and
`proof/Fixtures/SyntaxStatementChecks.lean`, the checks. A piece file imports
`SyntaxProof/Shared.lean` and nothing of the machine (`Rows`, `Forms`, the
interpreter): `Tree.all`, `Tree.subtrees`, `formBlocks` and `valueForm?`,
which the statements read, are in `Delivery.lean`, so a change to the
machine rebuilds no piece.

`Literals.lean` states the rounding interval once. The search for a
spelling and the statement `RoundBinaryExact` share `FloatBits.lower`,
`upper`, `closed` and `holds`. The search uses the lower end to compute
the first possible coefficient and checks it against both ends with
`holds`.

### How a piece starts

- It first runs its statements natively, as stated, over every conformance
  case of the overlay: a throwaway change to `proof/Syntax.lean`, whose
  `caseRecords` and `judgeCase` give each case's records, bytes, tokens and
  tree, run by the check `proof` (stage `proof-syntax`) and not merged; then
  what its row of the table names. The fast workflow stops the stage at
  900 s (run 48005999477 was stopped there), so a statement evaluated at
  every node of a tree is evaluated in one pass, as the fixture's `walk`
  does, and the run prints as it goes and stops itself before the limit with
  what it has found; item 504's run below is the pattern.
- In the kernel ("What the kernel evaluates"): force a value used twice to a
  numeral; compare each name once with a literal; pass a literal proved
  equal to a model constant instead of unfolding the constant in a loop; and
  give each heavy check its own theorem, in a module of its own that imports
  `SyntaxProof/Embedded.lean` and not `SyntaxStatements.lean`, so that its
  time is read from the build and a fix to a shared statement does not pay
  it again. The piece's own file imports that module and derives its
  statement.
- A piece that edits `Literals.lean`, `Analysis.lean`, `Delivery.lean` or
  another file under the statements rebuilds every merged piece's proofs as
  well, so its build over main's kept directory grows as the pieces merge.
  The engine reports the duration of a passing job. Where available, the
  full GitHub Actions job log gives the CPU model, the number of modules
  to rebuild after a cache restore and each stage's time and budget
  ("Item 868's float spelling checks" and "Item 873's proof"). Before its
  full check, such a piece times the build over main's kept directory.
  For a comparison on one machine, item 504 used a throwaway commit that
  builds main and then the piece over it and prints the CPU model
  ("The route for GRAM-1's analysis").

### The run over the conformance cases

Item 504 evaluated natively, over every conformance case of the overlay,
each statement that a case's tokens or derivation trees can evaluate, on the
joints' definitions as they merge: a throwaway commit, 34a04544c, over the
branch at 43482cda5 (main at e41e8aa0b merged), has `proof/Syntax.lean`
import the fixture and call its checks on every record of every case, as
055667f71 did over the branch at 13f0b0b29. Run 48118064966, 2026-12-08,
stage `proof-syntax`, 64.6 s; the run prints its counts last as problems, so
that the end of its output shows them, and so exits 1. A case counts for a
statement when it has something to evaluate it on.

| Statement | Evaluated on | Cases | Items | Failing |
| --- | --- | --- | --- | --- |
| `LexShaped` | every token of every segment that forms | 3,360 | 714,596 tokens | 0 |
| a token's symbols overlap pairwise (inside `ArmChoiceExact`) | the same tokens | 3,360 | 714,596 tokens | 0 |
| `LoweringExact` | each derived record: the recognizer's lowered tree is well formed, of its start production, and flattens to the derivation tree | 3,241 | 3,723 trees | 0 |
| `FirstSound`, `DerivationStepsBounded`, `ArmChoiceExact`, `FollowSound` | every node of those lowered trees, in one pass (`walkRecord`) | 3,241 | 2,317,162 nodes | 0 |
| the same, each node on its own (`loweredHolds`) | the lowered trees of records of at most 2,000 tokens | 3,223 | 3,705 trees | 0 |
| `DeliveryRecursionExact`, its two sides | each derived source record | 3,241 | 3,574 trees | 0 |
| `ConstructTableTotal` | each derived record | 3,241 | 3,723 trees | 0 |
| `RenderLexes` | each derived record that names no field by a mode word, which is every one | 3,241 | 3,723 trees | 0 |
| the first half of `RenderParseInverse` | the same records | 3,241 | 3,723 trees | 0 |
| `RoundBinaryExact` | each float literal of nonzero value, at the bits `roundBinary` gives it, the bits beside them, the least subnormal and the largest finite value | 24 | 61 literals | 0 |

The same checks on part L2's files as at ddef24355, over 3,359 cases, found
no failing case either (run 48019300829, commit 055667f71, 47.7 s; and run
48018489407, commit 03ebee357, which leaves out the counts and passed).

Item 875 ran `DeliveryRecursionExact` as it fixed it ("Fixes to the shared
statements") the same way: a throwaway commit, ef3303aa6, over the branch at
a43ec794b (main at f24d7df5f merged), has `proof/Syntax.lean` evaluate the
fixture's `checkDelivery` on every derived source record of every case of
the overlay, the generated families `D2` and `D3` of
`l2-proof-probes/L2Check2.lean` over the model's own definitions, and the
statement as written on the witnesses `braceLoop` and `braceGive`. Run
48530155664, 2026-12-10, stage `proof-syntax`, 8.8 s, which exits 1 to show
its counts:

| Evaluated on | Items | Reachable | Failing |
| --- | --- | --- | --- |
| each derived source record of the cases, 3,241 of 3,362 having one | 3,574 trees | | 0 |
| `D2`, a value conditional whose then-block is one or two statements | 6,012 programs | 3,796 | 0 |
| `D3`, the same in a loop | 3,340 programs | 946 | 0 |
| the witnesses, by the statement as written | 2 trees | 2 | 2 |

The fixed statement holds of both witnesses, whose tokens are not all
shaped. Of the 4,742 reachable programs the recursion accepts 1,017 (896 and
121), as many as the path judgment.

The first such run (run 48005999477, over 29ce32ffb) was stopped at 900 s
with nothing printed. It evaluated each joint at a node from the node
alone, which costs a pass over the node's subtree and, for
`ArmChoiceExact`, over the whole record, and the case
`prf1-pos-full-use-capacity` (124,106 bytes, 4,096 `use` steps) nests its
lowered tree 4,096 deep; `admissible` read every lookahead set that follows;
and `blockPaths` listed every path of a block. With the one pass, the two
sets and each outcome kept once ("Fixes to the shared statements"), the runs
above took 47.7 and 64.6 s; which of the three changes it needed was not
measured. On EX-1 and on the sources that are not canonical the one pass
agrees at every node with the evaluation from the node alone. That case
began at 13 s in run 48019300829 and at 18 s in run 48118064966, and in
neither run did a case take more than 5 s.

Before its proof, item 865 evaluated all five statements natively on all
3,362 overlay cases. The throwaway commit e0e7070f5 ran in
[run 48961248757](https://github.com/Ming-Research/Whitefoot/actions/runs/48961248757)
on 2026-12-12. The `proof-syntax` stage printed the totals as problems and
exited 1 after 10.11 s (budget 10 s). The separate `proof-theorems` stage
reported all five proofs missing with their rows marked proved.

| Statement | Evaluated on | Failing |
| --- | --- | --- |
| `SegmentsPartition` | 3,851 records | 0 |
| `LexDeterministic`, `SegmentLocal` | 14,312 segments, at their record offsets and at zero | 0 each |
| `LexLossless` | 14,302 segments whose raw formation succeeded, walking the token ranges and gaps in order | 0 |
| `LexShaped` | all 714,596 tokens of those segments | 0 |

Item 866 ran the spelling and form probes on all 3,362 overlay cases
(3,851 records, 714,596 tokens). [Run 48961551505](https://github.com/Ming-Research/Whitefoot/actions/runs/48961551505)
used throwaway commit `5d2b52f67` on `f7f7e07d5`. The ordinary syntax
comparison reported zero differences. The temporary `proof-syntax` stage
printed the counts as problems and exited 1 in 10.01 s against a 10 s
budget. In the same run, `proof-theorems` reported all five missing
theorems when given the proposed table before the proofs.

The literal checks grouped legal spellings across all formed segments,
including those of records that failed a later judgment. Each group had one
representative. For every group the control produced a different spelling
that retained the key, failed legality and disagreed with the representative
when compared without the legality filter.

| Statement | Instances | Failing | Controls that fired in the same run |
| --- | --- | --- | --- |
| `IntegerSpellingUnique` | 31,147 integers by `intValue?`, also compared with the sign, decimal digits of the magnitude and suffix | 0 | 1,921 groups with an extra leading zero |
| `FloatSpellingUnique` | 55 floats by `floatDenotes`, including the sign of zero | 0 | 47 groups with a zero appended to the fraction |
| `TextItemSpellingUnique` | 468,440 items by quote and scalar value, also compared with `canonicalItem` | 0 | 123 groups with a leading zero in the hex escape |
| `IntegerMatchSelectsOne` | 632 uniqueness and 628 existence checks | 0 | 30 duplicate first values rejected by `admittedArmSet` and selected twice, 30 missing hits detected with the candidate indices removed |
| `ConstructTableTotal` | 689,176 row counts across four callee classes in a walk of 1,360,326 nodes including leaves | 0 | dropping the selector gave multiple rows at 17,369 unmarked calls and 2,886 `set_stmt` nodes |
| `AtomOnlyPositionsDeriveNoCall`, first conjunct | `atomOnlyAreAtoms` on the seven production occurrences | 0 | adding `expr` to the list made the check fail |
| Second conjunct | 12,829 atoms occupying a whole `expr` and 62,106 other atoms, each tried as both `call` and `truth_apply` | 0 | all 17,440 calls and 109 truth applications recognized to their exact ends |

Of 1,198 matches, 33 had headers decodable from literals and `else` alone
and 30 of those passed `admittedArmSet`. For each such set the probe tested
every arm value, its two neighbours and one above the maximum, counting
each distinct value once. It checked existence when a value or else arm
covered the value.

The tree walk consumed all tokens of each of the 3,723 derived records and
checked `Tok.shaped` throughout. The atom probe started `recognize` at the
node's first token in the full record, so the closing decision saw the
actual following tokens. It counted a hit only at the node's end. This
samples recognition in context. The implication in `Spelling.lean` instead
uses derivations directly, so it needs only `GrammarUnambiguous`.

Before its proof, item 867 ran `RoundBinaryExact` natively again, on the
rationals the runs above leave out: the fixture's sample points have powers
of two for denominators, and a decimal literal's value has a power of ten. A
throwaway commit, 6dec2bbbf, over the branch at adf659494 (main at b3daea40e
merged), has `proof/Syntax.lean` evaluate the statement at each point below
and at each float literal of the overlay's cases; run 48528117106,
2026-12-10, stage `proof-syntax`, 43.3 s, which prints its counts last as
problems and so exits 1. At each point and format it compares both sides of
the statement at the bits `roundBinary` gives, at the bits beside them (the
significand one below and one and two above, the neighbours across the
binade's ends, the other sign), at the same bits around the bits a search
apart from `floorLog` and the rounding finds (the floor of the binary
logarithm stepped from the estimate, the significand truncated), at the
least subnormal and at the largest finite value. A point *uncovered* lies
strictly between the least subnormal's lower end and the largest value's
upper end with none of those bits holding it.

| Family | `f32` points | `f64` points | Disagreeing | Uncovered |
| --- | --- | --- | --- | --- |
| `c * 10 ^ e`, `c` in 1..999, `e` in -50..40 (`f32`) and -345..310 (`f64`) | 90,909 | 655,344 | 0 | 0 |
| `c * 10 ^ e` over the same `e`, for 144 coefficients of 8 to 18 digits around `2 ^ 24`, `2 ^ 25`, `2 ^ 53`, `2 ^ 54`, `3 * 2 ^ 52`, `10 ^ 7`, `10 ^ 8`, `10 ^ 16` and `10 ^ 17` | 13,104 | 94,464 | 0 | 0 |
| 20 decimals at the ends of both ranges (beside the least normal value, the least subnormal, half of it and the largest value, and at or beside the halfway point above the largest), both signs | 40 | 40 | 0 | 0 |
| `n / d * 2 ^ k`, `n` and `d` in 1..32, `k` around the least subnormal, the largest value and one and every 13th between (178 and 376 exponents) | 182,272 | 385,024 | 0 | 0 |
| the float literals of the cases, by `checkRoundLiteral` and by the checks above | 24 cases, 61 literals | | 0 | 0 |

`SyntaxProof/Rounding.lean` then proves the statement.

Before its proofs, item 872 ran its statements again as item 504 did: a
throwaway commit, 3ff2cbdd3, over the branch at f7f7e07d5, has
`proof/Syntax.lean` as 34a04544c has it; run 48532435190, 2026-12-10, stage
`proof-syntax`, 52.1 s, exiting 1 as above. Over 3,362 cases, a token's
symbols overlap pairwise on 714,596 tokens of 3,360 cases, and `FirstSound`,
`ArmChoiceExact` and `FollowSound` hold at 2,317,162 nodes of 3,241 cases in
one pass and on 3,705 trees of 3,223 cases node by node, with 0 failing, the
counts of the table above. `TablesClosed` is evaluated on the model's tables
by the fixture's `#guard`s, which every build of the fixtures runs and which
held in that run's build. `SyntaxProof/Select.lean` then proves the four
statements, the last three from `GrammarTablesBounded` and
`GrammarStrongLL2`.

Before its proofs, item 874 compared `derive` natively with a recognizer
that reads no `FIRST_2`, `FOLLOW_2` or `SELECT_2` table
(`l2-proof-probes/RecognizeProbe.lean`): for each production and token
position it lists every end position at which the production derives the
tokens between, with up to two of the trees `Shapes` admits, each node's
result at a position computed once. A throwaway commit, fb0b8958d, over main
at 385b48b17, has `proof/Syntax.lean` run it on every record of every case,
from the record's start production, and on each segment that forms, from the
segment's; run 48539568242, 2026-12-10, stage `proof-syntax`, which prints
its counts last as problems and so exits 1. All 3,362 cases of the overlay
ran, 18,143 token lists in 22 s with the rest of the stage's checks; no list
passed the probe's limit on combinations and no node was entered again at
the position it started from.

| Check | Token lists | Failing |
| --- | --- | --- |
| (S) where `derive` gives a tree, the probe's trees over all the tokens are exactly that tree | 17,963 | 0 |
| (C) where the probe derives the tokens, `derive` gives a tree | 17,963 | 0 |
| (U) no production derives a span the probe computed with two trees | 18,143 | 0 |

Each check reported its control and passed the same input unchanged: EX-1's
tree with its first leaf changed fails (S); a start production that chooses
between two productions each deriving `x` fails (U), and one that chooses
between two equal terminals `x` passes; the probe derives `x` from `expr`,
which `derive` refuses because `expr` is no start production, and (C) reports
it. The largest case, `prf1-pos-full-use-capacity` (124,106 bytes), ran last
and took 9 s. An earlier throwaway commit, f49036f27, failed to parse the
probe (run 48536904564). `SyntaxProof/Recognize.lean` then proves
`RecognitionExact` from `ArmChoiceExact`, `LoweringExact` and
`DerivationStepsBounded`, and `GrammarUnambiguous` from `ArmChoiceExact`,
`LoweringExact` and `GrammarFollowsInhabited`.

Its first builds stopped at Lean's maximum recursion depth in the
recognizer's step at a nonterminal, proved by `rfl` (run 48539574991, commit
e3b27e49f) and by `simp only [recognize, hc]` (run 48543289977, commit
f25166ef9). At a nonterminal `recognize` matches on `chooseArm`, which reads
`arms` before anything else, so a reduction of that match evaluates `arms`
over the grammar whatever the nonterminal; that the definitional check of
the first build and the equation lemmas of `recognize` the second asked for
did so is a guess. The file proves the steps at a nonterminal of
`recognizeWith`, the same loop with the choice of an arm a parameter, where
the match stops at the parameter, and `recognize_eq_with` gives `recognize`
as `recognizeWith chooseArm` by `rfl`; that build passed (run 48548553964,
commit d0ae2c663).

It passed slowly. Throwaway commits that turn Lean's profiler on in the
module and fail at its end, so that the failed build prints the module's
time and each declaration over the threshold, measured the module on the
engine's runner `14900k`:

| Commit (run) | The module | Kernel | Declarations over the threshold |
| --- | --- | --- | --- |
| 96f39fc7b (48552132959) | 149 s | 148 s | `chooseArm_mem` 32.8 s (`unfold chooseArm`), `rec_n_some` 37.9 s (`simp only` through the `if`), `derive_ok` 39.6 s and `derive_of` 37.9 s (`unfold derive`, `simpa`) |
| 3c9873058 (48555646422) | 85 s | 84 s | a copy of `chooseArm` and one of `derive` written out again, equated with them by `rfl`: 38.6 and 45 s |
| dc09ef0d9 (48557635541) | 78 s | 77 s | the same copies equated as functions: 34.1 and 42.4 s |
| 92f27087e (48559767088) | 1.4 s | 0.19 s | none over 0.5 s |

Each slow declaration had the kernel relate `chooseArm` or `derive` to its
body, or to a copy written out again with matchers of its own, and each cost
about one evaluation of the grammar's constants (a guess: no run named the
step). The last row built copies from the definitions' stored values.
`with_param% f c` makes the constant `c` a parameter of the stored value of
`f`. At that revision the two copies gave `chooseArm = chooseWith arms` and
`derive = deriveWith recognize` by reflexivity. Lemmas about the copies
held with `arms` or the recognizer a variable, where their matches stop.
The current model defines `chooseArm` directly as `chooseArmWith arms`
and still uses `with_param%` for `derive`. [Headroom study](../test-economy/lean-headroom.md#the-table-as-the-only-supplied-argument-2026-12-16)

### Item 868's float spelling checks

The old model with just the two conformance cases (6525c54da, run
48961508080) failed `proof-syntax` on exactly those cases out of 3,364.
It rejected the lower tie and accepted the later spelling. Both cases
passed against the compiler. With the same old model under the new
fixtures (temporary b929dab27, run 48961510551), both the pair's legality
guard and the guard evaluating `FloatCanonicalIsLeast` on tokens failed.

Before the proof, temporary 49ad11d96 over b31dfeee7 ran the corrected
model on every formed float token of the overlay (run 48961513175).
Of 3,364 cases, 26 contained 68 float literals, 59 of them candidates
of nonzero bits, including `1.5e-0_f64`. There were zero failures of the
statement and zero differences from the overlay. The same run compared
the search with the probe's search by significant digit count. The latter
enumerates through three digits beyond the minimum (`canonicalWide … 3`),
so agreement covers these samples. The last column uses one extra digit,
as the old model did.

| Family | Values | Different with three extra digits | Different with one |
| --- | ---: | ---: | ---: |
| W1, f64 `2^52 + j` | 300 | 0 | 27 |
| W2, f64 `2^53 + 2j` | 200 | 0 | 20 |
| W3, f64 `10^16 + 2j` | 200 | 0 | 20 |
| W4, f32 `2^23 + j` | 300 | 0 | 0 |
| W4, f32 `2^24 + 2j` | 200 | 0 | 0 |
| W4, f32 `10^8 + 8j` | 150 | 0 | 0 |

The temporary run reported its six lines of counts as problems so they
would appear in the returned log. Its `proof-syntax` exited 1 in 6.11 s.

`FloatLeast.lean` proves `floatCanonicalIsLeast_of_roundBinaryExact`.
`layout_sound` reads each layout minimum back as a candidate.
`cover_candidate` gives every candidate a layout minimum that comes
no later in FORM-5's order, shortening `e-0` to `e0` when necessary.
`exact_layout` places the exact decimal within the bound, so the search
reaches a nonempty length. The implication leaves `RoundBinaryExact`
to the composition in item 864.

With the proof and the original check driver, commit 08b27fcaf passed
`proof` on 2026-12-12 (run 48964069801, job 150599718454). The syntax
stage judged 3,364 cases with zero differences in 4.71 s. On a Xeon
Platinum 8370C the restored build counted 159 of 289 modules to rebuild.
`proof-build-cached-wide` took 195.47 s against a 235 s budget, with
8.1 s for `Whitefoot.SyntaxProof.FloatLeast`.

### Item 869's grammar data

`SyntaxProof/GrammarDataKernel.lean` compares the lowered rules with
`rulesLit` read back through the nonterminal and terminal tables. It checks
the range of every index and the order of first occurrences on numbers.
`SyntaxProof/GrammarData.lean` proves that reading a table without duplicates
commutes with erasing later occurrences of in-range indices and that
`listIndex` recovers each index. This gives the model's two tables and
recovers the indexed rules. For the overlap masks, the kernel checks each
fixed atom's one token once, then uses its shape and text at that index.
The proof transfers membership by `satisfies_of_shape_text`.

The native checks of this statement are the six guards in
`Fixtures/SyntaxStatementChecks.lean`. None depends on the source of a
case. On 2026-12-12, run 48961545575 at c9d1137b4 built the guards and
judged 3,362 cases with no syntax differences. Only the theorem table
failed when it required `grammarDataLiteral` before the proof was added.
Run 48963386649 at c1a6d74d7 passed the check `proof`.

Time of each `decide +kernel` command in milliseconds, measured with
`#ms` as in `l2-proof-probes/L2Ms.lean`, with asynchronous elaboration off.
Run 48963384137 (f4917da5e, Xeon 6975P-C, 2026-12-12) reported the times
as Lean errors. These are the commands of c1a6d74d7, copied into a fixture.

| Check | ms |
| --- | ---: |
| `ruleFields` | 3,930 |
| `namesSorted` | 2,292 |
| `termsDistinct` | 2,357 |
| `ruleBounds` | 285 |
| `nameOrder` | 1,591 |
| `termOrder` | 725 |
| `reserved_eq` | 2,937 |
| `productions_eq` | 3,821 |
| `starts_eq` | 140 |
| `count_eq` | 8 |
| `atoms_eq` | 1,024 |
| `masks_eq` | 6,779 |

The sum was 25.889 s, above the aim of about 20 s. The direct check of
distinct names took 11.806 s in run 48961548246 (b0273080a, Xeon 6975P-C).
Coverage also reported the two probe fixtures missing from the fixture
imports in that run. The later probes included both imports.
In run 48962238242 (155d17687, EPYC 7763), the
direct check took 13.729 s and checking a permutation and adjacent
`String.lt` comparisons took 22.163 s. Two changes gave the check above.
In run 48962982411 (502694a0c, Xeon 6975P-C), adjacent comparisons alone
took 5.951 s on characters and 2.284 s on UTF-8 bytes. Strict byte order
suffices for distinctness. In run 48963384137, checking the permutation
by distinctness, bounds and membership of every index took 6.185 s,
checking just length and bounds 0.020 s. The proof derives distinct indices
from distinct names and coverage from length and bounds. In that run the
masks took 4.904 s if distinct indices of fixed atoms were assumed to have
different spellings. The proof keeps the model's spelling comparison,
which also covers arbitrary indices in the equality of the two functions.

Build times in seconds, run 48963843126 (4719537d1, Xeon 6975P-C,
2026-12-12). After the ordinary checks the probe built main (4640f1df1)
from nothing and the branch (c1a6d74d7) over it in the same directory,
then repeated the pair in a fresh directory. All four builds succeeded.
The probe exited 1 to show the times. Lake reports the two modules' jobs
individually, including elaboration. Their sums include the object and
dynamic library jobs.

| Pair | Main from nothing | Branch over main | GrammarDataKernel | GrammarData | Both modules, summed jobs |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 251.93 | 73.03 | 24 | 9.4 | 33.775 |
| 2 | 257.32 | 74.03 | 25 | 9.5 | 34.875 |

The incremental builds fit the 100 s `proof-build-cached` budget. Main
alone exceeded the 205 s `proof-build` budget both times. Adding the two
modules' job times to main gives about 285.7 and 292.2 s. This estimate
counts the entire build of the changed module and ignores parallelism.
Run 48965303818 (a201f6053, EPYC 9V45, 2026-12-12) built the branch at
5ebcd2928 from nothing in the ordinary sequence of stages, after merging
main at 13479eb36. All stages passed and the probe exited 1 to report
the times. The build took 243.43 s against 170 s. Lake reported 37 s for
`GrammarDataKernel` and 14 s for `GrammarData`. The CPU and revision both
differ from the paired builds, so these readings do not measure what the
change adds to a cold build.

Applying the Linux budget formula to the two measured Xeon 6975P-C
cold builds of main gives 290 s (1.1 × 257.32 + 2.695, rounded up to
5 s), and to the one measured EPYC 9V45 cold build of the branch gives
270 s (1.1 × 243.43, rounded up). These samples fall short of 20 runs
per CPU model. The incremental measurements and the estimates above
contribute no cold-build readings.

### Item 871's certificates

`SyntaxProof/ShapeCert.lean` computes two certificates natively as it is
elaborated (`nats%`) and has the kernel check them over the literal rules;
`SyntaxProof/Shape.lean` derives the two statements from the checks alone.

- `DerivationStepsBounded`: each nonterminal has a flag that it derives no
  token, a bound on the steps of such a derivation and a rank, a terminal the
  rank 4,095. Each rule is checked so that a tree of no token takes at most
  its nonterminal's bound, below 4,096, and a tree of `n` tokens at most
  `4096 * n` steps less its symbol's rank: at a node with one child of
  tokens, the child's rank covers the node's rank, its two steps and the
  other children's bounds; with two or more, twice the least rank does. A
  node takes 2 steps in the check, a production's node 2 and a decision's 1
  in `LTree.steps`, so the check needs no premise about which nonterminals
  are productions.
- `GrammarFollowsInhabited`: each nonterminal has a string of its `FIRST_2`
  from one of its rules whose nonterminals' strings come earlier, and a
  string of its `FOLLOW_2`, `SOURCE_END` twice for a start production and
  otherwise from a position of a rule whose left side's string comes earlier.
  `TablesClosed` speaks only of settled tables, and `follow2` is empty where
  `follow2?` does not settle, so the proof takes `GrammarTablesBounded` as
  well, which row 871 of the table above allows.

Throwaway commit b18bd4edd over the branch at 00c5b8db5 (main at b3daea40e
merged), run 48528408859 on 2026-12-10, on the engine's self-hosted runner `14900k`, whose CPU
the budget table maps to no class:

| What | Result |
| --- | --- |
| `DerivationStepsBounded` at every node of every case's lowered tree, in one pass (`proof/Syntax.lean` of that commit, stage `proof-syntax`, 6.3 s) | 3,241 of 3,362 cases, 3,723 trees, 2,317,162 nodes, 0 failing; every tree well formed; at most 24 steps a token at a node of tokens (`ent3-pos-s4-requires-fact`), against the 4,096 `derive`'s fuel gives |
| `GrammarFollowsInhabited` (`followInhabitedAt` of the fixture) | 289 of 289 nonterminals |
| the certificates, natively (`Fixtures/ShapeProbe.lean` of that commit) | 289 nonterminals, 564 rules, 122 lookahead symbols; 124 nullable, the largest empty-derivation bound 4; least rank 4,063, the longest chain of positions whose other positions are nullable 12 nonterminals; least margin of the checks of nullable rules and of single positions 0 (the bounds are the least and the ranks the greatest that pass), of two or more children of tokens 4,017; `FIRST_2` orders up to 10, `FOLLOW_2` orders up to 15 |
| `decide +kernel` of the steps check (`#ms`) | 0.88 s |
| `decide +kernel` of the follow check (`#ms`) | 5.37 s |

The first build of the proofs (commit eed8ec630, run 48527575763) stopped at
Lean's maximum recursion depth where a definitional check of `endEnd` and of
`F2.cat`'s mask array reached `nLa` and `eofIndex`, which the elaborator then
evaluated over the grammar; stated over any count of symbols and
instantiated, the lemmas elaborate.

The change rebuilds `ShapeCert`, `Shape`, the library's root and what imports
the root: the kind of change that case i of
`research/investigations/test-economy/proof-build-cache.md` measured (a
theorem in a file only the root imports, 48 of 253 modules, 35.9 s on the
Xeon 8573C). With the two checks' 6.2 s that is about 42 s, below the
smallest `proof-build-cached` cell, 75 s; the hosted classes run the kernel
more slowly than the 14900K (guess: up to twice), and `ShapeCert` adds a
module with code, as case v did, so the full check's run of `proof.yml` reads
the stage on a hosted class before the merge.

### Item 873's proof

Before the proof, commit 24d2dba39 ran the fixture's `loweringHolds` and a
check of `Shapes` on every production node, in `proof/Syntax.lean` for this
run only. Run 48961480975 on 2026-12-12 visited all 3,362 overlay cases
(3,851 records). In 3,241 cases a record derived a tree. All 3,723 such
trees passed, including all 655,660 production nodes. The check worked up
from the leaves. At a production, each reference consumed one already
checked child, and the remaining EBNF sequence determined whether a split
of the children worked. The result at the root also had to equal the
tree of `derive`.

These trees can refute only the direction from lowered trees to
derivations. Each already has its own lowered witness. For the other
direction the run checked the construction's premises across the whole
grammar. A separate traversal of the EBNF enumerated the places, decoded
each name back to its production and path, and compared each list of arms
in order with the rules under that name. All 102 productions, 289 places
(productions and decisions) and 564 rules matched. The production names
were distinct and neither they nor the references contained `#`.

The controls ran first. The check rejected an `alias_decl` missing its
first child and the same node renamed to `item`. It rejected a duplicate
production, a `#` in a production name and in a reference, and an unknown
left side. Both removing the first arm of `program#` and moving it to
`item#1.1` failed the comparison of the arms of `program#`.

The temporary `proof-syntax` exited 1 to show these counts in the summary,
with zero probe failures and zero other differences. It took 10.31 s
against the stage's 10 s budget. The same run marked the statement proved
before the proof existed. `proof-theorems` reported the missing
`Kernel.loweringExact`.

`LoweringNames.lean` checks only the name conditions on the EBNF.
Commit 4ba518dbc repeated each check with `#ms` and asynchronous
elaboration off. In run 48963099670 on 2026-12-12 the two
`decide +kernel` commands took 1,259 and 1,723 ms in the build. The
four invocations in the job ranged from 1,259 to 1,285 ms for distinct
names and 1,714 to 1,743 ms for the separators. These times include
elaboration. The temporary command reported them as errors.

`Lowering.lean` reasons about the indexing of rules without evaluating
the indexed grammar in the kernel. Induction on `Shapes` constructs
a forest for the symbols a fragment contributes to its parent. For a
`+`, the first copy goes into the parent and the remaining copies use the
same rules as a `*`. In the converse direction, the production name and
child indices in a decision name recover its unique EBNF node. Induction
on expressions shows that each emitted rule preserves the reading of its
left side there. Induction on a well-formed lowered tree then gives the
source derivation of its flattening.

[Run 48963784116](https://github.com/Ming-Research/Whitefoot/actions/runs/48963784116/job/150598818392)
on 2026-12-12 passed on fd0d40f09, with the temporary
checks removed and `proof/Syntax.lean` unchanged from main. On the Xeon
6975P-C, Lake built `LoweringNames` in 4.4 s and `Lowering` in 1.5 s.
All stages finished within their Linux budgets in
`.github/time-budgets.txt`.

| Stage | Seconds | Budget in seconds |
| --- | ---: | ---: |
| `proof-coverage` | 0.70 | 10 |
| `proof-build-cached` | 46.02 | 100 |
| `proof-theorems` | 1.00 | 10 |
| `proof-conformance` | 3.50 | 10 |
| `proof-runs` | 24.12 | 45 |
| `proof-syntax` | 3.20 | 10 |

[Run 48964104147](https://github.com/Ming-Research/Whitefoot/actions/runs/48964104147/job/150599832866)
on the same day at f50882df0, with only this record changed, also passed
within all six budgets on the EPYC 9V74. The cached build took 54.92 s of
75 s and the syntax check 3.60 s of 10 s.

### Item 875's proof

`SyntaxProof/Delivery.lean` proves `DeliveryRecursionExact` with no premise,
from eight modules beside it, 4,348 lines in all against the guess of 1,800
to 2,500:

- `DeliveryGrammar`: what the kernel evaluates of the grammar data alone:
  only `program` and `graph_segment` derive no token and no right-hand side
  refers to either; a rank falls from a production to each production its one
  child may be; a production that holds no statement refers to none that
  does; the right-hand side of each production that holds a block, an arm or
  a value form; and raw formation of `{` gives one punctuation token.
- `DeliveryBasics`, `DeliveryShape` and `DeliveryWalk`: sizes, descendants,
  `bracedBlocks` as a recursion over the children, the unfolding of GIVE-1's
  functions at each production they distinguish, the structure `W` of the
  statements, value forms and arms both judgments read, and the walks of
  both judgments over a tree's descendants.
- `DeliveryBlocks`, `DeliveryLeaves` and `DeliveryCore`: by induction over
  `W`, a statement has a path that reaches its end exactly when `completes`
  is false, a delivering path exactly when `deliveries` counts one, and a
  path that breaks out to a loop exactly when `breaksTo` finds a break to it;
  a block agrees where each statement before its last reaches its end, which
  FN-11's reachability and the place of deliveries give.
- `DeliveryTrees`: a derivation from `program` over shaped tokens gives every
  node the children `W` states, and has at most fifteen times its tokens and
  one nodes, so the fuel of GIVE-1's functions, its tokens and one times 128,
  is more than twice its size.
- `Delivery`: joins the two; that each value form a binding holds has a
  delivering path, which a value form nested in it needs, comes by induction
  on its size.

The route differs from the table's in two places: the fuel is bounded by the
grammar's ranks, not by the recognizer's steps, so no other piece's statement
is a premise; and `blockPaths`, which keeps each outcome once, needed only
core's `List.mem_eraseDups`.

The fix of the statement ("Fixes to the shared statements") edits
`SyntaxStatements.lean`, which every piece's proofs import, so over main's
kept directory the branch rebuilds 74 of 285 modules (12 changed), the class
`proof-build-cached`, and with them every merged piece's proofs. Throwaway
commit 4642ac2cc, over the branch at e772c0e09 (main at 48dfda044 merged),
replaces `.github/proof-check.sh` with a probe that builds main's `proof/` at
48dfda044 and then the branch's over it, twice and alternately: run
48556016961, 2026-12-10, a hosted AMD EPYC 9V74 of four processors with
main's kept directory restored, over which main built nothing (0.6 s).
Seconds of wall time, and the seconds the build log gives each job, summed
(a sum over four processes, not wall time); the work's own jobs are its
modules and `Fixtures/SyntaxStatementChecks`:

| Build | Wall | Jobs | Job seconds | The work's own | The slowest jobs |
| --- | --- | --- | --- | --- | --- |
| the branch over main | 138.6 | 107 | 369.4 | 51.6 | `Select` 68.0, `Shape` 16.0, `Fixtures.DerivationOrderTesting` 15.0, `Fixtures.OwnershipCounterexamples` 15.0, `DeliveryCore` 12.0 |
| main over the branch | 132.9 | 83 | 323.8 | 10.5 | `Select` 64.0, `Fixtures.OwnershipCounterexamples` 16.0, `Fixtures.DerivationOrderTesting` 15.0, `Shape` 14.0, `Fixtures.DerivationTesting` 10.0 |
| the branch over main again | 133.7 | 83 | 328.8 | 8.9 | `Select` 66.0, `Shape` 16.0, `Fixtures.OwnershipCounterexamples` 16.0, `Fixtures.DerivationOrderTesting` 14.0, `Fixtures.Chapter6` 10.0 |

The first build is the merge's: the second found the outputs of the modules
main lacks from the first, whose inputs were the same again. The row
`proof-build-cached` is 75 s on the EPYC 9V74, so the change overruns it by
64 s; the edit of one statement makes the build 85 to 88 % as long as main's
from nothing on that class (156.8 and 160.4 s at 7d2b357c2, above). Without
the edit the branch would rebuild the 47 modules under the root and its own,
which would fit (a guess: case i of
`research/investigations/test-economy/proof-build-cache.md` rebuilt 48 in
35.9 s on the Xeon 8573C). Counted by modules the build is not wide; by their
source lines it is 24 % of the model. A raise or another handling is the
owner's, asked in item 875.

### Item 876's rendering checks

`renderLexes_of` takes `LoweringExact` to obtain a lowered tree and
`GrammarDataLiteral` to read its rules. `FirstSound` and
`GrammarTablesBounded` give the nullable flag of every subtree with an
empty yield. The proof lifts the check at each cut to neighboring leaves,
then reads the rendering from the end back to the first token. This gives
the reading of the bytes after a dot when a lower word could take a mode
suffix. A match there would require a field named by a mode word or an
operation name after the dot. The first violates `modeStepFree`, the second
the pair check. Before a range, a numeric token cannot end in a dot by
its digits or literal predicate.

Before the proof, the throwaway commit 5f00bf109 over 8449d81f8 ran the
fixture's `checkRenderLexes` on every derived record of the overlay. Run
48961607284 on 2026-12-12 visited all 3,362 cases. Of them 3,241 gave
3,723 trees, all meeting the premises and none failing. The same run
enumerated 598 pairs of positions in the 564 lowered rules with only
nullable symbols between them. Of the 3,472 terminal pairs at those
positions, counting repetitions, none failed `pairSafe`. The two closure
checks and the check of each cut also passed. As in item 504's run,
`proof-syntax` printed the counts as problems and exited 1.

`RenderLexTables.lean` groups the exclusions by the two terminal
predicates. For example a single dot requires IDENT or TYPEID on its
right, and a numeric literal may precede a double dot but never a single
one. For each nonterminal the certificate gives LAST and a mask of the
terminals excluded immediately before any of its possible first
terminals. The latter is computed from the first symbols of the literal
FIRST table. The kernel checks both masks for closure under the rules.
At each cut of a right side, the preceding symbol's LAST must be disjoint
from the exclusions of the suffix, including those reached across a
nullable prefix.

Run 48962247720 on 2026-12-12 timed the commands containing
`decide +kernel` with asynchronous elaboration off, in the throwaway
commit 2eb30d71e. The table gives the first build (`proof-build-cached`).
The timing command reported each time as an error, so the later stages
rebuilt the module too.

| Check | ms |
| --- | ---: |
| Terminal predicates equal the literals | 4,430 |
| Nullable flags equal the FIRST table's | 143 |
| Left masks for the exclusion classes | 693 |
| Exclusions for each right terminal | 557 |
| LAST closure | 4,030 |
| Closure of first-terminal exclusions | 4,057 |
| Disjointness at every cut | 6,223 |

### Item 877's proof

`renderParseInverse_of` in `SyntaxProof/RenderInverse.lean` proves
`RenderParseInverse` from all six premises row 877 allows. The proof takes
`SegmentsPartition` for the segments of a rendering: adjacent ranges from its
start to its end, each nonempty. Without it, the proof would show that
`eraseDups` keeps the increasing list of segment starts whole.

The lemmas lie in five files, none over 1,100 lines.
`RenderInverseLex.lean` and `RenderInverseTree.lean` build side by side, and
so do `RenderInverseLayout.lean` and `RenderInverseChunks.lean`, which import
the tree file.

| File | Lines | What it proves |
| --- | --- | --- |
| `RenderInverseLex.lean` | 1,013 | raw formation of bytes that end in an LF, followed by more bytes, is the formation of each part (`formSegment_append`, `formSegment_split`, `formSegment_join`); a shaped token's text is nonempty and holds no LF |
| `RenderInverseTree.lean` | 936 | a token's range changes no judgment and no rendering, which is the second half (`canonical_unique`); every top-level item and graph row leads with a leaf; the shapes of `program`, `graph_file` and `graph_segment`; what a derived record's judgment says of its segments |
| `RenderInverseLayout.lean` | 615 | a rendering is its items, with one LF or an empty line between two of them and one LF at the end; no line inside an item begins with a lower byte |
| `RenderInverseChunks.lean` | 347 | segment starts fall only where an item's chunk begins; the bytes between two chunk starts are those chunks |
| `RenderInverse.lean` | 658 | each run of items forms its tokens again; every segment passes; the composition |

This piece proves its lexer lemma from `formAt`'s definition. The
composition supplies the lexical and segmentation theorems from
`Lexer.lean` to `RenderInv.renderParseInverse_of`.

A run of a graph record's rows that holds no module row is no graph record
on its own. The proof extends such a run until it holds one:

- a run of package rows alone runs on to the first module row;
- a run of entry rows alone runs back from the last module row.

Both the extended run and the part added form their tokens by
`RenderLexes`. The split at the LF between the two parts then leaves the
run's own tokens (`form_right`, `form_left`).

Before the proof, both halves were evaluated over the conformance cases.
The throwaway commit 93aff023f, over the branch at ec5f73b0c (main at
f24d7df5f merged), has `proof/Syntax.lean` evaluate them on every derived
record of every case of the overlay:

- the first half by the fixture's `checkRenderDerives`;
- the second by `rendering t == rendering t.erase`, its core.

The definitions both halves read are the same as at item 504's run:
`git diff 43482cda5` over `Render.lean`, `Lexer.lean`, `Segments.lean`,
`Front.lean`, `Derive.lean`, `Terminals.lean`, `Grammar.lean`,
`Literals.lean` and `SyntaxStatements.lean` is empty. Run 48572687603 on
2026-12-10, stage `proof-syntax`, took 11.2 s, 10 s of it for the
evaluation. It prints its counts last as problems, so it exits 1. The
commit's first run, 48539375335, ran the same evaluation, but the work kept
no copy of its output.

| Half | Cases | Records | Failing |
| --- | --- | --- | --- |
| the first, on records that name no field by a mode word | 3,241 | 3,723 | 0 |
| the second | 3,241 | 3,723 | 0 |

Of the 3,362 cases, 3,241 have a derived record, and no derived record names
a field by a mode word.

### Fixes to the shared statements

A piece that finds a joint, a statement or a definition of the shared files
wrong commits the counterexample to the fixture file, makes the smallest fix
in its own work as a commit of its own, adds the fix to this list, and
reports it to the owner in a question of its work; the other pieces take it
when they merge main. A defect of a rule of the draft is amended on main as
an ordinary specification change, and a build budget too small for a piece
is raised by a question to the owner that gives the measured times.

Item 504 made these after the probes:

- `admissible` first asked only that the sets that follow hold a pair of
  `FOLLOW_2`, and `ArmChoiceExact` was then false (the witness under
  `ArmChoiceExact` above). It now asks that each set's symbols overlap
  pairwise, and of the first two sets only, the two `chooseArm` reads: the
  joint is no weaker, and a check of it reads two sets, not the rest of the
  record.
- `blockPaths`, GIVE-1's path judgment, listed every path of a block, `2^k`
  of them for `k` statements that each reach their end two ways. It keeps
  each outcome, a count of deliveries and an end, once: the judgments read
  only which outcomes occur, so no statement's truth changes, and the
  fixture judges a block of 40 such conditionals (`manyWays`).

Item 875 made this one:

- `DeliveryRecursionExact` held of any token texts, and a derivation whose
  atomic statement names its two bindings `{` and `}`, tokens of shape
  `lower` that raw formation never gives, falsifies it: the fixture's
  `braceLoop` is rejected by the recursion and accepted by the path
  judgment, and `braceGive` the other way. It now takes
  `∀ x ∈ t.tokens, x.shaped = true`, the premise of `RenderLexes`, and
  `checkDelivery` with it. `LexShaped` gives the premise of every record's
  tokens, so no source leaves the statement. The other fix, `breaksTo` and
  `deliveries` reading only the blocks the path judgment reads, would change
  `Delivery.lean`, which the machine and the construct rows import, for
  inputs no source gives.
