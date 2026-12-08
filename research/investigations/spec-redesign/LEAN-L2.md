# Part L2 of the Lean model: the lexical structure, the grammar and the construct table

Item 490 (L2) models chapters 3 and 4 of `spec/next/kernel-spec.md` and the
worked example EX-1 in the library `Whitefoot` (`proof/`, namespace
`Kernel`), and states part L2's statements. This note records the gaps of the
draft the work filled, the readings the model takes, how each disagreement
between the model and the conformance cases was resolved, the ledger lines
that wait for the draft front end, what exercises each construct row, and how
large the model came out. It is a design record and a measurement on the day
it names; it is deleted with `spec/next/` at the switch (C13).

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
- `SyntaxStatements.lean` states the eighteen statements of part L2, each
  `open` in `Whitefoot/theorems.txt`.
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
  parameters (`Params`; the owner's answer executable-construct-rows,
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
  under the provisional parameters. No row forms a range reference yet: a
  run of elements waits for L4's path step, so only `Fixtures/Rows.lean`'s
  probe reads through one.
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
| `psuffix` subscript | the array probe, `a[2_u64]` |
| `psuffix` subscript with a range tail | part L4, a run of elements |
| `call` of a function | the propagation probe |
| `call` of an operation row | the in-place update and array probes |
| `truth_apply` | the in-place update probe, `band(negated, small)` |
| `call` construction | the value match probe |
| `call` exchange | the exchange probe |
| `call` with `musttail` | part L6, the tail transfer |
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
| statements of part L2 | 17, in 226 Lean lines with the definitions they use |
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
