# Part L2 of the Lean model: the lexical structure, the grammar and the construct table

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
  (`tableOperation`). They still resolve the callees the fragment's cases
  call, release nothing, give no field a step and read a propagated value's
  outcome, until parts L13, L4 and L6 give theirs.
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

Item 504 proves the statements. Before any proof it checked each statement
natively, measured what Lean's kernel can evaluate of the model, and worked
out a split of the proofs into pieces. The measurements are of 2026-12-07,
on GitHub's hosted machines through the check `proof` of the fast workflow;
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

The literal tables are not kept as files. A term elaborator (`nats%` in
`l2-proof-probes/L2Ms.lean`) evaluates a term of type `List Nat` natively as
the file is elaborated and inserts its value as a literal; the kernel then
checks every property the proof needs of the literal, so the evaluation is
trusted for nothing. It adds no axiom to a theorem. Whether the axiom check
of `StandardAxioms`, which walks every declaration of the library, accepts
the elaborator's own declarations was not run; the plan keeps the elaborator
in a library of its own outside `Whitefoot`.

### The route for GRAM-1's analysis

`GrammarStrongLL2` is `strongLL2 = true`, which the kernel cannot run. The
route measured:

1. The fuel of `first2?` and `follow2?` becomes the height of the tables,
   `ntNames.length * (1 + nLa + nLa * nLa) + 1`, so that they settle by
   counting: a round that changes a table adds a string to it. The
   computation settles in 15 and 5 rounds, so nothing it gives changes.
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
takes 24.5 s. It trusts two helper fields of each set that a proved check
must derive or compare, and it looks a table up by walking a list, so the
time of the check that is proved is the certificate piece's to measure.

The build of the proofs has a budget of 115 s from nothing and of 35 to 75 s
by CPU model with main's cache restored (`.github/time-budgets.txt`). A run
with the cache builds only the modules that changed, so the 24.5 s are paid
by a build from nothing and by a change to the grammar's model or to the
certificate; from nothing, three hosted CPU models already took 115 to 128 s
(`research/investigations/test-economy/proof-build-cache.md`). The raise is
the owner's, brought with the certificate piece's own times.

### Statements and definitions the probes found wrong

Each is a statement or a definition of the model, not a rule of the draft,
except where it says so.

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
- **`canonicalFloat` is not FORM-5's least.** It compares the candidates
  with the fewest significant digits and with one more. For
  `2^52 + 14`, `4503599627370510.0` has 15 digits and
  `4503599627370509.5`, which has 17, as many bytes and comes first; the
  model judges the first legal and the second illegal (`F1`), and so for 27
  of the 300 values `2^52 + j`, 20 of 200 `2^53 + 2j` and 20 of 200
  `10^16 + 2j` (`W1` to `W3`; none of the `f32` families of `W4`). The
  active compiler accepts the second and rejects the first, as FORM-5
  reads, so the model is wrong and no conformance case holds such a value.
  A plain spelling's bytes are its integer digits, the point and its
  fraction digits, at least one: the least plain candidate is the least
  multiple of `10^-j` in the rounding interval for the least `j ≥ 1` that
  has one, whatever its digit count.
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
  191 (`D2`, `D3`). The statement also takes a derived tree.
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

### The proposed pieces

The split follows part L9's (`LEAN-L9.md`, "The pieces of the proofs"): each
piece is an item with its own file under `proof/Whitefoot/SyntaxProof/`, and
takes another piece's statement only as the premise of an implication. Item
504's own work corrects the statements above, each with its counterexample
in a fixture, writes the shared definitions and the joint statements, and
proves `ConditionalFormsNeverCompete`; it then replaces this section by the
pieces as the items number them.

| Piece | Proves | May take as premises | A route |
| --- | --- | --- | --- |
| lexer and segments | `LexLossless`, `LexDeterministic`, `LexShaped`, `SegmentsPartition`, `SegmentLocal` | none | induction along `formTokens`; a form reads only bytes from its cursor on |
| spellings and forms | `IntegerSpellingUnique`, `TextItemSpellingUnique`, `FloatSpellingUnique`, `IntegerMatchSelectsOne`, `ConstructTableTotal`, `AtomOnlyPositionsDeriveNoCall` | `GrammarUnambiguous` | a legal spelling is the canonical one of its value; `expr`'s arms `atom`, `call` and `truth_apply` give different trees of one token sequence |
| float rounding | `RoundBinaryExact` | none | `roundBinary` gives nonzero bits exactly on their rounding interval |
| float least | `FloatCanonicalIsLeast`, after correcting `canonicalFloat` | `RoundBinaryExact` | every candidate is a decimal of the interval; plain and scientific candidates by length |
| grammar data | `GrammarDataLiteral` | none | names compared once; a first-occurrence argument for `eraseDups` and `listIndex` |
| table certificate | `GrammarTablesBounded`, `GrammarStrongLL2` | `GrammarDataLiteral` | the route above |
| grammar shape | `DerivationStepsBounded`, `GrammarFollowsInhabited` | `GrammarDataLiteral`, `TablesClosed` | a rank on left corners and the size of empty derivations; a witness of each `FOLLOW_2` in the order the start productions reach it |
| table theory | `TablesClosed`, `FirstSound`, `FollowSound`, `ArmChoiceExact` | `GrammarStrongLL2` | a fixpoint is closed under each rule; a derivation's lookahead lies in its arm's rows and in no other arm's |
| lowering | `LoweringExact` | none | a decision's name determines its place, so its rules are its arms |
| recognizer | `RecognitionExact`, `GrammarUnambiguous` | `ArmChoiceExact`, `LoweringExact`, `DerivationStepsBounded`, `GrammarFollowsInhabited` | the stack machine follows any lowered tree, so two trees of one sequence are both its output |
| delivery | `DeliveryRecursionExact` | none | induction on the tree, the fuel bounded by the tokens |
| rendering lexes | `RenderLexes` | `LexShaped`, `GrammarDataLiteral`, `GrammarTablesBounded`, `FirstSound`, `FollowSound`, `LoweringExact` | which tokens the layout joins without a space, which pairs the grammar can put side by side, and that each such pair forms the same two tokens |
| rendering inverse | `RenderParseInverse` | `RenderLexes`, `LexShaped`, `LexDeterministic`, `SegmentsPartition`, `RecognitionExact`, `GrammarUnambiguous` | a rendering's segments are its items; a token's range changes no judgment |
| worked example | `WorkedExampleCanonical` | `RecognitionExact`, `GrammarUnambiguous` | literal bytes and a literal tree, checked by the kernel with literal constants |
| compose | every implication composed, every row of part L2 `proved` | every statement above | |

The joint statements, each a closed `Prop` with a row of its own:

- `LexShaped`: every token raw formation gives has the shape that raw
  formation gives its own bytes (`Tok.shaped`).
- `RoundBinaryExact`: a positive ratio rounds to nonzero bits of a format
  exactly when they are bits of the format and it lies in their rounding
  interval, closed where the significand is even.
- `GrammarDataLiteral`: the lowered rules by index, the nonterminals' names,
  which of them are productions, the start productions' indices and the
  overlap masks are the literals the elaborator embeds.
- `GrammarTablesBounded`: `FIRST_2` and `FOLLOW_2` settle, and each set lies
  in the literal table's.
- `TablesClosed`, `FirstSound`, `FollowSound`: a settled table holds each
  rule's contribution; the first two terminals of a lowered tree lie in its
  symbol's `FIRST_2`; what follows a child of a rule, then a string of the
  rule's `FOLLOW_2`, lies in the child's.
- `ArmChoiceExact`: where what follows a nonterminal is in its `FOLLOW_2`,
  `chooseArm` gives the rule of any lowered tree of it over shaped tokens,
  and what follows each child is in the child's `FOLLOW_2`. It is stated
  over lookahead sets, so a continuation needs no token.
- `LoweringExact`: a production's derivation trees are the flattenings of
  the lowered grammar's trees of it, a decision's children joining its
  production's node.
- `DerivationStepsBounded`: the recognizer's steps on a lowered tree are
  fewer than `(tokens + 1) * 4096`.
- `GrammarFollowsInhabited`: every nonterminal's `FOLLOW_2` holds a string.
- `RenderLexes`: the rendering of a start production's tree over shaped
  tokens, with no lower word followed by `.` and a mode word, forms its
  tokens again.

A piece that states a property of every derived tree first runs it natively
over the conformance cases that derive, as `lake exe syntax` reads them, and
over generated sources, and corrects the statement the L9 way if a case
fails: `RenderLexes` and `RenderParseInverse` were probed on one family
only, and `RoundBinaryExact`, `LoweringExact` and `ArmChoiceExact` on none.
