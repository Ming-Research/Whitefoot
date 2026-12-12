# Chapter 6 proof boundaries

Part L3 of the draft model has two consumers of type walks. The property
table computes a property of an instance. The declaration check also has
to identify the fields of a particular cycle. The two need different
information. This investigation asks what information each proof needs,
including the premise part L4 takes from the table.

## Comparison

Use the same fields, substitutions and rows in `proof/Whitefoot/` on both
sides. Compare the declaration summaries in `Summaries.lean` and the walk
in `Declarations.lean` with collecting distinct instantiated types, following
the indicated step relation until no type is new. In the probe a collection
that stops with work left gives no answer. Only a closed collection can
supply a bound to the path walk. The sample limit tests the probe itself.
A decision procedure needs a termination proof, including what it does on
a program with an invalid instantiation cycle.

Reject a representation if two inputs it identifies require different
answers. Reject a walk if it loses a field on the returning path, misses a
cycle below the starting type, reports a cycle under a fixed layout pair,
or fails to return the pair of a finite expansion. The following predictions
come from the draft in `spec/next/kernel-spec.md`.

* TYPE-2 condition 4 and OP-9 require a return through every field in
  `cycleInventory` in `proof/Fixtures/TypesTesting.lean`. The last declaration
  stores its parameter. Each preceding declaration stores two nested
  applications of the next. If the last takes one step to the parameter,
  each preceding one takes one plus twice the following count. Starting
  at D5 takes 63 steps to the parameter, plus Root's first field. In the
  acyclic `chainDecls`, D1 takes 1023 steps to the byte, whose pair is (1,1).
* A declaration storing its own instance at a closed argument is legal
  under FN-6. TYPE-2 still rejects a field of that instance whose layout
  requires itself. An enclosing type need never occur on the cycle.
* CONST-1 and TYPE-12 require the release of a field of constant capacity
  `n - 1` with a boxed element to do no work at 1 and work at 2. The
  zero flags of the two arguments coincide. The trial compares the same
  element and declaration at both arguments.
* FN-6 requires a closed type argument to be free of const parameters
  even inside operations and nested type arguments. A literal at the
  same position is closed. A caller's unchanged parameter is separately
  admitted at its own position.

## Domains to distinguish

Test the statements in `Chapter6Statements.lean` on the records they
quantify over. A run is a referent with no layout (TYPE-8). Two declarations
of one name need not give the same modifier, and two header parameters
of one spelling need not have the same type (TYPE-6). A bound on an
unapplied type can ask for a summary absent from the inventory (FN-2).
These are tests of statement domains. They do not assert that the source
checker accepts such records.

For FN-6 compare the written edges with the successors part L13 actually
visits. Include a raw view with a supplied call and no statement, and the
ordinary written growing call with a selector that always returns no
diagnostic. A growing finite prefix tests the edge correspondence only.
Infinitude needs a proof for all iterations. Check MOD-8 separately by
keeping the caller's scope view fixed while changing a foreign body.

For TYPE-12 and REF-4 use lengths [2,0,3] and [1,1,3]. They have the same
segment count and element total, and different first two extents. A
descriptor with only the counts cannot recover the extents. A representation
must give the first list an empty middle extent, three segments, five
elements in `all`, and no fourth segment. OP-13 fixes these answers.

## Further comparisons for FN-6 and MOD-17

Can an index within a kind stand for a position in an expanded argument
list? Compare two mutually recursive functions with a type and a const
parameter each. Vary only the second function's parameter order and
the matching call arguments. Repeat with the type supplied by a group
that also introduces a function member. FN-3 expands each group in
place. FN-6 admits the unchanged order and must reject the changed
order at the first call. Accepting both rules out the per-kind index.

Does exhausting the call queue suffice for MOD-17? Use a typed module
record with just the entry, no calls and a value of
`Option<Option<Box<u8>>>`. Use TYPE-12's owned parts and cell storage
on these types. The entry queue must empty after one visit. Compare
one visit with four, enough for the two payloads, the cell and its
content. Both must report MOD-17 at the entry. Replacing the cell by
a byte must give no report. A lost report while the entry queue is
empty rules out using completion of that queue for both walks.

## Observations in Lean

The [proof run](https://github.com/Ming-Research/Whitefoot/actions/runs/48964592475/job/150601366517)
at `e6972f023ed611d7aa14dd2ffa9cc7ce45082e90` reported seven failed
`#guard`s in the build. The run stage inherited that failure. The line
numbers below refer to that commit, including the comparison code in
[`WalkProbe`](https://github.com/Ming-Research/Whitefoot/blob/e6972f023ed611d7aa14dd2ffa9cc7ce45082e90/proof/Fixtures/TypesTesting.lean#L270)
and [`DomainProbe`](https://github.com/Ming-Research/Whitefoot/blob/e6972f023ed611d7aa14dd2ffa9cc7ce45082e90/proof/Fixtures/Chapter6.lean#L2051).
These two namespaces include controls that assert the observed faults
and bounded trial procedures. They belong to this experiment. A regression
test for a repair takes the required answer and the nearby valid case,
leaving out the assertion of the fault. The three earlier failing tests
from `b73ca3205` are unchanged.

| Fixture and failing line | Required answer | Observation and control |
| --- | --- | --- |
| TypesTesting 69 | TYPE-2 finds the cycle at Root | The bound in `Declarations.lean` is 40. At 64 field steps the witness exists. The collector needs one more removal to recognize the repeated root. |
| TypesTesting 123 | No release work at 1 | Both 1 and 2 give work. The keys coincide. Following `holdingStepTys` at the actual arguments gives false and true. Testing the substituted expression for zero gives true and false. |
| Chapter6 1465 | FN-6 refuses a type argument with a free const index | The literal and parameter both pass. The trial descent into all const arguments also separates a nested product containing the parameter from a literal. |
| Chapter6 2063 | TYPE-2 condition 4 at the field of `Reset<T>` containing `Reset<u8>` | The model accepts. The child returns to itself. The open parent does not. Putting a box around the child admits the declaration. |
| Chapter6 2134 | Read back `Array<u8, 2 - 1>` from the instance | The nested read gives `none`. The same operation alone reads back unchanged. |
| Chapter6 2147 | FN-2 requires the one const argument of a source nominal | The arity test allows omission. A supplied argument passes too. Only the three dual-capacity forms have the corresponding runtime spelling. |
| Chapter6 2176 | The execution closure reaches the function passed to the inner call | With two functions that each call their formal, the closure reaches the inner function and misses its actual. Both programs pass the model. With one level it reaches the actual. |

### A path, a row and an instance

The completed collection at Root contains 64 distinct types. The acyclic
D1 application has 1,024 types including the final byte, and
`layoutPair` gives (1,1). The existing scoped `layoutOf` also gives (1,1).
Its depth argument counts nested declaration scopes. Copying that bound
to the walk of individual fields loses the returning path.

The other trial changes the hit predicate of `layoutFollow` to the
identity of the declaration and asks about the proper steps of its open
instance. It detects both Root and Reset and returns false for the boxed
case and D1. With `Pass<T>` storing T, the nested type
`Pass<Pass<u8>>` repeats a name but has no cycle. Both trials agree there.
This compares detection only. It does not prove that a name hit produces
the required instance chain or selects its first written field.

For the release test, `Summaries.lean` records the zero status of each
input, while `PropertyTable.lean` needs the zero status of a substituted
expression. No answer keyed only by those flags distinguishes the two
inputs. `allMasks` also forms two choices per const parameter even for
columns that never inspect zero. Changing a path bound cannot repair that
loss of information.

### Domains and consumers

* In TypesTesting 324–343 a run referent has no parameters or layout
  steps and still lacks a layout. The second of two declarations named D
  removes drop but lookup sees the first, which allows copy and drop.
  The proof of `¬ BoundGrantsCapability` uses an empty inventory. The
  missing summary admits an array of floats under the equality bound.
  The independent reachability judgment reaches the float.
* In TypesTesting 382–390 the refusal below Inner contains a free const
  index. The summary substitutes an outer argument there. The actual
  steps still contain the index. `Inventory.WellFormed` checks field type
  indices only, and `Applies` allows any nominal to omit const arguments
  (`Types.lean`, 291–302). Neither checks FN-6.
* In Chapter6 2118–2127 two header parameters of one spelling have the
  same key and different types before TYPE-6 rejects the declaration.
  The current binder statement quantifies over this intermediate result.
* In Chapter6 2091–2098 a supplied call with no written statement survives
  typing. It produces no FN-6 fault and the walk is unfinished at 1, 2
  and 4 removals, with one more instance than removals. The written
  growing call also passes `check` with a selector returning no rejection
  for any input. These are raw inputs to the statements. The samples show
  a gap in their premises. For arbitrary depth, induction on the queue
  must show that substitution prepends one more Option and leaves a
  single fresh successor. No finite prefix proves divergence.
* In Chapter6 2114–2115 two raw programs have equal `closureScope` views
  for the root. Changing only a foreign body changes whether an FN-6
  fault is attributed to the root. The supplied call site names a root
  file. This tests the unconditional interface theorem on records, without
  claiming the source projection would produce that site.

The closure gap also crosses the module boundary. `Chapter6.lean` reads
only literals and parameters for consts inside a type, discards leftover
tokens in `instanceArgs` and does no instance checks on a failed decode.
`Declarations.lean` (354–417) skips function arguments while elaborating
a nominal. FN-3 identifies an instance by its expanded arguments, including
the functions. In `Modules/Composition.lean` (198–261) a function reference
holds type tokens and no further function actuals. A call through a formal
constructs an instance with an empty function list. Recording nested
bindings only in the FN-6 graph would still miss the leaf in the closure.

`entryConditions` consumes `closure` at the current parameters even if
`closureEnds` is false. The hypotheses of `ComposedClosureDefined` and
`NoHeapClosureSound` in `Modules/Statements.lean` concern that same walk.
Existence of some larger fuel in the two chapter 6 statements alone
cannot justify using a prefix. Also, `check` can return acceptance when
there are no named entries. There is then no selected entry to check.

### Segment information

The controls in TypesTesting use `segmentsOf` in `OpJudgments.lean`.
The first list gives [0,2), [2,2), [2,5) and no fourth extent. The
second extent differs for the other list. The trial proofs `bounded`
and `extentClause` elaborated without an error. They establish for every
length list that the reported endpoints are ordered and below or at its
sum, and for every successful read that this sum is the stored total.
The latter proof checks equality with `storedLen`. It does not prove a
round trip for machine storage or the other clauses of `LawfulCells`.

`Places.lean` (543–593, 617–622, 688–705, 754–774) reads the first
word for the extent of `all` and for the length of a single place.
Its shape and fit checks match exactly four parts. The counts alone
cannot distinguish the two runs with identical filled elements above.
The public measure of a run of segments counts segments, while `all`
selects elements (TYPE-12, REF-4, OP-13). See also the [L4
investigation](LEAN-L4.md) on the lawfulness premise.

## Proposed proof boundaries

1. Recover the full application from the common module view. Share group
   expansion, kind and position checks, const decoding, nested function
   bindings and substitution between the typed calls, graph and successors.
   Preserve symbolic identities until the concrete check. Derive scoped
   applications and unique lookup from the preceding judgments. A type
   walk can omit an argument only after proving its column independent
   of that argument.
2. Decide FN-6 on the finite written graph before any traversal requiring
   finite instances. Prove that each actual successor has a supplying
   edge, including calls through formals. Within a strongly connected
   component bound each position by its entry value and the closed terms
   supplied there. Induct over the acyclic component graph for entries.
   Include nominal uses and the subterms reached by field substitution.
   Use the bound as a proof of exhaustion of a deduplicated work list.
   A failed graph judgment has its own finite diagnostic, with DIAG-4's
   priority at a shared node. No exhausted trial count can select a verdict.
3. Share a finite fixed point for the columns that read just the row
   form, local facts and demanded parameter positions. For placement keep
   the first refusal and replay its path under substitution. For release
   retain the substituted zero tests. Specialize only demanded conditions
   and bound recursive demands by the admitted keys. Prove both directions
   against the independent walks. A zero count still carries the drop
   obligation. For layouts keep scoped evaluation, derive demand paths
   with field origins, and check return to the same instance separately
   from the existence of a cycle below a declaration. On an admitted
   recursive path, same-position forwarding or replacement by a closed
   argument makes a lap's substitution idempotent. This needs a proof
   connecting the path to the written edges, including parameter exits.
4. Derive the actual chapter 7 cells from the rows. A possible encoding
   keeps the four existing part indices and adds the ordered boundaries
   only to segmented storage. Use one checked reader for shape, fit,
   public length, element total and selection. Prove construction and
   readback, including repeated boundaries, as well as all four conjuncts
   in `Realizes.lean` (1372–1393). Preserve the L4 interface. An empty
   reader would satisfy a conditional about successful reads vacuously.

### Cost of visiting instances

In Chapter6 2178–2199 the acyclic trial calls the next template twice,
once at Box of its parameter and once at Option of it. The three levels
of calls pass the model, the queue empties and the counts by layer are
1, 2, 4, 8. In the family with n levels the last layer has one type per
word of length n over those two constructors. Different last constructors
give disjoint sets and each constructor is injective, so the count doubles
at every layer. The number of written call sites grows linearly.

This is a counting argument about the draft's per-instance requirement
(FN-2, FN-6), with a small model example. It is no timing result or
acceptance claim for a compiler. A queue that visits each distinct key
once still has this cost. Sharing property summaries removes repeated
work in those columns and does not settle the broader conflict with
the goal recorded in decision `checking-work-never-grows-exponentially`.
A separate language decision would have to justify shared checks for
families of instances, constrain the written programs, or accept this
growth. A depth or work limit would change acceptance.
