# Chapter 6 proof boundaries

This record is no longer appended to and its tables are not updated: new
work writes `LEAN-L3/<item>.md` beside it. `proof/Whitefoot/theorems.txt`,
which it names, is removed; `proof/Whitefoot/open/` and `lake exe theorems`
say which statements are proved (#1802).

Part L3 of the draft model has several consumers of type walks. The property
table computes a property of an instance. The declaration check also has
to identify the fields of a particular cycle. The entry check looks for
heap storage in an instance's concrete types. This investigation asks
what information each proof needs, including the premise part L4 takes
from the table.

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
| Chapter6 2134 | Read back `Array<u8, 2 - 1>` from the instance | The nested read gave `none` while the operation alone read back unchanged. After #1057 both read back unchanged. |
| Chapter6 2147 | FN-2 requires the one const argument of a source nominal | The arity test allowed omission. A supplied argument passed too. See “Instance and substitution laws (#1282)” for the correction. |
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

The closure gap also crosses the module boundary. In `Chapter6.lean`,
#1057 made `Ty.ofTyRef` read each nested const with `CArg.ofTyRef`,
including names and operations. `instanceArgs` now rejects a type or
const argument with tokens left over. `chapter6InstanceCheck` still
performs no instance checks on a failed decode.
Before #1284 `Declarations.lean` skipped function arguments while elaborating
a nominal (section "Function arguments in types (#1284)"). FN-3 identifies an instance by its expanded arguments, including
the functions. In `Modules/Composition.lean` (198–261) a function reference
holds type tokens and no further function actuals. A call through a formal
constructs an instance with an empty function list. Recording nested
bindings only in the FN-6 graph would still miss the leaf in the closure.

Before the [short-walk correction](#short-walks-1062), `check` consumed
`entryConditions` even if `closureEnds` was false. `ComposedClosureDefined` and
`NoHeapClosureSound` in `Modules/Statements.lean` then took the walk's end as a
premise. Acceptance now gives it (`composeEntries_accept`), and #515 proves both
without that premise.
Existence of some larger fuel in the two chapter 6 statements alone
cannot justify using a prefix. Also, `check` can return acceptance when
there are no named entries. There is then no selected entry to check.

### Positions and the two queues

The [second comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/48969359381/job/150616390104)
at [`cbfc359b1`](https://github.com/Ming-Research/Whitefoot/blob/cbfc359b1c4aecc90abc934be0c5def9a05ebf2e/proof/Fixtures/Chapter6.lean#L2051)
reported three new failed guards in `PositionProbe`, beside the three
from `b73ca3205`. The controls that explicitly reproduce the old answers
belong only to the trial. For a regression use the required verdicts
and the unchanged-order and heap-free controls.

* Lines 2079–2084. The calls in both directions pass the model in
  both orders. The two guards asking for FN-6 at the first reordered
  call fail. With explicit arguments, `f<T, const n: u64>` passes
  `<n, T>` to `g<const m: u64, U>`. With a group, the expanded
  caller order is type, function, const and the receiver order is
  const, type, function. Within each kind every index is zero.
  GRAM-2 admits mixed lists, FN-3 fixes the expanded order and FN-6
  compares positions in that order. `Declarations.lean` already expands
  groups in place. `Generics.lean` (633–650) uses a counter per kind,
  and `tyEdges` also groups type arguments before const arguments.
  Keep a parameter's full ordinal and kind together. The number of
  earlier parameters of that kind gives its substitution index. Resolve
  a forwarded index back to the caller's full ordinal before comparing it
  with the receiving ordinal. A closed term remains a separate case.
* Lines 2086–2121. The input is a supplied typed view of a single
  function, with no calls. It tests `noHeapReport` directly. The probe
  decodes the prelude types, reads the cell storage flag for this sample
  and follows `ownedStepTys`. At one visit `closureEnds` holds and the
  closure contains one function. The parts queue is unfinished and
  there is no report. At four visits the parts queue finishes and the
  report is MOD-17 with path `[main]`. Both limits give no report for
  the byte control. This isolates the consumer of a typed view. It
  does not establish that every source is projected correctly.

At the time of the comparison, `Modules/Composition.lean` returned false
on an unfinished parts queue. `NoHeapClosureSound` in `Modules/Statements.lean`
concluded that `usesHeapOnOwn` was false using that same queue. The missing
link is an equivalence with an independent path of zero or more TYPE-12
owned steps to a row with its own storage on the heap (MOD-17, OWN-15).
It must hold for every concrete type the instance uses, private fields
included. Neither arbitrary type arguments nor a handle's separate
state supply those steps. For the present queues, removing a previously
unprocessed key at each visit would bound the call walk by the number
of reached instances. The parts walk has its own bound for each concrete
root, counting distinct reached types including the root and non-nominal
leaves. These bounds would prove termination only. An unfinished walk
cannot establish absence of a requirement.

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
   expansion, full ordinals, kind checks, const decoding, nested function
   bindings and substitution between the typed calls, graph and successors.
   Preserve symbolic identities until the concrete check. Derive scoped
   applications and unique lookup from the preceding judgments. A type
   walk can omit an argument only after proving its column independent
   of that argument.
2. Decide FN-6 on the finite written graph before any traversal requiring
   finite instances. Prove that each actual successor has a supplying
   edge, including calls through formals. Within a strongly connected
   component bound each full position by its entry value and the closed terms
   supplied there. Induct over the acyclic component graph for entries.
   Include nominal uses and the subterms reached by field substitution.
   Prove finiteness of reachable instances and, separately, of the
   owned part types reachable from each concrete root.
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
   readback, including repeated boundaries, as well as every conjunct
   of `LawfulCells` in `Realizes.lean`. Preserve the L4 interface. An empty
   reader would satisfy a conditional about successful reads vacuously.

## Statement and file map

The split puts all common definitions and statements in #505.
Each file below is under `proof/Whitefoot/TypeProof/`. The last column
names the sources of premises by piece number. Use only the needed
statements from #505 as hypotheses of a piece that has not merged; a part
that starts after the piece it reads has merged may use that piece's
lemmas, and its row says so.
Within L3, pieces 2–21 use the shared statements of #505. Pieces 2 and
14 need the instance reader repair in 9a. A reference to piece 9 in the
premises column covers its two parts. Piece 14 (#1062) also
depends on the expansion cost study (#1088). The limit chosen from it,
FN-12, bounds one module's input and no entry's closure. The shared statements and the
proofs of finiteness and coverage can proceed independently of that
boundary. Only #1043 applies the proofs to one another
([Composition](#composition-1043)).
No row is open since then. The premises column below says what the
theorem of each piece takes as a hypothesis.

The table assigns the 41 original statements and 17 additional statements
registered as open in `proof/Whitefoot/theorems.txt`, #1061's five
statements of parts 13a to 13e, the five statements of piece 11's parts
3 to 7 and the three premises of part 4 in `TypeProof/Sources.lean`,
the six statements of part 7 in `TypeProof/Roots.lean`, the four new
statements of piece 14's parts 2 to 5 in `TypeProof/Closure.lean`, and
the three planned statements of piece 16 in `TypeProof/Cycles.lean`.
Piece 11 has seven parts (#1059 and #1267 to #1272). Part 4 has four items,
[the module verdicts and their three premises](#module-verdicts-and-source-records-1269).
[Part 7](#successful-roots-1272) has seven items. The row for each part
records the statements it takes from other pieces or parts.
Piece 13 takes `ViewOf` and `Entry` as hypotheses
(`successors_of_view`), which piece 11's parts 6 (#1271) and 4 (#1269)
supply, so its row names piece 11 as a whole.

| Piece and item | File | Statement or interface supplied | Premises from other pieces |
| --- | --- | --- | --- |
| 1 #505 | `Interface.lean` | Domains, operations and all shared statement types, including their sources and the checked segment extent computation | None |
| 2 #1050 | `Arguments.lean` | `ExpandedArguments` covers ordered expansion, the ordinal correspondence, identity by the complete argument lists (#1284), arity and substitution including nested function bindings. See the split under #1050, nested actuals under #1281 and the laws under #1282. The checks and composition belong to #1283. | None |
| 3 #1051 | `Rows.lean` | `TableNamesDistinct`, `EveryTypeOneRow`, `CellsCommuteWithSubstitution`, `CopyImpliesDrop`, `EqualityTypeIsCopy`, `ModifierRemovesCapability`, `HeapProjection` for Storage and Parts | None |
| 4 #1052 | `FixedPoint.lean` | `SummaryFixedPoint` gives monotonicity, exhaustion and stability for the finite fact domains | None |
| 5 #1053 | `Capabilities.lean` | `CopyDecides`, `DropDecides`, `EqTypeDecides`, `ConstAdmittedDecides`, `BoundGrantsCapability`, `InstantiationPreservesWellFormed` | The first five take `SummaryFixedPoint` from 4. The last is closed. Uses the merged substitution lemmas and 13e's `find_mem`. |
| 6 #1054 | `Placement.lean` | `placementHoldsInInstances` and `placeFaultReached` are closed. `placementDecides_of` gives `PlacementDecides` from `SummaryFixedPoint`. | 4 for the decision only. Uses merged lemmas from 3, 11 and 13. |
| 7 #1055 | `Values.lean` | `EqValueIsIdentity`, `ReleaseCellCovers` | None |
| 8 #1056 | `Constants.lean` | `constEvalTyped` proves `ConstEvalTyped`. `interfaceConstantsTyped_of` gives `InterfaceConstantsTyped` for the initial environment and local declaration types. | None for evaluation. For the interface, 2 (`ExpandedArguments`), 10 (`LookupUnique`, `LookupByRoleOnly`) and 11 (`ModuleVerdictSources`) supply declaration typing through `Scope.constantApplied`. |
| 9a #1057 | `ConstArgs.lean` | `ConstArgInRange`, `ConstArgSymbolicIdentity`, `ConstReadback` and the instance reader repair | None |
| 9b #1261 | `ConstSources.lean` | `constArgumentSources` proves `ConstArgumentSources` for written arguments, expanded sources and receivers | No open premise. Uses 13e's merged lemma `PartTypes.type_site` for successful type readings at different sites. |
| 10 #1058 | `Names.lean` | `LookupUnique`, `LookupByRoleOnly`, `LookupExtendsResolve`, `InventoryConditionsGiveOnce`, `InventoryOrderFree`, `InventorySources` for scope and unique lookup, by `inventorySources_of` | 2, and `ModuleReportSources` (15) for `InventorySources` |
| 11 #1059 | `Typing.lean` | Part 1: the repairs of [Typing's statements](#typings-statements-1059), `AssignStoresOnce`, `TypingFillsView`, `L3.valueType_iff`, and `typedViewSources_of_parts`, which gives `TypedViewSources` from the statements of parts 3 to 7 | None |
| 11 #1267 | `TypingState.lean` | Part 2 proves `NoReferenceStored` (`noReferenceStored`) and `BinderTypeFunctional` (`binderTypeFunctional`) | None |
| 11 #1268 | `EntryViews.lean`, `EntryCongruence.lean` | Part 3: `typedViewsEntryFree` proves `TypedViewsEntryFree`, typing's view, inventory and bound unit under a changed entry list | None |
| 11 #1269 | `ModuleVerdicts.lean` | Part 4a, `L3.SourceFormat`, `L3.RawModulesPass`, prelude and qualified lookup corrections, `L3.selectedEntryHeader` and `moduleVerdictSources_of_parts` | `InventorySources` (10) and the statements of 4b–4d |
| 11 #1327 | `ModuleReports.lean`, `ReportModules.lean`, `ReportStages.lean` | Part 4b, the reports a passing verdict clears and the source records recovered from the typed ones. 15 composes them into `ModuleReportSources`, including original TYPE-9 checks | No formation or resolution premise |
| 11 #1328 | `InitializerValues.lean`, `ModuleResolution.lean` | Part 4c, `moduleResolutionSources_of_inventory` gives `ModuleResolutionSources` | `InventoryConditionsGiveOnce` of 10 |
| 11 field types | `ModuleFields.lean` | Part 4d, `ModuleFieldSources`, field application and scope given the original reports and `ArgumentsPass` | Written expansion and argument type clauses of 2, 10, `NoReferenceStored` (#1267) |
| 11 #1270 | `ScopeTypes.lean` | Part 5, `scopeTypeSources_of` gives `ScopeTypeSources` for [value types, placements and written const arguments](#value-types-in-their-declaration-scopes-1270) | 2, 6, 9b, 10, `ModuleReportSources`, `ModuleVerdictSources` |
| 11 #1271 | `Views.lean`, `ValueSources.lean`, `ViewSources.lean` | Part 6: [`viewOf_of`](#the-proof-of-the-view) proves `ViewOf` for one accepted program, `viewOf_accepted` proves its application checks, and `viewSources` proves `ViewSources` | None |
| 11 #1272 | `Roots.lean` | Part 7, first item. Repair the judgments, state the input conditions and prove the implication to `SuccessfulRootsHold` given the [six statements](#successful-roots-1272) | The six statements of part 7 |
| 12 #1060 | `Graph.lean`, `GraphEdges.lean`, `GraphSites.lean`, `GraphPaths.lean` | [Written graph](#the-written-graph-1060), `writtenEdges` proves `WrittenEdges` including rejection sites | Merged reader and discovery lemmas, no other statement assumed |
| 13 #1061 | `Instances.lean` | Corrections, `Successors` from `ViewOf` (`successors_of_view`), `typedUnitOk`, and the statements of parts 13a to 13e ([Instance finiteness](#instance-finiteness-1061)) | 11 |
| 13a to 13e | [Instance finiteness](#instance-finiteness-1061) | `WrittenCyclesStayInModule`, `WrittenUsesFinite`, `GeneratedFinite`, `CallsCovered`, `PartTypesFromFields` | 2, 10, 12, L13 |
| 13f #1273 | `InstanceFiniteness.lean` | `instancesFinite_of` proves `InstancesFinite` and `partTypesFinite_of` proves `PartTypesFinite` | Both take 10 (`LookupExtendsResolve`), 12 (`WrittenEdges`) and L13 (`Modules.AcceptedGraphAcyclic`). Only the latter takes 2 (`ExpandedArguments`) and 10's `LookupByRoleOnly`. |
| 14.1 #1062 | `Closure.lean` | Walk correction, `check_accept_walks_end` and `acceptedClosureEnds_of_parts` for `AcceptedClosureEnds` | 11 (`TypedViewSources`), 13 (`InstancesFinite`), 14.2–14.5 |
| 14.2 #1263 | `ClosureWalk.lean` | `closureWalkExact` proves `ClosureWalkExact` for breadth-first order, reachable keys, termination, stability and MOD-17 report selection | 11, 13 |
| 14.3 #1264 | `PartsWalk.lean` | `heapWalkDecides_of` and `rootWalksDecide_of` prove `HeapWalkDecides` and `RootWalksDecide` respectively | Both take 3 (`HeapProjection`), 11.4 (`ModuleVerdictSources`) and 13f (`PartTypesFinite`). The first also takes 11.7 (`SuccessfulRootsHold`), the second 11.5 (`ScopeTypeSources`). |
| 14.4, first part #1265 | `InstanceChecks.lean` | [Instance checks](#checking-the-instances-of-one-entry-1265) in nine parts. The first corrects const checks, states the eight remaining obligations and proves their implication to `EntryChecksExact`. | 14.4 parts 2 to 9, with the view from piece 11 |
| 14.4, part 2 #1384 | `ConstPositions.lean`, `ConstPaths.lean`, `ForwardedTokens.lean`, `ConstSources.lean` | `constApplicationPositions` proves `ConstApplicationPositions` for any complete expansion. | No open premise. Uses 9b (`constArgumentSources`) and 15 (`moduleReportSources`). |
| 14.4, part 4 #1344 | `FullArguments.lean` | `fullArgumentsRead` proves the ordered reader exact on all written lists. | 13b (`expands_functional`) |
| 14.4, part 5 #1345 | `EntryRequests.lean`, `EntryRequestTransport.lean` | `entryRequestsEnumerated` proves exact membership of the three lists and preservation of requests across entry clearing and restoration. | Any reader satisfying `ReadsArguments` |
| 14.4, part 6 #1346 | `EntryRows.lean` | `entryRowsRecovered_of_viewSources` supplies `EntryRowsRecovered` for any enumerators satisfying part 5's contract | `ViewSources` (11) |
| 14.5 #1266 | `EntryChecks.lean` | `allEntryChecksIndependent` proves `AllEntryChecksIndependent` for MOD-9 at each fuel and schedule | 11 (#1268's `typedViewsEntryFree` and its congruence lemmas in `EntryCongruence.lean` and `EntryViews.lean` as merged lemmas) |
| 15 #1063 | `Interfaces.lean`, `ModuleInputCompose.lean` | [Module inputs](#module-inputs-1063) and [restricted module checks](#restricted-module-checks-1555): `chapter6ReadsOnlyInterfaces`, including `EntryJudgmentsIndependent`, `moduleReportSources` and `inventorySources` | No open premise. Uses the parts listed under restricted module checks and 11.4b |
| 16.1 #1064 | `Cycles.lean` | [Layout cycles](#layout-cycles-1064), executable correction, termination, shared statements and composition | #1562 and #1563 for `LayoutCycleDecides`, all three for `LayoutCyclesBelow`, #1563 and #1564 for agreement used by #1558 |
| 16.2 #1562 | `CycleFields.lean`, `CycleRoutes.lean` | `layoutFieldsRetained_of` proves `LayoutFieldsRetained` for regular inventories; `route_dependencyBack` proves that a recorded route is a dependency path | `ExpandedArguments`, `WrittenEdges` (#1060) and `Modules.AcceptedGraphAcyclic`; merged lemmas of 13a, 13c, 13e and #1321 |
| 16.3 #1563 | `CycleSearch.lean` | `layoutSearchExact` proves [`LayoutSearchExact`](#layout-search-1563) for both queries on every inventory: replay, the exact path in `layoutCycles`, completeness, excluded fields, and agreement of field decisions and traversals (`layoutSearchAgreement`) | No open premise. Uses the indexed steps and search of 16.1, `route_dependencyBack` of 16.2 and the cycle lemmas in `RootCycles.lean` (#1322) |
| 16.4 #1564 | `CycleReports.lean` | [`layoutReportsExact`](#reporting-proof-1564) proves `LayoutReportsExact`: eligible fields, diagnostics and agreement of reports; `layoutCyclesBelow_of_fields` joins it with 16.3 | No open premise. Uses traces and reporting of 16.1 and `lookupByRoleOnly`. |
| 17 #1065 | `Layout.lean` | `layoutDecides`, `ceilingWellFormed`, `allocSizeTotal` and `layoutAcyclicWellFormed_of` | Only the last takes `PartTypesFinite` (13f), using the cycle lemmas in `RootCycles.lean` (#1322). The decision uses `summaryFixedPoint` (4) and the parameter demand proof in `Capabilities.lean`. |
| 18 #1066 | `Release.lean` | `releasePartsDecides_of` proves `ReleasePartsDecides` with substituted zero conditions | 13f (`PartTypesFinite`) |
| 19 #1067 | `Subscripts.lean` | `SlotMapInjective`, `OffsetsContiguous`, `PageMapInjective`, `ExtentBounds` for the shared interval calculation | None |
| 20 #1068 | `Segments.lean` | `SegmentReadback` for construction, measures, extents and the places selected | 19 |
| 21 #1069 | `Cells.lean` | `RowCellsLawful` for the slot, range, page, segment, primitive and handle projections, any length reader and arbitrary unrelated cells | 19 |
| 22 #1043 | `Composition.lean`, `ActualCells.lean`, `CallArguments.lean` | [Composition](#composition-1043): every L3 row with no premise, including `ActualCellsLawful` for L4, and `ActualEntryChecks`, `CallArgumentsTyped` and `AcceptedClosureDefined` for L13 | 2–21 |

The common interface reads the one L13 view. For operations supplied later
it binds explicit parameters with specifications over the same input and
output types. It includes expanded argument positions, typed successors,
the two independent reachability relations, the summary operations,
layout witnesses and the machine's segment reader. `TypeArguments.lean`
and `TypeCells.lean` supply the computations used below the statements.
The shared files imported by `Interface.lean` divide the remaining work.

- `Domains.lean` separates the declaration, application, scope and
  storage conditions. `InventorySources` supplies unique lookup from
  the selected module verdicts. `TypedViewSources` supplies `Formed` and
  `PassesFN6` (#1269). Under the external result condition it gives
  `ScopeTypes` (#1270) and `ViewOf` (#1271), and with `EntrySuccess`
  for the whole selected entry it gives `SuccessfulRoots` (part 7).
  The capability and placement decisions can still reject an argument.
  Layout existence requires a concrete
  storage demand with no cycle below it. For TYPE-2 #1064 follows a
  prefix to a returning instance. Only the cycle contributes candidates
  for the report. Resolve the written type in the field's own record
  before substitution, and order eligible fields by record ordinal and
  source position. [The module and the field](#layout-cycles-1064)
  can differ. Making the field's module issue the report conflicts
  with MOD-8.
- `Expansion.lean` specifies #1050's `Encoding` operations through
  `EncodingFaithful`. #1057 supplies the prefix and whole-input laws.
  `ExpandedArguments` in `Dependencies.lean` also requires
  `ApplicationChecks` for FN-2, FN-3 and the TYPE-5 constructor case.
  `fullArgument` checks the ordered header at every nominal and function
  and checks indices in the writer's scope. A property query uses the
  type projection and its own `Applied` and `Scoped` evidence. It needs
  the children of a function argument even when its function header
  is unavailable. The key keeps every function argument, those a
  nominal argument writes included (section "Function arguments in types
  (#1284)"). Only `fullCall` omits the type of a direct exchange (OP-10). A raw
  `fn swap::<T>` and a binding selecting `swap::<T>` use PRE-1's type
  parameter. A partial `fn helper` inside `take::<fn helper>` fails FN-3
  condition 6 at the argument. The record view carries individual
  `rawArgSites` for tokens within a larger site. #1050 must use those
  positions for nested arguments and keep a binding's selected callee
  separate. Its instantiation is judged at the entry (FN-2), alongside
  the binding table (FN-3) and signature refinement (FN-4).
  `ArgumentsPass` includes the module's `bindingCycles` check, also
  required by `Formed`. #1050 proves `BindingChecks` on unexpanded
  dependencies including entry arguments. A cycle such as an empty
  binding `B : I<B>` must have an FN-3 condition 7 report with a cycle
  witness even though no finite expansion exists.
  For an acyclic path, `bindingShapes` (`TypeShapes.lean`) counts the
  declarations entered and `shapeItems` reads each declaration's own token list. A use of
  `B` can therefore read `A : I<Option<u8>>` through `B : I<A>`.
  Siblings share the result by declaration identity within that
  elaboration. `Expands.binding` requires the binding's arguments to
  fill its interface's written header, one type or const position per
  parameter (`interfacePositions`), and its entries to name the members
  in order. `bindingShapes` checks those conditions before caching the type
  and const positions. A binding with two arguments for one parameter
  keeps its own FN-3 diagnostic. Later references cannot duplicate
  that invalid list. The separate cycle traversal records each reached
  name once, even when several edges reach it in the same round.
  `expandArgs` distinguishes a complete empty list from a failed child.
  Only a complete list supports a parent count or kind judgment under
  DIAG-4. `EncodingFaithful` requires that list for every successful
  expansion. `BindingUses` checks the spelling before expansion.
  An applied binding name such as `A<2>` owes FN-3 condition 3 at that
  occurrence, even if A alone would supply the expected arguments.
  `BindingEntries` requires every selected function's lookup report
  independently of the application's kinds and the member table, so
  the resolution stage can select it before any semantic error.
  `Dependencies.lean` specifies #1060's `GraphOps` on written edges and
  ties the diagnostics to `moduleStaged`. Signatures include function
  formals and members renamed into the introducing header. Both kinds
  of run contribute the applications of their element. A resolved call
  through a formal keeps its call site and the site that supplied the
  actual. Module components count locally supplied callbacks directly,
  independently of the foreign body. FN-6 reports at the supplier.
  Composition resolves calls over the unit for the execution closure.
- Part 4c supplies `InitializersResolved` and `ArgumentNamesResolved`.
  #1269 joins these into `ModuleVerdictSources`' `Formed`. MOD-5 alone is insufficient (see
  [the module verdict probes](#module-verdicts-and-source-records-1269)). #1050
  proves `BindingApplication` and `InitializerChecks` in `ApplicationChecks`.
  A binding checks the ordered expanded kinds against the interface
  header even without members (FN-3 condition 3). Each entry checks its
  selected function separately. A constructor in a const initializer
  checks its own arguments under TYPE-5 condition 6. `NominalAt` locates
  nested types for FN-2 condition 1 and `RawChecks` locates raw function
  arguments for FN-3 condition 6. The same `argumentReports` supplies
  `ArgumentsPass` and `moduleStaged`. A complete application can still
  fail CONST-1.
- Piece 9b follows #1057. [ConstSources.lean](../../../proof/Whitefoot/TypeProof/ConstSources.lean)
  proves the [statement in Sources.lean](../../../proof/Whitefoot/TypeProof/Sources.lean)
  with no premise from another piece. Even on incomplete records,
  `ConstLookups` covers both operands, written const tokens occur in
  roots and all slot faults reach the module. Each triple of root, head
  and expanded position identifies at most one slot. Every typed slot has
  `WrittenReports`. In a `ConstApplication`, direct const items and
  const items of recognized forwarding uses have slots at their own
  tokens with the same values, even if a sibling fails to expand.
- For that application, `Expands` and `ConstSourceInputs` give the correspondence
  in both directions between `SuppliesConst` with the recorded sites and
  the slots, leaving only the receiver unspecified. A binding preserves
  the writer's scope and original token while the use determines the
  diagnostic sites. Every expanded const elaborates to that value in its
  writer's scope at the slot's argument site. `Expands.atom` excludes
  an ordinary reading of a group. Forwarding writes each
  binder in order with the right token kind and resolves each const name
  locally. At a binding, group and nominal lookups of its interface must
  agree. Each descent removes one occurrence of the binding's module,
  file and declaration from the finite list in
  [BindingKeys.lean](../../../proof/Whitefoot/BindingKeys.lean).
  Siblings retain the same choices.
  These inputs describe the written application. At instantiation,
  `ConstInputs` in `Execution.lean` requires a value for each parameter
  the elaborated expression references.
- Independently, `ConstHeadAgrees` compares TYPE-6 and L13 targets at
  the final head. It alone suffices within a `ConstApplication` to equate
  a slot's receiver with `ReceivesConst`. To use the typed equivalence
  with `WrittenConst` and its reports, callers need both this agreement
  and the expansion and input facts above. This applies to #1062's
  instance checks in #1265 for `ConstSuccess` and `CheckedConsts`, and
  to #1043 when composing them.
  The proof supplies none of those input facts from `ArgumentsPass`.
- [Fixtures/ConstSources.lean](../../../proof/Fixtures/ConstSources.lean)
  keeps seven records used to probe the limits of `ArgumentsPass`. In `shortField` and `bareField` a const token
  belongs to no application. In `runOfConst` the run's const has no slot,
  and its failure to expand prevents `SuppliesConst.later` for the next
  item even though that item has a typed slot. `constOfNominal` and
  `opWithConst` have slots without receivers. FN-2 condition 1 now rejects
  the former at the outer head of the const formal's type (#1270), and
  OP-7 rejects the latter at the conversion (#1379), each with the slot
  still present. In `namedBinder` a type-name
  token forwards a const without a slot.
- The sixth example, `AliasHead`, isolates the final head lookup.
  In `A<m>`, L13 follows the alias `A` to interface `I`, whose first
  parameter gives `ReceivesConst` at `u8`. The actual expands to const
  parameter 0 and satisfies `ConstSourceInputs`. The collector also sees a
  local type parameter `A`, so it finds two candidates and leaves the
  slot's receiver empty. MOD-4 separately rejects the alias collision.
- The lookup inside a binding affects whether the outer slot exists.
  In `shadowedI`, group lookup selects interface `I` and the binding
  expands to 3. A local type parameter `I` gives `nominalParams` a second
  candidate, so it returns no parameters and the outer application has
  no slot. TYPE-6 condition 5 rejects this shadowing.
- The prelude controls distinguish two changes in
  [Names.lean](../../../proof/Whitefoot/Names.lean). After #1278,
  `moduleCandidates` ignores extra nominal entries as independent
  targets. In `slotsField`, L13 finds no `Slots` and TYPE-5 reports the
  failure. Token 2 retains value 3 without a receiver. In `extraI` the
  binding keeps one candidate, one parameter and its outer `u8` slot.
  After #1269, `prelClasses` also ignores extra classes other than
  constructors and built-in bounds. The TYPE-6 condition 3 conflict
  in `extraI` disappears. In `valueCall`, declaring `apply` as a value
  leaves L13 without a callable target. OP-7 reports the call and the
  slot retains 3 without a receiver. Declaring it as a callable with the
  same signature makes both lookups succeed, gives the slot a `u64`
  receiver and satisfies `ArgumentsPass`.
- `Complete` proves the local premises for one application with a direct
  const, a forwarded name and two uses of one binding. The uses share
  the writer and origin but have distinct tokens, positions and diagnostic
  sites. The value 256 fits the interface's `u16` and fails at each
  separate `u8` use.
- `DeclView.argumentSites` indexes a root in `constRoots` and a token
  within it. A separately recorded application head occupies offset zero.
  Record projection supplies the argument, operand, operator and concrete
  instantiation spans wherever they differ from the enclosing span.
  Typing keeps them, since it fills only a view's calls, types and written
  types (`typedDecl`), and #1270 supplies scoped elaboration through
  `ScopeTypes`. Parts 2 and 9 of 14.4 must prove `CheckedConsts` and
  `ReportedAt` in `Execution.lean` for functions and nominals. A member
  uses the interface scope and the const values selected by FN-3
  forwarding. An instance fault keeps its template location and the
  separate MOD-8 request.
  #1043 supplies these results to the actual checks.
- `Sources.lean` gives #1051's `withRows` projection and #1271's
  `ViewOf` relation. #1058 establishes `recordLocalFaults` on each
  implementation record even when the interface supplies the inventory
  entry. It also supplies MOD-15 correspondence. For an empty root
  vector, PROG-3 requires an ordinary invocation of a nongeneric bundle
  definition or MOD-9 entry. #1269 transfers that check to the actual
  definition. This premise applies to entry checks only. It adds no
  bundle rejection under FN-7. #1061 relates the view to `succsOf` by
  `Successors`. `Execution.lean` specifies #1062's `EntryCoverage` and
  `WalksParts` on those same inputs. The later rule owns `ExpansionRule`,
  `RuleSource` and `ExpansionCost`. Only `ConditionalCoverage` adds the
  structural premise. The current statements require no such check.
- `Dependencies.lean` derives `Requested` from complete arguments, written
  uses, inferred terms and substituted fields. For a CONST-2 read such as
  `let x = item;`, `constantSources` resolves the place at the statement.
  `Inferred.constant` expands the type of the item in its declaring record.
  For a MOD-8 call whose definition is pending, `Inferred.signature` reads
  the inventory's interface and substitutes the callee's full arguments,
  including function bindings. Binding `make::<m>()` can thus require
  `Buffer<m>` inside `Option<Buffer<m>>`. At zero its field
  `Array<u8, n - 1>` must still give CONST-1. #1271 relates inferred
  types to these full keys before projection. For a named constant,
  `placeTy` and `constantSources` both look up the name at the use and
  obtain the declaring record through `constantScope`. Parts 13c, 13d
  and 13f of #1061 prove finiteness of the inferred terms, their subterms in `Generated` and
  the `Needed` keys across all functions reachable from one entry.
- Part 8 of 14.4 supplies `NominalVisits` grouped by requesting function in the
  entry's breadth-first order. `entryChecks` passes that schedule and
  the function and field checks to `Modules.runEntry`. The latter pairs
  each inspected request with its result, including an empty result.
  `Modules.entryConditions` consumes the reports of this run.
  `CheckedNominals` requires exactly one visit per key in `Needed`,
  comparing complete keys (#1284).
  `CheckedReports` relates each row to the template faults and
  requesting call. Once the walks end, increasing fuel must preserve the
  functions, keys, sites and individual results. An empty list of instance reports must
  be equivalent to `EntrySuccess`, including all successors. #1043 uses
  this operation and result for the layout and heap conclusions in L13.
- MOD-9 compares a fixed entry before and after replacing the graph's
  entry list. Both graphs must form, so duplicate entry names and
  unregistered modules still receive their graph diagnostics. Neither
  module nor instance success is assumed. #1268 shows that replacement
  preserves the inventory and bound unit and commutes with typing.
  #1063 shows that the chapter 6 judgments on the two typed views agree.
  Part 14.5 (#1266) covers any schedule, including the one for coverage.
  The schedule receives the fuel, the closure and the source program.
  `entryChecks` clears the entry list of a module program's own graph
  and leaves a source bundle unchanged. Each inspection uses the
  declaration's scope in the original program. For the two separately
  built `entryChecks`, #1266 proves
  equality of the function and parent rows, the instance keys, request
  sites, individual results and reports, including successful visits
  with no diagnostic, and that the runs agree on whether the schedule
  ended within the given fuel (`allEntryChecksIndependent` in
  `EntryChecks.lean`). It uses #1268's congruence lemmas, extended to the
  const argument slots an instance check reads, and no module judgment.
  #1043 derives the TYPE-12 parameters on each side in
  `EntryInputsIndependent` and supplies `Modules.EntryInputsAgree` through
  `ActualEntryChecks`. L13's `EntriesIndependent`, which #515 proves in
  `Modules/CompositionProof.lean`, turns these two operations into equal
  `entryConditions` and `composes` for that entry.
- `Storage.lean` specifies #1068's `SegmentOps` by `ReadsBack`, which
  `Segments.lean` proves ([Segment readback](#segment-readback-1068)).
  #1069 takes any reader of the segment metadata for `rowCells`.
  #1043 must use one reader for
  both successful construction and the complete `actualCells` projection.
  The latter must agree with `ownedStepTys` on concrete types, including
  the map's owned `Option<V>` entries. A measure adds no owned child,
  and the `Entries` view's subscript is injective, since the keys of one set
  are distinct (#1766).

Only the join supplies those implementations to the consumers and applies
the implications in dependency order. It checks each new hypothesis at
its source, including lookup in the program inventory, scoped arguments,
legal storage, the FN-6 judgment and the selected entry. A rejection
theorem must still apply on its rejecting inputs.

The shared statements specify reachability independently of any queue,
enumeration order or representation of a family of instances. For each
selected entry the execution closure consists exactly of the entry and
the instances reached by actual calls after substitution (MOD-17).
Supplying a function without calling it adds no such call. #1061 and its
parts 13a to 13f prove that every successor has a written source and that
both reachable sets are finite under the well-formedness and FN-6
hypotheses and a bound unit
([Instance finiteness](#instance-finiteness-1061)).
Restricting expansion later only narrows this domain. The proof needs
no enumeration of argument combinations and implies no polynomial cost
bound.

In `TypeProof/ClosureWalk.lean`, `closureWalkExact` proves that after
processing a prefix of callers, the walk lists the entry and all their
successors, each once. The queue holds the remaining positions in order.
Each step appends the current caller's previously unseen successors in
call order and records that caller as their parent. A walk still pending
after processing as many callers as there are reachable instances would
have more distinct keys than those instances supply. Once the queue
empties, more fuel leaves the list unchanged and every listed caller's
successors are on the list. The cached successors therefore agree with
the direct calls throughout the MOD-17 component and report selection.

Piece 14 also covers the checks that `entryConditions` uses on this
closure. Each required concrete instance is checked
after substitution. Preserve the specified rejection, including its
source and requesting call (MOD-8), and the breadth-first choice of the
heap report (MOD-17). The [short-walk correction](#short-walks-1062)
separates completion at some fuel from correctness and stability at
every fuel that gives a verdict.

#505 keeps the mathematical closure independent of the expansion
condition. #1062 may take that condition as a separate hypothesis for
the restricted domain. The new rule must supply the condition, a finite
witness for violations and a proof that passing the structural check
establishes the hypothesis. At integration, apply that proof to the same
program and the same closure computation. Until an amendment takes
effect, the existing draft judgments apply without an extra condition.

#1051 relates a correctly decoded view to the Storage and Parts columns.
#1050 and #1057 establish the coding laws. Typing writes the types of
parameters, results and values evaluated, bound or released into the view
(`valueTypes`), the types `ValueType` holds of (`L3.valueType_iff`, #1059),
and #1271 relates them to the instances (`ViewOf`). For each such concrete
type `t`, piece 14.3 shows that a decided heap test used by `usesHeapOnOwn`
returns `some true` on its encoding exactly when there is a type `u` with
`OwnedPart inv t u` and heap storage of its own according to `rowOf inv u`.
#1043 instantiates both results at the actual operations. L13's
`NoHeapClosureSound` and `NoHeapReportUsesHeap`, which #515 proves, do not
use them: they hold for any `Params` and take the answer of `usesHeapOnOwn`
as given. A proof that applies them at the actual parameters must still join
that answer to the types an instance owns, through these two results.

For segments, #505 supplies the extent calculation on a length reader
and the stored total. Before calling the reader, `checkedExtent` hides
the slots with `segmentMetadata`. An arbitrary reader of the full value
could move a boundary when an element changes (see the moving table
in `LEAN-L4.md`, #1083). #1069 proves that a successful edit below
`Layout.slots`, including a take, preserves the metadata and the stored
total, hence every extent result including absence. This needs no
assumption that the edited run is full. #1067 proves the bounds on
successful reads. #1068 proves that the same reader returns the
constructed lengths on the whole value and on its metadata, and proves
readback for every legal index, including empty segments. It must
separate the element total used by `storedLen`, the slot run and `all`
from the public segment count in `descriptor` and `lenOf`. The current
four-part window implementation equates them. For lengths [2, 0, 3],
reading the base must yield 3, reading `all` must yield 5 and reading
segment 1 must yield 0 on that same value. #1069
proves the subscript and extent clauses using the bounds as a
premise and `PropertyTable.lean`'s `slotOf_lt` for the slot capacity
bound. As merged by #505 the extent check, `ReadsBack` and `LawfulCells`
read the total from the `len` word; [Segment readback](#segment-readback-1068)
records why and how #1068 moved it to the `cap` word. It also proves the primitive and handle flags are disjoint,
as required by the last clause of `LawfulCells` (see the
`primitiveHandleCells` example in `LEAN-L4.md`). Both projections take
the primitive flag from TYPE-1 and the handle flag from the TYPE-12
Release cell, even if the supplied record marks a type as both.
#1043 supplies the real reader and all the remaining cells,
discharges the bounds and checks readback together with `LawfulCells`.

The source of the regression for each repair stays available in the two
comparison commits. The seven guards in the first run belong to #1050
(missing const and nested function), #1057 (nested const), #1060 (closed
type), #1064 (both layout cycles) and #1066 (release). The three further
guards belong to #1060 (plain and grouped) and #1062 (the entry). Each repair
must exercise the same required answers before and after the change.

### The written graph (#1060)

FN-6 uses the entire expanded sequence for parameter positions. In
[the comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/50567331876/job/156031071751)
the old per-kind counters admitted both permutations, with and without
the group. The type projection also admitted the free const in
`Array<u8, n>`. For the growing mutual call the report gave only the
first two vertices and no repair. The new slot check uses the writer's
and receiver's headers, with `ArgumentTable.check_eq` relating it to
`admitted`. No execution closure or bound on instances enters this proof.

The following are the reuse points for the restricted-input proof
(#1561). Names are in `Kernel.L3.WrittenGraph` unless qualified.

- `build pr l3 p ms` selects scopes by module membership. `mem_templates`
  retains both a declared signature and a definition. `mem_edgesOf`
  characterizes `WrittenAt` using `Discovery.mem_uses`, `FullArguments.reads`
  and `mem_origins`. Forgetting the supplying site gives exactly `Written`
  by `L3.written_iff_located`.
  `mem_build` gives both directions of `DependencyIn` for any list of unit
  modules,
  hence `DependencyOf` for the unit. The singleton version is the one
  that `moduleStaged` uses.
- `supply_origin` exposes a concrete seed and a path of forwarded
  function slots. `mem_supplies` recovers exactly `Supplies` at queried
  slots. `supplier_module` and `dependency_module` put the writer in the
  selected modules and the unit. The origin site locates the report even
  if an arbitrary record puts it in an unrelated file. The site does
  not establish module membership.
- `paths_spec` supplies predecessor walks and forward route evidence.
  `report_complete` and `report_sound` relate `faults` to `Invalid` and
  `ReportsChange` given exact membership for the module's graph.
  None of these lemmas requires `Formed`. Membership alone does not give
  equality of the ordered report lists for two different inputs.
- `module_filter` uses `ArgumentsPass` and module membership to isolate
  the exact FN-6 subsequence of `moduleStaged`. `decides` and `passes_iff`
  use `ArgumentsPass`, supplied by `Formed.arguments` in
  `Kernel.writtenEdges`. This work does not assume a source projection
  for the raw-record comparison or prove invariance under input restriction.

The repeated binding chain in `Fixtures/Chapter6Testing.lean` exposed
two distinct costs. The original `ReportsChange` required `reprStr` on
the expanded argument. Its [counterexample](https://github.com/Ming-Research/Whitefoot/actions/runs/50568148629/job/156033606228)
printed `plain` 1, 2, 4 and 8 times for A through D. The executable
report previously printed just the outer function name. Only this field
of the shared statement now uses `ArgumentTable.render`. Its table has
the root last and zero-based child indices. `ArgumentTable.recover_compact`
reconstructs the exact argument. `reportedLeaves` reads the emitted field
and checks both its contents and the single leaf. The default `Repr`
is unchanged.

`Subterm.left` and `Subterm.right` include the operands of a const
operation. For `f::<n + n>()`, [the first table](https://github.com/Ming-Research/Whitefoot/actions/runs/50581217793/job/156074597737)
rejected the call at the expected site but printed the parameter twice
in a single row and gave the operation no child references. The table
now gives the parameter one row and the operator two references to it.
Closedness uses the child results, and decoding rebuilds the ordered
operation without folding it. CONST-1 limits a written const argument
to one operation, so this example concerns representation and reuse.

[Without reuse](https://github.com/Ming-Research/Whitefoot/actions/runs/50570998858/job/156042672984),
both closedness and member-signature substitution completed 1, 3, 7 and
15 function nodes. The open wrapper added two nodes and the signature
one holder. `ArgumentTable.visit` checks membership before visiting
children. The table is local to one substitution environment or slot
list. `Discovery.renamed_eq` preserves the ordered optional substitution,
including failed children. The work counters measure completed rows
before any output filtering, without a time threshold.

The row count misses work done when looking up a result. In
`memberLookupHits`, the two parameters of `J.see` independently read
the same `&Holder<D>`. The first version of `renamed` built its table
from shared roots and looked up the original inputs. For each of A
through D, [the lookup probe](https://github.com/Ming-Research/Whitefoot/actions/runs/50577688306/job/156063653148)
found one Holder row and two structurally equal inputs, with neither
input identical to the row key. All four programs passed FN-6. The
probe observes object identity in the fixture to check the shortcut
used by `withPtrEqDecEq`. It does not count recursive comparisons.
Without shared children, comparing two equal `pair` terms descends into
both copies of the preceding level. `ArgumentTable.prepare` keeps the
shared roots alongside the table built from them. Both `renamed` and
`WrittenGraph.changes` query those roots in order, with each position
retained. The probe checks the two keys from that same preparation.

#### Nested forwarding and the return through a formal

The two forwarding examples in #1281 check more than the self-edge.
In `h::<fn k::<fn f::<fn w>>>()`, the edge from `f` to itself forwards
`w` unchanged. The edge from `f` to `k` supplies `fn f::<fn w>`, which
contains the caller's parameter. When `k` calls its formal, that call
resolves to `f` and closes the second cycle. FN-6 rejects the argument
on that cycle. Expanding the single member of `I` gives the same result.
The old `Generics.edgesOf` kept only calls resolved directly to declarations
and missed the return through the formal.

[The two original acceptance checks](https://github.com/Ming-Research/Whitefoot/actions/runs/50576049781/job/156058575814)
failed with the cycle `f → k → f` at the supplying call in `main.wf`
at bytes [263, 268). [The controls](https://github.com/Ming-Research/Whitefoot/actions/runs/50576761467/job/156060795488)
change only the call in `k` to `plain()`. Both forwarding cases then
pass and both cases wrapping the formal in `g` still fail FN-6 on the
self-edge. The two original acceptance checks remained red in that run.

#### A nested type supplies the changed argument

The `recursiveField` fixture in `proof/Fixtures/Chapter6Testing.lean`
models the following declaration as a record. The source is a sketch.

```whitefoot
struct P<T> { item: T; rest: Box<P<Option<T>>>; }
```

[The fixture run](https://github.com/Ming-Research/Whitefoot/actions/runs/50588431494/job/156096786169)
and [the reproduction after merging main](https://github.com/Ming-Research/Whitefoot/actions/runs/50589106087/job/156098853594)
both rejected the self-edge. The second run reported the cycle `P → P`,
the changed argument `Option<T>` and a repair at bytes [23, 47), the
whole field. FN-6 selects the type supplying the argument. DIAG-1 gives
that node's complete extent, [33, 45) for `P<Option<T>>`. The record
gives this span at root 1, token 1, distinct from both the enclosing
`Box` at [29, 46) and the argument at [35, 44).

In the statement at `648d36cc4`, `Written` takes the site of the
containing `Use` for every subterm. The direct branch of `DependencyIn`
equates the origin to that site and `ReportsChange` requires the origin.
For this field the only `Use` containing the application of `P` has
the field's site. A report at the type's span alone therefore fails
the completeness clause of `GraphDecides` as that statement stands.

**Equal applications at different positions.** The [paired field
probe](https://github.com/Ming-Research/Whitefoot/actions/runs/50590305506/job/156102596890)
at `7c7ee5d82` checked both the edges of `WrittenGraph.build` and the
FN-6 reports of `moduleStaged`. The field type in the record was
`Box<Result<P<Option<T>>, P<Option<T>>>>`. The graph had one self-edge
and one report, both at the field [23, 69). Replacing the second
application with `P<T>` gave two self-edges and one report, all at the
field [23, 61). Thus the equal applications already lost a position
before reporting. Unequal applications retained both edges but lost
both type spans.

The graph needs the source of the use and the type supplying the
argument. In both records the first occurrence is [40, 52). The second
is [54, 66) for the repeated application and [54, 58) for the unchanged
forwarding. Both occurrences belong in the graph. Only the growing
ones give reports. The choice on #1060 is to keep both locations in
the graph. Finding them again at report time would leave the first
record's two dependencies indistinguishable to other graph readers.
Sharing a computed argument still permits a list of all its written
positions.

The [member probe](https://github.com/Ming-Research/Whitefoot/actions/runs/50592396172/job/156108993398)
found one edge at the enclosing declaration [60, 65) when an introduced
member's `Pair<X>` and a header's `Pair<T>` both read as `Pair<T>`.
The type positions [42, 49) and [83, 90) belong to different records.
`MemberTypeAt` uses the original signature's root and token, then
renames its arguments in the introducing scope. Local types use the
same `NominalToken` judgment in their own record.

A function argument inherits its supplying call or type. In the
[nested function probe](https://github.com/Ming-Research/Whitefoot/actions/runs/50592893448/job/156110500067),
both the nominal and the function in `Box<Holder<fn work>>` need
the span of `Holder<fn work>`, [55, 70). `SuppliedHere` follows
function children only, so the outer `Box` cannot supply `work`.
`OriginFor` retains the enclosing use when expansion has no separate
written source there. A concrete binding starts with the supplying
site. Forwarding carries it unchanged to each call through a formal.

### Release work after substitution (#1066)

The [regression run](https://github.com/Ming-Research/Whitefoot/actions/runs/50572199682/job/156046491198)
at `fea4e7a65` failed the two negative guards in `Fixtures/TypesTesting.lean`.
`Buffer<1>` and `Cycle<1>` returning to itself both have an array field
of capacity `1 - 1`. Neither can hold a box. At 2 the same field holds
one. The cycle probes ask only the type property question, independently
of layout. Returning from `Cycle<1>` to `Cycle<2>` checks that the search
distinguishes arguments and reaches the field after a repeated type.

`releaseSearch` follows `holdingStepTys` on the actual type, so the field's
own substitution determines whether the element is reachable. The search
checks each type's own action under the original bounds. It skips a visited
prefix and adds the fresh head's children before the tail. This order
decides existence only. STOR-3 still orders the machine's actions.
No release summary table remains, so `ModuleTableSources` (#1558) asks
agreement only of the four summary tables and the placement table.

`ReleaseParts.search` uses the finite list from the owned-part closure
only in the proof. Each recursive call removes one fresh type from that
cover. When no pending type remains, the visited types contain the root,
are closed under holding steps and have no action. Drop still follows
every owned element type, including at zero capacity.

The interface requires finite owned parts. `PartTypesFinite` supplies this
for an applied type in a regular inventory, including a symbolic one.
The calls in `Fixtures/Types.lean` and `Fixtures/TypesTesting.lean` have
finite closures directly. The only recursive release probe returns to
the same closed argument after at most one change. Unchecked recursive
growth can prevent termination. Finiteness alone gives no bound in the
size of the source (see [Cost of visiting instances](#cost-of-visiting-instances)).

### Name lookup and the inventory (#1058)

Can the module verdicts supply the local checks, distinct identities and
distinct spellings in `InventorySources`? The examples below exercise the
draft model on record views in `proof/Fixtures/VerdictInputs.lean`,
`InventoryInputs`. They do not run the parser or the native compiler.
[The first probe](https://github.com/Ming-Research/Whitefoot/actions/runs/50565351136/job/156024960983)
at `c1b7294f0` printed the clean verdict and the number of copies.
[The readback probe](https://github.com/Ming-Research/Whitefoot/actions/runs/50566264307/job/156027777073)
at `f35a2c448` failed the build with five false guards, at lines 831,
859, 862, 881 and 892. The other guards in that namespace passed.

| Input and comparison | Observation before correction | Required property |
| --- | --- | --- |
| `paired`, one signature and its definition with two lets in one block | With `x` twice the module was clean, although checking the definition on its own gave TYPE-6 condition 4 at the second let. Changing only the second name to `y` was clean. | MOD-3 counts the pair once. TYPE-6 still checks the definition's locals. |
| `twoNames`, a child module declaring `T` and a root declaration | With root name `T` its type read back. With the hand-built name `data::T` the two ids had equal text. Both passed the module checks, but only the child's type read back. | The two program rows need distinct heads for `Ty.ofTyRef`. The hand-built name is outside the identifier grammar but allowed by the current record premises. |
| Package directory components `["a, b"]` and `["a", "b"]`, same module path and type name | The two declaration texts compared equal. This probe compares keys directly. | A package identity retains component boundaries (MOD-11). |
| `boundLibrary`, the same directory reached by a package binding and selected by a std dependency | The module checks were clean and the inventory held two copies of the same id. Removing the dependency left one. | Each module contributes its declarations once, even when reached twice (MOD-3, MOD-10, MOD-11). |
| `processNames`, a package and std each declaring `process::ExitStatus` | The module checks were clean and the host type read back, but the program id was absent. | A host row belongs to the standard library package (MOD-10). |

The last example checks completeness separately. Uniqueness among the
rows left in the inventory would still allow a row to be missing. The
earlier `instantProgram` example under #1328 also exercises a package
declaration at a host path. The successful executable guards check
individual inputs and reports. They do not prove `SelectsByContent`
for the fixture selector or quantify over all interface files.

**Within one package.** [The reference round trip](https://github.com/Ming-Research/Whitefoot/actions/runs/50567114014/job/156030402150)
at `e7596e09d` kept both references in the standard library. For
`hostRef`, the module path `["process"]` and name `ExitStatus` gave the
host row and read back unchanged. For `joinedRef`, an empty module path
and the single hand-built name `process::ExitStatus`, the round trip
failed at line 900 alongside the five earlier failures. Comparing only
the package cannot distinguish these inputs. The second is a test of
the Lean representation, outside the source identifier grammar.

**After correction.** [The proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/50570386283/job/156040724295)
at `d2117cf25` passed the six previously failing guards and their controls. The paired
definition now reports condition 4 at bytes 44–57. Both types read back,
each selected module contributes its nominal declarations once, and
`processNames` keeps the package type alongside the host type.

The proofs in [TypeProof/Names.lean](../../../proof/Whitefoot/TypeProof/Names.lean)
establish the six statements in row 10 with their original premises.
For TYPE-6, each spelling can occur once in the lexical domain
(functions and constants) and once in the nominal domain (the other
top-level kinds). Reordering the
items preserves this condition and the absence of local faults, even
when it changes which conflict a report cites. Each definition supplies
its own locals. MOD-15 compares the same resolved signatures before and
after erasing the derived fields.

The declaration text records the boundaries of both component lists
and of each component. Cancelling these prefixes leaves just the name.
The fixed declarations use a separate range of spellings.
`DeclId.toRef_ofRef` proves the reference round trip for every standard
library root. A candidate host path must name the exact input reference
under that root.

**Waiting declarations.** The MOD-15 erasure proof preserves what the
comparison reads. A [separate probe](https://github.com/Ming-Research/Whitefoot/actions/runs/50573019719/job/156049089351)
exposed a field missing from that comparison. With `waits` on just one
side of an interface function, either side, the source records and the
module passed and MOD-15 produced zero reports. The [regression guards](https://github.com/Ming-Research/Whitefoot/actions/runs/50573348877/job/156050093385)
failed in both directions. The written signature carried the marker,
but normalization dropped it. FN-1 and WAIT-1 include it in the complete
signature required by MOD-15. Normalization now keeps the marker separately
from the effect row. [The corrected model](https://github.com/Ming-Research/Whitefoot/actions/runs/50574529695/job/156053826661)
reported `waits` at the definition in the interface correspondence stage
in both directions and accepted both matching pairs.

### Reports inside unused binding entries

#1405 checked chapter 6's candidate list before DIAG-4 selects a report.
The `TypeInterface` fixture declares `pick`, writes `run = pick::<Missing>;`
inside a binding, and has no consumer of the binding. On `fc97c18db`, the
Lean run printed these resolution-stage candidates at the fixture's
half-open byte spans:

| Written entry | Chapter 6 candidates |
| --- | --- |
| `run = pick::<Missing>;` | TYPE-5 at 52–59 and 40–72 |
| `run = pick::<u8>;` | None |
| `run = absent::<u8>;` | FN-3 at 40–72 |
| `run = pick::<Missing, Missing>;` | TYPE-5 at 52–59, 61–68 and twice at 40–72 |

In the same run, `entryArgumentFaults` returned TYPE-5 at 40–72 from
`expandArgs`, which receives the entry span. `applicationFaults` read
the entry's argument tokens through `constRoots` and returned TYPE-5 at
52–59, the use required by TYPE-5 condition 1. `argumentReports` included
both. The guards for one candidate per written missing type failed, and
the two controls passed.
([baseline proof run](https://github.com/Ming-Research/Whitefoot/actions/runs/49775688206))

#1245's follow-up `fd9676748` leaves the argument lookup reports to the
written-occurrence check while retaining the entry's own function lookup
and the kind check on complete expansion. Its `proof` run passed the
guard for one TYPE-5 at `Missing` and the guard for FN-3 when the selected
function is absent.
([candidate proof run](https://github.com/Ming-Research/Whitefoot/actions/runs/49776361225))

The same #1405 regression guards failed on `4feef1b82` for both the single
missing type and the two occurrences. On `8cd17ebdb`, with the binding
entry correction applied, `proof` passed. Each missing type contributed
one TYPE-5 at its own span, the valid entry contributed no report, and the
missing function kept its FN-3 report.
([before](https://github.com/Ming-Research/Whitefoot/actions/runs/49778345799),
[after](https://github.com/Ming-Research/Whitefoot/actions/runs/49778340061))

### Reports for rejected binding uses

#505 merged the shared statements with the model its review read at
`26b6983e4`. Two answers of that model, both on programs FN-3 already
rejects, were left to #1210.

1. A binding whose own list disagrees with its interface header still
   supplied that list to later declarations. Take a one-parameter
   interface `I` with `A : I<u8>`, `B : I<A, A>`, `C : I<B, B>` and
   `D : I<C, C>`. B alone owes FN-3 condition 3. On the model of main
   `d51f20cbb`, B, C and D expanded to 2, 4 and 8 positions, doubling
   with each declaration (a temporary guard of `512ce1c93`,
   [run](https://github.com/Ming-Research/Whitefoot/actions/runs/49611097234)).
   The cycle walk `bindingReach` kept a name once for each edge that
   reached it, so its list also multiplied in each round.
2. An applied binding name inside another argument, as in
   `f::<Tag<A<2>>>()`, owes FN-3 condition 3 at `A<2>`. The enclosing
   call, binding and initializer constructor each added a report of
   their own, formed from the list left short by the failed child.
   A raw function argument `fn f::<Tag<A<2>>>` also gave more than the
   inner report; the code reads the extra one as FN-3 condition 6 on
   the short list. DIAG-4 excludes a parent rejection inferred from
   an unfinished child.

#1210 restored the guards of `fc3aef4c3`, `802c34e4c` and `e6b3a6f57`
(`85c1cb756`) and the repair `5e325b765` (`c182d29c9`), which #505 had
reverted. On main's model eight of those guards failed, at lines 733,
736, 781, 783, 785, 789, 812 and 814 of `512ce1c93`'s
`Fixtures/TypeInterface.lean` (same run). With the repair, `proof` and
`static` passed
([run](https://github.com/Ming-Research/Whitefoot/actions/runs/49611102613)).
The guard `rawUse` for the raw function argument failed on main's model
at its own line
([run](https://github.com/Ming-Research/Whitefoot/actions/runs/49614494599))
and passed with the repair
([run](https://github.com/Ming-Research/Whitefoot/actions/runs/49614491639)).
A guard on the repaired model requires that B, C and D expand to no
list and A to one position.

The repair publishes a binding's positions only when they fill its
interface's header, so each reference contributes at most the header's
width. `expandArgs` gives no list when any written item fails, and
every parent judgment that reads the list skips it then. The relation
`Expands.binding` is restated to match, and `EncodingFaithful` requires
a complete list with no rejection for every derivation.

Two open statements read this change, one in each direction.

- Expansion from the checks. `ApplicationChecks.complete` needs a
  derivation for each written item, binding application and initializer
  argument list of a program with `ArgumentsPass`. This needs independent evidence about
  the written records, as [the probes for #1283](#binding-and-application-checks-1283)
  show. The following checks address individual failures.

  - an applied binding name, and an interface application that names
    no introduction: FN-3 condition 3 in `applicationFaults`, which
    reads every token of every root, call arguments, raw arguments and
    initializer constructors included;
  - a function parameter written with arguments: FN-3 condition 6 in
    `rawArgFaults`;
  - a binding whose list misses its header, supplies a function
    position, or names entries out of order or missing:
    `bindingFaults` (conditions 3 to 5) on its declaration;
  - a binding entry whose function or arguments fail:
    `entryArgumentFaults` and `entryFaults`;
  - a cycle, where `bindingShapes` runs out of declarations:
    `bindingCycleFaults`;
  - an unqualified lookup that fails: its resolution report;
  - a qualified one, which has no chapter 6 report:
    `ArgumentNamesResolved` and `InitializersResolved`.

  The grammar rules out a token list that `takeItems` cannot split.
  The quantifier over record views still includes such lists.
- A derivation implies a complete list. The fifth conjunct of
  `EncodingFaithful` needs each condition `expandItem` and
  `bindingShapes` check to follow from a premise of `Expands`. Four
  conditions were written differently:
  - The site: `bindingShapes` reads at the binding's site and
    `Expands.binding` at its first argument's. `lookup` reads no site
    (`Names.lean`), so a lookup, and every elaboration built on
    lookups, succeeds at both or at neither.
  - The header: `Expands.binding` compared with the expanded header
    (`header dst`), `bindingShapes` with the written one. An interface
    header holding a group or a function parameter told them apart,
    so both now read `interfacePositions` (`1396fe047`).
  - The interface's scope: `BindingTarget` requires it, and
    `bindingShapes` now does too.
  - `suppliesFunction` and the fuel: an item that supplies a function
    position gives an argument of kind `fn`, which no position of
    `interfacePositions` takes. A path needs a bound on distinct binding
    scopes. Counting stored declarations misses different modules reading
    one record (section “Instance and substitution laws (#1282)” and
    the [shared record example](#one-record-in-two-module-scopes-1384)).

  One difference remained. A binding entry's function was found by
  `lookup` in `bindingArgs` and by `Modules.resolveFn` in
  `Expands.function`. The difference predates #1210, since the old
  `bindingArgs` dropped an entry whose lookup failed. The two cannot be
  proved to agree (P3 below), so #1050 made both, and `RawChecks`, read
  one lookup, `fnTarget`.

The draft stated that an interface header holds no group and no
function parameter (FN-3), but no rejection condition judged it, and
`gparam` admits both. A binding of such an interface publishes no
positions in the model while `bindingFaults` accepts it, so
`ApplicationChecks` failed for a use of it. #1050 gave the draft FN-3
condition 8 for that header.

#1245 checked a different failure on the model after #1210. The
`Fixtures/TypeInterface.lean` record for `interface I<T> {}` and
`binding B : I<Missing> {}` gave two resolution-stage TYPE-5 reports.
Adding `struct S { value: Option<B>; }` gave a third. The run of
`94b4d2ec7` printed each producer's result. `applicationFaults` located
`Missing` at fixture bytes 24–31. `bindingFaults` located it at the
interface application, bytes 22–32. Typing `S` located it at the whole
binding, bytes 10–32, which the fixture's selector reported first. In the
last path, `bindingItems` elaborated in the binding's scope at its
declaration site and passed that lookup rejection through `elabTy` to
`TCtx.elab`.
([proof run](https://github.com/Ming-Research/Whitefoot/actions/runs/49769089588))

The two guards requiring a single TYPE-5 at `Missing` failed on
`9dc3b5ef1` and passed on `ace43ff54`. The latter makes a failed binding
expansion supply no list or rejection to the use, and makes `bindingFaults`
leave argument lookup reports to the written-occurrence checks. Both
runs exercised the controls for expanding a valid binding to `Option<u8>`
and for reporting a missing type written directly in a field.
([before](https://github.com/Ming-Research/Whitefoot/actions/runs/49770789417),
[after](https://github.com/Ming-Research/Whitefoot/actions/runs/49771222732))

The same occurrence rule applies inside `run = pick::<Missing>` and
`I<Holder<fn pick::<Missing>>>`. Both guards requiring only the TYPE-5
at `Missing` failed on `27e5c0c66` and passed on `fd9676748`. A binding
entry or a raw function argument written in a binding now leaves the
failed argument lookup to the written-occurrence checks. The controls for
a missing function name in each position and a complete list with the
wrong argument kind passed in both runs.
([before](https://github.com/Ming-Research/Whitefoot/actions/runs/49774094647),
[after](https://github.com/Ming-Research/Whitefoot/actions/runs/49774692351))

The fixture for `interface I<L, R> {}`, `binding B : I<Missing, Missing> {}`
and a field of type `Option<B>` checks that distinct sites with the same
spelling each keep their own resolution-stage TYPE-5. Before the fix,
`56974ab45` reported five: one at each written name (bytes 37–44 and
46–53), two at the interface application (35–54) and one at the binding
declaration (23–57). The assertion passed on `afeac42ee` with exactly
the two written sites.
([before](https://github.com/Ming-Research/Whitefoot/actions/runs/49791633641),
[after](https://github.com/Ming-Research/Whitefoot/actions/runs/49791627970))

### Segment readback (#1068)

`SegmentReadback` as #505 merged it could not hold: it asked the
constructed value's `len` word (part 0, `storedLen`) to hold the element
total and the store's descriptor, which reads the same word, to give the
segment count. `proof/Fixtures/SegmentCounterexamples.lean` proves it false
for the lengths `[0]` (`segmentReadback_first_false`; first run on
`42f96b594`, [run 49611378412](https://github.com/Ming-Research/Whitefoot/actions/runs/49611378412)).
Three definitions of part L4 equated the two counts too: `selStep` selected
`all` up to `len`, and `windowShapedExcept`, `fitsF` and `walkF` read only
four parts and filled the slots below `len`.

The specification counts segments in `len` (TYPE-12's Measures row,
`box_segments_filled`'s `ensures result.inner.len == lengths^.len`), so the
model now keeps them apart, as the statement's descriptor clause already
asked:

| Part | Holds |
| --- | --- |
| 0, `len` | the segment count |
| 1, `cap` | the element total (`storedTotal`) |
| 2, `head` | 0 |
| 3, the slots | every element, each slot filled |
| 4 | the boundaries, one more than the lengths, as words (`afterSlots`) |

`filledEnd` gives, once, where the filled offsets end (`len`, or `cap` for a
run of segments), and `afterSlots` what may follow the slots; the shape, the
fit and the release walk read both, and `all` selects up to `cap`. The extent
check, `ExtentBounds`, `ReadsBack` and `LawfulCells` read `storedTotal`.
Because a run's `len` may exceed its `cap` (lengths `[0, 0, 0]`), an element
index, range or page at a run of segments itself is no longer typed
(`slotStepTyped`) or shaped (`shapedAt`, which `OverlapSound` reads); the
specification has no such step either, since a subscript of a run of
segments selects a segment. #1067 and #1069 read `storedTotal` in place of
`storedLen`.

`Segments.lean` builds the run with `segmentsMake` and reads the boundaries
with `segmentsLengths`, and proves `SegmentReadback` with no other piece's
statement as a premise. The guards in `SegmentCounterexamples.lean`, for the
lengths `[2, 0, 3]`, read `len` 3, `all` 5, segment 1 empty and segment 0
of 2 elements, a fitting run and a release walk of 5 handles; on
`57568a252`, which has the construction and the definitions before the
separation, the guards of `all`, segments 1 and 0, the fit and the walk
failed ([run 49617436982](https://github.com/Ming-Research/Whitefoot/actions/runs/49617436982)).

### Short walks (#1062)

In the model at `c19b7d359`, `Modules.Params.fuel` (`Modules/View.lean`) bounds the execution-closure
walk (`closureLoop`) and the walk of a type's parts (`partsLoop`) in
`Modules/Composition.lean`; nothing else in the library reads it. At fuel 0
`closureEnds` is false and `holdsHeap` is false for every input, by the
definitions' second equations. `entryConditions` and `check` read neither
`closureEnds` nor whether a parts walk ended, so they judge the prefix the
fuel leaves. `AcceptedClosureEnds` and `EntryCoverage` quantify over every
`Params`, and `HeapWalkDecides` and `WalksParts` over every `Params` with
L3's rows (`UsesRows`, which fixes the two columns and not the fuel);
`ActualEntryChecks` keeps the base's fuel through `withRows`. None of them
holds at fuel 0 on a program that passes the module stage with a selected
entry.

The probe `proof/Fixtures/ClosureFuelProbe.lean` at `c19b7d359` asserted the
answers the model gave; its `proof` check passed
([run 49638806096](https://github.com/Ming-Research/Whitefoot/actions/runs/49638806096)),
so each guard held. (The run on `385abc871` stopped at the coverage stage,
because the file was not yet imported by `Fixtures.lean`.)

| Input | Fuel | Observed |
| --- | --- | --- |
| `stor8-neg-entry-closure-allocates` | 0 | closure of one function, `closureEnds` false, `check` accepts |
| the same | 64 | MOD-17 |
| `Box<u8>` | 0 / 64 | `holdsHeap` false / true |
| `Option` four deep around `Box<u8>` | 3 / 5 | `holdsHeap` false / true |
| `stor8-neg-entry-closure-holds-heap-layout`, `wipe`'s value four `Option`s deep | 3 | `closureEnds` true, `check` accepts |
| the same | 64 | MOD-17 |

The last rows show that `closureEnds` alone is not enough: the closure walk
ended and the parts walk did not. The module verdicts are the same at both
fuels, since the rejection at 64 comes from the entry's conditions. The
probe was removed after the run. At `5ab539f62`,
[`proof` run 49647980520](https://github.com/Ming-Research/Whitefoot/actions/runs/49647980520/job/152912610646)
failed only the two guards in `Fixtures/ClosureCounterexamples.lean`
requiring that the two programs not be accepted at fuel 0 and 3 respectively.

No fixed fuel can serve every program, since closure and part counts are
unbounded (and can be exponential, see below). A repair either gives the
walks a bound proved sufficient on every program that passes the module
stage, or keeps a fuel and has `check` give no verdict when a walk did not
end, with the statements speaking of walks that ended and the existence of
a fuel at which they end. A bound counted in instances follows from FN-6's
component structure only by a product argument over the condensed graph
that #1061's plan does not make; a bound on argument size (#1061's rank
bound) gives finiteness but a count whose bits grow exponentially, so it
can only guard a well-founded walk, which also needs a finite token
alphabet for each walk. The nominal visits that `NominalVisits` must
schedule follow `Requested.nested` through fields and need the same
treatment as the two walks.

Piece 14.1 takes fuel out of `Modules.Params`. The closure and the nominal
schedule each return a completion flag. `holdsHeap` returns `some true`
as soon as it finds a heap part, `some false` on an exhausted queue and
`none` on an incomplete search. A heap-allocating call or any positive
type answer decides `usesHeapOnOwn` even if another type is undecided.
`check` reads heap answers only for a named entry stating `no_heap`.
After module success, it returns `unfinished` if any required walk is
incomplete, before selecting any entry rejection. With no named entry
the check still ends at the verdicts of the program's own modules.

The whole-program guards passed at `bbbb4e34f`
([run 49652295154](https://github.com/Ming-Research/Whitefoot/actions/runs/49652295154/job/152928099988)).
Single-entry composition still read the reports of a partial walk.
At `52d2e97e4`, [run 49654484612](https://github.com/Ming-Research/Whitefoot/actions/runs/49654484612/job/152935955648)
showed that `composes` accepted an incomplete closure and an undecided
heap check. With an unfinished schedule it accepted an empty report list
and returned an injected instance rejection when given one. The two
completed-schedule controls passed. Both `composes` and `check` now use
`composeEntries` for the selected modules and entry conditions.
`Modules.composeEntries_accept` proves that acceptance requires completed
walks for every entry in that list.

`AcceptedClosureEnds` and `ActualEntryChecks` separate a common sufficient
fuel for all selected entries from `EntryCoverage` at each completed fuel.
Both walks use the typed view.
The existence proof uses TYPE-12 rows. `ModulesPass` supplies the bound
unit, and `InstancesFinite` supplies finite sets of reachable functions
and needed nominals. Only the bounds on their walks require those sets.
[Selection of the call targets](#instance-finiteness-1061) is proved in
piece 13, so neither statement asks the caller to supply it.
For coverage, part 14.2 uses `successors_of_view`
from piece 13, which needs no selection premise. Part 14.4 supplies
`CheckedAt` on each reachable key independently of scheduling so the
join can use it even without an eventual completion bound.

`WalksParts` states correctness for decided answers, completion at the
owned-part count and stability with more fuel. In `PartsWalk.lean` (#1264)
the processed prefix and the queue together list each discovered reference
once. If fuel runs out, the queue still holds a reference, so every cover
of the reachable references is longer than the processed prefix.
`constReadback` and `HeapProjection` relate the reference steps in both
directions to owned parts. Mapping the finite list of parts to references
therefore gives a sufficient bound.

`heapWalkDecides_of` proves stability even on failed instances. One
allocating operation or one positive walk suffices for a positive answer.
A negative answer requires every walk to have finished. For agreement
with MOD-17, `SuccessfulRoots` supplies `Concrete` under `EntrySuccess`.
For completion, `rootWalksDecide_of` instead uses `ScopeTypes` at the
definition in the bound unit and substitutes the closed arguments from
`ViewOf`. Every reachable root is then `Applied` and scoped at zero,
which suffices for `PartTypesFinite` and readback even on a failing entry.

The scope premise became visible at the application in `root_domain` on
`e2052e6b6` ([proof 49694382744](https://github.com/Ming-Research/Whitefoot/actions/runs/49694382744)).
`UsesRows` fixes only the two heap columns. It says nothing about the
types supplied by operations or by prelude signatures. The out-of-scope
parameter and incomplete `Option` in #1270 refute the unrestricted type
claim. Neither example establishes a nonterminating walk. At a reachable
definition, `reached_scope` identifies its declaration in the unit.
The interface conditions reach `RootWalksDecide` and the sufficient-fuel implications in
`AcceptedClosureEnds` and `ActualEntryChecks` through `heap_bound` and
`all_end`. The proof of coverage at a completed
fuel and the proof that acceptance requires completed walks use neither
of those bounds.

`acceptedClosureEnds_of_parts` fixes the completed list of callers,
takes bounds on that list's schedule and type roots and combines them
over the program's named entries. Its hypotheses are the statements of
parts 14.2–14.5, `TypedViewSources` and `InstancesFinite`. Part 14.2
supplies `ClosureWalkExact`. The argument gives no numerical bound on expansion
cost and does not supply the structural restriction studied in #1088.

### What the argument statements need (#1050)

Before proving `ExpandedArguments`, #1050 checked each conjunct and each
statement that shares its `Encoding` against the model of `dc5159eea`.
The probe `proof/Fixtures/ArgumentProbe.lean` of `a62a1adbe`, removed in
the next commit, held one guard for each answer below, each stating what the
model gives; all held
([run 49639951110](https://github.com/Ming-Research/Whitefoot/actions/runs/49639951110)).

| Probe | Program | The model gives | The draft requires | Statement it makes false |
| --- | --- | --- | --- | --- |
| P1 | `outer::<fn inner::<fn leaf>>()`, each apply function calling its formal | closure from `main` reaches `inner`, not `leaf`; both programs accepted | `leaf` is called (MOD-17, FN-2) | the closure; `ViewOf` with any key that keeps `leaf` |
| P2 | `f::<Tag<B1>>()` and `f::<Tag<B2>>()`, `Tag<interface I>`, bindings differing only in their entry | one L13 instance for both calls; one `Ty` for `Tag<B1>` and `Tag<B2>`; accepted | two instances (FN-3) | `EncodingFaithful`'s inverse together with `ViewOf`: `TypedViewSources`, `ActualEntryChecks` |
| P9 | a `Tag<B2>` value passed for a `Tag<B1>` parameter | accepted | two types (FN-2, FN-3), so TYPE-5's agreement fails | no L3 statement; the model's types |
| P3 | a binding record with a function parameter `h` beside a function `h`, entry `run = h` | `lookup` fails, `resolveFn` finds `h` | one lookup (TYPE-6, FN-3) | `EncodingFaithful`'s fifth conjunct (`Expands.function` resolves by `resolveFn`, `bindingArgs` by `lookup`) |
| P4 | type parameter `B` beside a binding `B`, use `g::<B>` | `groupTarget` finds the binding, `elabTy` the parameter | one expansion | `EncodingFaithful`'s fourth conjunct: `Expands.atom` and `Expands.binding` both derive |
| P5 | `inspect::<Run<u64>>()` (manifest case `type8-neg-paged-run-type-argument`), `f::<S<Run<u8>>>()` | both accepted, no TYPE-8; typing judges TYPE-8 at header parameters, results and fields only | TYPE-8 at a type argument | the case's verdict; `ApplicationChecks`'s first conjunct (`Expands` has no run); `Requests` misses a call `callsOf` has |
| P6 | `interface I<interface J>`, `binding B : I<C>`, `take::<B>()` | accepted; the use expands to nothing with no report | the header holds no group (FN-3), and the manifest case `fn3-neg-formal-generic-header-2` expects FN-3 for a function parameter there, but no condition of the draft's FN-3 judges it | `ApplicationChecks`'s first conjunct |
| P7 | `binding B : I<Tag<u8, u8>>` for a one-parameter `Tag`, `f::<B>()` | FN-2 at `B`, nothing at the use, whose expansion holds the misapplied `Tag` | the report at `B` (DIAG-4) | `ApplicationChecks`'s last conjunct, which wants a report in the using declaration |
| P8 | `binding B : I<u8> { run = pick::<B>; }`, `pick<T, fn g>` | accepted; `bindingDeps` reads the application only | FN-3 condition 7 | `BindingChecks`'s first conjunct; no finite `Expands` for a use of `B` |

Two facts needed no probe. A global inverse of the key the typed view wrote
could not exist: `u8` as a type argument and a const argument named `u8` that
CONST-2 gives no value both wrote `[.head "u8" 0]`. Since #1284 the const
writes `.constTerm "u8" 0` (`CArg.toTyRef`), so the two tokens differ. No statement reads `Encoding.unpack`, `write` or `read`;
consumers read `pack` alone and recover types and consts through
`instanceArgs`.

For P2 three directions were compared. Keeping the key up to the function
arguments nested in nominal arguments matches the model's types, which hold
none, and restates `EncodingFaithful`'s inverse and `CheckedNominals`'s key
coverage up to that erasure; no instance check reads those arguments, since
each reads types and consts, and no call reaches a function through a type
argument. Giving `Ty.named` function arguments makes the key and TYPE-5
faithful, and touches the 177 lines that write `.named` in 45 files under
`proof/`, part L5's proofs among them. Carrying them in call keys alone would still disagree with `typesOf`,
which substitutes the same actuals into types read from `Ty`.

The owner split #1050 into four parts and took the first direction for P2.
#1284 later took the second (section "Function arguments in types (#1284)"),
so the model has no `Argument.erase` now and the statements below that
mention it describe the model before that.
Part 1, #1050 itself, corrected the model and the statements:

- P6: the draft's FN-3 gained condition 8, an interface header parameter
  that is a group introduction or a function parameter, at that parameter;
  `groupFaults` judges it at the interface, as the view gives a generic list's
  parameter no site of its own.
- P5: `typeArgumentFaults` judges TYPE-8 at the type arguments of every
  written item `headerFaults` does not read. An item written as a type
  argument (a call's, a construction's, a destructuring's, a binding
  application's, an entry's, a raw function argument's at any depth) is
  judged whole; a function parameter's or a member's signature and a const
  item's type are judged below their top (`argumentForms`). A form whose
  Placement cell is `none` at the top of such a signature's value parameter or
  result is not judged; no statement needs it, since `referentBody` strips it.
- P8: `bindingDeps` reads the entries' arguments, as `BindingStep` does.
- Two more defects of condition 7, which the testing of part 1 found:
  `bindingDeps` gave a binding's spelling and `bindingCycles` looked it up
  among the module's own declarations, so a root binding `B` whose entry or
  application names `data::B` found itself and was refused. The graph's nodes
  are now declarations (`DeclRef`), as `BindingStep`'s are. And the payload
  was the binding alone, while FN-3 says "payload the cycle" and
  `BindingChecks` writes the cycle from the binding's successor back to the
  binding, so two bindings on one cycle had no witness. `bindingCycle`, a
  breadth-first search that replaces `bindingReach`, both finds the cycle and
  gives the shortest one as the payload.
- P3: `fnTarget`, the lookup of a function argument, resolves it in
  `bindingArgs`, `Expands.function` and `RawChecks`.
- For P4, `Expands.atom` requires that a name-headed item names no group,
  the order `expandItem` reads. [Written uses](#written-uses-1275) gives
  the two derivations under the old rule and the proof of uniqueness.
- P7: the last conjunct of `ApplicationChecks` admits FN-2 condition 1 at a
  binding that a group use written in the declaration reaches by
  `BindingStep` steps (`SuppliedMisfit`).
- P2 and the inverse: `Encoding` keeps `pack` alone. `EncodingFaithful` states
  that the key keeps the function and is injective, on closed instances of one
  function whose lists take one kind at each position at every depth the
  erasure keeps (`sameKinds`) and whose kept type parts are applied, up to
  `Argument.erase`, which drops the function arguments a nominal argument
  writes. Kinds had to agree inside function actuals because a type `u8`
  and an unvalued const `u8` wrote one token. Since #1284 the tokens differ
  and nothing is erased, and `sameKinds` remains because a type holds its
  types, consts and functions in three lists without the order between them
  (section “Instance and substitution laws (#1282)”). `CheckedNominals` compares its keys up to the same erasure.
- In place of `expand ↔ Expands`, `EncodingFaithful` states that `Expands` is
  functional, which is all a consumer reads of an executable expansion, so the
  model keeps one, `expandArgs`. With P3 and P4 corrected the rules' premises
  are functions of the item and the rules are disjoint: a const item has no
  type, an atom is no nominal, a group is no type, a formal is no raw function
  and `elabTy` refuses a top-level function argument.

What the three later parts owe:

- Part 2: `bindingArgs` drops an entry's own function arguments and
  `Modules.callsOf` a function actual's (P1), so the execution closure misses
  `leaf`. It expands an entry's arguments through `expandArgs`, gives L13's
  instances nested function actuals in place of `FnRef`, extends
  `EncodingFaithful`'s completeness conjunct to function actuals, and supplies
  the concrete key `L3.encoding`. Done by #1281 (section "Nested function
  actuals (#1281)").
- Part 3 covers the laws `Numbering`, `parameters` and `origins`, substitution,
  arity, and `EncodingFaithful L3.encoding` (section “Instance and
  substitution laws (#1282)”). Its expansion uniqueness conjunct is the
  statement of `L3.expands_functional` in `WrittenUses.lean`.
- Part 4 covers `BindingChecks`, its `Route` witness read from
  `bindingCycle`'s path, and `ApplicationChecks`. The five items in
  [Binding and application checks](#binding-and-application-checks-1283)
  share the statements first and close `ExpandedArguments` in the last
  item. Parts 3 and 4 share only the relevant conjuncts.

The guards of part 1 are in `proof/Fixtures/Chapter6.lean`: the case
transcriptions `formalInHeader`, `typeInHeader` and `pagedRunTypeArgument`,
and the constructed programs after "Interface headers, binding entries and
type arguments". On `dc3618d3b`, which holds them with the model before
part 1, each refusing guard failed and each accepting one held, but for the
member signature's guard, whose layout did not parse there
([run 49651382417](https://github.com/Ming-Research/Whitefoot/actions/runs/49651382417)).
That guard failed alone on `d56da39ac`, which leaves member signatures out of
the walk
([run 49652901509](https://github.com/Ming-Research/Whitefoot/actions/runs/49652901509)),
and every guard held on `a4218f61c`
([run 49652904815](https://github.com/Ming-Research/Whitefoot/actions/runs/49652904815)).
The testing's guards are in `proof/Fixtures/Chapter6Testing.lean`, after
"FN-3 conditions 7 and 8, and TYPE-8 at type arguments": one report for each
form, raw arguments at two depths, referents in signatures, a form supplied
through another binding, condition 8 in a mixed header and not in a struct's
or a function's, cycles of two bindings and bindings of another module that
share a spelling. The imported bindings' guards fail on `ab7b705c8`, before
the graph's nodes were declarations, and the cycle payloads' guards on
`a820a8fea`, before `bindingCycle`. The others were written against the
corrected model; each refusing one fails on `850a268ed`, which gives the model
a wrong judgment for each and which `5f3fbffda` takes back.

### Nested function actuals (#1281)

Part 2 of #1050's split. The model dropped a function actual's own function
arguments in three places, so a function reached only that way was in no
execution closure and no instance check (MOD-17, FN-2):

- `Chapter6.calleeView` kept a raw function argument as `FnArg.path q tys`,
  dropping the function arguments of its list;
- `bindingArgs` elaborated an entry's arguments with `elabArgs`, which reads
  a function argument as nothing, and kept its types and consts alone;
- `Modules.callsOf` gave a call through a function parameter the actual's
  function and types with no function actuals (`⟨a.fn, a.tys, []⟩`).

What changed:

- `Modules.Inst.fns` is a `List Inst`, so a function actual is an instance
  with its own actuals at every depth, and `FnRef` is gone. Lean's
  `DecidableEq` deriving does not cover the nested types, so `Inst` and
  `FnArg` have equalities of their own (`Inst.decEq`, `FnArg.decEq`). An
  `Inst`'s `==` is that equality's, whose `LawfulBEq` is core's, so
  `TypeProof/Instances.lean` lost its `FnRef` and `Inst` instances.
- Every function argument reaches L13 resolved: `FnArg` is `.formal k` or
  `.ref r tys fns`, and `fnActual` makes no lookup. Typing resolves a raw
  argument written in a call (`resolveFns` in `calleeView`) by `fnTarget`,
  FN-3's one lookup that `Expands.function`, `RawChecks` and the entries
  already use. Before, `callsOf` looked it up a second time by `resolveFn`,
  so `ViewOf`'s calls conjunct would have needed the two lookups to agree on
  raw arguments.
- `XArg.entry r args origin` holds a resolved function argument's complete
  expanded list. `bindingArgsAt` reads a binding's entries as `Expands.binding`
  does, `entryItem` expanded in the binding (`entryItem` moved to
  `Declarations.lean` for both), and resolves them by `resolveFnsAt`.
  `bindingArgsAt`, `expandItemAt`, `expandArgsAt` and `resolveFnsAt` are one
  mutual block: a binding's entries can name a binding again.
  - Its measure is the bindings followed, with the scope bound shared
    with `bindingShapes` (section “Instance and substitution laws (#1282)”).
    FN-3 condition 7 refuses a cycle. Within one written list the measure
    is the list's tokens, which no nesting exceeds.
  - `expandArgs` is `expandArgsAt` at that bound. The shared `expanded_type`
    theorem in `TypeProof/PartTypes.lean` and the field proof in
    `TypeProof/ModuleFields.lean` use `expandItemAt` at the same bound.
- FN-6's `edgesOf` gives an entry's edge its complete list (`xs.map plain`),
  where before it held the entry's types and consts alone. FN-6 says every
  edge keeps its complete list. The arguments added are closed, since a
  binding has no parameters, so FN-6 admits them.
- FN-6's `edgesOf` also gives each function argument nested in another its
  own edge with its complete list (`fnArgEdges`, and `entryEdges` for a
  binding entry's), where before only a call's top-level function arguments
  had one. A nested raw argument is read in the template, and the written
  list's tokens bound the depth. Without it, `f<fn w>` returning
  `h::<fn k::<fn f::<fn g::<fn w>>>>()` had no edge from `f` to `f`, so FN-6
  admitted it, while the closure, now carrying nested actuals, has an
  instance of `f` at every depth.
- `fnItemsClosed` checks a function argument's leaves after FN-3 expansion
  in the writer's scope. A group with header parameters writes the forwarded
  binders as leaves. A group without them is itself a leaf and can still
  forward function parameters. Reading the leaves at every depth also
  covers function arguments inside nominal arguments.
- `L3.encoding` is the concrete key, made of `keyTys` (types in prefix order,
  then consts) and `encodeFns` (each function argument's key, at every
  depth). `EncodingFaithful` has a further conjunct: a closed instance's key's
  function actuals are the keys of its function arguments (`fnActualsOf`).
  Part 3 proves `EncodingFaithful L3.encoding`.

The guards are in `proof/Fixtures/Chapter6Testing.lean`, after "Nested
function actuals (#1281)". Under a `no_heap` entry, `boxed` allocates and is
reached as a nested function argument in four ways. Each is MOD-17 with the
whole call path:

| Guard | Program | Call path |
| --- | --- | --- |
| G1 | `outer::<fn inner::<fn boxed>>()` | `main, outer, inner, boxed` |
| G2 | `outer2::<B>()` for `binding B : I { run = inner::<fn boxed>; }` | `main, outer2, inner, boxed` |
| G3 | `fwd::<fn boxed>()`, `fwd` calling `outer::<fn inner::<fn w>>()` | `main, fwd, outer, inner, boxed` |
| G5 | `fwd2::<u8, fn boxed>()`, `fwd2` calling `outer::<fn inner2::<T, fn w>>()` | `main, fwd2, outer, inner2, boxed` |

G4 is the program of G1 with an allocation-free `plain`, which is accepted
with `plain` in the closure.

The encoding's guards check that the closure's keys are `L3.encoding`'s on
G1's and G5's programs, that `inner2`'s key holds `u8` and `boxed` read
directly, that the root's key is empty, and that two instances differing
only in a nested function argument have two keys.

Runs:

- On the old model, G2 did not parse on `818d90654` and the other four
  guards failed ([run 49678696222](https://github.com/Ming-Research/Whitefoot/actions/runs/49678696222)).
  With only G2's layout corrected on `6f72847c4`, G1, G2, G3 and G5 each
  failed to match the expected MOD-17 rejection and call path. G4's
  membership check showed that the closure lacked `plain`
  ([run 49679194370](https://github.com/Ming-Research/Whitefoot/actions/runs/49679194370/job/153023641523)).
- With the additional guards on the same old model (`b718534d4`), `deep`
  also failed to match MOD-17 with the path `main, outer, mid, inner, boxed`
  ([run 49693718362](https://github.com/Ming-Research/Whitefoot/actions/runs/49693718362/job/153073606619)).
  For all five path checks the logs show only that `Probe.agrees` was
  false. The actual verdict could have been acceptance, a rejection with
  a different rule or payload, or an input error.
- After the fix, G1 to G5 and the encoding guards held on `b45acd703`.
  The proof check passed, including the axiom check and conformance runs
  ([run 49679197889](https://github.com/Ming-Research/Whitefoot/actions/runs/49679197889)).

The testing added guards after "Nesting at depth, by position, through
bindings and on cycles":

- MOD-17 call paths through two levels of nesting, through a nested actual's
  second function argument, through a forwarded formal at its own position,
  and through the second of two instances of `outer` that differ only in a
  nested actual;
- a forwarded type and const parameter inside a nested actual;
- a binding entry whose list names another binding, and an interface
  application forwarded inside a function actual;
- the keys at depth;
- FN-6 on a nested self-reference: `f` reaching `f` only through
  `fn f::<fn g::<fn w>>` is refused, as is the same one level up, while
  the model then admitted both forwarding `w` at its position and a closed
  actual. See [the additional cycle found in #1060](#nested-forwarding-and-the-return-through-a-formal)
  for the correction to both forwarding expectations.

Every guard but the nested FN-6 refusal held on `03df7d7a4`, the guards over
the model of `c04e638cc`. That one failed because `edgesOf` added an edge for
a call's top-level function arguments alone
([run 49693714477](https://github.com/Ming-Research/Whitefoot/actions/runs/49693714477)).
`e327269f5` adds the nested edges. These guards passed on `216f6bc73`
([run 49709525892](https://github.com/Ming-Research/Whitefoot/actions/runs/49709525892)).

The review found another growth case on the nested edge from `f` to `f`.
`f<interface I>` introduces the member `run` with no header binders. The
old scan of explicit names missed the function parameter that `I` forwards
in `fn g::<I>`. On `183fd5515`, only the `nestedGroupRecursion` guard asking
for FN-6 at that call with changed argument `fn g` failed. Forwarding `I`
at its own position and supplying `fn g::<B>` with the binding `B.run = plain`
both passed ([run 49711995359](https://github.com/Ming-Research/Whitefoot/actions/runs/49711995359)).
With `fnItemsClosed` in `155039616`, all three guards passed
([run 49714637646](https://github.com/Ming-Research/Whitefoot/actions/runs/49714637646)).

For MOD-10, `Modules/Written.lean` reads function argument paths and their
spans from the written record. The typed call keeps only the direct callee's
path. In `Fixtures/Modules.lean`, `BundleSelection.passedFn` checks that
the resolved reference preserves the diagnostic at the written argument.
`BundleSelection.nestedActual` checks that `apply::<fn apply::<fn std::x::f>>()`
selects the same library modules before and after typing and that the
closure reaches `x`'s `f` through both instances of `apply`.

#### Sharing repeated binding entries

The design review gave a chain with one new instance at each level.
`A.run` selects `plain`. Each of B, C and D selects `pair` with the
previous binding in both positions. On the guards alone, reading each
level from `main` produced 1, 2, 4 and 8 edges to `plain` and 0, 1, 3
and 7 to `pair`. Every `pair` edge had two arguments
([run 49724569998](https://github.com/Ming-Research/Whitefoot/actions/runs/49724569998/job/153175921400)).
These repeated visits come from paths to the same entries. The number
of distinct instances discussed under “Cost of visiting instances” is
a separate question.

- Within one expansion, `readBinding` memoizes the complete result by
  declaration in the binding's own scope, including failures. A visit
  in progress cannot supply a list. FN-3 condition 7 still reports cycles.
- A resolved entry carries its binding's declaration and member ordinal.
  The edge walk shares the expansion memo across the written call and
  emits the dependencies of each member once there. The first occurrence
  fixes the order. Every parent retains both positions. The typed view
  builds the member once per call and reuses it at every occurrence.
- The origin stays out of `FnArg` and `Inst`. Substitution memoizes by
  complete resolved argument for one caller instance. Lean's
  `ShareCommon.shareCommon'` and `withPtrEqDecEq` allow shared children
  to compare equal immediately while retaining structural equality.

In `Fixtures/Chapter6Testing.lean`, `sharedWork` counts completed binding
expansions, projected members and substituted actuals. Each count must
increase by one per level. The lists used for lookup can take linear
work per lookup. The guard makes no timing claim.
`sharedEdges` checks the edges and their arities. `pairTargets` inspects
both calls before closure deduplication and replaces D's second C with A
to check order. `distinctMembers` checks that two members selecting
`inner` with different arguments retain the second one's path to `boxed`.

With the two-member control added, the same edge counts were the only
failure in [run 49727455475](https://github.com/Ming-Research/Whitefoot/actions/runs/49727455475/job/153185301956).
After sharing in `9342ea757`, `Fixtures.Chapter6Testing` passed, including
counts 1, 2, 3 and 4 at each of the three construction steps and only
one edge to `plain` at each level. The [build](https://github.com/Ming-Research/Whitefoot/actions/runs/49727456850/job/153185305973)
then failed in `Fixtures.EntryChecks` on the old callback key and
exchange law described below. After adapting that fixture and the
type and const readback proof in `ErasedRequests`, both `proof` and
`static` passed on `a522c29ed`
([run 49733335138](https://github.com/Ming-Research/Whitefoot/actions/runs/49733335138)).

### Instance and substitution laws (#1282)

[`Arguments.lean`](../../../proof/Whitefoot/TypeProof/Arguments.lean)
exports the following results in `Kernel.L3` for part 4 of #1050.

| Statement in `Dependencies.lean` | Result |
| --- | --- |
| `ArgumentNumbering` | `numbering` relates the ordinal and the index within a kind in both directions. Substituting a formal selects the actual at that ordinal. |
| `ParameterOrigins` | `parameter_origins` proves that zipping the positions and written origins loses nothing. `origins_nodup` makes the pairs of introduction and offset unique. |
| `ArgumentSubstitution` | `substitution` preserves the kind and commutes with the type projection, including substitution of const expressions. |
| `InstantiationArity` | `instantiation_arity` recovers the counts from a successful nominal check. |
| `ArgumentEncoding` | `encoding_faithful` supplies all seven laws for `encoding`, including expansion uniqueness from `expands_functional` in `WrittenUses.lean` and the checker's `argument_projection`. |

[The proof check at `b3fe5c76b`](https://github.com/Ming-Research/Whitefoot/actions/runs/49798915965/job/153425637465)
passed with these theorems, the guards below and the `StandardAxioms` check.
`argumentNumbering`, `parameterOrigins`, `argumentSubstitution`,
`instantiationArity` and `argumentEncoding` in `Kernel` have exactly these
statements as their types, and `theorems.txt` lists the five as proved.
`expandedArguments_of` also takes the four checks of
[Binding and application checks](#binding-and-application-checks-1283),
which are proved, and `expandedArguments` proves `ExpandedArguments`.

In [`ArgumentEncoding.lean`](../../../proof/Whitefoot/TypeProof/ArgumentEncoding.lean),
`key_readback` applies `constReadback` with an empty tail to each type and
const. `encoded_functions` gives the list of child keys. To invert the
encoding, `encoding_identity` first erases both sides. The order identifies
the column to read next. Equal nominal types determine the declaration and
the lengths of both columns, so the proof can descend into their retained
arguments. At a function it reads the child key and repeats. Conversely
erasure preserves the columns and all child keys. `nominal_order` shows
that applications satisfying `fullArgument` for the same nominal in one
scope meet the new order test, even across the two capacity forms.

The guards under “FN-2 argument laws” in
[`Chapter6Testing.lean`](../../../proof/Fixtures/Chapter6Testing.lean)
use hand-built scopes for the binding probes. They establish no failure
on parsed source. The model corrections below passed
[proof at `10a720f5b`](https://github.com/Ming-Research/Whitefoot/actions/runs/49776631028/job/153348828062).

**Count.** A program nominal `Cap` with one const parameter and no
arguments needs FN-2 condition 1. The guard failed on
[`626cac54e`](https://github.com/Ming-Research/Whitefoot/actions/runs/49771075880/job/153329722266).
Supplying 1 succeeded, as did both capacity forms of `Array`.
`instantiationFaults` now uses the same TYPE-12 row test as the written
application check. The arity statement is unchanged.

The two `checkCapSite` probes passed [before the count correction](https://github.com/Ming-Research/Whitefoot/actions/runs/49832666155/job/153544585474)
and [failed after it](https://github.com/Ming-Research/Whitefoot/actions/runs/49832666117/job/153544582815).
In `Option<Cap>` and in `Option<Arg>` with a later binding `Arg : I<Cap>`,
the elaborated field reported the missing argument again at the field.
`applicationFaults` now gives the sole FN-2 condition 1 report for
these types. It visits the written `Cap` in the field or the binding.

A function's parameter and result types take the same path. The probes
for `fn f(x: Cap)`, `fn f() -> r: Cap` and `fn f(x: Option<Arg>)` with
`Arg : I<Cap>` each expect one report at the written `Cap`. The first two
failed with no report when the written application check skipped the
heads of parameter and result types
([run 50476222162](https://github.com/Ming-Research/Whitefoot/actions/runs/50476222162/job/155748142283)).
All three failed with an extra report at `f` when the header again
reported counts for them
([run 50476224257](https://github.com/Ming-Research/Whitefoot/actions/runs/50476224257/job/155748148232)).

**Bounds.** Condition 2 had the same fault. Beside `struct N<T: Int> {}`,
the header reported `N<f64>` at the whole field in
`struct H { item: Option<N<f64>> }` and at the whole function in
`fn f(x: N<f64>)`. It reported `binding Arg : I<N<f64>> {}` only through a
field that expands `Arg`, and there at that field. With no such field the
binding was accepted. The four probes under “FN-2 report sites of
condition 2” failed in the same way before and after the count correction
([run 50490422070](https://github.com/Ming-Research/Whitefoot/actions/runs/50490422070/job/155791641947),
[run 50490424291](https://github.com/Ming-Research/Whitefoot/actions/runs/50490424291/job/155791648130)).
`applicationBoundFaults` now judges condition 2 at the heads
`applicationFaults` reads, with the same site and `boundFaults` in the
writing declaration's bounds. Header types give only TYPE-8 reports.
Both checks use `DeclView.isTypeRoot` for the outer name. The header
length alone misses types after the application roots. In the
`Chapter6Testing` record for `struct H<const n: N<f64>> {}`, the
type of `n` is such a root. The guard requires exactly one FN-2
report, condition 2 at `N<f64>`.
`instantiationFaults` remains the judgment of one elaborated type, with
both conditions, and the arity and bound statements read it.
When the counts or kinds disagree, no argument is paired with a bound,
so `struct H { item: Option<N<f64, f64>> }` gives condition 1 alone at
the written `N<f64, f64>`. With `boundFaults` also called on that branch
the probe failed with an added condition 2 at the same site, and no
other module failed
([run 50509875065](https://github.com/Ming-Research/Whitefoot/actions/runs/50509875065/job/155851570257)).

**Order.** Inside a nominal, splitting types from consts loses their
interleaving. `Array` with children `[unit, 1]` and `[1, unit]` gives
the same projected type, hence the same instance key. Both projections
satisfy `Applied` in the fixed inventory, although FN-2 admits only the
first order. Erasing function arguments leaves the two lists different.
The [probe at `15d1b6589`](https://github.com/Ming-Research/Whitefoot/blob/15d1b6589e2f5533425f3e84b5e8095667617444/proof/Fixtures/Chapter6Testing.lean#L1477-L1496)
proves `¬ EncodingFaithful encoding` with the former `sameKinds`, including
`Declarations` via `ModuleFields.fixedDeclarations` on that commit.
[The build](https://github.com/Ming-Research/Whitefoot/actions/runs/49776635435/job/153348843369)
exited 1 with only the two order and two depth guards failing.

The corrected premise compares retained kinds recursively inside
nominals of the same declaration and retained length. A different head
or length already distinguishes the projected types. This permits the
two capacity forms to be compared. The guards also cover a callback
containing a second nominal, different declarations and function positions
removed by erasure. The key, the erasure and the checker use the same
representation as before. Adding kind tags to the key would also change
the typed view and its readers to distinguish an order FN-2 rejects.

**Identity.** Two bindings called `B` in one module have different
declarations. A separate interface view sees the second, whose entry
names the first in its own record. The full reader gives `outer2` with
`plain` as its function argument. A second example reads `Result<B, C>`,
where `C` supplies the first `B`. The projected arguments must be
`unit` and `u8` in that order. The full reader's guards passed on
[`626cac54e`](https://github.com/Ming-Research/Whitefoot/actions/runs/49771075880/job/153329722266)
and the checker's guards failed. Changing only the keys of `bindingItems`
and `readBinding` to include the declaration alongside its reference
made both projections agree on
[`a353f8cb5`](https://github.com/Ming-Research/Whitefoot/actions/runs/49771071157/job/153329705567).
Both builds exited 1, including an unfinished inverse probe. The later
[passing run](https://github.com/Ming-Research/Whitefoot/actions/runs/49774487445/job/153341396486)
also checks `sharedWork` and the member and call-path controls of #1281.
The additional equality compares declaration records. Within one program
`declSource` determines the file from precisely these two inputs.

**Depth.** `sharedFileScope` lists the standard module's file in a bundle
too. The bundle reads A, B, C and X. Its X names the standard module's A,
which leads through B and C to a different X. One interface and five
stored bindings yield eight distinct visits. On `15d1b6589`, the full reader
and explicit depth 8 succeeded both through applications and through
entries. The default depths 6 and 7 failed in the build linked above.
`FullArguments.bound` counts the full reader's finite cover. For a file with
`n` directory components there are `n + 1` package/module splits and
one bundle identity. This bound covers every successful `scopeOf`
independently of graph validity (`FullArguments.source_key` and
`key_count`). The same paths occur in interface lookup, TYPE-9 call
sites, FN-4 argument expansion and member resolution, and FN-6 member
edges. The guards beside `sharedFileScope` exercise each reader with
the same two records. Both checker memos use the projection of this
cover to declaration references paired with declarations. The
[const trace](#one-record-in-two-module-scopes-1384) uses the same
cover with the file and module of each declaration.

With the old depths and header cutoff, the [control at `9fb337a80`](https://github.com/Ming-Research/Whitefoot/actions/runs/50554744342/job/155991532282)
failed all five reader guards and gave no FN-2 report for the const
formal in **Bounds** above. The [same probes at `58ab03b54`](https://github.com/Ming-Research/Whitefoot/actions/runs/50554746345/job/155991536892)
passed with the binding bound and the shared type root test.

**Alternative.** The [source identity proof](https://github.com/Ming-Research/Whitefoot/blob/15d1b6589e2f5533425f3e84b5e8095667617444/proof/Fixtures/Chapter6Testing.lean#L1545-L1581)
uses `Selection.InUnit`, a written path, `ArgumentsPass` and
`InventoryConditionsGiveOnce` to identify two located bindings of one
reference. It would save the declaration comparison. It would also
restrict the fifth conjunct to selected, written inputs and require
carrying those facts through the readers. It provides no bound on the
number of distinct module identities of a record. Both field proofs
have `ArgumentsPass` at the call chain's start. Requiring `Formed` would
be circular in `moduleVerdictSources_of_parts`, which uses the fields to
construct `Declarations`. The shared scope bound and declaration keys
keep the implication from `Expands` independent of those premises.

**Application cache.** In
[`TypeShapes.lean`](../../../proof/Whitefoot/TypeShapes.lean),
`shapeItems` and `bindingShapeStep` take the child reader as an argument.
`bindingShapes` checks depth, looks in the cache, calls `bindingShapeStep` on
a miss and publishes a success. The simulation in
[`BindingTable.lean`](../../../proof/Whitefoot/TypeProof/BindingTable.lean)
lifts preservation of successful child results through both operations,
including the unconsumed tokens and a relation on the final memo states.

For the proof, fix the program and its parameters. Let `R 0` be everywhere
absent and `R (n+1)` apply those checks once with child lookups in `R n`.
An empty successful list counts as present. The simulation gives inclusion
of successive partial maps, preserving the value at every old key. Map
each full reader key `(m, f, d)` to `(.decl m d.name, d)`. By the name and
declaration test in `declSource`, this list covers every successful key.
Counting its positions that are present works even with duplicates. A
strict step increases that count, and an equal step repeats forever.
Thus at `FullArguments.bound` the map is fixed. The executable checker need
never enumerate these maps.

The simulation has two different directions. An actual success at any
depth from a memo whose entries agree with the fixed map belongs to that
map (`sound`). Conversely, success in `R n` gives success at depth `n` from
any such memo (`complete`). Both steps preserve memo agreement. Equality
at each intermediate depth would fail on `sharedFileScope false`. After
the successful depth-8 read of A, its memo contains A, so depth 1 can
return it immediately. From an empty memo the same call must read B
at depth 0, which fails before lookup. This guard, the empty introduction
and the nested substitution controls passed before extracting `bindingStep`
in [proof at `6ed1d01c6`](https://github.com/Ming-Research/Whitefoot/actions/runs/49784426135/job/153375692916).
`ApplicationItems.lean` proves that a successful prefix read can be replayed
with more tokens after it. `BindingApplications.lean` uses this fact and
the fixed table to recover an application's arguments from `Expands`.

**Entry cache.** [`ExpansionMemo.lean`](../../../proof/Whitefoot/TypeProof/ExpansionMemo.lean)
relates the newest record for each key to the current path. A pending
key belongs to the path. A completed key agrees with every derivation
of the binding's arguments. A bound member (`B.m`) reads its binding's
list from inside a function argument list, so no measure of the expanded
list decreases on the way back to a binding. `Avoids S` instead repeats
`Expands` with the bindings `S` entered on the path, and its binding rule
requires the entered binding to lie outside `S`. A derivation that enters a
binding inside that binding's own entries holds, at the innermost such
entry, a reading of those entries that avoids it again (`Avoids.extend`),
so every finite derivation has a reading from the empty path
(`Expands.avoids`). The finite cover bounds the distinct visits on the path.

`ArgumentResolution.lean` separates expansion of all items from resolution
of raw functions. Later items may populate the cache, so a prefix must
resume from any consistent cache on its path. Token count bounds the
nesting of raw functions within each written list. In
[`ArgumentProjection.lean`](../../../proof/Whitefoot/TypeProof/ArgumentProjection.lean),
induction on that reading joins the two passes, and at a binding name it
also gives the binding's resolved list, from which the resolution pass
selects a bound member. Starting with an empty cache
gives success, no diagnostics and agreement on types, consts and ordered
kinds in any scope, without a module verdict.

### Binding and application checks (#1283)

At `816da9e4c`, the first conjunct of `ExpandedArguments` in
`TypeProof/Dependencies.lean` starts with a module of the unit and an
empty TYPE-6 report. Several parts concern *rejected* declarations.
The success clauses start with `ArgumentsPass`. These quantifiers also
cover hand-built records. None of the following probes establishes a
compiler verdict or reachability from source.

#### Two changes to the executable model

* In `Fixtures/TypeInterface.lean`, `ArgumentOrigins.sameName` puts a
  function B before or after a binding B that uses itself. Both pass
  TYPE-6, and both bindings have the same edge. Only the function-first
  guard for FN-3 condition 7 with payload `["B"]` failed in
  [run 49768551171](https://github.com/Ming-Research/Whitefoot/actions/runs/49768551171/job/153321131441).
  GRAM-2 distinguishes the spellings available in source. In
  `58609a177`, restricting the lookup in `bindingCycles` in `Generics.lean` to
  bindings left traversal and payload unchanged. Both orders passed
  [proof](https://github.com/Ming-Research/Whitefoot/actions/runs/49771714413/job/153331907795).
* A const parameter whose type is `Run<Run<u8>>` has one argument at
  each head. Stripping the outer referent leaves an inner Run in an
  argument position. At `d516c68c2`, `runFacts` evaluated to true. The
  accompanying Lean implication derives `SourceFormat`, `ArgumentsPass`,
  `WrittenItem` and absence of an expansion from that Boolean equality.
  The separate `completeRecord` guard includes `VerdictInputs.judgedClean`
  on a one-file bundle. This tests the executable reports and verdict
  with the fixture selector. The guard does not prove `ModulesPass`.
  Only the expected TYPE-8 report failed in
  [run 49773917570](https://github.com/Ming-Research/Whitefoot/actions/runs/49773917570/job/153339434838).
  Thus token shape alone cannot repair the success statement.
  In `b80c8a7b7` both that guard and the one for an outer `Run<u8>`
  failed in [run 49774656458](https://github.com/Ming-Research/Whitefoot/actions/runs/49774656458/job/153341979161).
  In `86e5bbdd4` the only change was to apply TYPE-8 to const parameter
  types in `writtenType8Faults` in `Chapter6.lean`. Both guards and the `u64`
  control passed [proof](https://github.com/Ming-Research/Whitefoot/actions/runs/49774661198/job/153341997668).
  They use the declaration site. With distinct spans at `11a21262d`,
  [run 49789227379](https://github.com/Ming-Research/Whitefoot/actions/runs/49789227379/job/153392201689)
  failed both the outer and inner position check and the raw argument
  and sibling check. The initial fix used `signatureType8Faults` at the
  const formal's ordinal after the header and application roots.
  That walk skipped the children checked at each raw function argument.
  At `f6970d275`, [run 49833336280](https://github.com/Ming-Research/Whitefoot/actions/runs/49833336280/job/153547020201)
  failed four guards. A complete `Run<u8>` at 44–51 disappeared both
  under a short `Pair` and under a type parameter whose projection
  drops its arguments. In two more guards the raw function's span
  42–62 hid its child's span 51–58. `constType8Faults` checks a prefix
  at each type token independently. It uses the innermost raw function
  as a fallback for missing sites, and replaces just the const
  parameters' interval of raw reports in the original ordinal order.

#### Which statement needs which evidence

* In `Fixtures/ConstSources.lean`, `shortField` promises two children and writes
  one. It passes the executable sufficient test for `ArgumentsPass`,
  fails `SourceRecord.shape` and gives `none` on the referent.
  `FullArguments.absent` rules out any other derivation.
  `FullArguments.reads` relates a successful read to `Expands` in both
  directions. Existence from independent checks is still owed.
* `ArgumentOrigins` proves a `MemberUse` of bare `Tag` where the
  declaration requires `Tag<T>`. The introducing function has no raw
  items, entries or argument reports. The interface and module cite
  FN-2 condition 1 at the member. Preserve that site under DIAG-4.
  Trace the nominal subterm back through `forwards` to the very member
  and occurrence before substitution. A forwarded parameter only
  renames an index. For a binding-supplied subterm require the path
  from the supplying token to the binding that wrote the occurrence.
  An arbitrary report elsewhere in that interface would prove too little.
  Even the same site can be ambiguous. In `Modules/Written.lean`,
  `signatureTypeRoots` gives all parameters of a member the same parent
  site, and `sitesAt` falls back to it when a span is absent.
  Consider two parameters written as `Tag` and `Tag<u8, u8>`, for
  `Tag<T>`. Their FN-2 condition 1 reports at that site would have
  different actual kind lists. By definition, `Cites` still holds
  on a singleton containing only the second report. Its existential
  payload can be the second payload.

  In the shared statement for nominal applications, retain the
  writer's root and token offset through the check, with the domain
  correction below.
  Require the result at that occurrence to carry the resolved name
  and the expected and actual ordered kinds, and require that same
  staged report in the supplied list. Derive `Cites` by forgetting the
  payload. Test the list condition with both reports, then with each
  removed in turn. The local result also ties an occurrence to its own
  check when two reports have equal payloads. List membership alone
  cannot distinguish equal copies. Keep the indices in the proof
  without changing the diagnostic format.
* Other temporary guards at `d516c68c2` passed the same executable
  bundle test. They include bare `Tag` as a const parameter type, a
  constructor missing a function argument and its supplied control,
  and a direct exchange carrying a written type. The last record is a
  call probe without operands. Recheck these against the parallel
  changes when they land. In #1270 at `db2a361a9`, `isTypeRoot` includes
  the trailing type roots. In #1379 at `c8242c67e`, `constructionFault`
  compares ordered kinds and the direct exchange checks the written
  list. In that version `rawItems` keeps constructor heads for paths
  and positions, and `WrittenItem` uses `expansionItems` for the actual
  children. A variant spelling need not itself resolve as a type.
* In the same probes the fixture allowed `place_back` to be selected
  as a function actual. The reader returned the function with no
  actuals and `functionHeader` returned `none`. A missing signature
  differs from a known empty header. The parallel #766 at `fbd934c01`
  supplies a way to prove availability. In `Prelude/Records.lean`,
  `moduleNames` gets its callable entries from `functions` and
  `signature` searches that same list. In `Names.lean`, `prelSig`
  uses that lookup. `Prelude/Text.lean` gives `place_back` two type
  parameters. When the definitions join, prove the lookup lemma by
  list membership and check direct calls with `implicitHeader`
  separately from raw arguments and entries. Keep field projection
  independent of that equality while the provider is pending.
  `PartTypes.instantiate` uses only the child-list half of fullness
  at a function node, and both halves at a nominal.

#### Scope, head roles and the position supplied

The [proof check of `28500cbbb`](https://github.com/Ming-Research/Whitefoot/actions/runs/49784095425/job/153374560320)
passed the following probes in `Fixtures/ConstSources.lean`, namespace
`BindingScope`. They test the judgments before the change to the shared
statements.

* **Scope after expansion.** Both versions of `boxedBinding` pass the
  sufficient check for `ArgumentsPass`. The reader returns a single
  `Box` with one type argument and `fitsNominal` succeeds in both.
  The fixture connects those checks to `ArgumentsPass` and `Expands`
  by `argumentsPass_sound` and `FullArguments.reads`. In the empty header
  of `Holder`, `fullArgument` succeeds for `u8` and fails for the binding's
  own type parameter at index 0. The two `Scoped 0 0` proofs give the
  corresponding positive and negative results on the projected types.
  The failure survives even if the caller supplies an expansion witness.

  Keep the kind comparison on an existing list independent of scope.
  For conclusions that include scope, require that each binding entered
  in producing the arguments has an empty generic header (GRAM-2).
  Prove this locally from `groupTarget` for the declaration kind,
  `scopeOf` and `declSource` for membership in the file, and
  `SourceFormat.shape` and `SourceRecord.genericHeader` for its header.
  Test the premise on both bindings. The general proof that the
  resulting arguments are in scope belongs to item 5.
* **Forwarded scope.** The same [review probes](https://github.com/Ming-Research/Whitefoot/actions/runs/49833336280/job/153547020201)
  built `BindingScope.Forwarding`. A parameter with a group path to
  `I<T>` can still have an empty kind in a hand-built record. Both
  versions pass the sufficient argument checks. With an empty kind,
  `forwards` produces index 1 in a one-parameter header. With an
  interface introduction it produces index 0. For a member's scope,
  `UseBindings.member` now requires the selected introduction to have
  kind `interface`. `introduction_kind` derives this from the generic's
  grammar and the successful group lookup.
* **Head role.** In `boxProgram`, the first token of root 0 writes
  the interface name of `binding B : Box`. Read separately as a type,
  it expands to a nominal that fails `fitsNominal`. The record has
  no `applicationFaults` and its only argument report is FN-3.
  The old `NominalAt` included that token. `NominalToken` now requires a
  nested token or a type root in a position other than the interface head.
  In `Chapter6.lean`, `applicationFaults` tests `bindsTo` before
  group lookup. The same holds with `isTypeRoot` at `db2a361a9`.
  Token 1 in each of `Left` and `Right` below writes an argument
  and has its own FN-2 condition 1 report.
* **Equal results from distinct bindings.** `Use` names `Both`,
  which names `Left` and `Right` in that order. Reading `Both` gives
  two identical bare `Box` terms. The two reports agree on the target
  and kinds but cite spans 36–39 and 56–59 in the fixture.
  `BindingStep` records neither the supplying token nor its output
  position. A walk from `Both` can reach either writer for either term.

  Quantify over the selected use, output index and path of child
  indices before asking for a writer. Follow the indexing pattern of
  `SuppliesConst` in `TypeProof/Sources.lean`. An earlier sibling
  advances the token offset by its written length and the output
  index by the length of its expansion. Enter the binding selected
  at that token in its own scope. Split the output at the length of
  the expanded interface arguments, as in `Expands.binding`, and carry
  the remaining index into the arguments or entries. Descending into
  a nominal or function selects a child in its own ordered list.
  Use the resulting occurrence to check the report. Project binding
  edges from these steps for the graph proof. Test both correct paths
  and rule out each switched writer while both reports remain present.
  This preserves equal values and keeps the indices out of the model's
  diagnostic and instance representations.

#### Division of the checks

The answer to #1283's split question, version 1, option 1, divides
part 4 of #1050 into five items. The middle three can start together
once #1283 lands. The first item must let their proofs proceed without
depending on the completed theorem.

| Item | Result |
| --- | --- |
| 1 (#1283) | Keep the model fixes and controls, correct the statements, supply the source evidence at both field consumers and prove the conditional composition. |
| 2 (#1416) | Prove both directions of the binding cycle check, including the reported route. |
| 3 | Prove the application reports and their correspondence to the written occurrences. |
| 4 (#1418) | [Recover ordered lists](#ordered-lists-and-raw-callbacks-1418) from the independent checks, using the statements of 2 and 3. |
| 5 (#1415) | [Prove kinds and scope](#kinds-and-scope-of-the-arguments-1415), join the proofs with the laws of #1282 and discharge the remaining premises. |

The four inputs to `expandedArguments_of` in
[`ArgumentChecks.lean`](../../../proof/Whitefoot/TypeProof/ArgumentChecks.lean)
are closed statements in `Dependencies.lean`. Each starts with membership
in the unit and an empty TYPE-6 inventory report.

| Statement | Scope of its conclusion |
| --- | --- |
| `BindingCycleChecks` | Both directions of `BindingChecks`, using the unexpanded graph even when no expansion exists. |
| `ApplicationReportChecks` | Local reports, their inclusion in module reports and the supplier of each selected nominal mismatch. No source format or successful parent is needed for a local judgment. |
| `ArgumentExpansionExists` | `ArgumentsPass` and `CompleteRecords` give the four fields of `ExpansionWitnesses` for written items, binding applications, initializers and calls. |
| `ArgumentKindsAndScope` | With `ArgumentsPass`, compare the kinds of existing expansions. Nominal kinds also take `InterfacesRecorded`. Function argument kinds and every scope conclusion also take `CompleteRecords`, which gives `BindingHeadersEmpty`. Scope conclusions also take `InterfacesRecorded` and the introduction kind for a forwarded member. Full callable checks use signature availability, while field projection uses `Projectable`. |

`applicationChecks_of` takes one witness per binding or initializer and
applies the kind and scope result to that same list. The five other inputs
to `expandedArguments_of` are `ArgumentNumbering`, `ParameterOrigins`,
`ArgumentSubstitution`, `InstantiationArity` and `ArgumentEncoding` from
the laws of #1282, which `theorems.txt` lists as proved (section
“Instance and substitution laws (#1282)”). The four checks and
`ExpandedArguments` are proved there. The examples in
`Fixtures/TypeInterface.lean` pass the conditional result to
`moduleFieldSources_of` and `partTypesFinite_of`.
Both still take `LookupByRoleOnly`. The latter also takes `WrittenEdges`
and shares the resolution and graph premises of the binding cycle proof.

**Binding cycles (#1416).** In
[`BindingCycles.lean`](../../../proof/Whitefoot/TypeProof/BindingCycles.lean),
`bindingCycleChecks_of` supplies the first input to `expandedArguments_of`
for #1415 given `LookupExtendsResolve` and `InventoryConditionsGiveOnce`
(#1058) and `Modules.AcceptedGraphAcyclic` (#1672). All three are proved,
so `bindingCycleChecks` has no premise. Each reported path
reverses a frontier path of actual `BindingStep` edges. Its first edge
supplies the successor and the remaining `Route` ends at the starting
binding, so a self-cycle has a one-name payload. The module report
includes this list in declaration order. Neither direction needs FN-6
or a completed expansion.

For completeness the two module paths around a return force the same
module at every step. Inventory uniqueness then identifies each binding
in the search. Cut the return walk at its last visited vertex. Its
remaining destinations are unseen. Each missed round discovers the next
local declaration on this suffix, even if a different path reaches it
first. Cutting again among the fresh heads restores the property. The
count of unseen local declarations strictly decreases within the existing
round bound even when the search also discovers imported bindings.

**Which graph is acyclic.** The `libraryBackEdge` probe in
[`Fixtures/Modules.lean`](../../../proof/Fixtures/Modules.lean)
([proof run 50566347741](https://github.com/Ming-Research/Whitefoot/actions/runs/50566347741))
forms the root graph with a dependency on the library. The library
binds its parent, so the two dependency lists return to the root.
Only `boundUnit` checks the selected library's graph and rejects that
binding under MOD-10. The former L13 premise required acyclicity after
forming the root graph alone. It now covers every graph module of the
formed unit. A bundle's synthetic module has no row and may name any
library module. Of two distinct unit modules at least one has a row,
so a return between them would contradict acyclicity there. Part 13a
uses the same argument.

`ArgumentScopes.lean` recovers the selected binding's file and declaration
kind in `binding_source`. `closedBindings_of_headers` follows the application
and entry arguments recursively. `CompleteRecords.closedBindings` obtains
the header condition from record shape. `SourceFormat.useBindings`
uses those facts in the writing scope, including the member's interface.
`ModuleFields` reads the format from `ModulesPass` before `allFields`,
and `PartTypes` reads the same evidence from `Formed.source`. Neither
step requires `ConstApplicationSources` or `ModuleVerdictSources`.

In `NominalOrigins.lean`, `NominalReport` checks a single token with
`typeApplicationFault` and requires its full result in the supplied list.
`NominalReport.of_fault` carries a given result through the token scan
and the report filter. Item 3 still has to derive that result from a
kind mismatch and trace each use to its supplier.
`SelectedUse` fixes the occurrence before `Selection.report` requests a
supplier. `Picks.unique`, `SuppliesNominal.in_args` and
`SuppliesNominal.written_eq` let `BindingScope` invert the two paths to
equal results. `BindingHop.step` recovers the graph edge for a token
inside the binding application or an entry. In the review probes the
extra field of `Use` reads `Left` while its only successor is `Both`.
Requiring an edge for the field made its `BindingHop` impossible at
`f6970d275`. The field now traces to the report at `Left` without an
edge, and the step from `Both` to `Left` still gives `BindingStep`. The
`EntryOrigin` example follows a forwarded signature through an entry to
the argument of the selected function.

At `6244e8d8e` the trailing type root check of #1270, the separation
of construction heads from actuals and the construction and exchange
checks of #1379, and the shared prelude declarations of #766 are still
on separate branches. The probes above explain why these dependencies
matter. The conditional composition does not establish the pending
claims against a model missing those changes.

The merge of `b865bf960` added the optional span `Generic.site` for
FN-3 condition 8. It covers the complete parameter. TYPE-8 cites the
complete offending type, which can be smaller. Use distinct spans
for the declaration, the parameter, the type and its inner argument
in the regression. `DeclView.sitesAt` indexes the type occurrences.
Keep the old records without spans as controls.

#### Proof dependencies to test

1. Retain the raw diagnostic domain, including incomplete parents.
   For expansion existence use source evidence along with `ArgumentsPass`.
   `moduleVerdictSources_of_parts` in `ModuleVerdicts.lean` obtains the latter
   from original reports and resolution before calling the field proof.
   `ModuleFields.source_field` already receives `passed.source`.
   Carry that evidence in `Formed` for `PartTypes.projected_fields`.
   Derive the local binding header fact for the scope clauses at both
   consumers, separately from the evidence for expansion existence.
   Derive any needed agreement of selected declarations from inventory
   and module lookup facts available before fields. Requiring
   `Declarations` at the first call would require its result as input.
2. Relate `bindingDeps` to `BindingStep` before expansion. Use the
   module-row lemmas of `WrittenCycles` on a returning walk. Bound a
   shortest return by local declarations, allowing imported successors
   outside that bound. Prove the reverse path carried in each frontier
   is a witness and that suppression of seen heads preserves reachability.
3. Prove report inclusion and origins separately from existence.
   For existence, partition complete prefixes and decrease on child
   tokens or on the remaining acyclic binding path in the writer's
   scope. Recover the ordered list before using the projection laws
   of #1282. Check kinds and scope before projecting to `ArgumentType`.
   #1383 can use the list result at the applications it recovers.
   Position and receiver proofs for const slots remain separate.

The checks and the laws compose in `ArgumentComposition.lean`, where
`expandedArguments` has no premise.

### Application reports and their sources (#1417)

These probes use hand-built Lean records. They establish no compiler
verdict or claim that a parser can produce the records.

* In `Fixtures/TypeInterface.lean`, `EntryOrigin` selects `B::run` in
  an entry of C. B's entry supplies `helper::<Tag>`. The
  [proof check at `f71e008a6`](https://github.com/Ming-Research/Whitefoot/actions/runs/50567475018/job/156031515634)
  checked the selection, the FN-2 report at B's span 71–74 and the
  negation of the requested source evidence. `Expands.boundMember`
  selects a member from the suffix of a binding's expansion. The
  corresponding function token in C has no children. Following a
  child or looking for a bare binding name cannot reach B's entry.
  The qualified step now follows the resolved member ordinal into
  that suffix. The [build of `Fixtures.TypeInterface`](https://github.com/Ming-Research/Whitefoot/actions/runs/50591909332/job/156107473993)
  checked the positive report and proved that every supplier for
  this selection ends at B's root 1, token 1. A second example keeps
  two equal function values at distinct entry roots.
* In the same run, a direct exchange with a written argument and an
  empty supplied prelude signature gave OP-10. Turning off the exchange
  flag gave FN-2 condition 4. `DirectChecks` now takes the exchange
  obligation from the written list independently of expansion.
* At [`5a0dfa383`](https://github.com/Ming-Research/Whitefoot/actions/runs/50568302660/job/156034103090),
  an unintroduced interface had a span of 31–32 but FN-3 condition 3
  used the call's span 30–35. The [regressions at `1a8fdd901`](https://github.com/Ming-Research/Whitefoot/actions/runs/50568872182/job/156035886629)
  failed for the explicit span, two distinct sibling spans and a
  missing TYPE-5 condition 6 candidate for an opaque construction.
  [At `e73212c1e`](https://github.com/Ming-Research/Whitefoot/actions/runs/50571190373/job/156043281105)
  the interface check uses the root and token's argument site with the
  parent as fallback. The opaque construction emits TYPE-2 first,
  retains a separately established argument mismatch and returns no value.

#### A binding entry can lose its item boundaries

In `Fixtures/ConstSources.lean`, `BindingScope.EntryBoundary` gives
`helper<A>` one type parameter. The entry has no qualifier. Each
`u8` below is a single primitive token.

| Stored type arguments | Expansion of the stored list | FN-2 at the entry |
| --- | --- | --- |
| `[[u8], [u8]]` | two types | condition 1 at 30–35, expected one type and received two |
| `[[], [u8, u8]]` | fails | none |

`entryArgumentFaults` in `Generics.lean` reads the stored list.
`entryItem` in `Declarations.lean` originally kept the two counts and flattened
the qualifier and arguments. Both rows therefore have the same function
token and tail. `Expands.function` could split that tail into two types
even in the second row, crossing the empty item's boundary.

The [proof check at `04208a2e0`](https://github.com/Ming-Research/Whitefoot/actions/runs/50572576319/job/156047675546)
evaluated `splitReady` to true and checked an implication from that
equality to both negations below. The sufficient check for
`ArgumentsPass` verifies the entry's name lookup as well as the
inventory, cycle, initializer, other lookup and report premises.

* `ApplicationReportChecks` would give `BindingEntries` at the second
  row. The expansion of `[entryItem e]` and the header mismatch would
  put FN-2 condition 1 in an empty report list.
* `ArgumentKindsAndScope` would give `UseChecks.argumentKinds` for
  the same function through `WrittenItem` and `ItemAt`. Its list of
  two kinds would have to equal the singleton header.

The second record fails `SourceRecord.shape`. Neither implication
requires that check. The report now requires expansion of `e.targs`.
To rule out the second contradiction, `entryItem` checks that the
stream splits into the original qualifier and arguments with no tail.
Failure leaves one unreadable item at that ordinal. The original
children remain available for DIAG-4. The three guards for the entry,
the whole binding and the qualified member
[failed at `f4d1387e9`](https://github.com/Ming-Research/Whitefoot/actions/runs/50574426968/job/156053496328).
The [build of `Fixtures.ConstSources`](https://github.com/Ming-Research/Whitefoot/actions/runs/50585235399/job/156086941476)
checked both readers on both rows and the separate FN-2 report on
`Tag` at 31–34 following an empty item.

#### A second lookup can change the expected kinds

Two [failing guards in `Fixtures.BindingReports`](https://github.com/Ming-Research/Whitefoot/actions/runs/50585235399/job/156086941476)
isolate different ways to lose a header.

* The binding names an alias of an interface with one type parameter.
  Adding a local type parameter of the alias's spelling lost the FN-3
  condition 3 report on an empty argument list. The binding now uses
  the interface that its own lookup selected.
* A partial standard interface advertises a type parameter on `Clock`.
  The resolved host identity still has no parameters. The nominal
  check now compares the supplied type with the header of that identity,
  retaining FN-2 condition 1 at 29–38.

Both pairs of guards [built at `b4f95b388`](https://github.com/Ming-Research/Whitefoot/actions/runs/50587328125/job/156093383189).
These are results for the named fixture modules. Other proof modules
failed in the same jobs.

#### Results that needed #1418's readers

* `RunPositions` writes `&Run<A, Tag>` and `&Run<Tag, A>` with an empty
  binding `A`. With only the single-item referent, the
  [proof check at `b28d040e3`](https://github.com/Ming-Research/Whitefoot/actions/runs/50613540642/job/156175130001)
  proved that no `SelectedUse` reaches `Tag`. With `referentItems`
  both written items stay in the list. `tagSelected` proves the
  selection at expanded index zero, at token 2 or 1 respectively, and
  its report is the FN-2 condition 1 at that token's span.
* Eight guards pair a direct entry with a nested argument for `B::run`
  while B's table is unavailable, `B::missing`, `B<u8>::run` and
  `B<Tag>::run`. They
  [failed at `09f9720da`](https://github.com/Ming-Research/Whitefoot/actions/runs/50594228286/job/156114576945),
  before #1418's pre-publication member dependency and the binding
  branch of `fnArgNameFaults` were on the branch. After #1418 merged
  they pass in the
  [proof check at `7c9cc35ea`](https://github.com/Ming-Research/Whitefoot/actions/runs/50634332360/job/156240069054):
  only `B::run` gives a dependency, `B::missing` gives FN-3 condition 6
  at its own occurrence, and each qualifier gives FN-3 condition 3 at
  50–56. For `B<Tag>`, FN-2 condition 1 at 52–55 is reported as well.
* `Prefix.entry_intact` reads the boundary check from
  `SourceRecord.shape` through #1418's `Prefix.entry`, so every entry
  of a complete record expands from its raw stream.

`ArgumentSubstitution` and `ArgumentEncoding` are proved, so
`applicationReportChecks` closes `ApplicationReportChecks`.
### Forwarded members in written arguments (#1418)

Does resolving the group suffice to expand a function selected from it?
`ForwardedEntry` in `proof/Fixtures/TypeInterface.lean` gives interface
`I` one member `run`, and binding `B` selects `leaf` for it. Change just
the member selected from `B` in another binding's entry.

| Entry in the record | Argument reports | Full argument reader |
| --- | --- | --- |
| `run = B::run;` | none | `leaf` |
| `run = B::missing;` | none | no list |
| `run = relay::<fn B::run>;` | none | `relay` with `leaf` |
| `run = relay::<fn B::missing>;` | none | no list |

At `c24590ecb`, the [proof build](https://github.com/Ming-Research/Whitefoot/actions/runs/50567361704/job/156031165918)
exited 1 on just the two guards expecting FN-3. All four records passed
the fixture's shape, inventory, cycle and name checks. The fixture
uses hand-built records and does not test a compiler verdict.

In `Declarations.lean`, `fnArgNameUse` looks up the qualifier and
`fnArgTarget` then selects the member. In `Generics.lean` the binding
branch of `fnArgNameFaults` returns no report for a failed selection.
Both `entryArgumentFaults` and `rawArgFaults` use it. The missing
member leaves the entry without a derivation by `FullArguments.absent`.
FN-3 requires a selected function even when no caller uses the binding.

### Qualifiers and empty groups in references (#1418)

The [proof build on fb940a226](https://github.com/Ming-Research/Whitefoot/actions/runs/50568676119/job/156035266690)
failed the two missing-member guards above and four more guards in
`ForwardedEntry`. The ordinary function `leaf` resolves. Give its bare
name a stored qualifier containing `u8`, either in the entry or inside
`relay`. Both records passed `SourceRecord.shape` with no argument
reports, yet `FullArguments.read` returned no list. Removing the
qualifier restored both readings. GRAM-2 and GRAM-5 distinguish a
member qualifier from trailing arguments. A bare IDENT has no place
for the stored qualifier. These are constructed record tests.

In a reference parameter, let `A` bind a zero-member interface with no
parameters. The two readers below take the same scope and site.

| Written parameter | Argument reports | Reader on the arguments | Reader on the old singleton referent |
| --- | --- | --- | --- |
| `&Run<u8>` | none | `[u8]` | `[u8]` |
| `&Run<A, u8>` | none | `[u8]` | no list |
| `&Run<u8, A>` | none | `[u8]` | no list |
| `&Run<u8, u64>` | FN-2 condition 1 | `[u8, u64]` | no list |

All four elaborate to the same paged run of `u8`. The FN-2 check
compares expanded kinds, while `referentBody` in `Dependencies.lean`
strips a named Run only at written arity one. Keeping the whole child
list preserves the two distinct positions of `u8` at tokens 2 and 1
respectively, even though both give output position 0.

### Member dependencies before a binding publishes its table (#1418)

In [BindingMemberCycle.lean](../../../proof/Fixtures/BindingMemberCycle.lean),
`I` has no header parameters and one member, `run`. The hand-built
records represent these two declarations (a sketch, uncompiled).

```whitefoot
binding B: I<C> { run = leaf; }
binding C: I { run = B::run; }
```

The [branch check](https://github.com/Ming-Research/Whitefoot/actions/runs/50575710638/job/156057514960)
on `7e3f4f855` and the [isolated check](https://github.com/Ming-Research/Whitefoot/actions/runs/50575709090/job/156057509833)
on `7deb2ed2d` failed only the two guards requiring module rejection.
Both the direct entry and `run = relay::<fn B::run>;` passed the fixture's
source checks and `VerdictInputs.judgedClean`. The trace showed only
`B → C`, no cycle reports and no argument faults in any declaration.
Reading the entry returned no list. By `FullArguments.absent`, the
entry has no `Expands` witness. These checks do not construct a proof
of `ModulesPass`.

The isolated check also verified that the qualifier resolves to a
binding, its interface table is unavailable, selecting the function
fails and reading `[C]` fails. In `TypeShapes.lean`, `bindingShapes`
withholds B's table because C supplies a function. Consequently
`fnArgTarget` cannot select B's member. Both `bindingDeps` in
`Generics.lean` and `BindingStep` in `TypeProof/NominalOrigins.lean`
require a successful selection for the return edge. Meanwhile
`fnArgNameFaults` leaves the unavailable table to B's own checks, and
`bindingFaults` cannot compare the kinds at B because resolving C's
entry failed. The two directions of `BindingChecks` agree on the same
incomplete graph.

Replacing C in B's application with the empty binding A made the entry
readable and the module checks stayed clean. Replacing the reference
to B's member with `leaf` made C readable and exposed FN-3 condition 3
at B. Both controls passed for direct and nested entries.

The [member and qualifier probes](https://github.com/Ming-Research/Whitefoot/actions/runs/50577763256/job/156063880729)
on `1a67c3649` distinguish the reason for a failed selection. Six guards
failed. For each direct and nested `B::run`, the module remained clean
and the expected FN-3 condition 7 reports were absent. B at [40, 64)
should report `[C, B]` and C at [65, 92) should report `[B, C]`.
Changing the name to `B::missing` gave the other two failures. Both
records passed the source and module checks, with no reading, return
edge, cycle or argument report. The declaration of I already establishes
the absence of that member, independently of B's table. Both forms of
`B<u8>::run` gave condition 3 and no return edge as expected.

Use the resolved binding and the member declared by its interface
to recognize a written dependency before publication [FN-3]. Keep the
complete table check for obtaining the actual function. Counting every
resolved binding prefix would invent a cycle for `B::missing`. Treating
every unavailable table as a missing member would misdiagnose `B::run`.

The [proof check on the repair](https://github.com/Ming-Research/Whitefoot/actions/runs/50582232887/job/156077727174)
at `512e9242a` passed the six guards and their controls. Both forms of
`B::run` give the two routes above at the declaration sites. Both forms
of `B::missing` give semantic FN-3 condition 6 at the use without a
return edge. The proof of `bindingCycleChecks_of` relates the new
declaration lookup to the written step in both directions, with the
same module and inventory premises. This run also passed the earlier
member, qualifier and Run reference guards. Its wide rebuild took
389.337 seconds against a budget of 290 seconds.

### Entry boundaries and non-nominal heads (#1418)

The isolated check above also built `Fixtures.ConstSources` with the
entry from #1417 and the parameter head from #1383.

* The stored lists `[[], [u8, u8]]` and `[[u8], [u8]]` have the same
  `entryItem`. Only the second passes `SourceRecord.shape` and reads
  as a list of two items. Reads through the flattened entry, the binding
  and the selected member succeeded for both records. For the existence
  proof, `CompleteRecords` supplies shape again at each declaring record.
  The branch check verified `Prefix.replay` and `Prefix.entry` in
  `TypeProof/ArgumentExpansion.lean` recover the original lists and
  preserve an arbitrary suffix. Report statements on incomplete records
  do not have this premise.
* In `T<Run<u8>, n>` the record passed the source check, the list had
  no reading and FN-2 refused the application. Appending a raw `g` with
  a stored qualifier `u8` still left one const slot and no reading.
  The source check now refused the record and the module reports
  included semantic FN-3 condition 6 at `g`. The ordinary IDENT has
  no qualifier position in GRAM-5. The `Work<T>::run` control in
  `Fixtures.ExtraGenericArguments` passed with its member qualifier.

### Ordered lists and raw callbacks (#1418)

In [ArgumentWitnesses.lean](../../../proof/Whitefoot/TypeProof/ArgumentWitnesses.lean),
`argumentExpansionExists_of` and `parameterHeadExpansions_of` take
`BindingCycleChecks` and `ApplicationReportChecks`. Both use the proved
`argumentEncoding` of #1282. Neither needs kinds and scope, field
formation or the const application proofs.

* At each binding edge, enter the supplier's own declaring file and
  recover its record shape and reports there. A return to a binding on
  the current path contradicts the cycle check. Siblings may use the
  same supplier. Once the application and entries have been derived,
  `BindingProjection.binding_application` establishes that the checker
  can publish the table. The selected member keeps its ordinal after
  the application prefix.
* Within a record, split the complete prefix into complete children
  and keep its suffix. `TypeInputs` retains the type reading of an
  ordinary name containing a Run until the enclosing check excludes
  it. Joining these readings in the stable table of #1282 and replaying
  them with the checker's memo gives the ordered type column. At a
  parameter head the proof first derives child success. Only then can
  an empty FN-2 report establish zero width. The proof for #1383 uses
  the original `ConstApplication` root, token, site and positive guard.
* `WrittenExpansions.list` concatenates items whose referents are the
  items themselves. For a reference to a paged Run, the written list
  also identifies its single expanded element. At a call this would
  lose the difference between a whole `Run<u8>` and its element.
  `ExpansionWitnesses.call` therefore gives both `c.targs` and `c.bare`
  as whole lists at the statement index and call site. Both use the
  TYPE-8 judgment at that call, including when one list is empty.
* For a raw callback, `raw_at` recovers the original ordinal, row and
  suffix. `Tracks` keeps a path to the function node and its trailing
  arguments. Written offsets advance by tokens and output indices
  by expanded widths. An entry's synthetic callee adds no raw token.

[WrittenArguments.lean](../../../proof/Fixtures/WrittenArguments.lean)
uses constructed records. In the [proof build on 5f5583370](https://github.com/Ming-Research/Whitefoot/actions/runs/50590647153/job/156103633242),
`T<A>` with an empty binding gave a successful empty child list.
`T<fn p::<u8>>` also elaborated to parameter zero with no FN-2 report,
but the child read failed and FN-3 condition 9 marked [80, 90).
A type-name lookup excludes the module and variant branches that
could produce the fallback unit. Two equal `swap<T>` operands under
`relay` kept ordinals 1 and 2 at [80, 95) and [100, 115). An unresolved
first operand left the second at [100, 115). Other proof modules still
failed in that run.

### Kinds and scope of the arguments (#1415)

[`ArgumentComposition.lean`](../../../proof/Whitefoot/TypeProof/ArgumentComposition.lean)
proves `kindChecks_of_scope`: a declaration of the unit (`InRecord`)
whose program passes the argument checks has `KindChecks`. Its conclusions
on nominals use that every construction names an identity with a header
(`ConstructionKnown`), which `ConstructionHeaders.lean` proves for such a
declaration when the interface records are listed (#1307).
`argumentKindsAndScope` and `expandedArguments` are the closed statements,
the second from #1416's cycle checks, `Modules.AcceptedGraphAcyclic`
(#1672), #1417's reports, #1418's expansions and the five laws of #1282.

The parts are separate files. `ArgumentParamScopes.lean` proves that
every expansion and use names only the writer's parameters, and that a
direct call's arguments have the callee's kinds. `ArgumentFunctionKinds.lean`
traces each function node to a raw token or an entry, whose FN-3 or FN-2
judgment is clean. `ArgumentHeaders.lean` proves that every nominal has a
header. `ArgumentTypes.lean` proves `Applied` and `Scoped` for every
projected type: a nominal's first inventory row is the declaration its
header was read from, and integers and floats come from primitive
keywords.

**A binding entered through a member name.** O5168 asked whether the old
scope premise `ClosedBindings` covered a binding that another binding's
entry reaches through a member name. It did not. `SelectsBinding` required
a name token of the binding, and `Enters` visited only an entry's
qualifier and type arguments. In `MemberEntry` of
[`ConstSources.lean`](../../../proof/Fixtures/ConstSources.lean), C's
entry forwards `B::run`, and B declares a type parameter that its entry
passes to `helper`. The local premise held at C's entry, yet C's use read
an argument naming a parameter C does not have
([proof run 50748309390](https://github.com/Ming-Research/Whitefoot/actions/runs/50748309390)).
The scope conclusions now read `BindingHeadersEmpty`, which says that no
binding of the program declares a generic, from `CompleteRecords`, which
they take as a premise. The parser forms no such binding, and
`SourceFormat` gives the premise to every consumer.
`SelectsBinding`, `Enters` and `ClosedBindings` are removed. The fixture
proves `¬ BindingHeadersEmpty` for the generic program, and its legal
control derives `KindChecks`.

`CompleteRecords` is also the premise of the kinds of function
arguments: the record's shape relates each expanded function node to its
written token, whose FN-3 or FN-2 judgment compares the kinds. The proof
takes it for that relation, not for a known counterexample: no record is
known that breaks a conclusion without it. On a record without the shape,
such as the shortened entry of O5196 (`EntryBoundary`), those conclusions
say nothing.

A nominal's header also needs `InterfacesRecorded`. Without it, a standard
library graph that binds the bundle's root module reaches the interface
branch of `Located` for a module whose records are the bundle's files.
`SourceFormat` gives it as well.

**A construction with no header.** `let s = Run::v();` names the prelude's
`Run`, which has no inventory row. The draft stated no rejection of such a
callee, and the model accepted the program
([proof run 50755998390](https://github.com/Ming-Research/Whitefoot/actions/runs/50755998390)).
TYPE-5's condition 8 now rejects a construction that writes a variant no
source enum of the written name declares, and `RunMember` of the same file
holds the rejection. `ConstructionHeaders` follows from it under
`InterfacesRecorded`: a type name written alone resolves to a declared
struct or enum or to a prelude type, and a name with a variant to an enum
of the inventory. The premise is needed. In `UnlistedInterface` the
standard library's vector module has an interface record that the host does
not list; the lookup reads it, the inventory does not, every argument check
passes and `ConstructionKnown` fails. No source program gives such records.

`kindReady` in `ConstSources.lean` derives `KindChecks` for a declaration
in a program that passes. The empty-entry
boundary of O5196 (`EntryBoundary`, `splitScope false`), the empty binding
in either position of O5173 (`RunPositions` in
[`TypeInterface.lean`](../../../proof/Fixtures/TypeInterface.lean)) and
the legal `MemberEntry` control all derive it, with no contradiction.

### Typing's statements (#1059)

#1059's research read piece 11's five statements against the model of
`fc23c95bf` and ran probes and trial repairs in `proof/Fixtures/`. The probe
file was `b345525d4`; the trial repairs were `6be18422d`, `0fd71bf12`
and `682509431`. All are reverted in `97501708b`.

Three of the statements are false of the model as it stands.

- `BinderTypeFunctional`: two arms of one match may bind one spelling.
  The draft lets an arm's field binder be seen only in its arm's body
  (TYPE-6, `spec/next/kernel-spec.md` lines 1010 and 1046). The view puts
  each arm's binders in a scope of their own (`Names.lean`,
  `LocalName.decl`). Condition 4 compares only declarations of one scope,
  and condition 5 skips a declaration at the same point, so TYPE-6 admits
  both binders. Typing keys a local by its spelling and point alone, and
  both arms' binders sit at the match's point. Take
  `enum E { A(a: u8); B(b: u16); }` and a match whose arms bind `a` and
  `b` both as `v`. Then `main`'s locals hold `("v", some 1)` twice, once
  as `u8` and once as `u16`, though every premise of the statement holds.
  Arm B's `v` also reads arm A's `u8`: a call that passes it to a `u16`
  parameter is refused, and one that passes it to a `u8` parameter is
  accepted, the opposite of TYPE-5's verdicts. All three guards passed on
  the model ([run 49636523715](https://github.com/Ming-Research/Whitefoot/actions/runs/49636523715),
  probe lines 53 to 62). With a binder of another spelling the model gave
  the draft's verdicts (lines 48 and 49).
- `TypingFillsView`: `typedDecl` returns a function whose body has no
  statements with its view unchanged. A call written into that view stays
  there, though the body writes none. The probe `leftover` passed on the
  model (same run, line 75). `Fixtures/Modules.lean` relies on this:
  `fnDef` and `mainDef` write the calls and types of conformance cases into
  views with no statements.
- In the type equivalence of `ViewOf`, `typesOf` reads the typed view's `types`.
  `typedDecl` fills that list from results, bound locals and literal
  suffixes. `ValueType`, through `TypeRoot`, also holds an owned result
  the body evaluates without binding it. For `one();`, `one`'s `u64` was
  missing from `main`'s typed view, and present when the statement bound
  the result (same run, lines 99 and 103). The view of a function with no
  statements also leaves out its parameters' types, by the same branch as
  `TypingFillsView`. The probe of that case did not compile in any of the
  runs, so it rests on reading.

The trial repairs were these.

- Typing keys a local by its spelling, point and scope (`ScopeKey`),
  as `LocalDecl` carries them. `fnPlaces` and the `valueBlock` guard of
  `Fixtures/Chapter6.lean` read the wider key. With that alone, the match
  probe gave the draft's verdicts, the two locals had the keys of their
  arms' blocks, and every other fixture, the coverage and the runs passed
  ([run 49639530951](https://github.com/Ming-Research/Whitefoot/actions/runs/49639530951);
  its one failure was the probe file's own syntax at line 81).
- Typing fills the view of every function, with or without statements.
  This changed the verdicts of six part-L13 probes in `Fixtures/Modules.lean`:
  `callsRow`, `closureAllocates`, `holdsHeapLayout`, `recursiveComponent`,
  `calledActual` and `typeArgument`. Each writes by hand the calls through
  which its case uses the heap
  ([run 49636517466](https://github.com/Ming-Research/Whitefoot/actions/runs/49636517466)).
  With those six guards evaluated without failing the build, nothing else
  failed except the list `recordProbes`, which holds the same six
  ([run 49639535001](https://github.com/Ming-Research/Whitefoot/actions/runs/49639535001)).
  The repair therefore needs those probes' functions written as
  statements, as `namesBox`, `noHeapProgram` and `forwardVisibility`
  already are.

Two statements hold as written.

- `AssignStoresOnce`: `assignSteps` adds only `offset` and `referent`
  steps between `[.rhs, .base]` and `[.store]`, so a list computation
  proves it.
- `TypingState.lean` proves `NoReferenceStored` with `noReferenceStored`
  and the corrected `BinderTypeFunctional` with `binderTypeFunctional`.

`TypedViewSources` needs more than pieces 2, 5, 9 and 10 give.
`ScopeTypes` asks that each placement question typing asks holds
(`PlacementHolds`). Part 4b's `ModuleReportSources` gives #1270 the
absence of a rejection at each original question from `ModulesPass`.
Interpreting that answer takes piece 6's `PlacementDecides`.

`SuccessfulRoots` asks each type root of a successful entry to be `Stored`,
`Concrete` and free of cycles throughout layout descent. The original
estimate counted the decisions in pieces 6 and 16. The
[study of part 7](#successful-roots-1272) below revises that estimate
and separates the premises of the cycle argument from its conclusion.

`TypedViewSources` follows from five statements, one per part.

- entry independence
- what the module verdicts give (`Formed`, `PassesFN6`, `Regular` and
  the entry facts)
- `ScopeTypes`
- `ViewOf` with its encoder
- `SuccessfulRoots` given `ViewOf`

The implication uses the same encoder for the last two statements.

Estimated sizes, in lines of Lean, guessed from the model functions each
proof must follow and not measured:

| Part | Estimate |
| --- | --- |
| the repairs, the fixture transcriptions, `AssignStoresOnce`, `TypingFillsView` and the implication | 600 to 900 |
| `NoReferenceStored` and `BinderTypeFunctional` | 1,000 to 1,500 |
| entry independence | 800 to 2,000 |
| what the module verdicts give | 800 to 1,500 |
| `ScopeTypes` | 1,500 to 2,500 |
| `ViewOf` | 2,000 to 4,000 |
| `SuccessfulRoots` (original estimate, superseded below) | 800 to 1,500 |

The architect chose seven parts for the owner. The
[statement map](#statement-and-file-map) gives part 1 (#1059) and
parts 2 to 7 (#1267 to #1272). Part 1 keeps both trial
repairs. It writes the body of every function of `Fixtures/Modules.lean`,
`Fixtures/ModuleLocality.lean` and `Fixtures/TypeInterface.lean` as
statements transcribed from its case, so no fixture writes a view's calls or
types. It also fills the typed view's types from `valueTypes`, the owned
types of parameters, results and every value a statement evaluates, the
types `ValueType` holds of (`L3.valueType_iff`). The type equivalence in `ViewOf`
then holds of an unbound result too.

### Calls and types at an instance (#1271)

[Run 49775462747](https://github.com/Ming-Research/Whitefoot/actions/runs/49775462747)
checked `proof/Fixtures/Views.lean` at `5848aec8f`. The module premises
passed, including the source format, binding, report selection and
verdict. The following comparisons failed in the Lean build.

- Changing just the supplied result of `imin(1_u8, 2_u8)` to the declared
  type `Hidden` puts it in the entry's value types with no request for it.
  The guard sought a direct request. The proof of `missingSource` in that
  revision rules out every `Needed` witness, including field descent and
  other reachable instances, and refutes the version of `ViewSources`
  requiring only `ModulesPass`. The proof uses only the three standard
  axioms. The shared input condition belongs to #1272.
  Since #1559 the typing reads withhold a result that names a program
  nominal absent from the operands and type arguments, so this supplier no
  longer puts `Hidden` in the record and the refutation is removed.
  #1043 removed the supplier itself, and the guards on it with it.
  When `main` supplies `Hidden` to `slots_new::<Hidden, 4>()`, there is a
  request at that site for the nominal inside the result.
- The written calls `g::<6>()` in `main` and `g::<n + 1>()` in `f::<5>`
  select the same key under CONST-1 and FN-2. Only the literal call
  recorded it. The same comparison failed for the callback inside
  `outer::<fn inner::<fn g::<n + 1>>>()` and the type of the unbound
  `slots_new::<Hidden, n + 1>()` result. `CArg.subst` evaluates a pair
  of literals. The former `Modules.substTy` only replaced parameters.
  The prefix substitution now reads the original tokens from right to
  left and uses `CArg.foldOp` on substituted operands.
- TYPE-6 condition 1 rejects a source declaration named `imin`. A
  prelude callable is outside that inventory. Adding `swap` to the
  operation names lost its call even though lookup selected the
  exchange. Giving the exchange and a source function `g` a prelude
  operation kind lost both calls. These are tests of the metadata
  allowed by the model. The record projection now uses the same
  scoped resolution as typing and consults the kind only for a
  prelude call other than the exchange.

#### One implementation file in two modules

In `proof/Fixtures/ViewShared.lean`, `Shared.source` puts the implementation
file `library/x/g.wf` in a bundle [PROG-2]. The bundle's `main` calls
`std::x::g`. This selects the library module [MOD-10], which reads that
same file [MOD-2]. Each module declares its own private `Hidden` [MOD-3].
The body of `g` evaluates `slots_new::<Hidden, 4>()`.

[Run 49788430421](https://github.com/Ming-Research/Whitefoot/actions/runs/49788430421/job/153389477320)
at `74041f3c1` checked the Lean examples for `ModulesPass`, `Entry`,
`Reachable` and the library instance's `TypeRoot`. The bundle's record
contained the bundle type. The only two errors were the guards at
lines 477 and 478. The library's record lacked its own `Slots<Hidden, 4>`
and contained the bundle's instead. The build exited 1. This run used
the statement before the external-result premise of #1272.

At that revision `Program.typed` in `Whitefoot/Chapter6.lean` used the
first module containing the file as the scope of `typedDecl`. The instance
readers `callsOf` and `typesOf` in `Whitefoot/Modules/Composition.lean`
selected a definition by module and read the single set of fields in the file.
The last conjunct of `ViewOf` fixes the key of this reachable instance
to `encoding.pack key`, so a different encoder cannot supply the missing
record.

[Run 49792904344](https://github.com/Ming-Research/Whitefoot/actions/runs/49792904344/job/153404800109)
at `ef2fd6965` checked two further bodies in `Fixtures/Views.lean`.

- Both scopes separately gave the expected template and written type
  for `helper::<Hidden>()`. The library call record kept its own
  `helper` and the site 50–68 but carried the bundle's `Hidden`.
  The written type comparison failed too. The proof of the library
  module verdict left an open goal containing `resolveFnsAt`, so this
  run alone establishes no `ModulesPass` for the call example.
- Each scope separately gave its local owner to `Hidden(x: 1_u8)` and
  `v.x`. Both uses passed access checking with that owner. The typed
  library record supplied the bundle owner at both sites, 56–71 and
  82–85. MOD-5 reported that the row did not list `pkg` at each.
  The source format and bound unit checks passed. The record failed
  access checking before an entry verdict.

The model now stores `DeclTyping` by module on the written declaration.
The instance readers select by the definition's module, and the heap,
access and prefix checks select by the module under judgment. The record
retains the written uses and their spans. Erasure drops the per-module
results as a whole. The arithmetic, operation metadata and shared-file
examples are in `Fixtures/ViewArguments.lean`, `Fixtures/ViewMetadata.lean`
and `Fixtures/ViewShared.lean` respectively. The original combined
`Fixtures.Views` took 247 s in run 49788430421 and 309 s in run
49792904344. The respective build stages exited 1 after 396.88 s and
459.06 s against a 290 s budget. These times include failed comparisons.

[Run 49802432236](https://github.com/Ming-Research/Whitefoot/actions/runs/49802432236/job/153437899442)
at `38187372c` compiled the general projection lemmas in
`Whitefoot.TypeProof.Views` (5.1 s) and all four fixtures. The shared
type comparisons now pass in both modules. Both modules also have the
expected call and written type, and their own field owners. The private
field of another module still gives MOD-5. This revision proves
`ModulesPass` in Lean for all three shared-file programs, both metadata
variants and the arithmetic program. It still predates the extra
external-result condition. The build exited 1 on a separate fixture,
`ClosureCounterexamples.layoutWith`, which still supplied the two heap
inputs directly on the declaration. They belong to the defining root
module. The four heap assertions are unchanged.

That run rebuilt 488 of 572 modules on an AMD EPYC 9V74. The build took
811.43 s against 205 s and the executable judgments took 46.16 s against
45 s, with exit 0 for the latter. The scalar case took 9.5 s, arithmetic
109 s, metadata 168 s and the shared programs 250 s. These are module
times, which overlap. Each positive example had reduced the full typed
module judgments by `cbv` to construct a proof of an empty report list.
The expansion equations use well-founded recursion, so ordinary kernel
reduction alone did not discharge these goals. The maintained checks
evaluate the reports with `#guard` and prove `clean_iff` for the same
programs. Given the source format and bound unit, checked in Lean for
each input, the guard succeeds exactly when some content-based selector
gives `ModulesPass`. This keeps every chapter 5 and 6 judgment in the
regression. The positive verdicts themselves are now executable checks.
The unconditional proofs remain at `38187372c`. The scalar counterexample
still proves the whole premise, and the arithmetic requests now share
one reduction of the written edges.

[Run 49806334960](https://github.com/Ming-Research/Whitefoot/actions/runs/49806334960/job/153451317818)
at `f0bf221a4` passed, including the heap fixture (4.8 s). The scalar,
arithmetic, metadata and shared-file fixtures took 11, 17, 10 and 44 s
respectively. The AMD EPYC 7763 runner had no source record for the
restored build. The wide build took 867.38 s against 235 s, including
118 s for `SyntaxProof.Select` and 106 s for `FirstCaseWalk`. The
executable judgments took 64.45 s against 45 s. The runs used different
processors and cache inputs. They show the change in the cost of the
individual fixtures but do not isolate a change in overall build time.

#### A prelude function supplied as an argument

`PreludeActual` in `Fixtures/ViewShared.lean` uses the same two modules.
At the revisions of the two runs below, the bundle passed `fn frozen_new`
to `std::x::g`. The function `g` took one callback and returned unit
without calling it. Only the library declared interface `I`, with one
member. The probe varied the signature that the model let the supplier
associate with the callable name.
PRE-1 defines the actual records in the appendix. Neither a missing
record nor a reference to a program's private interface is a PRE-1
declaration.

[Run 49816636399](https://github.com/Ming-Research/Whitefoot/actions/runs/49816636399/job/153487579646)
at `ab7cf5d7f` built `ViewResolution`, `ViewSlots` and `Views`. The shared
fixture took 52 s. With an ordinary empty generic list, the module
checks and the receiver's `fullList` both succeeded. With an introduction
of `I`, the module checks and the caller's `fullList` succeeded. The
receiver found one function position and its completeness guard failed.
With no signature, the guard that requires either rejection or
completeness failed too. The proof of `Defined` failed separately at
line 351, so this run did not establish the contradiction for every
encoder. It predates #1272's external-result premise.

The two lookups differed in that model. In `Generics.lean`,
`functionParams` used an empty list for a missing signature, whereas `functionHeader`
in `TypeProof/Expansion.lean` returned `none`. When a signature existed,
both used `expandParams` in the module reading the argument. Its group
lookup could give the same callback different arities across modules.
The first discrepancy affected `ApplicationChecks` at the written use.
The second arose when transferring completeness to the receiving
scope in `ViewOf`, without reading any operation or prelude result.

[Run 49821179861](https://github.com/Ming-Research/Whitefoot/actions/runs/49821179861/job/153503734056)
at `59a107f8a` checked both counterexamples in Lean. Lines 328–372
establish `ModulesPass`, `Entry`, `Reachable` and `Defined` in each case.
The second conjunct of `ViewOf` requires `fullList` in the definition's
scope. Its value is false for both inputs, independently of the encoder.
Lines 377–413 also prove `¬ ExpandedArguments` for the statement at
this revision. The missing-signature input satisfies `ArgumentsPass`
and the written function token gives an `ArgumentUse`, yet the caller's
`fullArgument` is false. This contradicts the implication in
`ApplicationChecks` even without any entry or view.

The only errors were the guards at lines 420 and 425. The empty-header
control and the comparisons of both scopes' headers succeeded.
`Fixtures.ViewShared` took 162 s with both concrete module proofs.
`Whitefoot.TypeProof.Views` took 11 s, including `prelude_header`
for signatures without group introductions and `full_list_in` for
scopes agreeing on prelude headers. The wide build rebuilt 460 of
576 modules on an AMD EPYC 9V74 and exited 1 after 604.36 s against
205 s. The executable judgments exited 0 after 46.09 s against 45 s.

There are two separate obligations for the proof. Every callable name
needs a signature, and that signature must give the same sequence of
kinds in both scopes. In #766 at `6f5387924`, `Prelude.moduleNames` and
`Prelude.signature` read the same `Prelude.functions` in
`Whitefoot/Prelude/Records.lean`. The fixed record for `frozen_new`
has one type parameter. In #1283 at `3b3759c81`, `UseChecks.call`
and `UseChecks.argument` in `TypeProof/Dependencies.lean` require
`UseBindings` and `FunctionHeaders` to establish completeness. These
changes were absent from the tested revision. So was #1272's
`ExternalResults`, which at `0716c3169` checks operation results,
prelude results at calls and integer receivers. This run establishes
no counterexample to those revised statements.

Both counterexamples concern those revisions only. PRE-1's records are
now the model's own fixed table, so no input can leave a callable without
a signature or give it an introduction of a program's interface, and the
two refutations are removed with their inputs. `PreludeActual` keeps the
part that is still a question about programs. `fn frozen_new::<u8>` is
accepted with a complete list in both modules, and the bare
`fn frozen_new` is refused by FN-3 condition 6.

#### The proof of the view

`viewOf_of` in `TypeProof/ViewSources.lean` proves the nine conjuncts of
`ViewOf` for one program, with the encoder `L3.encoding`, from two
premises about that program: `ModulesPass` and `UnitApplications`, the application checks of the unit's own
declarations. No statement about other programs enters.

- Induction along the calls from an entry gives each reachable instance
  closed arguments that fit both of its declarations. An entry has no
  parameter at either (`entry_header`), also where no definition exists.
  The boundary's kinds agree with the definition's by MOD-15.
- The types that signatures, constants and requests supply are complete
  by the same application checks, read at the receiving declaration.
- The type of each value is traced to requests by the value induction of
  `RootValuesConcrete`. `ValueSources.lean` states it for one program and
  for any property that the supplied types have and field selection and
  projection keep. `RootValues.lean` instantiates it with concreteness,
  `ViewSources.lean` with the requests alone.
- A written call has an expansion exactly where its record has a list.
  The function arguments in the record come from a memo keyed by binding
  entries, and `ExpansionMemo.resolves` keeps, for each entry in it, the
  argument that entry stands for. TYPE-6 makes the binding of a name
  unique, so a memo hit gives the argument of the occurrence that asks.

`viewOf_accepted` proves `UnitApplications` from the modules' reports by
`expandedArguments`, which holds since TYPE-5's condition 8 rejects
`Run::v()`, a construction that names no header
([above](#kinds-and-scope-of-the-arguments-1415)). `viewSources` proves
`ViewSources` with it. `ScopeTypeSources`, `ModuleVerdictSources` and the
const statements are no premises of it. `Fixtures/ViewSources.lean` proves
both premises for a program whose `main` calls `g::<u8>()` and derives its
`ViewOf` with no hypothesis left.

### Typing under a change of entries (#1268)

A source bundle starts at `main` (PROG-3). It has no graph whose entries
could be replaced (MOD-9). In `proof/Fixtures/TypeInterface.lean`,
`rootStdBundle` selects standard library modules from a graph at the empty
directory. At `3da1a0b65`, that directory was also the bundle's `ownRoot`,
and `withEntries` replaced the standard library's entries there.
The original bound unit contained the bundle and both library
modules. Replacing the entries with one naming an unregistered module
lost that result ([run 49670588846](https://github.com/Ming-Research/Whitefoot/actions/runs/49670588846),
the second guard at line 1034). Both `GraphForms` premises hold for every
bundle.

`Modules.withEntries` now leaves a bundle unchanged. The probe expects
the [distinct bundle root](#instance-finiteness-1061) and the same two
library modules. `entryChecks` passes the bundle to the visit schedule with the standard
library's entries intact. For a module program it still clears the own
graph's entries for the schedule and restores the original program in
each demand's scope.

For a module program, successful formation on both sides gives a clear
entry check at the root. The walk and row checks agree independently
of the entry list, so formation also agrees when starting at the
standard library. At a fixed inventory the statement walk changes the
program held in its context and preserves the locals, pending initializers,
reports and uses. The proof uses these facts to compare the inventories
and the records produced by typing. The bound unit of a module program
reads its module paths from graph rows and its file lists from the host,
so filling the typed records leaves that unit unchanged.

### Module verdicts and source records (#1269)

The [original guards](https://github.com/Ming-Research/Whitefoot/blob/4e0818cff46571079d347ac5eda4e80be1468ca4/proof/Fixtures/ModuleVerdictProbes.lean)
passed [proof on 4e0818cff](https://github.com/Ming-Research/Whitefoot/actions/runs/49678033812/job/153019554652).
The [trial guards](https://github.com/Ming-Research/Whitefoot/blob/527d61d2353ace8217d7d07a21307d54e605fdf3/proof/Fixtures/ModuleVerdictProbes.lean)
passed [proof on 527d61d23](https://github.com/Ming-Research/Whitefoot/actions/runs/49678038301/job/153019569895).
Both include #1050. Main through c06851e5f changed no further Lean file.
The commits keep the experiments, including guards for known defects.

`judgedClean` requires the typed unit to form, the concatenated tagged
reports of chapters 5 and 6 over **all** its modules to be empty and
`unitVerdicts` to return none with the fixture selector. On empty reports
both passes in `Modules/Composition.lean` return none for *every*
`SelectsByContent` selector by its last clause. This tests the module
premise. It makes no claim about checking an entry or parsing these records.

| Record | Original model | Trial |
| --- | --- | --- |
| `touching false`, a field naming `Tally` and a call to `touch` in the same std module, neither listed as a use | Clean. The source inventory's `Holder` field names `Tally`, absent there but present after typing. This contradicts `Applied`. | Both inventories have it. |
| `touching true`, the paths listed | Clean, both have it. | Same. |
| `fieldOnly`, no such call or listed use | Clean, both omit the module, the field still names its type. | Same. |
| `missingIn false`, field `pkg::nothere::Gone` | Clean, no group, lookup gives `.qualified` at root and token zero, contradicting `ArgumentNamesResolved`. Listing the use gives MOD-5. | Same. |
| `binding B : pkg::Shape {}`, use listed, `Shape` a struct | Clean without a `BindingTarget`. The unqualified form reports FN-3. | The qualified form reports resolution FN-3 condition 1. An interface works in both runs. |
| `extraProgram`, a number followed by a stray constructor token | Clean. CONST-2 reads the number, `initializerCalls` sees the tail, `resolveCallee` returns none, contradicting `InitializersResolved`. | Same. |

The difference can also go the other way. In
[the #1270 control](https://github.com/Ming-Research/Whitefoot/actions/runs/49673822574)
a prefilled call alone selects `std::snapshot`. Typing replaces the call
list and loses the module with a TYPE-9 error. Neither inclusion holds for
arbitrary records. Equal module lists alone would still allow `fieldOnly`.

The trial changed four model files (51 insertions, 30 deletions). It took
written callees as bundle paths, erased the derived view fields and
typing's non-path uses at the three chapter 6 judgments, and distinguished
an absent qualified path from a resolved declaration of the wrong class.
The existing chapter 6 transcriptions with programs gave back their records
after erasure, the same bound unit and the same chapter 6 reports. The
trial fixes call-only selection in `eqBound` but misses field-only paths.
With #1262 the written field alone selects `std::collections::vector`.
The guards in `VerdictInputs.lean` now check the exact unit order before
and after typing for `touching false` and `fieldOnly`. Both source inventories
contain `Tally` and both module verdicts stay clean. Neither record lists
the path uses MOD-5 needs. The model still reads prefilled calls, so
selection of all call targets does not imply preservation of an arbitrary
prefilled record.

The chosen boundary records which inputs represent source. Erasing
typing output fixes the input, qualified occurrences have the corresponding
path uses for MOD-5 and token lists represent complete syntax. These are
obligations for the projection to L13's one record view. They say nothing
about lookup success. A binding's required class still needs checking under
TYPE-6 and FN-3 even with a complete path list. Check the constructor role
of a const construction too. `ApplicationChecks.complete` already takes
`ArgumentsPass` to obtain `BindingApplication` and `InitializerChecks`. Using those clauses
to obtain it would be circular.

For report transfer it suffices to prove that source modules survive,
then recover the source by erasure. Keep MOD-5's typed uses. Prove the stage
range of `moduleStaged` before joining the two filtered lists. An empty
`argumentReports` has an empty final `constResolution` list, so the earlier
filter removes nothing. This gives empty typing reports. The empty TYPE-9
search gives no rejection at every question, the input #1270 needs before
piece 6 decides placement. For successful fields use #1267's
`NoReferenceStored` with the written expansion and subterm clauses of
piece 2 and the inventory and lookup statements of piece 10.

One independent defect of piece 2 appeared in both runs. For `Cap`
with no type parameters and one const parameter in `Inventory.of`,
`instantiationFaults` accepted both argument lists empty and
`namedRow id []` is none. The fifth conjunct of `ExpandedArguments`
requires `RuntimeForm id` in exactly that case. A separate written FN-2
check cannot prove this implication over arbitrary inventories. See
“Instance and substitution laws (#1282)” for the correction.

Size estimates in Lean lines, inferred from the model and the trial,
are 500–1,000 for the shared changes, controls, entries and join,
800–1,500 for report transfer, 500–1,000 for names and initializers and
800–1,500 for fields. The 2,600–5,000 total supersedes the earlier estimate
for part 4. Within transfer, erasure looks like 250–600 lines. A direct
congruence proof would follow the readers in `Names`, `Declarations`,
`Typing`, `Generics` and `Chapter6` (4,478 model lines), perhaps
1,500–3,000 lines just for congruence. For comparison, #1268 at eefb2e64a
uses 641 lines of `EntryCongruence` for a change that keeps declarations
identical. Erasure adds a pass over the records but avoids maintaining a
congruence lemma for each typing operation.

**The four items.** `TypeProof/ModuleVerdicts.lean` joins the
`InventorySources`, `ModuleReportSources`, `ModuleResolutionSources`
and `ModuleFieldSources` statements in `moduleVerdictSources_of_parts`.
Part 4b proved `ModuleReportSources` by transferring the verdicts of
any checked program to its erased records, then recovering the original
program from the typed records by `SourceFormat.unfilled`. Since #1063
the proof goes through each module's restricted input
([Restricted module checks](#restricted-module-checks-1555)). Parts 4c and
4d and the unconditional `ModuleVerdictSources` stay open. The syntax
projection must separately establish `L3.SourceFormat`.

For arbitrary records, `check_accept_walks_end` extracts `RawModulesPass`
and completion of each named entry walk from acceptance, the second
direction of `AcceptedClosureEnds`. `ModulesPass.mk` combines the raw
facts with the projection's format evidence for source typing. The
forward direction reads the bound unit through `ModulesPass.raw`.

`TypeProof/Domains.lean` requires erasure to preserve source records.
Each qualified occurrence needs a path use in its own file and domain.
Aliases retain their paths in their headers. The GRAM-2 and GRAM-3
checks distinguish a type from an argument and check each separately
stored argument before flattening. Bare arguments and members attach to
a type name (GRAM-5). A literal suffix in an atom or match arm must fit
FORM-5, which permits a single generic name on an identity literal.
A const initializer consumes one complete value, counting list elements
and construction fields and checking numeric token shapes.
CONST-1 takes both terms as single names or numbers and the operator
and mode from GRAM-5's `infix_op`. CONST-2 takes a single IDENT for
a name. GRAM-4 gives a destructuring target no argument list.
These checks need neither a successful lookup nor an inferred type.

GRAM-2 gives generic lists to functions, structs, enums and interfaces.
`genericParam` checks the name and fields of each `gparam` form. A
type bound can be any TYPEID or a `capability_bound`. A group introduction
must carry its interface path. FN-3 judges the bound and group binders.
In `Fixtures/VerdictInputs.lean`, `boxedBinding` puts a parameter `T`
on the record for a binding of `I<T>`. Expansion of `Box<B>` then
carries that parameter into a field of the nongeneric `Holder`. The
source condition excludes the binding header itself. The concrete
binding of `I<u8>` supplies `Box<u8>` in the same field.

The join in 4a specializes the three statements to the same source,
inventory and verdict. Part 4b supplies module and per-declaration reports,
including empty binding-cycle and argument lists. Part 4c uses those
reports to supply both name facts. With the inventory check this gives
`ArgumentsPass`, which 4d can then use. Its `Applied` and `Scoped` facts
give the field clauses of `WellFormed` as well. Piece 10 supplies
distinctness, the program inventory and MOD-15. Empty original module
reports give `PassesFN6`. The same program witnesses `Regular`.

For an existing entry definition, the bundle invocation already reads
`definitionOf`. A graph entry belongs to the source unit by formation
(see `graphEntryModule` in `TypeProof/Calls.lean`). MOD-15 compares the
interface to the first matching definition and reports every later one.
Thus the definition found in `implRecords` is that first one. Normalization
maps the generic list, preserving emptiness. A missing definition still
belongs to the composition check.

Main at b8ab24985 includes #1278's restriction of independent prelude
candidates in `moduleCandidates` for single names. It leaves the qualified
branch of `lookup` unchanged. Preserve its success case when repairing
the class failure. `TypeProof/PartTypes.lean`'s `target_source` unfolds
that branch and `Fixtures/Chapter6.lean`'s `groupFieldScope` checks the
separate single-name case.

**Prelude inputs and accessible classes.** Three further proof runs
checked `proof/Fixtures/VerdictInputs.lean` on main through 0013daea5.
The [unchanged model](https://github.com/Ming-Research/Whitefoot/actions/runs/49683744344/job/153039591813)
at 1a79dfd13, [the first qualified lookup repair](https://github.com/Ming-Research/Whitefoot/actions/runs/49683739269/job/153039576390)
at 0c0db2ad6 and [the revised repair](https://github.com/Ming-Research/Whitefoot/actions/runs/49683736308/job/153039564772)
at 15264157e all passed their respective guards. The commits retain the
experiments. Each clean case checks the whole typed unit's tagged reports
before choice and the actual module verdict. These are record-level tests.

| Input | Unchanged | First repair | Revised repair |
| --- | --- | --- | --- |
| `Ghost` advertised as a prelude type, used in a field | Clean, the elaborated field names a missing row | Same | TYPE-5 at the field, no such nominal in its elaboration |
| `Box` given the extra class interface, used as a binding target | Clean, no `BindingTarget` | Same | FN-3 at the binding |
| Private struct in a dependency's interface used as a binding target | MOD-5 | MOD-5 and FN-3 | MOD-5 alone |
| Same struct, public | Clean, no `BindingTarget` | FN-3 | FN-3 condition 1 with nominal type as available class |
| Qualified function argument naming only a const | MOD-5 | MOD-5 and FN-3 | MOD-5 alone at the use |

The ordinary `Bool` field names its actual inventory row. Ordinary `Box`
as a binding target fails FN-3. A public interface in the same dependency
resolves with its declaring scope and a qualified function argument naming
a function passes. Choosing just one rejection would hide the duplicates.

PRE-1 in `spec/next/kernel-appendix.md` fixes the nominal declarations.
The first two counterexamples vary the toolchain tables independently of
source syntax. In `Names.prelClasses` the revised trial admits a nominal
only for a name in `Prelude.decls` or the special `Run` spelling that
`namedTy` handles separately. Extra classes are limited to constructors
and built-in bounds, including when attached to an existing target.
This also settles the extra-class issue of #1307's item 4 at the
shared reader. Keep its separate inventory-conflict control. No new
toolchain assumption or list of prelude names is needed for these cases.

Use the same domain selection for occurrence coverage and qualified
failure classification. Restrict lexical domains by the use classes of
the admitted declaration classes. Nominal and constructor uses select
`.typeName`. `resolvePath` alone does not check a foreign declaration's
public mark. Use `mod5Path` before listing any available classes and
leave a forbidden std prefix to MOD-10. The trial keeps the original
singleton success and suppresses a role error when no accessible
selected-domain target remains. On failure, check the exact classes and
all reports at the use before the selector runs.

### Restricted module checks (#1555)

Piece 15 has ten parts. This part shares the computation and states
the obligations in `TypeProof/Interfaces.lean`. Six parts supply the
proofs below, two more prove the module tables' source facts and
typing's declaration reports and CONST-2, and the last (#1063) switched
the judgments and discharged the premises. `chapter6Judgments` in
`ExpansionLimit.lean` is these checks at the three stages and FN-12's
limit on expansion, a judgment of its own on the same input
([the limit](../generic-expansion/LIMIT.md)), so `ModuleReportSources` and `Chapter6ReadsOnlyInterfaces` concern them.
`TypeProof/ModuleInputCompose.lean` proves both. `moduleStaged` stays as
the whole program's reports, which `OriginalReports` states.

`ModuleInputs.lean` takes the first lookup for each file in
`recordsOf` order, erases the result fields of those hits and keeps
the original host and graph data with the main entry list cleared.
Missing keys remain absent. Each requested interface retains its
module identity even on a miss. The comparison view for MOD-8 can
contain every registered library module. A bundle computes its actual
requests with `bundleSeeds` and `stdClose` on its own records before
looking up any library interface. A direct library query starts at the
queried module. The graph still determines direct naming permissions.
Both inventories collect each module identity once, preserve record
order within it and recognize host types using the standard library
root. The restricted inventory takes structs and enums from all local
records and from foreign interfaces, including the fields of published
types. Its records need not form a new bound unit.

Three conclusions have different domains.

- For arbitrary records, `ModuleInput.readsOnly_of` needs just
  `ModuleInputDetermined`, which #1556 proves, so `moduleInputReadsOnly`
  holds with no success condition on a graph, supplier or program.
- For two formed graphs, `entryJudgmentsIndependent` gives exact equality
  of the three typed judgments. Erasing after a first lookup agrees with
  looking up the erased record. Clearing entries twice removes the
  change even before imposing formation.
- For source records, `ModuleInput.checked` extracts from `ModulesPass`,
  a content-based selection, successful binding and a passing unit
  verdict, the selected modules, chapter 5 checks and empty components
  of each module's checks. `moduleReportSources_of` then recovers `OriginalReports` by
  joining the original components and applying `L3.details`. It needs
  the following statements, all proved, in addition to the merged lemmas.

| Work | Statement | Inputs and use |
| --- | --- | --- |
| #1556 | `ModuleLookupSources` | Proved by `moduleLookupSources` (below). Gives ordered declarations, interface-first lookup, misses, scope and inventory correspondence, and that a covered lookup reaches only the target and its requests. |
| #1557 | `ModuleExpansionSources` | Proved by `moduleExpansionSources` (below). Uses lookups and local FN-3 checks. Gives integer constants, field elaboration, binding and member expansion, memo and cycle reports before building the inventory. |
| #1558 | `ModuleTableSources` | Uses lookup and expansion. Gives `InventoryAgreement`, ordinary and placement table lookups and ordered layout reports with #1064's decision. |
| #1557 | `ModuleEnvironmentSources` | Proved by `moduleEnvironmentSources` (below). Uses lookup and `InventoryAgreement`. CONST-2 needs the rows of actual interface items and their arguments, array elements and substituted fields, those of the module's own interface included. Both programs read the environments at the same depth. |
| #1559 | `ModuleOperationSources` | Proved by `moduleOperationSources` with no premise (below). At type arguments and operand types known to both inputs, the two inventories give the same row type, whose program nominals are among those types (#1043). |
| #1560 | `ModuleTypingSources` | Proved by `moduleTypingSources` (`TypeProof/InputDeclCompose.lean`), which `moduleTypingSources_of` composes from `ModuleDeclarationReports` (below). Proves the signatures of retained functions and each declaration's typing state, locals and bounds from the preceding results. |
| #1063 | `ModuleDeclarationReports` | The premises of `ModuleTypingSources`. Each declaration's argument and const slot reports, TYPE-9 questions and placement verdict, and CONST-2. Proved by `moduleDeclarationReports` (`TypeProof/InputDeclCompose.lean`), which `moduleDeclarationReports_of` composes from the three statements below. |
| #1660 | `ModuleArgumentReports` | Proved by `moduleArgumentReports` (below). The same premises. Each declaration's `argumentReports` agree for every typed list. |
| #1661 | `ModuleConstantReports` | Proved by `moduleConstantReports` (below). The same premises. Each declaration's const slot reports agree, and CONST-2 passing carries to the original program. |
| #1662 | `ModulePlacementReports` | Proved by `modulePlacementReports` (below). The same premises. Each declaration's `type9Questions` at its final context agree, and placement passing carries to the original program. |
| #1561 | `ModuleRecursionSources` | Proved by `moduleRecursionSources` (below). Uses lookup, #1557's readers at kept scopes and #1060's written graph to show the two ordered FN-6 report lists equal, with sites, payloads and rendered arguments. |

The full specialization still takes the original inventory. FN-6 reads
the written graph of the module alone (#1060), so neither specialization
selects supplying modules. `fullInventory` and `fullStages` check its
enumeration and concatenation by definitional equality. `Fixtures/ModuleLocality.lean`
checks first hits, missing and reordered records, entry replacement,
transitive field types, bundle requests and a direct library layout
cycle with and without selection. Of the four failing guards from
[#1063's proof run](https://github.com/Ming-Research/Whitefoot/actions/runs/50569158728/job/156036806206),
the invalid operation supplier's is pair 4 of that fixture and passes
since #1559. The misplaced FN-6 site and the long layout cycle, pairs 5
and 3, pass since #1060 and #1064. Pair 6, a library module the bundle
does not select, passes since [the switch](#switching-the-judgments).

#### The module input view and its lookups (#1556)

`TypeProof/ModuleInputView.lean` proves `ModuleInputDetermined` with no
premise. The own view of `withEntries p []` is the comparison view with
the own graph's entries cleared and its records erased, the closure
scope reads only graph data and row counts, and every request lies in
the closure scope, whose interface hits the comparison view holds.

`TypeProof/ModuleLookups.lean` proves `ModuleLookupSources`. It uses
only `SourceFormat` and the formation of the source program's unit that
`m ∈ p.unitModules` implies; the chapter 5 checks in `LocalChecks` are
not needed. The route has four parts.

- The restricted program stores only first hits of the source program,
  so each own record and each request's interface reads as the source
  stores it, and an unlisted record reads as empty.
- `TypeProof/ReadCongruence.lean` states once what name resolution
  reads: graph data, the record, the records its module sees, and the
  interface declarations of each other module an alias or a qualified
  prefix names and may name. `EntryChange` instantiates it with every
  record agreeing.
- A module program requests every other module of the closure scope.
  The walk stays in any list closed under dependencies, and its fuel
  suffices because the closed list of the unit's registered modules is
  no longer than the graphs' rows, so the closure scope holds the
  dependencies of each of its modules. A dependency back on the module
  itself reads its own interface, which `SourceFormat.interfaces` makes
  agree.
- A bundle requests the library modules its records select. An alias or
  a written path of its records names a seed, and the dependencies of a
  selected module are selected. A qualified use whose role admits no
  class of a module domain is a qualified miss in every program, so its
  coverage, which is vacuous, needs no written path.

`Lookups.reached`, which #1560 reads, states that a covered lookup in a
retained scope finds a declaration of the target or of a request, the
modules whose nominals the restricted inventory holds. It follows from the
requests, not from the records: `ModId.interfaceFile` gives the modules of
two packages one interface record when one package's directory is the
other's module directory. The found module is the scope's module or one it
may name (`WrittenCycles.lookup_decl`), a dependency of a request is the
target or a request, and in the bundle's own records `path_selected` and
`name_selected` place the found module in the bound unit.

The fixtures compare lookups in the restricted and source programs for a
direct and a transitive dependency, a missing interface, an alias, a
bound package and an interface-first function, each against a
restricted program without the interface it reads, and a bundle that
selects no library module. The other statements #1063 needs are in the
table above.

#### Expansions and CONST-2's environments (#1557)

`TypeProof/ExpansionRuns.lean` proves `ModuleExpansionSources` and
`TypeProof/ModuleEnvironments.lean` proves `ModuleEnvironmentSources`.
Each program bounded these readers by its own size, and the restricted
input is smaller, so a run could not be compared step by step with the
original. The model and the statements were corrected where a result
depended on the bound, and the runs were then compared at a common fuel.

- The named const fuel was the declaration count. A file that belongs to
  a bundle and to a library module gives more distinct (module, file,
  declaration) keys than declarations. `sharedConstChain` in
  `Fixtures/Chapter6Testing.lean` takes eight steps over five
  declarations; it had no value at the old fuel (the guard alone failed
  on the base, [run 50632708279](https://github.com/Ming-Research/Whitefoot/actions/runs/50632708279))
  and has one at `FullArguments.bound + 1`, the bound binding expansion
  already used. `declCount` is gone.
- `bindingConst` followed a const position through bindings keyed by
  binding and position, so a binding cycle could return to a binding at
  another position and still reach a value after more steps than the
  bound: its result depended on the fuel. `bindingConstFrom` records the
  bindings on the chain and gives none on a repeat. The guard `bindingPair`
  alone failed on the base ([run 50642345810](https://github.com/Ming-Research/Whitefoot/actions/runs/50642345810))
  and passes, and its acyclic twin gives the same value at both fuels.
  An accepted program never repeats a binding: FN-3 condition 7 refuses a
  cycle within a module, and the module graph is acyclic across modules.
- `interfaceConstEnv` ran to the record count + 1, which differs between
  the two programs. It now runs to `interfaceDepth`, the graphs' rows + 1,
  which both share. Under MOD-1 each step into another module goes to an
  earlier row, so rows + 1 suffices; only a graph MOD-1 rejects can get
  another CONST-2 report, and the conformance runs keep every verdict.
- `bindingReads` compared bindings at the declaration count, which no
  reader uses. It now compares them at the readers' `bound` and
  `bound + 1`.
- `Lookups` gains `targets`, that a covered lookup from a retained
  declaration finds a retained declaration with the same source, and
  `paths`, that a group introduction's `resolvePath` agrees and finds a
  retained interface. #1556 merged without them, so this item proves
  both in `moduleLookupSources`.
- `InventoryAgreement.items` and `ModuleTables.Sources.items` also cover
  the module's own interface consts. `Lookups.reached` lets an
  interface's const chain read the checked module's consts, and only the
  acyclic graph, `Modules.AcceptedGraphAcyclic` (L13, proved by #1672),
  rules that out. `constItems_known`, which `moduleTableInputs` (#1619) uses, covers
  that case.

The expansion proof is in four files. `ExpansionSteps.lean` compares the
single lookups, group targets, scopes and const steps of a kept scope.
`ExpansionFuel.lean` shows that each reader gives the same result at any
fuel above its program's bound. `ExpansionReads.lean` compares the
readers that run over written token streams from every memo; a
member-qualified path's fallback lookup reads no module, by MOD-1's
module path form (`SourceFormat.modulePaths`). `ExpansionRuns.lean`
compares the mutual `bindingArgsAt` block, whose stacks of entered
bindings are distinct binding keys of each program. The environment
proof evaluates at types both inventories read alike, compares a kept
const's value, type and IDENT lookups, and inducts on the depth over the
checked module and its requests.

`Fixtures/ModuleLocality.lean` compares the expansion results and the
environments in the input and the source program for an imported const
read at its type and at another type (a CONST-2 report), each with and
without a private const in the other module's implementation; a const
read through aliases across three modules, with a control that another
value at the chain's end gives another environment; two consts that name
each other; a binding cycle (an FN-3 condition 7 report); an aliased
group introduction applied twice; and a const position forwarded through
two of another module's bindings, with a control that another const at
the chain's end gives another read.

#### The operation results the typing rules read (#1559)

This section describes the model before #1043, which made typing read
the operation table and removed the supplier of results, `readResult` and
the guards on both ([Composition](#composition-1043)).

Chapter 6 judges a module for every supplier of operation results,
including one `externalAt` refuses. Pair 4 of `Fixtures/ModuleLocality.lean`
gives `imin` on two `u8` operands the result `data::Hidden`, a type private
to another module, and varies only whether that type is `nocopy`. At
`95647a635` ([run 50746489444](https://github.com/Ming-Research/Whitefoot/actions/runs/50746489444/job/156593380394))
the caller's reports differed between the two programs, the restricted
input's judgments differed from the whole program's, and the read kept
the five invented results its guards withhold, among them `Option<Hidden>`,
`[Hidden]` and a nested `Option`.

`L3Params.readResult`, which `callTy` and the infix branch of `exprTy`
read, now keeps a supplied result only when every `DeclId.program` it
names, at any depth through `Run` and type arguments, is named by the
written type arguments or the operand types: the list `operandTypes`
passes, so the read and #1320's operand check see the same operands.
Prelude and host nominals are not constrained, and a const argument name
in a supplied result is read only through the caller's own scope
(`constNameInt`). Prelude signatures need no such read: `preludeScope`
elaborates them over the default program, which declares no program type.
`externalAt` still compares the raw supplier with the row, so a wrong
supplier keeps failing the premise.

Every scalar row's Result type is a type argument, an operand type,
`Bool`, `u32`, or the prelude `Result` around one with `Overflow`,
`DivError` or `NarrowError`. `RootRows.rowType`, factored out of
`RootRows.operation`, gives a row's Result type every property `Fixed`
keeps, and `ModuleOperations.originFixed` shows that "names only the
program nominals of a list" is one. `moduleOperationSources` in
`TypeProof/ModuleOperations.lean` then proves `ModuleOperationSources`
with no premise, which `moduleReportSources` passes as
`operationSources` to `moduleReportSources_of`. The fixture adds two controls: a `Result`
around an operand's program type is kept, and the table itself as the
supplier gives `==` on two `data::Hidden` operands `Bool` unchanged.
The proof check at `23d94a3bc`
([run 50749011527](https://github.com/Ming-Research/Whitefoot/actions/runs/50749011527/job/156601377582))
passed every stage, pair 4's formerly failing guards included.

#### Typing in the restricted input (#1560)

The proof compares two runs of chapter 6's typing of one declaration:
in the scope and inventory of the restricted input, and in the original
program's. `TypeProof/InputTyping.lean` states what the two scopes must
agree on as one relation, `Reads`, over an arbitrary set `key` of
declaration identities, and proves that the two walks then give the same
state and locals (`typeDeclEq`). `TypeProof/InputInventory.lean` proves
the inventory reads equal at types whose nominals are in `key`. A type
naming only such identities is #1558's `ModuleTables.Known`, and the reads
at a type's head are `ModuleTables`' lemmas over `Head`.
`InputInventory.Agree` stays beside `ModuleTables.Agree`: the latter is
the hypothesis on raw declaration rows from which #1558 proves `Tables`,
while the former is what `Tables` gives the walk, the declarations of the
identities in `key`, their summary and placement tables, prelude and host
identities, and the known field types of a known type. No file reads
`ScopeTypeSources`, `Regular` or `InterfaceConstantsTyped`.

`InputCalls.retained_reads` proves every field of `Reads` for a
declaration the input retains, from `Checked` with its `SourceFormat`,
`Lookups`, `Expansions`, `Tables` and `Operations`. From it
`InputDeclState` proves the `signatures` of `ModuleInput.Typing` and, for
each declaration of the module, its final typing state, locals and
bounds. The rest of `declarationReads`, the `perDecl` transfer and
CONST-2 are the statement `ModuleDeclarationReports`
(`TypeProof/InputDeclReports.lean`), which `moduleDeclarationReports`
(`TypeProof/InputDeclCompose.lean`) proves from three statements (table
above) with `moduleDeclarationReports_of`;
`moduleTypingSources_of` derives `ModuleTypingSources` from it, the
`perDecl` transfer by `Lookups.own` and the per-declaration
implications.

`Fixtures/ModuleLocality.lean` types every declaration of the root module
in its input and in the source program and compares the typing reports,
argument and const slot reports, TYPE-9 questions and placement reports,
and the module's per-declaration and CONST-2 reports: a field of another
module's type that TYPE-9 refuses and one it places, a member call
through another module's binding, an imported function, const and alias
in a body and an initializer, and a qualified member call whose callee
names a binding, which TYPE-6 reports alike in both. The
[proof check at `1c832be22`](https://github.com/Ming-Research/Whitefoot/actions/runs/50752488414/job/156612367081)
builds these files with only Lean's three standard axioms and passes the
controls; with their expected values flipped,
[each of the five fails](https://github.com/Ming-Research/Whitefoot/actions/runs/50752489744/job/156612370156).

The audit of what typing reads, against the premises of
`ModuleTypingSources`. Each row is confirmed by the lemma named in it.

| Read | Premise or local fact |
| --- | --- |
| Lookup of a name written alone | `Lookups.names`: such a path is covered in every record. |
| Qualified callee, constructor and destructuring type | `Lookups.names` with `SourceRecord.paths` from `SourceFormat`. The nominal and constructor domains both read the module domain `typeName`; a lexical callee admitting functions reads `callable`, as `fnArgUse` does. |
| Written types, field types and call arguments | `Expansions.scopes` at the written site; `elabTy!` at the default site follows by `PartTypes.type_site`. |
| A group introduction's interface | `groupScope` reads `resolvePath`, which no premise compares. `InputGroups.group_agree` derives it from the lookup of the covered `groupUse`, which fixes the resolved interface or binding, and from `declSource` of the retained interface. |
| Inventory rows, declarations, fields, elements and summaries | `Tables`, at types whose nominals are in `key`. |
| `key` of a nominal another module declares | Its first clause, that the found module is the target or a request, is `Lookups.reached` (#1556) for a declaration. For a variant, `InputFound.variant_reached` follows #1556's `found_reached` with the variant's resolution: the scope's module may name the enum's module, and in a bundle's own records the bound unit holds it. The records alone cannot give the clause: `ModId.interfaceFile` gives two packages' modules one interface record when one package's directory is the other's module directory. The second clause needs the supplier's TYPE-6 uniqueness from `Checked.modules`, read on the supplier's own records in its own restricted input, which equal the original's by #1556's `view_read`. Only the target module's `Lookups` is a premise, so this equality is proved here. |
| A named constant of another module | `constantScope` reads `Modules.inventory`, which differs between the programs for a supplier. The supplier's TYPE-6 uniqueness selects its interface declaration. |
| Operation results | Only `Operations.origin`; `L3Params.readResult` is never unfolded. |
| Argument, slot and TYPE-9 reports | They rerun atoms, expressions and calls at the final context, whose locals the walk proves known. `ModuleDeclarationReports` states them. |

#### What the declaration reports read beyond the premises (#1645 research)

An audit of `argumentReports`, the const slot reports, `type9Questions`,
`placementReports` and CONST-2 against the premises of
`ModuleDeclarationReports`, on main at `2b6e6c664`, by reading the
definitions. It found reads that neither `Lookups` nor `Expansions` gives
equal; each closes as below, and none gives a counterexample to the
statement. No fixture was built: the first two rows are proofs on #1557's
branch, and the others follow from the source format.

| Read | How it closes |
| --- | --- |
| Expansion of a list other than a written call's or an initializer's (nested items under `constRoots` heads, entry and binding arguments, raw tokens, `initializerHead` at the declaration's site), and the per-item runs with a shared memo in `refineArguments`, `callTypeSites` and `rawExchanges` | #1557's branch at `6458c57b2`, whose `proof` check passed ([run 50794935812](https://github.com/Ming-Research/Whitefoot/actions/runs/50794935812)), proves `args_agree` (`TypeProof/ExpansionRuns.lean`) for every list whose tokens the record covers, each program at its own bound, and `runs` for the memo-level reads; `ty_onto` and `args_onto` give `elabTy` and `elabArgs`. A bound difference never shows: the bindings entered on a path are distinct keys of each program (`ExpansionMemo.Path`), so neither run reaches depth zero. |
| The lexical lookup of a member path `T::f` whose `T` is a type but no group | `member_onto` on the same branch: a member path's prefix ends in a TYPEID, which no registered module path holds (MOD-1's form, a new `SourceFormat` clause there), so the lookup reads only its record. |
| `rawArgRefinement`'s lexical lookup of a type-named qualified callee | The record covers the callee as a group use (`SourceRecord.paths`), so `Supply.paths` puts the prefix's module among the requests. `PathReads` names the module, not the domain, so `RecordReads.lookupEq` gives the lookup in every role. |
| A lowercase initializer callee | None exists: `initializerCalls` come from the `cvalue`'s constructions, which `SourceRecord.shape` holds to `typePath`. |
| `bindingReads` at `declCount` | No reader uses that fuel. Commit `7cbdd22ae` moved only the third clause to `FullArguments.bound`; #1557's branch moves the other two and removes `declCount`. |
| Known types of nested items and raw exchange operands | `expanded_known` and `written_known` use membership in `rawItems` only for token coverage (`raw_covered`); `items_known` takes any covered stream, so both extend to covered token lists. |

The shared known-types lemmas are in `TypeProof/InputScopes.lean` and
`TypeProof/InputExpand.lean`, for a retained declaration's original scope
and token lists whose `.name` tokens its record covers (`Covered`, which
#1557's `TokCov` gives by unfolding `tokensCovered`):
`covered_items_known` (item elaboration from any known memo, also the
`elabArgs` reads), `covered_written_known` (`elabTy`),
`covered_item_keeps` and `covered_args_keeps` (`expandItemAt` and
`expandArgsAt` at every depth from every known memo, as `Keeps`) and
`covered_expanded_known` (`expandArgs`). `written_known`,
`expanded_known` and `raw_covered` are derived from them unchanged. The
reads that continue from an earlier memo (`callTypeSites`,
`refineArguments`, `resolveFns` and `resolveFnsAt`) chain
`covered_args_keeps` with `keeps_bind` and `keeps_mapM`, and take
resolution's known types from `expand_ok`'s `RFOK`.

Estimated size of the proof with #1557's lemmas merged: argument reports
1,200 to 1,800 lines, const slots 300 to 600, TYPE-9 questions with the
placement implication 500 to 1,100, CONST-2 350 to 600, and the shared
known-types lemma 100 to 200 (estimates, from the audit's count of the
cases each reader has).

#### `ModuleArgumentReports` (#1660)

`moduleArgumentReports` is proved in `TypeProof/InputArgumentCompose.lean`
from `Checked`, `Lookups`, `Expansions`, `Tables` and `Operations`, with no
premise added and no counterexample found. `argumentReports` prepends ten
readers of one declaration to the typed list. Each reads the restricted
scope as `onto` of the original, a kept scope, and has its own equality:

| Reader | Lemma | What closes it |
| --- | --- | --- |
| `constResolution` | `constResolution_eq` | The declaration's own covered lookups. |
| `groupFaults` | `groupFaults_eq` | Each bound and group use is covered, so its lookup agrees (`single_lookup`, `Prem.lookup_eq`), and each group path resolves to the same interface (`groupInterface_eq`, from `Lookups.paths`). |
| `bindingFaults` | `bindingFaults_onto` | `args_agree` and the interface's parameters (`found_params`). |
| `applicationFaults`, `applicationBoundFaults` | `applicationFaults_onto`, `applicationBoundFaults_onto` | Every name of a root is covered (`roots_cov`, from #1661's `constRoots_ok`), a nominal's header and parameters agree at a key identity (`named_agree`), and bounds are judged at known types (`covered_expanded_known`). |
| `entryArgumentFaults` | `entryArgumentFaults_onto` | `fnArgTarget_onto` and #1661's `functionParams_eq`. |
| `entryFaults`, `rawArgsOf` | `entryFaults_onto`, `rawArgsOf_onto` | FN-4 finds the supplied function by module and name in the inventory. Every function reference an expansion resolves names a function of a retained record (`fns_carried`, an instance of the induction `carried_ok` in `InputExpand.lean`), so both programs find the same one (`find_fn_eq`). |
| `initializerArgumentFaults` | `initializerArgumentFaults_onto` | The constructor is covered as a type name and its header agrees. |
| `writtenType8Faults` | `writtenType8Faults_onto` | `ty_onto`, and `type8Faults` agrees at known types (`covered_written_known`). |

A function argument `T::f` whose `T` is no group falls back to a lookup of
the whole path, and the record covers only `T`. A path that finds a
declaration this way is one name (`member_no_target`, #1696), so what it
finds is of the module or a request (`found_reached_ref`): the fallback is
no gap in the statement.

#### `ModuleConstantReports` (#1661)

`moduleConstantReports` is proved in `TypeProof/InputConstants.lean`
(CONST-2, 287 lines) and `TypeProof/InputConstSlots.lean` (the const slot
reports, 852 lines) from `Checked`, `Lookups`, `Expansions` and `Tables`;
the [proof check at `f6a4fbbde`](https://github.com/Ming-Research/Whitefoot/actions/runs/50852849809/job/156954147140)
builds both files with the three standard axioms and the theorem table's
check passes. It found no counterexample to the statement. The slots are
proved by reading the restricted scope as `onto` of the original: every
slot the restricted program writes is the original's with its source read
in the restricted program (`SlotsOf`), each source a kept scope, and
`constSemantics` reads the same there (`constSemantics_onto`). The roots of
`constRoots` split by where their lookups get coverage (`constRoots_ok`):

* A row that `rawItems` holds, a binding's application and an entry's
  arguments are covered by `SourceRecord.paths` as tokens.
* A call's bare arguments name a type, so the callee's group use is
  covered (`bare_named`, from the shape of `writtenCalls`); a
  destructuring writes no arguments (`destr_facts`).
* The callee of a call with type arguments is covered in the function role
  unless it is spelt as a type. The record then covers it as a group, and
  `FnHead` closes it: a path the record lists reads nothing beyond the
  record and a request's interface, so its function-role lookup agrees
  (`RecordReads.lookupEq` with `group_reads`) and finds only kept
  declarations (`lookup_reached_ref`, from `found_reached_ref`, which places what a
  path the record lists finds, in any role). A member
  path that is not written alone resolves to nothing
  (`member_unresolved`), because no registered module's path holds a TYPEID.

`found_agree` in `TypeProof/ModuleEnvironments.lean` is the identifier-found
step of `program_agree`, extracted for CONST-2's const program.

#### `ModulePlacementReports` (#1662)

`modulePlacementReports` is proved from `Checked`, `Lookups`,
`Expansions`, `Tables` and `Operations`; the
[proof check at `9c0e11136`](https://github.com/Ming-Research/Whitefoot/actions/runs/51043330284/job/157596771252)
builds it with the three standard axioms and the theorem table's check
passes. It found no counterexample to the statement. `typeDeclEq` first
gives the restricted final context as the original one with its scope and
inventory replaced (`lift`), so both question lists are compared at one
context with known locals. The proof has four parts, 1,130 lines in all:

* `TypeProof/InputQuestionInventory.lean` (239 lines): what the questions
  read of the inventory, and `placementReports_carry`, which carries a
  passing verdict on questions whose placed types are known.
* `TypeProof/InputQuestionReads.lean` (587 lines): `questions_eq`, with one
  lemma for each builder of the list, and `questions_known`. Both take
  `Reads` and `PlaceReads`.
* `TypeProof/InputQuestionScope.lean` (242 lines): the two readers of written
  tokens, `rawExchanges` and `callTypeSites`.
* `TypeProof/InputPlacement.lean` (62 lines): the assembly.

`PlaceReads` is what the questions read beyond `Reads`:

| Read | How it closes |
| --- | --- |
| The results' types and the fields' types | `paramAt` and the field clause of `Expansions`; `header_known` and `bang_written` give known types. |
| `rawExchanges`: the lookup of each written function argument and the expansion of its items | `fnHead_name` gives the lookup, and `args_agree` the expansion, because the tokens after a covered raw token are covered (`raw_tail_covered`). |
| `callTypeSites`: one expansion for each written type argument, all in one memo | `expand_shared` runs from any memo that `runs` and `covered_args_keeps` both admit, and leaves such a memo; `idLoop` carries this through the loop, its early return included. |

The types the questions place are known by the walk that already puts them
in the declaration's domain: `Scope.questionsIn` (`TypeProof/ScopeTypes.lean`)
states it for any property of types that `QuestionReads` holds of the
context, and the domain's statement is one instance of it.
`introducedExchanges` needs no lemma. Only an instance's questions read it,
and `type9Questions` asks at no instance.

### Binding scopes and initializer resolution (#1328)

Do the source conditions above suffice for part 4c?
[The two guards at 28e2c7ba4](https://github.com/Ming-Research/Whitefoot/blob/28e2c7ba44627461b767471e743a8febc9ac0897/proof/Fixtures/VerdictInputs.lean#L535-L610)
failed at lines 576 and 610 in
[the proof build](https://github.com/Ming-Research/Whitefoot/actions/runs/49709840858/job/153127427000)
(exit 1). Both records passed the source checks and the whole typed
module check. The adjacent controls passed. These are hand-built views.
Neither witness establishes that a source file can produce the view.

* `childBinding false` aliases `std::collections` as `lib` and binds
  `lib::vector::Shape`. The bundle selects the parent and leaves out
  the child. The group lookup finds the child's public interface in
  the record map, but the child's file list is empty. The original
  module has no staged reports. Adding the file to the host list
  alone gives the binding its scope. Compare `lookupIn` in
  `Modules/Inventory.lean` with `declSource` in `Declarations.lean`.
  MOD-2 identifies a registered module's interface with a record of
  that module. Whether a bundle selects the child is a separate question.
* `variantProgram importedKey` uses a variant alias as the head of a
  construction. The callee reader returns none. The local const's
  spelling equals the imported key in the visible environment. With
  just that spelling changed to `local`, CONST-2 reports the bad value.
  `constProgramWith` in `Chapter6.lean` spells foreign keys using
  `DeclRef.text`, which contains `::`. Both `evalConsts` in `Constants.lean`
  and `firstFaultItem` in `Judgments.lean` use the presence of a name
  in the environment to skip an item. A CONST-2 declaration's IDENT
  cannot contain a colon.

With the interface and spelling conditions in place,
[proof at b4244130e](https://github.com/Ming-Research/Whitefoot/actions/runs/49711666865/job/153133453518)
passed both controls and excluded both records from the source premise.
The raw module checks still accepted them at that revision.
After #1262, `bundleSeeds` also selects the child through the binding.
In [the build at e37584262](https://github.com/Ming-Research/Whitefoot/actions/runs/49718389966/job/153155683481)
the guard at line 594 confirmed that formation reports the missing
`module.wfm`, and the former success guard failed at line 597.
The fixture checks the selection, the input error, the missing scope
and the restored file separately. The interface condition lets the
binding proof recover the exact declaration from its module's records
without relying on how the bundle selected that module.

**A prelude variant with no owner.** A third
[probe at e866df151](https://github.com/Ming-Research/Whitefoot/blob/e866df1510b1acc3e36eae32411c1c8bde79803b/proof/Fixtures/VerdictInputs.lean#L629-L694)
failed only at line 694 in [the proof build](https://github.com/Ming-Research/Whitefoot/actions/runs/49716510014/job/153149439747).
The typed unit passed with no reports. The source checks and original
inventory and staging checks passed, CONST-2 computed `stamp`, yet the
one initializer call returned no callee. Removing just the extra prelude
entry gave one TYPE-6 resolution report. The adjacent list and field
probe resolved all four constructors at their own sites. These probes
use hand-built records and the failing case varies a toolchain table.

* The alias `Chosen` names the package enum `time::Instant` with one
  const parameter. Before #1058, `DeclId.ofRef` in `Declarations.lean` tested the path
  without the package and selected the host struct `std::time::Instant`.
  Its `ticks` field accepts the written value. The host row takes no
  const parameter, so `capsOf` in `Summaries.lean` supplies only the
  runtime key. For the written argument 1, `Table.get` returns the
  empty summary and the placement exclusion does not reach CONST-2.
* The package enum contributes no struct constructor. With
  `("Chosen", .enumVariant)` in `prelExtra`, `moduleCandidates` in
  `Names.lean` supplies a constructor independently of that enum.
  No variant of `Prelude.decls` has that name. In `Typing.lean`,
  `resolveCallee` returns `none` without emitting a report when the
  owner search fails. In this branch `initializerArgumentFaults` in
  `Chapter6.lean` returns just the emitted reports.

At e37584262 the guards at lines 668 and 695 exposed both paths to a
spurious variant, through the classes of an existing prelude target
and through independent candidates. Lines 715 and 716 showed the
effect on acceptance and the report list. Both paths now check the
same `Prelude.variantOwner` as `resolveCallee`. The extra class leaves
the ordinary TYPE-6 report intact. The fixed `True` variant still
resolves to its owner `Bool`. The host identity and CONST-2 behavior
stay separate from this lookup correction.

**Proof of part 4c.** `InitializerValues.lean` uses inventory uniqueness
to identify the evaluated local item. The prefix reader tracks the
unread values through identifier renaming, list elements and fields.
After #1379 a successfully evaluated construction gives the owner,
variant and expanded arguments directly. `ModuleResolution.lean`
transports the lookup to each recorded site. The path checks for
qualified names still cover type arguments, function actuals and binding
entries. A binding also recovers the scope of its interface.
`moduleResolutionSources_of_inventory` takes only
`InventoryConditionsGiveOnce` from piece 10. The unconditional row
remains open until that premise is proved.

**A source variant alias after lookup.** MOD-4 preserves the target's
identity. The case `tests/conformance/cases/mod4-pos-aliases/main.wf`
uses `Pos()` for a variant alias. To isolate the same spelling in a
const initializer, `signalProgram` in `Fixtures/VerdictInputs.lean`
keeps the ordinary const name `selected`, its type `Signal`, the enum
and the alias header fixed. Only the initializer changes.

The [probe on main 0df66baad](https://github.com/Ming-Research/Whitefoot/actions/runs/49726520782/job/153182257836)
and the [same probe with #1328](https://github.com/Ming-Research/Whitefoot/actions/runs/49726524703/job/153182270390)
each recorded one initializer call per alias case. The direct
`Signal::Ready()` resolved to the program enum `Signal` and variant
`Ready` and passed the module check in both builds.

| Probe | Main with the fixture only | With #1328 |
| --- | --- | --- |
| `Chosen()` under ordinary parameters | One source candidate, no callee, CONST-2 | Same |
| `Chosen()` with a fictitious prelude variant | Extra candidate, no callee, TYPE-6 and CONST-2 | One source candidate, no callee, CONST-2 |
| `Box` with a repeated struct constructor and a fictitious variant | More than the real constructor | Only the real constructor |

At that revision `aliasTarget` retained the source enum and variant,
but the bare constructor branch had no case for that target. The
value reader separately elaborated the alias as a type. The positive
checks from [the paired test](https://github.com/Ming-Research/Whitefoot/blob/00d4a937959c9d2802129f9413f81c2a48ac5671/proof/Fixtures/VerdictInputs.lean#L127-L136)
are now guards in `VerdictInputs.lean` and `ConstSources.lean` (#1379).

Since #766, PRE-1 fixes the constructor inventory, so the fictitious
prelude variant of the second row can no longer be written. The fixture
proves that changing any L3 parameters preserves the constructor
candidates of a scope, checks the owner test directly for `Chosen`,
`Box`, `Bool` and `True`, and repeats the positive guards under a second
effect comparison (`strictRows`).

### From a derived source to module records (#1330)

At 24767b6f2 the two ends exist separately. In `proof/Whitefoot/`,
`Kernel.judgeRecord` in `Front.lean` yields a tree and
tokens. The first steps of `SyntaxProof/RenderInverse.lean`'s
`renderParseInverse_of` give a route from that verdict to the `program`
tree, its `item` derivations and shaped, passing tokens. This part uses
`judgeRecord_derived`, `judged_tokens`, `lexShaped`, `recognitionExact`
and `source_inv`. Stop before the rendering argument needs `modeStepFree`.
`Rows.lean` reads a `Source` for execution. Its `readSource` retains the
inner declaration nodes but drops the enclosing item's `public` token.
Read the original items for module records.

At the other end, `Modules/View.lean` defines `Program.records`.
`Chapter6.lean` maps the supplied records to erase or fill typing results.
`proof/Fixtures/GraphReader.lean` reads graph files with an empty source
record list. The examples in `proof/Fixtures/Modules.lean` supply the views
by hand. None of these constructs the list from source derivations.
The shared view still needs written declarations, signatures, clauses,
types, constants, body statements with scopes, argument sites and uses
at their source files. `CallW` has no spawn marker and `StmtKind` has no
atomic statement. The move of execution to this view belongs to #762.

**Where syntax ends.** Can a group introduction store each complete
argument spelling as a binder? [Proof run 49708876437](https://github.com/Ming-Research/Whitefoot/actions/runs/49708876437/job/153124186857)
at 35eed7d1d ran `groupArgumentSpelling` in `proof/Fixtures/VerdictInputs.lean`.
For `struct D<interface G<…>> {}` the real parser derived all four inputs.
The probe joins the first outer `targ`'s token texts and puts that string
into the binder field of the same generic header.

| Argument | Header passes the format check |
| --- | --- |
| `T` | yes |
| `u8` | yes |
| `T<u8>` | no |
| `pkg::T` | no |

GRAM-2 and GRAM-3 admit a full argument here. FN-3 condition 3 checks
the binder requirement later. `TypeProof/Domains.lean`'s `genericParam`
allows one name or a concrete argument as defined by `Generics.lean`'s
`concreteArg`. The probe rules out verbatim binder strings as a total
conversion. It tests neither name resolution nor a module verdict. Taking
only the head would make the first and third cases indistinguishable.
Keep the written argument structure and its paths available through
resolution, and derive binder names only for binder forms. Check the
analogous split between a callee's bare arguments, member and explicit
arguments in GRAM-5 against `WTok.fnArg` and `BindEntry` before using those
fields for every callee.

**Composition.** In `proof/Whitefoot/TypeProof/SourceFormat.lean`,
`derived_items` gives each item's derivation and its tokens' shape and
terminal and value checks. The reader supplies one item and its written
path uses. Its `ItemFormat` proof must give coverage in any record that
contains those uses, including a record with just its own uses.
`covered_of_emitted` takes a witness into the enclosing record.
`assemble_format` supplies inclusion by concatenation in written order.
This keeps the composition proof independent of the declaration forms
that `SourceRecord.paths` inspects.

`program_format` proves erasure identity on the entire record list.
It lifts shape and coverage through `Program.view`'s first match or
empty default. Neither file uniqueness nor successful name lookup is
needed. The program supplies two facts separately, since a derived item
attests to neither: the MOD-2 correspondence between interface views and
files, and MOD-1's module path form, that every segment of a graph
record's registered module path is an IDENT and not a TYPEID
(`SourceFormat.modulePaths`). A proof of the concrete graph reader
derives the second from the `module_path` grammar. Given both facts and
a reader meeting the local obligation, `format_of_derived`
gives `SourceFormat` on the projected records and `modulesPass_of_derived`
combines that result with `RawModulesPass` for the same program and bound
unit. These implications leave the proof for the concrete reader open.

**Remaining work.** The shared representation and the readers for paths
and type arguments, constant values, headers and declarations, and scoped
statements need their own proofs. Prove prefix consumption with
an arbitrary remaining stream, then specialize to a complete argument
or one initializer. Assemble the actual readers and discharge the item
premises at the end. Reuse that projection for execution and the corpus
in #762. A projection guarded by the format test itself could
silently lose inputs. A theorem about successful conversions alone would
therefore also need coverage of the derived inputs. The separate module
proofs in the preceding section remain necessary.

### Value types in their declaration scopes (#1270)

Three temporary fixtures exercised the inputs to `ScopeTypes` before
the repairs. Each checked the type itself where a verdict could hide
a wrong type.

- At `e015d9806` ([proof 49670989641](https://github.com/Ming-Research/Whitefoot/actions/runs/49670989641)),
  destructuring a `Pair<u8>` in `main` bound the field at free parameter
  zero. GRAM-4 writes no argument list on a destructuring. Under OWN-13
  and TYPE-5 the struct must match the operand and its fields use that
  operand's type and const arguments. `destrTy` now obtains both from
  `placeTy` and projects with `fieldOf`. TYPE-7 still requires an explicit
  referent step and refuses a whole run as a value. The same probe let
  an operation return parameter five to a caller with no parameters.
- At `a9af186de` ([proof 49673822574](https://github.com/Ming-Research/Whitefoot/actions/runs/49673822574)),
  an alias for a constant gave the reader's `Parcel<T>` with zero
  arguments in place of the declaring module's `Parcel`. MOD-4 brings in
  the constant name. `placeTy` and `ctermTy` now read the CONST-2 type
  in the constant's own record. A prelude result of `Option` without
  its argument also reached the value list.
- At `18e32f35c` ([proof 49676530646](https://github.com/Ming-Research/Whitefoot/actions/runs/49676530646)),
  an uncalled function could read `n` in `f<const n: Option>` without
  an FN-2 report. An ordinary parameter of that type got condition 1.
  For #1050 and the argument proofs, `isTypeRoot` now includes the
  const formals and literal suffixes after the application roots.
  `applicationFaults`, `NominalToken`, the written case of `SelectedUse`
  and `ArgumentNamesResolved` use the same test. Every `argumentSites` index keeps its meaning. Application
  heads with their own constructor or binding judgment keep that judgment.
  This probe also found that a caller declaring `T` changed the result of
  `box_new<u8>` from `Box<u8>` to `unit` and caused TYPE-5 condition 4.
  The prelude signature now has its own scope under FN-1 and TYPE-6.
  Actual arguments keep the caller's scope. After #1272 merged,
  `resultTemplates` and `preludeResults` still read prelude results in
  the caller's scope. They now use `preludeScope` too. The guards in
  `Fixtures/Roots.lean` for a caller that declares `T` failed with only
  that change reverted at `a91fe207c` ([proof 50482333562](https://github.com/Ming-Research/Whitefoot/actions/runs/50482333562))
  and passed at `6e9a76df6` ([proof 50482334174](https://github.com/Ming-Research/Whitefoot/actions/runs/50482334174)).
  After PR950 merged, FN-4 still read a prelude actual's signature in
  the caller's scope, for a function argument and for a binding entry
  alike. It now uses `preludeScope` there as well. The guards in
  `Fixtures/Chapter6Testing.lean` compare `box_new<u8>` with
  `fn(value: u8) -> Box<u8>` in both positions, for callers that
  declare `S` or `T`. With only that change reverted at `2b6911d2c`
  ([proof 50507366349](https://github.com/Ming-Research/Whitefoot/actions/runs/50507366349)),
  the two assertions for `T` failed and the two for `S` passed. All four
  passed at `9786b65a7` ([proof 50507366317](https://github.com/Ming-Research/Whitefoot/actions/runs/50507366317)).

The two bundle probes at `a9af186de` cover both directions of the
selection change. Filling calls from statements dropped a pre-filled
call to `std::snapshot`, hiding the TYPE-9 refusal of a `Paged<u64>`
field. A call written only as a statement added that module, leaving
the original inventory without its result type `Token`. Part 4 (#1269)
supplies the original module reports. Part 5 reads each `judgeType9`
answer there and uses `PlacementDecides` to obtain `PlacementHolds`.
Selection of written call targets alone cannot transfer those reports.

The permanent guards in `Fixtures/Chapter6Testing.lean` failed at
13 assertions on `550367cf7` ([proof 49680479702](https://github.com/Ming-Research/Whitefoot/actions/runs/49680479702))
and passed unchanged on `25e76f7ee` ([proof 49680482173](https://github.com/Ming-Research/Whitefoot/actions/runs/49680482173)).
They check the substituted field and the actual `u8` in the rejection
at a `u16` parameter, the capacity of an array field, operand identity,
reference and run diagnostics, both const formal cases, the imported
identity with and without a name collision, and both callers of `box_new`.

After PR891, `constOfNominal` in `Fixtures/ConstSources.lean` still
expected `ArgumentsPass` for an uncalled `f<const N: Foo<3>>` with
`struct Foo<T>`. That assertion alone failed at `d4a38f3bb`
([proof 49735768851](https://github.com/Ming-Research/Whitefoot/actions/runs/49735768851)).
The same outer-head check that finds the missing argument of `Option`
also checks the kind of the argument to `Foo`. The guard now requires
semantic FN-2 condition 1 at offsets 30–31 with expected kind `type`
and actual kind `const`. The slot for 3 still has no receiver. Changing
only the formal of `Foo` to `const k: u64` keeps the same root, head,
position and token and gives the slot a `u64` receiver.

The next two paragraphs describe `RowsInDomain`, a premise that #1043
removed ([Composition](#composition-1043)).
`RowsInDomain` stated what chapter 6 needs from the supplied interfaces.
An operation preserves the domain of its inputs. The types of prelude
parameters, results and const formals must elaborate successfully in the
signature scope and have the right arities and parameter indices there.
For a reference this obligation covers its referent.
An unknown result name in the third probe recovered as `unit` or a
reference to `unit`. That recovery satisfies the type condition alone.
Conversely, the bare `Option` result elaborates but fails the arity check.
`Fixtures/TypeInterface.lean` separates these failures and gives
`fixture_rows` for the supplied signatures and operations.

Since #766 the prelude is PRE-1's 47 records, which no parameter can
replace. `preludeScope` takes only the name and the signature, so typing,
`resultTemplates`, FN-4 and the supplied call boundary read every PRE-1
signature in one scope. `SignatureTypes` no longer takes the program's
parameters. The prelude half of `RowsInDomain` is the statement
`PreludeSignatureTypes`, which #515 proves in
`TypeProof/PreludeSignatures.lean`, and `fixture_rows` adds the operation
half. The six-entry provisional table that the earlier proof enumerated no
longer exists. The controls for an unknown or bare `Option` result now
refute `SignatureTypes` directly, since no fixture can substitute a
signature.

At `20435d504` ([proof 49800080654](https://github.com/Ming-Research/Whitefoot/actions/runs/49800080654))
Lean proved the previous `SignatureTypes` for a signature returning
`u64` with a single const formal of type `Unknown`, bare `Option` or
`u64`. Only the result contributed an obligation. The receiver read by
`expandParams` recovered with `unit` for `Unknown`. The same run proved
that bare `Run`, a const or function argument in its sole position, and
`Run<unit, u64>` all elaborated to the same referent as `Run<unit>` and
satisfied that premise. At `f9e19acff`
([proof 49803078781](https://github.com/Ming-Research/Whitefoot/actions/runs/49803078781))
the premise also admitted `&Run<Run<unit>>`. These are failures of the
interface condition. The model's checks on written source applications
are separate.

`SignatureType` checks the const formal itself before recovery. For a
run reference it requires the written element read by `referentBody`
to elaborate to the element of the projected run. That reader removes
the prelude name only for one argument. A const or a function argument
alone cannot elaborate as a type. `argumentForms` excludes a run inside
the element [TYPE-8]. At `b9982feb4`
([proof 49803078149](https://github.com/Ming-Research/Whitefoot/actions/runs/49803078149))
the fixtures retain the valid `u64` receiver and `&Run<unit>` and prove
the malformed signatures fail the premise.

**Which records supply the types.** At `dd6f2f3a8`
([proof 49706146698](https://github.com/Ming-Research/Whitefoot/actions/runs/49706146698)),
`Fixtures/ScopeRecords.lean` checked the complete antecedent before
the record correction. The same statements were present after the merge
of `9c7816a1a`. The executable guards checked a successful bound unit
of the typed program, empty tagged chapter 5 and 6 judgments over all
its modules, and selection of the original bundle module. The fixture
constructed a selector satisfying `SelectsByContent`, proved that those
checks imply `ModulesPass`, used `fixture_rows` and proved the exact
file and declaration membership by index in `moduleDecls`. At that
revision `ModulesPass` contained no syntax assumption.

- An interface parameter tagged `"type"` was read as a type by name
  lookup but paired with the const binder `n` by the FN-3 kind check.
  The call resolved to `I.get` and its result was parameter zero, with
  zero type binders in the consumer. The ordinary empty tag with `U`
  gives the same member and parameter with one binder. The empty tag
  with `n` fails. The permanent control in `Fixtures/TypeInterface.lean`
  also checks the source format on the ordinary introduction.
- A constant with a type parameter `T`, declared type `T` and empty
  initializer supplied parameter zero to an unparameterized reader.
  Removing the parameter left an unresolved name. The probes used
  `valueType_iff` and the zero bound to contradict the value conclusion.
- A binding `A` with a const parameter `n` supplied that parameter to
  `B`, which had no const parameters. The probe proved `WrittenConst`
  directly from the application of `I<A>`, the binding step and the
  receiving `u64` parameter. Elaboration in `A` gave index zero,
  contradicting the bound in `B`. Removing the parameter in `A` failed
  the module check.
- The direct `snapshot` call from the earlier probe still passed.
  The typed bundle gained `snapshot`. Its result `Token` occurs in
  `valueTypes` but has no declaration in the original inventory,
  contradicting `Applied`.

After #1269 merged at `24767b6f2`, all four of these examples fail
a premise of `ModulesPass`. The interface tag fails `genericParam`.
The binding and constant headers fail `genericHeader`, and the constant
also has no initializer. The call is missing from the record's path
uses. The proof now projects the permitted parameter kinds and the
two empty generic lists from `SourceFormat.shape`. No separate header
premise is needed. The interface control checks the projected paths
and shape in all records, including those supporting the program.

**Selection and file identity after #1269.** The temporary
`Fixtures/ScopeSelection.lean` at `b4bc89c7a`
([proof 49711939356](https://github.com/Ming-Research/Whitefoot/actions/runs/49711939356))
checked five programs against the shared statement with `RowsInDomain`
and the merged `ModulesPass`. The merge of #1330 at `4de1bbe21`
adds a way to derive the format, leaving these inputs unchanged.
For each program, the fixture proved that erasing typing left the
records unchanged. It checked paths and shape on every record, including
the library, and `MemberScope.formatOf` carried this check to the universal
`SourceFormat` clauses. It constructed a selector satisfying
`SelectsByContent`, obtained a bound unit for the typed program and
proved `unitVerdicts = none` from the empty tagged reports on all its
modules. It used `fixture_rows` for the same parameters, tested selection
of the bundle and proved membership of the original file and declaration
by index. For values, `valueType_iff` and `applied_named` turn a missing
declaration or a wrong arity into a contradiction of the first clause.

* In `direct`, the path list contains `std::snapshot::make`.
  The longest registered prefix is a child module named after the
  function. MOD-5 resolves the callable in its parent. The parent
  is absent and the returned `snapshot::Token` has no inventory entry.
* In `member`, a module alias `s` selects `snapshot`, but the member
  of `s::child::I` returns the child's `Token`. Only the parent is
  selected. The local `I.get` control above has a checked declaration
  and an in-scope result.
* In `indirect`, a hand-built bundle's extra graph binds `dep` to
  the library directory. MOD-4 resolves the alias of
  `dep::snapshot::item`. Selection follows only paths rooted at `std`,
  leaving the constant's `Token` outside the inventory. With a `std`
  root the same type has a declaration.
* In `fromChild`, a binding in the bundle takes a const argument from
  `s::child::A`. The child's binding supplies the unresolved name
  `absent`. The fixture derives `WrittenConst` from the application,
  binding step and receiving `u64` parameter. Elaboration fails in the
  child, contradicting the third clause. A literal seven in its place
  elaborates to seven. The missing child also matters to the argument
  proofs in #1050 when they read a binding's expansion.
* In `twoFiles`, both files are selected. A hand-built struct and a
  function have the spelling `supply` in different name domains. The
  format checks the parameter tokens but does not check the struct's
  own uppercase spelling. The call finds the function in the second
  file. `declSource` searches by name alone and uses the first file's
  alias for its result, yielding `Parcel` with zero arguments where
  one is required. Renaming the struct to `Other` gives the host type
  `std::process::ExitStatus`. The earlier proof run 49709628867
  failed only because this control expected a program nominal.
  `DeclId.ofRef` and `Host.decls` specify its host identity.

**Replay after PR886 (#1262).** At `33ca93c08` the unit follows paths in
their written roles, including children of module aliases. A bundle
cannot use a graph binding as an extra root. `declSource` checks the
resolved declaration in the file it returns.

At `b553fc0dc` ([proof 49721168529](https://github.com/Ming-Research/Whitefoot/actions/runs/49721168529))
the only failing assertion expected `direct` to pass the module checks.
The parent now receives its own MOD-3 check. At `8a1bbc76d`
([proof 49722883663](https://github.com/Ming-Research/Whitefoot/actions/runs/49722883663))
the replay checked the same five records and their controls.

* `direct` selects the parent and reports MOD-3 on the function at
  offsets 12–40 with payload `pkg::snapshot::make`. Renaming only the
  child to `child` admits the call. Both give the complete `Token`.
  The arity check in the replay runs independently of admission.
* `member` admits the call and selects both the parent and child.
  The returned `Token` belongs to the child and has an inventory entry.
* `indirect` reports MOD-4 at the alias at offsets 3–5. The `std`
  control still admits the read and supplies the library's `Token`.
* `fromChild` selects the child. Its unresolved const argument fails
  elaboration and the module checks fail. The literal control passes
  and elaborates to seven.
* `twoFiles` admits both spellings and returns the host `ExitStatus`
  in each. The first file's generic `Parcel` still requires one argument.

The temporary replay was removed after the comparison. The permanent
interface control in `Fixtures/TypeInterface.lean` connects its record
checks to `SourceRecord.program_format`. These examples concern the
Lean record view. They establish no parser failure or nonterminating walk.

The scope proof uses the selection lemmas on the original records.
`Selection.callee` retains the file and declaration from `source`.
`InUnit.member` and `InUnit.constant` locate the records of interfaces
and constants. Member identity follows from `LookupExtendsResolve` and
the common type-name lookup, including aliases. `written_root_tail`
accounts for argument paths even when an application has a synthetic
head. Induction on the `SuppliesConst` witness in `WrittenConst` then
follows each binding to the record that wrote the token. Part 9b's
`ConstLookups` and the empty resolution reports there give both operand
lookups without requiring a separate receiver check or complete expansion.
These facts discharge the record obligations inside the proof.
The scope clause of `TypedViewSources` and `ScopeTypeSources` take the
module inputs alone.

`scopeTypeSources_of` applies `Scope.ofReports` in `TypeProof/ScopeTypes.lean`
with `ExpandedArguments`, `LookupUnique`, `LookupByRoleOnly`,
`LookupExtendsResolve`, `PlacementDecides`, `ConstArgumentSources`,
`InventorySources`, `ModuleReportSources` and `ModuleVerdictSources`.
The statement stays open for the final composition.

Since #1272, `type9Questions` asks in source order about the header's
owned parameters and results, the raw exchanges of the declaration,
the bindings, moved operands, the parts of places and call results,
and the operands of exchange calls. `Scope.questions` proves that each
value these questions place is in the domain. The operand of a raw
exchange is the type `expandArgs` gives for the declaration's raw
tokens. In [ArgumentTraces.lean](../../../proof/Whitefoot/TypeProof/ArgumentTraces.lean),
`rawExchangeSources_of` derives `RawExchangeSources` from two existing
inputs, `ExpandedArguments` and `ModuleVerdictSources`. It projects
the singleton operand from the trailing list at the raw site and
uses the enclosing argument at the parent site. `SourceFormat.useBindings`
and `UseChecks.projectedType` give the domain there. The type invariant
includes owned types, single referents and
run elements, and holds through the body fold and the final
reevaluation of expressions.

Since PR943, a construction compares the kinds of its expanded
arguments with the construction header instead of counting them
against the inventory's declaration. `PartTypes.construction_arity`
counts the header's type and const parameters for the declaration
the inventory gives under the same identity, so a constructed value
is still fully applied.

### Successful roots (#1272)

The question is whether the verdicts that `EntrySuccess` reads imply
`Stored` and absence of a layout cycle for every `TypeRoot`. Check a
value which no binding receives, a result supplied by the operation
table and a field reached only after substitution. A root with a refused
part, a nonliteral const argument after substitution, or a reachable
returning layout path rules out the corresponding implication. The
premises to check separately are module acceptance, the correspondence
of the typed view and the coverage of the entry's requests.

[`proof` run 49676526360](https://github.com/Ming-Research/Whitefoot/actions/runs/49676526360)
passed all the probes at [`66810b7ba`](https://github.com/Ming-Research/Whitefoot/blob/66810b7ba24c29c398e119f574f642aa04846297/proof/Fixtures/RootsProbe.lean)
after #1050's changes to argument expansion, instance keys and TYPE-8.
The linked revision preserves the probes. The guards describing an
incorrect acceptance would fail after the model is corrected.

**Unbound results.** At `bd38e8caf`,
[`proof` run 49672627814](https://github.com/Ming-Research/Whitefoot/actions/runs/49672627814)
passed the guards in `proof/Fixtures/RootsProbe.lean`. They check L13's
verdict with the function check, membership in the typed view and the
refused placement. These are executable witnesses, not Lean proofs of
the quantified encoder and view premises.

| Expression in main | Owned type in the view | Refusal |
| --- | --- | --- |
| match on `None<Array<u8>>()` with no binders | `Option<Array<u8>>` | payload field |
| `slots_new::<Array<u8>, 4>();` | `Slots<Array<u8>, 4>` | element |
| `cvt::<Option<Array<u8>>>(x);` under the fixture table | `Option<Array<u8>>` | payload field |
| `iadd(a, a);` with a supplied run result | run of bytes | every place |

All four verdicts were accept. The first two use PRE-1's declarations
(`spec/next/kernel-appendix.md`, lines 76–79 and 125). TYPE-9 judges the
place of the type argument even when the enum holds no payload or the
window is empty. The runtime-capacity array takes only cell content
(TYPE-12). For any proposed place of the containing type, the same
`placeStepTys` step followed by `PlaceReach.refl` disproves
`PlacementHolds` (`Judgments.lean`). The types contain no program
nominal. In `Chapter6.lean`, `valueTypes` includes those results but
`type9Questions` and the instance placement check read only fields or
`fnPlaces`. The instance check also skips placement for an empty
argument vector. The check of a program nominal in `nominalFaults`
cannot cover PRE-1's own forms.

The last two cases test a different boundary. OP-17's conversions name
two numeric types (`spec/next/kernel-spec.md`, lines 1465–1471).
`Fixtures/Modules.lean` gives the last written type for a conversion.
`L3Params.opResult` in `Names.lean` permits an arbitrary result, which
`callTy` and the infix branch of `exprTy` take as owned (since #1559
through `L3Params.readResult`, which withholds a result naming a program
type its operands and type arguments do not name). Neither example
establishes that an actual OP-17 row gives such a result.

**Layout controls.** In the same run, the field `Box<R<B, B>>` in
`R<A, B>` and the field `Box<R<N + 0>>` in `R<const N: u64>` were
refused by FN-6. With `P<T>` storing `T`, a field `P<G<T>>` in `G<T>`
was refused by TYPE-2. This last path enters a parameter of the
intermediate declaration, yet returns to the open instance of `G`.

**Instance and view probes.** At `251a27955`,
[`proof` run 49674602130](https://github.com/Ming-Research/Whitefoot/actions/runs/49674602130)
passed the following additional guards in the same file.

* Asking `judgeType9` about the immediate parts of the first three
  results, each at the place `placeStepTys` gives it, produced TYPE-9.
  Replacing the element in the second call by `Box<Array<u8>>` gave
  acceptance both for the program and for these questions. The array
  now takes the content of a cell. This tests a way to check the
  missing positions without treating the whole intermediate as a binding.
* Giving the operation in the fourth case the result
  `Slots<u8, 1 / 0>` gave acceptance and passed placement at a result.
  The operation survived `AtInstance`. No written const slot supplies it.
  `CArg.closed` in `TypeArguments.lean` excludes parameters but allows
  both operations and names. Even `CArg.isValue` in `Chapter6.lean`
  admits this operation. Neither test entails the literal clause of
  `Concrete`.
* With the ordinary fixture table, `slots_new::<u8, 1 + 2>();` passed.
  At the time of this trial `typesOf` at the entry contained the type with
  the sum and lacked the type with capacity 3, which `AtInstance` gives.
  This contradicted the correspondence required of the root key in
  `ViewOf`. `EncodingFaithful` fixes that key even before choosing an
  encoder. `Modules.substTy` in `Modules/Composition.lean` then replaced
  only parameter tokens, whereas `CArg.subst` in `Types.lean` evaluates
  the sum. `substTy` now evaluates it too
  ([#1271](#calls-and-types-at-an-instance-1271)). This case tested the
  premise, not the conclusion under that premise.
* Take `struct R<T> { next: R<u8>; }` and call
  `slots_new::<R<u8>, 1>();` in main. The program passed, the result was
  in the view and the demand for `R<u8>` gave no nominal faults.
  `layoutStepTys` takes `R<T>` to `R<u8>` and the latter to itself.
  `layoutCycles` finds the latter's return in one step.
  `decideLayoutCycle` finds no return to `R<T>`. This is exactly the
  distinction in `LayoutCyclesBelow` (#1064). At the time of this trial
  `layoutCycleFaults` asked for a return to the open type. With
  `Box<R<u8>>` for the field, the program also passed, the box had no
  layout successor and the closed type had no detected return. TYPE-2
  condition 4 requires rejection of the first field alone. The earlier
  [walk comparison](#a-path-a-row-and-an-instance) covers the separate
  problem of the bound on returning paths.

**A signature without a body.** At `1e52908f8`,
[`proof` run 49675535925](https://github.com/Ming-Research/Whitefoot/actions/runs/49675535925)
passed the guards for `usesMaker`. A public function with a const
parameter `n: u64` returns `Slots<u8, n - 1>`. Its definition is pending.
Main binds the call's result. At 0 the run visits the function with that
argument and reports nothing. The type in main retains `0 - 1` even under
`AtInstance`. Applying `constQuestions` to the declaration itself gives
CONST-1. At 1 the same judgment gives no fault and main has capacity 0.
The whole program at 0 is rejected by MOD-8.

`EntrySuccess` in `TypeProof/Sources.lean` reads the instance reports.
`entryConditions` in `Modules/Composition.lean` lists pending declarations
separately. `chapter6InstanceCheck` returns no errors when `definitionOf`
finds no body, and `CheckedAt` in `TypeProof/Execution.lean` explicitly
requires that result. `Inferred.signature` can lead to a program
nominal's check but `Slots` itself has no such request. Checking the
available signature at the instance would preserve the separate MOD-8
requirement and the ability to check a module against an interface alone.

**Which inspection found the refusal.**
[`proof` run 49681103726](https://github.com/Ming-Research/Whitefoot/actions/runs/49681103726)
passed the [separate placement probes at `e407697ad`](https://github.com/Ming-Research/Whitefoot/blob/e407697ad6e877173d86a7f193ff4ba3056d2b2b/proof/Fixtures/PlacementInputsProbe.lean).
In `Modules/Composition.lean`, `check` and `composes` return a module
error before asking the entry's conditions. The two observations below
are therefore needed even when the whole program is rejected.

* For the unbound `None` and `slots_new` results above, both
  `moduleStaged` and the direct `chapter6InstanceCheck` on `main` with
  empty arguments returned no errors. The boxed element passed both
  checks too. After repair each negative case should give one TYPE-9
  from each check in isolation, and the boxed case none.
* In `Fixtures/TypeInterface.lean`'s `fieldProbe`, `main` binds
  `Slots<Holder<Paged<u64>>, 1>`. The first row of `runEntry.checked`
  gave no function report and exactly one nominal report. Applying
  `instQuestions` to the binding at empty arguments gave a TYPE-9
  refusal of `Paged<u64>` at the field. Putting the pages in a box
  cleared both the binding question and the nominal report.

Keep one ordered TYPE-9 decision per declaration or function inspection
for its placement questions. The binding and intermediate paths can
lead to the same refusal. In particular a call can occur in both
`StmtW.exprs` and `StmtW.calls` (`Generics.lean`). A second report
from the same function for that occurrence adds no information.
The scheduled nominal inspection has a different obligation.
`CheckedReports` in `TypeProof/Execution.lean` requires the reports of
each inspection separately. In the unboxed case check one function
report and one nominal report, then check that `entryConditions` keeps
them in that order. Preserve the nominal key, field site 20–21,
request site 40–80, requesting function, payload and repair.

**A pending signature with a type parameter.** The same run tried
`make<T>()` returning `T` with no body and a caller discarding its
result. The closure visited the precise instance in each case. The
direct instance check returned no reports for either actual, while
the signature's `fnPlaces` substituted through `instQuestions` refused
`Array<u8>` at the result with only cell content admitted and accepted
`Box<Array<u8>>`. Both compositions reported MOD-8. Check the reached
instance itself for TYPE-9 and the pending declarations independently
for MOD-8. The earlier numeric example alone could pass after a repair
that evaluated consts and still omitted result placement.

**External results before entry success.**
[`proof` run 49679597707](https://github.com/Ming-Research/Whitefoot/actions/runs/49679597707)
passed the [guards at `ca5e857b7`](https://github.com/Ming-Research/Whitefoot/blob/ca5e857b72d819619ac89a0f7f2faa4b8be75012/proof/Fixtures/RootInputsProbe.lean).
The module judgments gave no errors even before selection and the
fixture check accepted each program. Each altered result occurred in
both `valueTypes` and the entry's `typesOf`. The source was fixed within
each pair.

| Use | Result supplied | Consequence |
| --- | --- | --- |
| `imin(1_u8, 2_u8)` | type parameter 0 | The enclosing function has zero binders. |
| Same call | the program struct `Hidden` | No written use supplies this nominal. |
| `slots_new::<u8, 4>()` | a prelude signature returning `Hidden` | The nominal is absent even from the actual arguments. |

With the ordinary inputs the first call selects `u8` by `opRowType`
and none of the three altered results occurs. As a positive control,
`slots_new::<Hidden, 4>()` with the ordinary signature passes and
supplies `Slots<Hidden, 4>`. The difference is the origin of `Hidden`.

The implications for the statements follow by reading their definitions.
`L3.valueType_iff` connects the first observation to `ScopeTypes`.
`Scoped` in `TypeProof/Domains.lean` would require `0 < 0`. In the other
two cases `ViewOf` requires a `Needed` witness for `Hidden`. In
`TypeProof/Dependencies.lean` the entry has empty arguments, neither
call names a source function, and the standard exit call, written
types, constant sources and fields supply no use of this struct.
`Requested.nested` needs a parent request. Neither a supplied scalar
result nor a fabricated prelude result is a source of requests.
The guards check the data in these examples. They do not decide the
quantified propositions.

The merge at `f3e6fb983` restricts independent `prelExtra` candidates
in `Names.lean` to constructors and built-in bounds. All entries in
`l3Fixture.prelExtra` already have those domains. The change leaves
the two result inputs and their uses in `Typing.lean` unchanged.

**Division of part 7.** The architect chose seven items (answer 1 to
`split` on #1272). The first, #1272, owns the placement and pending
signature corrections, their regression cases, the conditions on external
results, six shared statements and one proof by composition. #1064 owns
the walk and report for the reset field. #1271 owns the agreement of the
recorded sum with its evaluated instance. Both examples above remain
evidence for those items.

**Placement and receiver counterexamples.** The guards in
`proof/Fixtures/Roots.lean` failed at [`739d90726`](https://github.com/Ming-Research/Whitefoot/actions/runs/49693778368/job/153073809750).
Moving `b.inner` out of a `Box<Array<u8>>` into the value parameter of
`box_new` gave no report. The result's cell can hold the array, but the
move's destination cannot. With `Box<Array<u8>>` and `Array<u8>` as the
two arguments of `Ok` or of a function returning `Slots<B, 4>`, the
refusal named the first argument (105–119). The second (121–130)
supplies the Err payload or the element. Both forms of exchange gave
their own report before the earlier invalid element in the same body.
The placement questions now follow the destination of each move and
the binder positions in result templates, and include both exchanges
in the declaration's selection of its first refusal.

The [bound result and field probes at `9292577ba`](https://github.com/Ming-Research/Whitefoot/actions/runs/49729153416/job/153190838925)
failed five guards. Binding the result of `slots_new::<Array<u8>, 4>()`
lost the written argument at 812–827 in the module, instance and whole
program reports. The binding now traces the supplying argument through
the result template too [TYPE-9, DIAG-1]. In `Pair<T>`, a field of type
`Holder<T, fn swap::<T>>` stores no `T`. The direct nominal check and
the scheduled visit both missed the exchange operand after substituting
`Array<u8>`. Read the written exchange in the declaring scope and apply
the same type and const substitution as for fields [FN-2, TYPE-9].
The visit key could still erase function arguments. The two boxed controls
passed in the original run.

The [payload and interface probes at `d264465c7`](https://github.com/Ming-Research/Whitefoot/actions/runs/49744025845/job/153239242344)
failed twelve guards. Seven lost the argument of a binding in a
`Some` or `Err` arm or after propagating the result of `make<T>() -> T`.
Trace each variant and field through the open result. When one parameter
supplies the whole enum, its argument also supplies the projected value.
Five guards concerned two introductions of `I<T, n>` after an unrelated
type and const parameter. Both functions and nominals missed the
`swap::<T>` in the member signature. Resolve the exchange in the
interface and apply each introduction's forwarding before the instance
substitution [FN-2, FN-3, TYPE-9]. The second exchange in each signature
distinguishes `Slots<u8, 4>` from `Slots<u8, 6>`. The open declaration
and the boxed controls passed in the original run.

Replacing the type of the const parameter of `slots_new` with `unit`
left `Slots<u8, 4>` in the view and produced no module fault. Its
written argument had receiver `unit`, which has no integer range.
`WrittenConstsEvaluate` therefore needed the shared input premise too.
`ExternalResults` checked that the receiving types of const slots have
integer ranges, including in introduced interfaces. It did not assume
that the values fall within those ranges. Since #1043 CONST-1 refuses a
const parameter of another type, and `IntegerReceivers.lean` proves the
fact for every accepted program.

The condition proposed here was `ExternalResults`. #1043 removed it with
the supplied results it speaks of ([Composition](#composition-1043)). The rest of this
section describes the statements while they carried it.

In `TypeProof/Sources.lean`, keep `ValueType`, `TypeRoot`, `EntrySuccess`,
`ScopeTypes`, `ViewOf` and the three conclusions of `SuccessfulRoots`.
Give `ScopeTypeSources`, `ViewSources` and `SuccessfulRootsHold` one
shared condition on the results supplied at uses of `opResult` and `prelSig` in
`Typing.lean`. For an operation use the selected OP-17 result at its
written types, operand types, inventory and bounds (`OpTable.lean`,
`opRowType` for value rows). Test integer addition with `+` on two
bytes, the spelling in `Ops.lean` (`Op.base`). The earlier `iadd` probe
uses a fixture spelling, so its lookup alone cannot isolate a wrong
result for a real row. For a PRE-1 signature allow its own type and
const parameters. Require well-scoped applications and preservation
of run-free types and literal arguments under valid substitution.
Every program nominal in a substituted prelude result, at any depth,
must come from an actual type argument. Express this locally by checking
the result template before substitution for fixed heads and its own
binders. The condition needs no knowledge of requests or reachability.
This leaves the placement of every actual part to TYPE-9 and says nothing
about layout paths. A fabricated row is a failure of the supplied table,
with no new source diagnostic.

Carry the premise through the corresponding clauses of `TypedViewSources`
and `ActualEntryChecks` where the latter supplies the view and uses its
roots. Leave `ModulesPass`, entry independence and the conclusions of
`ModuleVerdictSources` independent of the supplied results' correctness.
The encoder remains outside the quantification over programs.

**Shared statements.** Each row below names a later item in order. Use
one program and inventory, one faithful encoder and its `ViewOf`, and
the same successful entry in every entry-specific conclusion. In the
table, checks mean the actual questions at a recovered argument vector.
Literal arguments include consts in nested type and function arguments
before projection.

| Item | Input from these items | Result available to the composition |
| --- | --- | --- |
| 2. Instance readback and placement | None | Recover the arguments and successful checks at a definition or available signature and at requested nominals. Each const expression checks its own inputs. For each concrete root give a place satisfying `PlacementHolds`. |
| 3. Written const arguments | None | For a written position with literal substitutions and successful applicable source and instance checks, elaboration and substitution yield a literal agreeing with evaluation in the receiver's range. |
| 4. Calls and requests | Checks from 2 and evaluation from 3 | The arguments of each reachable function and requested nominal have literal consts. |
| 5. Evaluated values | 2–4 | Every `TypeRoot` is `Concrete`, including intermediate expressions, atoms and each call result. |
| 6. Fields and layout descent | 2–4 and a concrete starting root | Project a written field use through substitution. Preserve concreteness and the witnesses for program nominals through layout descent, including zero steps. |
| 7. Layout cycles | Field projection from 6 and a concrete starting root | Transfer a cycle below a root to one below an open program nominal and exclude it using `LayoutCyclesBelow` and the module verdicts. |

State field projection independently of entry success so item 7 can use
it at an open nominal. Item 4 starts with the empty entry vector and
uses the silent checks from item 2 with the current literal arguments
to apply item 3. Item 5 then discharges the premise of the placement conclusion
of item 2. Pair that place with the descendant result of item 6 to
obtain `Stored`, then add the root result of item 5 and the exclusion
from item 7. Only this implication is proved in #1272. Keep the six
statements open for their respective proofs and the eventual L3 join.

**Proof routes for the six items.** These are proposed arguments.

* Read the actual judgments on a reachable key. Relate the number of type
  binders to the header's type positions and apply the last clause of
  `EncodingFaithful` using `ViewOf` and `Declarations`. Keep the scope of
  the declaration when moving between source and typed records. Prove
  this locally. Using an entry coverage theorem that itself takes
  `TypedViewSources` would be circular.
* Check the places that the type of an owned intermediate gives to its
  parts after substitution, including at the entry's empty argument
  list. Keep the actual positions of parameters, bindings, results and
  moves. With `PlacementDecides`, the absence of a refusal gives
  `PlacementHolds` at each such position. For the existential at an
  intermediate, combine admission of the outer row at some place with
  the actual first steps of `PlaceReach`. A run admits no place. TYPE-8
  checks written types. The operation and PRE-1 inputs must supply
  scoped applications that preserve absence of runs and literal const
  arguments when valid inputs are substituted. Keep placement and cycle
  conclusions out of this condition. Filtering out intermediate results
  would lose MOD-17's release roots.
* Trace a const argument from its written position, including a forwarded
  group, to the substitution in which it is evaluated. Use
  `ConstArgumentSources` for coverage, CONST-2 for the value of a name
  and `constQuestions` for the symbolic case. `WrittenReports` alone says
  what happens on an error, and `ConstArgInRange` assumes the evaluator
  returned a result. Both leave the case of no result open. Propagate
  literal values along calls and nominal requests, including the field
  case of `Requested.nested`. Then follow the sources of the values
  enumerated by `ValueType`. `ScopeTypes` supplies scope and application.
* Relate each elaborated program field to a written `Use` at its field
  site. `ExpandedArguments` commutes projection with substitution.
  Maintain a witness for every program nominal in the type and its
  arguments. For a root these are `Needed` by `ViewOf`. In a substituted
  field, a program nominal is inherited through an argument or supplied
  by the field use. Apply the request's `nominalFaults` and retain the
  witnesses for the next step. Induction on `Reach` gives the literal,
  closed, applied and run-free conditions throughout layout descent,
  including the initial type by reflexivity.
* The same field argument works with `FieldGenerated` in place of
  `Needed` for a nominal's open instance. Its formal vector is a seed.
  `GeneratedFinite` (13c) gives finitely many such terms without a
  call-target premise. Use the full vector to follow written uses and
  project only for the type. Do not invert the instance key.
  `PartTypesFromFields` (13e) is stated for every `Applied` type, so it
  also gives the finitely many owned parts of an open instance.

The proposed cycle argument is structural induction on an applied
type. A reachable cycle supplies an infinite walk by repeating the
returning segment. For a program nominal, lift the walk to the open
instance by commuting nonparameter layout steps with substitution.
If the lifted walk reaches a parameter of the start, its actual argument
has an infinite suffix, excluded by the induction hypothesis. A
parameter of an intervening declaration can be traversed, as in the
`P<G<T>>` control.

An infinite walk unable to exit must visit infinitely many program
nominals counting repetitions. In `Types.lean` and `Layout.lean`, fixed
pairs terminate descent, a repeated element or the payload of `Option`
or `Result` selects an argument, and the other fixed fields lead to
acyclic fixed types. These cases also handle a nonprogram start. Some
projected program instance therefore repeats by 13c. A shortest return
between equal types has no internal repetition and supplies a
`layoutCycles` witness at its length. This gives a cycle **below** the
open instance. `ModuleVerdictSources` gives regularity, so the
[layout result](#layout-cycles-1064) yields a fault in the module
checking that nominal, excluded by its module verdict. The diagnostic
may point to a field in another module's interface.

**Fields and layout descent (#1321).** In `TypeProof/RootFields.lean`,
`rootFieldsConcrete_of` proves item 6, `RootFieldsConcrete`, from
`ExpandedArguments`, `LookupByRoleOnly`, `ModuleVerdictSources`,
`InventoryConditionsGiveOnce` and #1319's `ConstsTraced`. The suspected
counterexample to field projection would read a type parameter as a
group during expansion. A group lookup can only find a declaration.
MOD-4 rejects a colliding alias in the record, and TYPE-6 condition 5
rejects a parameter shadowing a visible interface or binding. Thus
`fieldProjection_of` needs only the module checks and applies even at
open arguments. For a concrete root, `ViewOf` supplies the initial
`Needed` witnesses. At a program field, `field_consts_from` traces the
written consts and `use_literal` applies `literal_of_from` with the
parent request's silent checks. The layout step preserves `Scoped 0 0`,
so no out-of-range parameter remains in the projected type. Each program
nominal in that type comes from the substituted field term, which
`Requested.nested` uses to supply the next witness.

The proof of `RootCycleTransfer` (#1322, `TypeProof/RootCycles.lean`)
takes a shorter route with no infinite walk. Every layout step is an
owned step, and a layout step of a substituted type is the substituted
step of the open type, as for 13e's `ownedStep_subst`. A path from a
substituted program nominal therefore either reaches a parameter of
the open instance and continues inside the actual argument, a smaller
type for the induction, or stays a substituted path of the open
instance. In the second case, the open types whose substitution is the
returning type each descend to another such type, and they lie among
the owned parts of the open instance, finitely many by 13e applied to
that instance with 13c's `GeneratedFinite`. So one of them returns to
itself. Cutting the loops out of that return leaves no repeated type,
and the walk of `layoutCycles` finds it within its length. Fixed rows lead into their
arguments, to the `Option` around a map's entries, or to leaves. The
proof takes `LayoutCyclesBelow`, `ModuleVerdictSources`,
`GeneratedFinite`, `ExpandedArguments` and `LookupByRoleOnly` as
premises, and leaves the shared statement's field projection premise
unused. Without FN-6 the open walk need not repeat:
`struct R<const N: u64> { next: R<N + 0> }` has the concrete cycle
`R<5>` to `R<5>`, while the open terms `R<N>`, `R<N + 0>`, … are all
distinct.

**Size estimate.** These are guesses in lines of Lean, including the
checks and their examples. The lower ends assume the record and scope
correspondences can be shared. For scale, at `66810b7ba` the induction
over reachable calls in `TypeProof/Calls.lean` occupies a file of 498
lines and generation in `TypeProof/Generated.lean` one of 788 lines.
Here the induction over calls must also carry evaluated const arguments
and there is a separate induction over nominal requests. Following the
sources of a value covers the most cases, including each form of call,
locals of several scopes and the steps to a selected field.

| Item in part 7 | Estimate |
| --- | --- |
| 1. Corrections, regression cases, statements and composition (#1272) | 400–800 |
| 2. Instance readback and placement | 600–1,200 |
| 3. Values of written const arguments | 800–1,500 |
| 4. Substitution along calls and requests | 700–1,400 |
| 5. Concrete types of evaluated values | 1,300–2,400 |
| 6. Field projection and concrete layout descendants | 700–1,400 |
| 7. Transfer of a layout cycle to an open instance | 900–1,700 |
| Total | 5,400–10,400 |

#### Instance readback and placement (#1317)

`rootInstanceChecks_of` in `TypeProof/RootInstances.lean` derives item 2,
`RootInstanceChecks`, from `ModuleVerdictSources` alone. The placement
half takes `PlacementDecides` from `placementDecides_of summaryFixedPoint`,
so it is not a premise. The composition (#1043) proves
`ModuleVerdictSources`, and with it the statement.

Readback follows `functionReadback`. `EntrySuccess` makes the instance
report and each requested nominal's faults empty, and each empty list
gives its const questions and every TYPE-9 question accepted. For
placement, each `ValueType` of the final typing context other than a run
is asked about. A question places the type at its instance, or one
question asks each `placeStepTys` step at the place that step gives. In
the first case the accepted question gives `PlacementHolds` at its site.
In the second, the outer row admits the content of a cell, which only a
run's row refuses, and each step is accepted. Parameters and results are
asked in the header list. A local is asked at the statement that binds
it, except two kinds of statement. A moved binding is asked through the
move's question. A value initializer's binding is asked at the delivery
that records it. Intermediate values are asked through
`intermediateQuestions`.

The questions retype a statement in the final context, while the walk
recorded its locals in the context before that statement. The proof
shows that the two typings agree. Typing reads a local only through a
lookup at the statement's point. Every key the walk adds from that
statement on is outside the lookup's region [TYPE-6].

That needed a correction to the model. A value initializer's binder was
visible inside its own initializer block. A binder whose region is a
block was visible before the statement that declares it. TYPE-6 makes
a local visible after its complete statement and an arm's field binder
visible in the arm's body after the binder list. A statement recorded
before the block opens cannot see a binder introduced by that opening
(`spec/next/kernel-spec.md`, lines 1009–1015). The probe guards in
`proof/Fixtures/Chapter6Testing.lean` failed four times at `37c78c04b`
([`proof` run 50569037473](https://github.com/Ming-Research/Whitefoot/actions/runs/50569037473)).
A delivery inside the initializer's block found the binder. A statement
before a `match` found an arm's binder. Inside the initializer, reusing
its name in a local binding failed the shadowing check (TYPE-6 condition
5), and reusing it in an arm failed the freshness check (condition 2).
The other guards passed in that run. At
`5502d2f19`
([`proof` run 50569038875](https://github.com/Ming-Research/Whitefoot/actions/runs/50569038875))
`Region` carries the statement that opens a block. `coversStmt` excludes
the initializer's own block and every statement up to the declaring one.
All guards passed and every conformance and ledger verdict was unchanged.
Lookup and TYPE-6 conditions 2 and 5 read the corrected regions.

#1320 corrected the initializer's region on main as well, with
`valueBlock?`, which leaves out only a statement whose own scope lies in
the initializer's block. The merge of main at `f38cbc723` keeps the rule
above as the one judgment, since it also leaves out a later statement
of the enclosing block that the record places before a statement of the
initializer's block. In `proof/Fixtures/RootValuesProbe.lean`, the
statement that `loopFirst` records before its loop no longer finds `x`,
and the program is rejected by TYPE-5's condition 2 at that read. An
operation result is still refused for an incomplete operand list apart
from any failed lookup: `refOperand` reads a visible `a` through a
borrow, and neither bad table gave a result there (#1043 removed the
tables and their guards). These guards and
every conformance and ledger comparison passed at `84709ffc8`
([`proof` run 50581783457](https://github.com/Ming-Research/Whitefoot/actions/runs/50581783457)).

#### Literal arguments along calls and requests (#1319)

`RootArgumentsLiteral` in `TypeProof/Roots.lean` asks that every
reachable instance and every request of a successful entry carry only
literal consts, at any depth, function arguments included. The
induction is the one `alongCalls` in `TypeProof/InstanceChecks.lean`
already runs: start from the empty root, extend along `Calls`, and
follow `Requested` by its four constructors. Each step substitutes a
written argument `a` by the caller's arguments `xs`. A const of the
result comes from an actual in `xs`, literal by induction, or is
`c.subst (constants xs)` for a const `c` of `a`. Closedness needs no
new evidence: `ViewOf` gives `closedArgs` for a callee and
`fullArgument d.scope []` for a request and an inferred term, so a
parameter left out of range would contradict it. What remains is
whether a closed const of the result can be an unevaluated operation
or a name. Three facts settle the design.

**A constant's type is read unsubstituted.** `Inferred.constant` in
`TypeProof/Dependencies.lean` infers the item `ItemAt source none
source.d.site source.d.constTy a` as elaborated. `elabConst` in
`Declarations.lean` keeps `2 + 2` as `.op "+" (.lit 2) (.lit 2)`, and
only `CArg.subst` folds an operation. Every other source of a request
substitutes its use. [`proof` run 50570249542](https://github.com/Ming-Research/Whitefoot/actions/runs/50570249542)
passed the guards in `proof/Fixtures/RootArgumentsProbe.lean` at
`260495855`. The program has `struct Marker<const n: u64> { size: u8 }`,
`const item: Marker<2 + 2> = Marker::<2 + 2>(size: 1_u8)` and a `main`
that reads `item.size`. It is accepted with the fixture table, and
`externalResults` holds. `Discovery.inferred` and `Discovery.direct`,
which enumerate exactly `Inferred` and `DirectRequest` with the reader
of `fullArgumentsRead` (`mem_inferred`, `mem_direct`), give the request
for `Marker` with the argument `[.constant (.op "+" (.lit 2) (.lit 2))]`
and none with `.lit 4`. Writing `4` gives `.lit 4`. The request has no
nominal fault, its const questions are empty, and the inferred term is
full at `main`'s boundary scope as `ViewOf` requires. `substitute []`
folds the term to `Marker` at `.lit 4`. The guards check these data.
They do not decide `ViewOf`, `EntrySuccess` or the module premises as
quantified propositions. Under those premises `EntryLiterals` fails for
this program, so `RootArgumentsLiteral` cannot be proved as the model
stands. With `nominalFaults` at the unfolded vector, `Ty.subst` also
puts the operation into the field types, which `Concrete` refuses.
When `main` reads the whole constant, `AtInstance` folds the root to
`Marker<4>` while `Needed` holds only the unfolded term, which is
`ViewOf`'s clause for root nominals. The minimal correction substitutes
the empty vector in `Inferred.constant`, which is the instance of a
declaration with no parameters. A constant has no generics
(`genericHeader` in `TypeProof/Domains.lean`), so the substitution
fails only on a parameter that no constant's scope can elaborate.

**A signature item is read at the interface.** `Inferred.signature`
reads `boundaryScope`, the inventory's declaration, which in a graph
module is the interface record's. `callTy` reads the same declaration
through lookup. `RootChecks` gives `constQuestions` only at
`instanceScope`, the definition when there is one
(`Chapter6.lean`). `WrittenEvaluation` needs silence at the scope whose
slot it evaluates. `Entry` gives `mod15 = []` for every unit module,
and `normalize` in `Modules/Correspondence.lean` compares every path by
its identity and every generic binder by its position. A const term is a
binder or a path (`ConstW.toks` in `Modules/View.lean`). Elaboration
reads the same identity, and `namedConstInt` reads only the program
through the declaration found. No counterexample was found by reading
how a const term resolves: to a generic binder, to a named const of
the module or of an alias, to a prelude value, which #1318's plan
refuses, or to nothing, which CONST-1 refuses. The proof must still relate the
const slots of two records whose tokens agree only up to renaming and
alias spelling, a congruence of the same kind as those in
`EntryCongruence.lean`. Reading the definition's signature in
`Inferred.signature` would move the same correspondence to `ViewOf`,
whose `Needed` witnesses for a call's result come from the interface
`callTy` reads. Checking the interface's questions in
`chapter6InstanceCheck` would add a second report, at the interface's
site, for each fault in the header. A
statement of its own keeps the correspondence in one proof. It is
likely also needed for the literal consts of a prelude result type
written at an interface, which no request covers (#1320).

**Nested consts have no slot lemma.** `ConstCoverage` in
`TypeProof/Sources.lean` gives a slot only for a top-level position
`xs[j]?` of one application. In `TypeProof/ConstSources.lean`,
`single_of` drops the inner derivation of `Expands.nominal` and
`Expands.function`, and `entry_positions` shows only that a binding's
entries hold no top-level const. A const inside a nested argument is a
slot of the application at the nested head, and a const inside a
binding entry is a slot of the binding's own record. Relating a nested
derivation to `ConstApplication` at a later head, and the entries to
the binding's roots, is new work. `ConstSourceInputs` and
`ConstHeadAgrees` reach a closed slot only through
`ConstApplicationFacts`, which #1318's plan generalizes by removing its
`a.closed = false` premise. A binding or constant scope has no
generics, and a symbolic slot elaborates to an expression containing a
parameter, which `CArg.inputsReady []` refuses. So
`localConstQuestions src [] = []` for every scope, and
`constQuestions src [] = []` for those two.

**Proposed decomposition.** State where a const of an expanded use
comes from, independently of entries: a parameter of the reading scope,
the elaboration of a `WrittenConst` slot of that scope, such an
elaboration substituted by the forwarding of an introduced interface,
or the elaboration of a slot of a unit declaration with no generics.
The four cases match the two branches of `ConstContext` and the empty
vector. `WrittenEvaluation` then gives each a literal at the
instance. For the interface case use `constSubst_comp` in
`TypeProof/Subst.lean`, whose scoping premise follows from the literal
result itself. Separately, state that at a defined function silence of
the definition's const questions gives silence at its boundary scope
under MOD-15. The induction above needs only these two statements and
merged lemmas. Its size is a guess of 800 to 1,500 lines with the
correction. The coverage statement is a guess of 1,500 to 3,000 lines,
and the correspondence 1,000 to 2,000. These replace the earlier
700 to 1,400 for item 4, which counted neither.

The architect chose three items (answer 1 to `split` on #1319). #1319
owns the correction, its regression guards, the two statements
(`ConstsTraced` for the coverage, `BoundaryConstsQuiet` for the
correspondence) and the proof of `RootArgumentsLiteral` from them.
#1553 proves `ConstsTraced` after #1319 and #1318 merge, since the
closed applications reach `ConstSourceInputs` only through #1318's
generalized `ConstApplicationFacts`. #1554 was to prove
`BoundaryConstsQuiet` after #1319 merged; it corrected the model and
reduced the statement to two others; #1607 proved the group one, #1672 the slot cover and
#1658 composed them (see their sections below). #1552, which carries #1320's proof of the value
types, may use the latter for the consts of a result type written at an
interface.

**The correction.** `Inferred.constant` in `TypeProof/Dependencies.lean`
now infers the term `substitute []` gives from the constant's written
item, and `Discovery.constantsRead` in `TypeProof/EntryRequests.lean`
enumerates the same terms. The merged proofs that take `Inferred` apart
carry the substitution: `mem_inferred`, `inferredUse` in
`TypeProof/RequestCoverage.lean`, and `good_inferred` in
`TypeProof/Generated.lean` through `good_root_nil`, which bounds a root
substituted at the empty vector by `layer_subst`. The guards of
`proof/Fixtures/RootArgumentsProbe.lean` now expect the request for
`Marker` at `.lit 4` and none at `2 + 2`. With those guards and the old
definition, proof run 50573680771 at `b33181327` failed at exactly the
three changed guards, lines 61 to 63; with the correction, run
50573682680 at `d402e70e8` passed. A further guard shows that the
written item itself still elaborates to the operation, so the
substitution is what evaluates it.

**The two statements.** `ConstFrom` in `TypeProof/Sources.lean` names five
kinds of source of a const of a use of `sc`: a parameter, the elaboration
of a `WrittenConst` slot of `sc`, that of a slot of an introduced interface
substituted by the introduction's forwarding, a `ClosedConst` (a slot of a
unit declaration with no generics), and either operand of one of these,
the last kind with one constructor for each side. #1553 adds a sixth kind,
a `ClosedConst` substituted by an introduction's forwarding (below).
The operand cases let `ConstsTraced` quantify over every `Subterm`, the
form `LiteralArguments` reads. `literal_of_from` in
`TypeProof/RootArguments.lean` gives each source a literal value at a
literal vector of the header's length at which the scope asks no failed
const question, or names a parameter beyond the vector, which the closed
arguments and full requests of `ViewOf` exclude. For an introduced
interface `constSubst_comp` composes the two substitutions; its scoping
premise follows from the literal result (`scoped_of_lit`). A closed slot
is evaluated at the empty vector, where its declaration asks no question
(`constQuestions_nil` in `TypeProof/EntryConsts.lean`).

`ConstsTraced` (#1553) asks that a const inside a nested
`Expands.nominal` or `Expands.function` derivation be located as a slot
of the application at the nested head token, a const of a binding entry
as a slot of the binding's own record, which has no generics, and a
forwarded binder as a parameter. A closed slot reaches
`ConstSourceInputs` and `ConstHeadAgrees` only through #1318's
generalized `ConstApplicationFacts`. The types of the constants a
declaration reads are written types of the constants' own records.
`BoundaryConstsQuiet` (#1554) asks that the const slots of an interface
declaration and of its definition correspond under MOD-15's equality of
normalized headers, up to binder renaming and alias spelling, and that
each pair elaborates and evaluates alike.

`rootArgumentsLiteral_of` takes `ConstsTraced`, `BoundaryConstsQuiet`,
`ModuleVerdictSources` and `InventoryConditionsGiveOnce`. The last two give
`ArgumentsPass` and the arity of a nested request through
`requested_header`. Interface silence comes from `RootChecks` when the
function is pending and from `BoundaryConstsQuiet` with `Entry`'s MOD-15
premise when it is defined.

**Field types for #1321.** `field_use` makes a field's written type a
`Use` of its declaration through `expansionItems`, and
`field_consts_from` gives each of its consts a `ConstFrom` source. An
example in `TypeProof/RootArguments.lean` combines it with
`literal_of_from` at a request's scope. In the fixture,
`struct S<const n: u64> { items: Array<u8, n - 1> }` has its field type
among the expansion items of `S`. At `[.lit 0]` the substituted capacity
stays `.op "-" (.lit 0) (.lit 1)` and `constQuestions` is not empty; at
`[.lit 1]` it is empty and the capacity is `.lit 0`. Substitution alone
gives no literal; the silent questions that `WrittenEvaluation` takes do.

#### Traced consts (#1553)

`constsTraced_of` in `TypeProof/ConstsTraced.lean` proves `ConstsTraced`
from `ConstApplicationSources` alone. Its other inputs are proved:
`constArgumentSources`, `moduleReportSources`, `Resolution.names` and the
source format `ModulesPass` carries. An example in
`TypeProof/BoundaryTypes.lean` composes it with `rootArgumentsLiteral_of`
and `boundaryConstsQuiet` (#1658), so `RootArgumentsLiteral` rests on
`ConstApplicationSources`, now proved (#1385, #1307), and
`ModuleVerdictSources`. `ConstsTraced` stays open in the theorem table
until the final composition applies `constsTraced_of`.

**Route.** A const subterm is a top const, below nominal and function
arguments, or an operand of one (`split_subterm`). An induction over
`Expands` shows that every top const of a scope's expansion satisfies the
predicate the scope admits (`Admits`), given where each written item sits
(`Seat`): at a position of a const application, in a root as no const
item, as a bare name, or as a qualifier's name of a const binder. A direct
const item has a slot (`ConstApplication.direct_slot`), which
`ConstApplicationFacts` and `ConstCoverage` make a `WrittenConst`. The
items of a nested `Expands.nominal` or `Expands.function` form an
application of the same root at a deeper head, read back by `takeItems`
(`nested_nominal`, `nested_function`, `take_items`). A binding is read in
its own record, which has no parameters, so its consts are `ClosedConst`.
A forwarded group gives parameters. A member's signature is read in its
interface and substituted by the introduction's forwarding
(`substitute_top`). `ItemAt` reads `referentItems`, so the items of a
`Run` wrapper are again items of an application (`referent_seats`).

**The correction.** `proof/Fixtures/ConstsTracedProbe.lean` writes
`binding B : J<Marker<2 + 2>>`, an interface `I` whose member takes
`Foo<B>`, and `fn g<interface I>`. The program is accepted, its one const
token is `B`'s `2 + 2`, its one slot is `B`'s, and `g`'s substituted
member item holds the literal 4, because `CArg.subst` folds an operation
over two literals. No source the statement named covered 4: the
[`proof` run 50622817861](https://github.com/Ming-Research/Whitefoot/actions/runs/50622817861)
at `152794d52` passed with those guards and no correction.
`ConstFrom.memberClosed` names a `ClosedConst` read in an introduced
interface and substituted by its forwarding, and `literal_of_from`
evaluates it as the closed const it is, since substitution leaves a
closed const unchanged (`GeneratedProof.const_closed`). Two other
corrections were not taken. Extending `member` to any source of the
interface is recursive, an interface can introduce interfaces of its own,
and `literal_of_from` reads one level of forwarding through
`ConstContext`. A closed const under any substitution covers more than
the probe needs.

**Qualified entries.** An entry's qualifier is no const application, so
its const items have no slot. In a binding, which has no parameters, a
qualifier names no introduction and FN-3 refuses it: the probe's
`binding C : K { run = A<5>.run; }` is refused at condition 3. A record of
the model can carry entries outside a binding. There a qualified entry
that the module check accepts selects the formal member of an
introduction (`qualified_target`), has no trailing list (condition 9), and
each const item of its qualifier is a binder's name. The source format
makes that name an IDENT (`const_name_item`), so the binder is a const
parameter, and lookup finds it or fails on a second candidate
(`binder_candidate`, `found_local`); the item elaborates to a parameter
(`binder_param`). The probe shows both sides. With the binder `n` of a
const parameter, the qualifier item expands to `.param 0`. With the
binder `N` of a type parameter and a module `const N`, the probe accepts
the program and the item expands to the literal 4, a const of no slot, but
the record is outside the source format, which `ModulesPass` requires.

**Size.** `ConstsTraced.lean` has 1,436 lines and the probe 246; the
other files of the model gain 49 lines. The estimate was 1,500 to
3,000 lines for the proof.

### The interface declaration and its definition (#1554)

#1554 set out to prove `BoundaryConstsQuiet`. Five of the model's premises
turned out wider than the specification, each shown by a counterexample in
`proof/Fixtures/RootArgumentsProbe.lean` whose guards evaluate every
executable premise of the statement. The model now follows the
specification at each, and the specification is unchanged.

1. **Record parts by kind** (`Boundary`). A bodiless interface function
   with an interface member passed `SourceFormat`, and its member's const
   root asked a question the definition did not. `SourceRecord.kindShape`
   (`TypeProof/Domains.lean`) gives each GRAM-2 declaration form its own
   parts, and `SourceFormat` carries it as `kinds`. The probe proves
   `¬ SourceFormat p` (before: run 50613551296 at `978aec0bb`).
2. **FN-3 for an introduction naming a binding** (`BindingGroup`).
   `groupFaults` checked an introduction's binders only when its path named
   an interface, and `expandParams` classed a binding introduction's
   binders by spelling. FN-3's condition 3 now refuses an introduction
   whose path names no interface (`df5ba8c61`; red before on `6b6470237`,
   run 50620361223).
3. **A function parameter's row** (`RowSplit`). MOD-15 compared a
   function parameter's signature as one flat stream, so `- 1` could move
   from a result type into the row. `effectRow` requires a row to start
   with `pure`, `reads` or `writes` (GRAM-2's `effects`, EFF-1), in
   `genericParam`'s `"fn"` alternative and in `kindShape`.
4. **MOD-15's binders in written types** (`FnParamConst`,
   `FnParamBinder`). `normalize` read a const argument's name as a generic
   binder whenever a generic of that spelling existed, function
   parameters included, and applied one-atom contract definitions to
   header types. Written types are now read through `typeGens`, the
   binder list with each function parameter's name masked, and take no
   atom (`63d2c8789`). The mask hid a function parameter's position from a
   function argument too; #1696 corrects that (see the
   [four wrong verdicts](#the-four-wrong-mod-15-verdicts-corrected-1696)).
   A clause that calls a function parameter, a function parameter's own
   clause included, renames it by its position: `NestedClause` keeps a
   definition that swaps two function parameters a clause calls rejected
   (red before on `8bb513060`, run 50630946944).
5. **A function parameter's results and its row** (`ResultRow`). With
   result names unread, an interface declaration could name a second
   result `pure`, and its definition write that result's tokens after its
   row's `pure` (guards true in run 50637821764 at `d9b259167`). MOD-15
   now compares a function parameter's signature by its parts:
   `NGeneric.sig`, an `NFnSig` of parameters, results, row, `waits` and
   clauses (`b5b864ca2`). `RowSplit` and `ResultRow` are regression
   guards at `generic 2`. The clauses were still one token stream, as on
   main, with each clause's kind and each definition's name dropped, so
   `requires x > 0` corresponded to `ensures x > 0` (`ClauseKind`, red in
   run 50745329362), and two compound definitions whose names traded
   places corresponded with their uses kept. A function
   parameter's contract is now normalized as the signature's own, by
   `contractNames` and `nclause`: clause by clause, its one-atom
   definitions erased and its contract-local binders renamed by first use.

The conformance and runs stages of the `proof` check show no verdict
moving (runs 50634732843 and 50637821764). The owner settled the draft's
wording at FN-3's condition 3 and at MOD-15's "a use of it" in
[#1307](#agreement-with-the-draft-1307).

**What #1554 proves.** `TypeProof/BoundaryConsts.lean` locates the pair,
`boundaryPair`: a caller's scope and the definition's are one declaration,
or the interface record's bodiless declaration and the definition MOD-15
compares with it. `constNameFound` reads a const name's successful lookup
off an accepted module's empty `moduleStaged`. `boundaryConstsQuiet_of`
derives `BoundaryConstsQuiet` from two statements of an
`InterfacePair`: `L3.InterfaceSlotsCovered`, that each boundary slot
asking a question at a literal vector has a definition slot asking one,
and `L3.InterfaceGroupsQuiet`, the group part of `constQuestions`. #1672
has since proved the first and #1607 the second.
`pointwise_of_flatMap` is the core of the token decoding below.

**What #1607 inherits.** This is #1554's handoff as written then; the result
is in the #1607 section below: only the group part was proved. The sizes are
guesses from reading the definitions.
- (b) Roots, 200 to 300 lines. The bodiless declaration's const roots are
  its header types, its function parameters' signature types and its const
  generics' types (MOD-7 and `kindShape` leave no others). The header
  types share indices with the definition's; the const generics' types sit
  `applicationRoots.length` further on at the definition. The cover works
  by membership, since `localConstQuestions` is a `filterMap`.
- (c) Resolution, 500 to 800 lines. Equal `identity` texts and successful
  lookups give one target and `DeclView`, or locals at one binder
  position. `resolveName` takes an alias first, then `visibleDecls`,
  whose interface record sees only its own declarations; MOD-4 refuses an
  alias a declaration would shadow; `InventoryConditionsGiveOnce` gives
  one entry per name and domain; prelude texts carry the spelling.
- (d) Decoding, 300 to 400 lines. Each type's normalized list is the
  `flatMap` of one image per token. Continuation literals (`<k>`,
  `qualifier<a>` and the `infix_op` atoms) never start an image, which
  starts with a primitive keyword, a numeral, `fn`, `[]` or a name; with
  the arity counts of `SourceRecord.arguments`, an image followed by a
  token or by the end of the list cuts at one place. The cross pair of a
  type name and a const term of one identity needs the next item's answer.
- (f) The slot walk, 1,000 to 1,500 lines, over `slotsIn`, `slotsAt`,
  `takeItems`, `constSteps`, `constItemSteps` and `stepSlot`. Observations
  that shorten it: a lookup reads no site, so firing is independent of
  sites; a binding declaration has no const locals, so a binding step's
  slot never fires; both scopes' `Clean` reports (`ArgumentHeads.lean`)
  give each interface application an introduction; with
  `moduleStaged = []`, `WrittenReports` makes a slot's receiver the type
  of the const names it holds, which MOD-15 makes equal on both sides, and
  a slot with no receiver fires only on a value fault, which fires at any
  receiver; `constParamIndex` agrees through `typeGens` given FN-3's kinds
  check of each group binder against one interface.
- (g) The group part, 200 to 400 lines: one `groupScope`, from the group
  path's identity, and the same forwarded indices.

Two cases found by reading had no counterexample then; their status after
#1607 is in its section:
- `shape` and `kindShape` give no declaration's name a token class, so the
  model admits a binding named with an IDENT, which GRAM-2 excludes. A
  type name in one header and a const term in the other could then share
  one `.ident` identity at one position, and a binding expands to several
  positions. GRAM-2's name classes in `kindShape`, with the const term's
  lookup, exclude the pair; without them the proof needs an FN-2 argument
  through group expansion.
- `groupUse` drops a generic type binder, whose class it does not admit,
  so a module-level interface or binding of the binder's spelling could
  give the two headers different `groupTarget`s. TYPE-6's `competes`
  makes the two compete, so the proof extracts that from
  `type6Inventory = []`.

### The group part of the interface pair (#1607)

#1607 asked for the five parts (b), (c), (d), (f) and (g) of #1554's
reduction, then `BoundaryConstsQuiet` and `BoundaryConstTypes`. This section
records what the work proved, what stays open, and what it learned about the
rest. The statements' status is in `Whitefoot/theorems.txt`.

**Proved: (g).** `L3.interfaceGroupsQuiet` in
`TypeProof/BoundaryGroups.lean` (705 lines; the estimate for (g) alone was
200 to 400). It reads the accepted unit's reports of both declarations
(`moduleReportSources`) and goes by the position of each generic:
- `generics_align` takes MOD-15's equal normal forms to a counterpart at the
  same position with the same kind, and `normalize_interface` takes an
  introduction's normal form to the identity of its interface's path.
- `resolve_agree` takes equal identities of two type paths of one module to
  one `DeclRef` and one `DeclView`, through `lookupIn_unique`
  (`InventoryConditionsGiveOnce`) and `Names.key_injective`; the one
  declaration gives one `groupScope`, since `scopeOf` reads only the
  program and the parameters.
- FN-3's kinds check (`group_checked`, from `Clean.groups`) gives one
  pattern of type and const binders to both introductions of that
  interface (`binder_pattern`), hence one const count per position.
- `constParamIndex` is a position only if a header's const binders are
  distinct. TYPE-6 condition 4 gives that (`constBinders_nodup`): the const
  binders are the header-scope `constGeneric` locals, which are the first
  entries of `localDecls`, and a repeat would be a `redeclaredLocal`.
  `constParamIndex_at` then reads the index as the count of earlier const
  binders plus the binder's place in its group, equal on both sides by
  `take_count`.
The pieces `position_aligned`, `resolve_agree`, `lookupIn_unique`,
`constBinders_nodup` and `constParamIndex_at` are what (f) and
`BoundaryConstTypes` reuse.

**Open at the end of #1607: (b), (c), (d), (f) and the two statements that need them.** #1659 has since proved (d), #1670 (b), #1671 (c) and #1672 (f), and #1658 the two statements, the second of them narrowed.
When #1607 ended, `InterfaceSlotsCovered`, `BoundaryConstsQuiet` (which
`boundaryConstsQuiet_of` derives from the cover) and `BoundaryConstTypes`
were open. The (g) work used none of the pieces the estimates above name
for (b) to (d), so the estimates of 2,000 to 3,000 lines for the rest were
neither confirmed nor refuted by it; the (g) estimate was low by a factor of
two, and the cover is not smaller in kind. What the reading found, for the
next attempt:
- `ConstW.toks` makes a const term not among the generic binders a
  `.path ⟨.here, [s]⟩`, so MOD-15 compares a named const by identity, and a
  numeral or operator by its spelling (`.lit`). A name in `typeGens` is a
  `.bound` index; `typeGens` holds every binder of an introduction, const
  binders included, so a const generic and a group's const binder are both
  `.bound` positions (what `constParamIndex_at` aligns).
- The cross pair of a type name and a const term of one identity is the one
  place the equal streams do not identify the written form. `identity`
  takes the first of the type, callable and value domains that resolves, and
  `declarationKey` holds a module and a spelling and no domain; `topCondition`
  lets declarations of different domains share a spelling, so a type and a
  const of one spelling in one module can share an identity text. The name
  classes of #1659 exclude it, which #1671 proves
  (`L3.interfaceTermsApart`).
- Two candidates of #1554's first questions: no counterexample was found
  here, and #1671 has since proved both absent. A generic type binder named like a
  module-level interface or binding competes with it (`competes`), and
  `shadowed` reads the module's inventory, so TYPE-6 condition 5 and
  `type6Inventory = []` exclude it for module-level declarations
  (`Side.binder_inventory`). The IDENT/TYPEID class of a
  declaration's name affects only `Path.memberQualifier?` and the cross
  pair, so it belongs to (f).
- (g) did not need either candidate: it reads the interface through
  `groupInterface`, whose result FN-3's checks make `some`.

**The binding witness.** `BindingGroup` in `Fixtures/RootValuesProbe.lean`
now checks that FN-3 condition 3 reports the introduction naming a binding
(`moduleStaged` holds a `FN-3` rejection with payload `condition 3`), so the
program fails the modules premise of both statements. The control, the same
program with the introduction naming the interface `I`, has no such
report; the pair shows the guard separates the two programs.

**`sourceRecords`.** It now also checks `kindShape`
(`Fixtures/VerdictInputs.lean`). None of its 35 occurrences needed a repaired
fixture: the proof check passed with the change.

**The names of parts (#1675).** `signature` requires the name of each
parameter and result to be an IDENT, in a header, in an interface member and
in a function parameter's signature (GRAM-2, FORM-3), and `formParts`
requires a field's and an interface member's name to be an IDENT and a
variant's to be a TYPEID. No proof here uses these: `normalize` keeps the
names as written (`NParam.name`). They narrow the theorems over
`ModulesPass` to records a source can write. The source format therefore
refuses the declaration of `ResultRow`, whose result is named `pure`, and
MOD-15's per-part comparison refuses its pair without it.

### The slot cover of the interface pair: decoding and name classes (#1659)

#1659 asked for `L3.InterfaceSlotsCovered` and proved two pieces of it; the
rest is named below, and #1672 finished it. Size of the whole, an estimate from reading `slotsIn`,
`slotsAt`, `applicationSlots`, `constSteps` and `stepSlot` against
`normalize`: more than 3,000 lines, which is more than #1554's 2,000 to 3,000 for (b), (c), (d)
and (f) together, because the two scopes `sb` and `sc` must agree in six
families before a slot of one has a counterpart in the other: the group
target of a head, the nominal and function parameters of a head, the length
of an introduction and of its forwarded arguments, the symbolic, elaborated
and indexed form of a const term, the receiver at each step position, and
the exclusion of the cross pair below.

**Proved.**
- `decode_images` in `TypeProof/BoundaryDecode.lean` (500 lines). The image
  of a written token is the normalized tokens it writes. A continuation
  literal (`<k>`, `qualifier<a>`, an operator of `infix_op`) starts no
  image, so equal streams of valid tokens split into equal images at the
  same places, token by token (`Pointwise`). It rests on `decide +kernel`
  facts about the spellings of the primitive table and the `infix_op`
  atoms (a numeral, `fn`, `[]` and `<k>` are none of them). `Valid` is a
  predicate on one token (a primitive keyword is in `primTy`, an operator
  is spelled as `infix_op`). #1670 proves that `SourceRecord.shape` gives it
  (`SourceToken.valid`).
- The name classes (`SourceRecord.nameClass`, `aliasClass`, in
  `TypeProof/Domains.lean`). `kindShape` now requires a struct, enum,
  interface and binding to be named by a TYPEID and a function and a const by
  an IDENT, told apart by the first letter [GRAM-1, GRAM-2], and
  `SourceFormat.aliases` requires an alias's `upper` flag to be true exactly
  for a TYPEID. The owner chose this over deriving the exclusion from the
  argument-kind check (decision `lean-source-typing-requires-source-records`).
  The premise narrows every theorem that reads `ModulesPass`, only to
  programs the grammar admits. `ItemFormat` and `RecordFormat` carry the same
  field, `assemble_format` composes it, and `sourceRecords` of both fixture
  files checks it. The guards in `Fixtures/RootArgumentsProbe.lean` refuse a
  lowercase struct, an uppercase function, an interface and a const of the
  other class, and an alias whose flag disagrees with its spelling; the four
  negative name guards fail on the commit that adds them before the premise
  (`0799a9001`) and pass after it.
- One fixture changed. `twoNames "data::T"` in `Fixtures/VerdictInputs.lean`
  declares a struct whose name holds a path separator, which no TYPEID does,
  to test that identities read back apart. It no longer is a source record;
  the guard now asserts that (`!sourceRecords`) and keeps the rest (the unit
  is recorded, judged clean and its identities read back). No other
  fixture needed a repair: the proof check passed on `41623a577`.

**The three cases of #1554's questions.** #1671 has since made each a Lean
lemma (its section below).
- A type binder named like a module-level interface or binding: excluded by
  TYPE-6 condition 5 and `type6Inventory = []` (`Side.binder_inventory`).
  For an alias of that spelling MOD-4's `aliasCollision` reads
  `(p.view f).locals`, which holds a header's generic binder in the type
  domain (`DeclView.localDecls`): the guards after `program` in
  `Fixtures/ConstSources.lean` (`alias A = I;` beside `Holder<A, ...>`) show
  the binder in `locals` and MOD-4's only rejection, `a local declaration
  would shadow the alias`. `Side.binder_alias` proves it for every
  accepted declaration.
- A declaration or alias name without a class: this was a gap of the model,
  not of the draft. A record can hold an alias `foo` flagged upper, which
  `aliasTarget` resolves in the type domain, so a const term `foo` and a type
  `Foo` get one identity text (`declarationKey` ends with the target's
  name). GRAM-2 cannot write that program, so the draft's wording is not at
  fault; the premise above closes the gap.
- The cross pair of a type name and a const term: with the name classes a
  type path ends in a TYPEID spelling and a const term in an IDENT, a
  declaration key ends with the declaration's own name, a lowercase alias
  binds only functions and consts and an uppercase alias only type-domain
  declarations, and a prelude name is read as written. So their identity
  texts differ (`terms_apart`).

**Remaining stages, in order.** The roots of `dI` and `d` and the
`takeItems` correspondence are proved (#1670, the next section), and so are
the six agreement families above and the exclusion of the cross pair (#1671,
the section after it). The congruence of the slot walk,
`L3.interfaceSlotsCovered`, is [#1672](#the-slot-cover-of-the-interface-pair-the-walk-1672).
`boundaryConstsQuiet_of` is unchanged, and `boundaryConstsQuiet` (#1658) applies it.

### The slot cover of the interface pair: roots and items (#1670)

`TypeProof/BoundaryRoots.lean` (877 lines; the estimate was 400 to 800) reads
MOD-15's equal normal forms back to what the two headers write. The model's
definitions are unchanged.

- `TokRel` relates two written tokens that name the same things, each read
  with its own identities and its own `typeGens`: equal keywords; names with
  one argument count that are binders at one position or paths of one
  identity; const arguments with related terms and one operator and mode;
  function arguments of equal counts whose callables are function parameters at
  one position or paths of one identity (#1696); `.run`. The cross pair
  of a type name written alone and a const argument that is one name has two
  constructors of its own, because their images can be equal. #1671 excludes
  it from the name classes (`L3.interfaceTermsApart`). `tokRel_of_images`
  derives the relation from equal images, with `SourceToken` on both sides.
- `SourceToken` is what `SourceRecord.arguments` requires of one token. It
  gives the `Valid` that `decode_images` needs, so no validity premise is left.
  It is in `TypeProof/SourceTokens.lean`, which `ModuleResolution.lean` and
  `ForwardedTokens.lean` read too, in place of a token walk of their own.
- `rootsCorrespond`: for an `InterfacePair`, the root of `dI` at `root` is
  written at no statement, and `d` has a root related to it by
  `Pointwise TokRel`, at `root` for a header type and at
  `root + d.applicationRoots.length` for a const parameter's type. It also
  gives `SourceToken` for every token of both roots, which the exclusion of
  the cross pair reads.
- `takeItems_rel`: at one fuel and count, `takeItems` on two related streams
  is `none` on both, or gives items and a rest related token by token. It
  holds for every relation that keeps the child count (`TokRel.inner_eq`), so
  a relation without the cross pair can use it too. `takeItems_rel_length`
  is the form at the fuel `ts.length + 1` the slot walk uses.

The proof check passes on `5ca238644` (run 51037218489). The two runs before
it (51035948196 and 51036786434) failed on names already taken and on one
step of `function_parts`; no statement had to change.

### The slot cover of the interface pair: the two scopes (#1671)

`sb` is the scope of the interface declaration `dI` and `sc` that of the
definition `d`. #1670 relates their written tokens; this part proves that the
two scopes read related tokens alike. No statement turned out false, and the
model's definitions are unchanged.

**Proved**, as closed statements over an `InterfacePair`:
- `L3.interfaceTermsApart`: a type name of one header and a const argument's
  name of the other never have one normal form, in both directions.
- `L3.interfaceHeadsAgree`: related type names have one `groupTarget` and one
  `nominalParams`; related function arguments have one `functionParams`; the
  related items of an introduction select the introduction at one position,
  and `forwardedArgs` has one length there.
- `L3.interfaceConstsAgree`: for two related const arguments with one
  receiver, `slotQuestion` is `some` at the same literal vectors, of any
  length.

They take as premises that the lookups of the names succeed (`TypeRead`,
`FnRead`, `ConstReads`), because two failed lookups say nothing about each
other's identity. `typeRead_of_head`, `fnRead_of_selected` and
`constReads_of_root` give these for an accepted declaration.
`fnRead_of_selected` starts from `ArgumentExpansion.Selected` with items; the
alternative `MissingTable` of `raw_selection` is excluded by #1672's
`raw_selected`.

**Two layers.** `TypeProof/BoundaryNames.lean` (2,308 lines) is the only file
of the two that takes an identity text apart. It reads the normal form of a
type, const or function name back to what chapter 6's lookups find
(`TypeImage`, `ConstImage`, `FnImage`), and gives one lemma for each role
that two related names have: `types_same`, `consts_same`, `functions_same`,
and `names_apart` for a type name beside a const term.
`TypeProof/BoundaryScopes.lean` (1,107 lines) computes from their conclusions.
The corrected MOD-15 comparison (#1696) changed the proofs of the first file
and the premise of a function argument's lemma `functions_agree`, which was
that the two identities are equal and is now that the two callables are
related tokens.
The two files are longer than the 2,000 to 3,000 lines once estimated for
(b), (c), (d) and (f) together.

What the proofs rest on:
- A binder's spelling is taken by no alias that binds a target
  (`Side.binder_alias`, MOD-4) and by no nominal declaration of its module
  (`Side.binder_inventory`, TYPE-6 condition 5) or of PRE-1
  (`Side.binder_prelude`, condition 3).
- The first of these answers O5562: the `locals` of a record's view do hold
  the generic binders of its headers. They map `localDecls`, which starts
  with the header's binders (`binder_recordLocal`).
- Comparing two identities needs only that a module's key starts with `:`
  and a prelude identity with `p`, and `Names.key_injective`. No further
  prefix freedom of `declarationKey` is needed.
- `Params` is arbitrary, so it can list a function's spelling as uppercase.
  A type of the module can then share it, and the function argument has the
  type's key as its identity (`FnImage.prel`).

**Four wrong MOD-15 verdicts on function arguments.** A probe put a function
argument in a parameter's type and compared the two headers. It ran on
`54dba35a0` (run 51035810752, removed in `ef7082ebe`), and its controls gave
the expected verdicts:

| Function argument in `dI` and in `d` | Expected | Model |
| --- | --- | --- |
| `B::run` and `C::run`, the module having a `run` | refused | accepted |
| `B::run` and the module's `run` | refused | accepted |
| two function parameters, swapped | refused | accepted |
| one function parameter, renamed in the whole header | accepted | refused |

The normal form of a function argument was its path's `identity`, which knew
neither a group's member nor the position of a function parameter. The
statements above hold all the same: `functions_agree` is about arguments that
find an ordinary function, and a function argument contributes only
`ConstStep.other` to a slot's steps. #1696 corrects the comparison, in
[a later section](#the-four-wrong-mod-15-verdicts-corrected-1696).

**Guards.** `TwoScopes` in `Fixtures/RootArgumentsProbe.lean` holds an
accepted pair that names its struct and const through different aliases and
its binders differently. The two scopes give one group, parameter list and
introduction, and ask alike at two vectors. In the control the definition's
alias names another const: MOD-15 reports `parameter 1` and the questions
differ. Two more programs break one premise each: an alias flagged against
its spelling gives a const term a type's identity, and a type parameter named
like the module's interface is reported under TYPE-6 condition 5 while
`groupTarget` still finds the interface.

The proof check passes on `b9e371018` (run 51045946324).

### The slot cover of the interface pair: the walk (#1672)

`L3.interfaceSlotsCovered` proves `L3.InterfaceSlotsCovered` with no premise,
and the theorem table lists it as `proved`. `boundaryConstsQuiet` (#1658)
composes it with `L3.interfaceGroupsQuiet`.

**The module graph has no cycle.** The walk reads a header's names in the two
scopes, so it needs their lookups to succeed. #1671 gives that for an
accepted declaration except for a function argument with items, where
`raw_selection` leaves the alternative that the function's table is missing.
Excluding it takes the expansion of the argument, `ArgumentExpansionExists`,
which rests on `BindingCycleChecks` and so on `Modules.AcceptedGraphAcyclic`.
`Modules/Acyclic.lean` (441 lines) proves the latter from graph formation. A
module's rank is its package's place in the order in which formation finished
the packages, with the library first, and then its row's place in the
package's graph record. A row names only earlier rows of its own graph or
modules of packages its own binds, which are finished before it, so each dependency
has a lower rank (`step_below`) and a path cannot return to its start.

Seven statements that had this one premise left are then proved and listed:
`BindingCycleChecks`, `ArgumentExpansionExists`, `ParameterHeadExpansions`,
`ConstApplicationExpansions`, `WrittenCyclesStayInModule`, `GeneratedFinite`
and `InstancesFinite`. The fixture `libraryBackEdge` is the program that
formation of the root graph alone would accept with a cycle.

**The walk.** `TypeProof/BoundarySlots.lean` (489 lines) has three steps.
- `root_reads`: the lookup of every type name, function argument with items
  and const term in a root of an accepted declaration succeeds. A function
  argument is `raw_selected` in `ArgumentWitnesses.lean`.
- `slotsIn_rel`: where two token streams are related position by position,
  each slot of the first has a related slot (`SlotRel`) in the second. It
  states neither the order of the slots nor the converse. `Agree` holds what #1671 proves
  about one pair of tokens. The induction goes through `itemSteps_rel` (a
  written item gives equally many steps: a const, an introduction with its
  forwarded members, a binding with the positions of its interface, or an
  item without a const), `constSteps_rel`, `stepSlot_rel` and `slotsAt_rel`.
  A step through a binding reads the same binding scope from both sides, so
  its two slots have one value and one source.
- Related slots ask at the same vectors. `SlotRel` has two cases. For slots
  written in the two scopes with related const arguments this is #1671's
  `interfaceConstsAgree`. For slots that one position of one binding
  supplies, with equal receiver, source, point and value, it is
  `question_site`: the sites of the two uses do not matter.

`rootsCorrespond` now also says that the definition's counterpart of a root
is one of its header roots or const parameter types, so the two cases meet
the same `root_reads`. The definition's const parameter types stand after the
applications its body writes, and the cover works by membership, so the
shifted index does not matter.

**Guards.** `EveryKind` in `Fixtures/RootArgumentsProbe.lean` is an accepted
pair with a slot of each kind: a parameter's own application, an
introduction's const, a const that a binding supplies, an item of a function
argument, and the type of a const parameter. A call in the body moves the
last from root 6 to root 7. The guards check the place and the origin of
every slot and which slots ask at three vectors. In the control the
definition's alias names another const: MOD-15 refuses it, the interface
declaration asks at `n = 0`, the definition does not, and the cover fails.

### The four wrong MOD-15 verdicts corrected (#1696)

The four programs of the table in the
[section on the two scopes](#the-slot-cover-of-the-interface-pair-the-two-scopes-1671)
are guards of `Fixtures/HeaderFunctionArguments.lean`, written in the source
format and with no other report of chapters 5 and 6. Before the correction
they gave the verdicts of the table, and so did seven more guards (red in run
51101055545 on `668506765`):

| Program | Expected | Model |
| --- | --- | --- |
| `S<fn B::run>` and `S<fn D::run>`, `D` an alias of `B` | corresponds | refused |
| `S<fn I::run>` and `S<fn J::run>`, two introduced interfaces, beside a function `run` | refused | corresponds |
| `S<fn S::run>` and `S<fn N::run>`, a struct and an unknown name, beside a function `run` | FN-3 | no report |
| `const item: S<fn B::run> = S::<fn B::run>(..)`, without a function `run` | accepted | refused |
| the same with `N` in the initializer, and with `N` in both, beside a function `run` | FN-3 | no report |

**Causes.** `resolvePath` resolved a path without a module root by its last
component alone, so `B::run` and `N::run` found the function `run`. The
constant's initializer looked a member up as an ordinary function, which only
that defect let succeed. A function parameter's name was masked in a header's
types.

**Corrections.** `resolvePath` resolves such a path only when it is one name.
`identity` gives a member or a variant the identity of its group or enum with
its own name. `typeGens` holds a function parameter as `functionBinder`, the
name after a `#`, which no name token starts with, and `callableTok` reads a
function argument written alone as that binder. `initializerFunctionsResolved`
uses `fnArgTarget`, which knows members.

**Clauses and rows.** They renamed over one list of plain spellings, so a
value that shares a function parameter's spelling was read as that function
parameter [TYPE-6]. `requires n > 0` beside `fn n` corresponded to `requires m
> 0` beside `fn m`, for `f(n: u64, m: u64)`, and `requires n > 0` beside
`fn n, const n: u64` did not correspond to the same clause beside `fn a, const
n: u64`. Rows and a function parameter's own signature had the same defect.
`normalize` now reads the whole signature with one list, the one written types
use. `markNames` finds a clause's callables by their place in the written
tokens: after `fn`, or before `(` or `::`, a range clause's name excepted. A
row names no callable. The guards are in the section "Clauses and effect rows"
of `Fixtures/HeaderFunctionArguments.lean`. Nine of them were red on the model
before this correction (run 51161414175 on `72c85575c`), and all pass after it
(run 51161417499 on `2f53a72e1`).

**Names of one clause.** The name of a range clause was read as a const
parameter or a contract definition of its spelling, though it is an invariant
name [TYPE-6, REL-3], so renaming only the other one was refused (three guards
of `Fixtures/HeaderFunctionArgumentsTesting.lean`, red in run 51174306872 on
`4c26c8b0b`). `rangeName` marks it. A range variable or a route's binder was
numbered over the whole contract, so two clauses that both bind `x` differed
from two that bind `x` and `y`; `Names.inClause` numbers them in their clause.
A one-atom definition of an earlier one-atom definition stopped at the earlier
name; it is now followed to its atom. The guards for these are
red on the model before the correction (six with the three above, run
51178042355 on `406f3b77c`) and pass after it (run 51178039344 on
`3a930f0bb`).

#1307 changed two of these: a one-atom definition may be a place, and a
range clause's name is compared as written
([Agreement with the draft](#agreement-with-the-draft-1307)).

The comparison stays on the written form: `S<fn B::run>` and `S<fn h>` differ
although `B` selects `h`, since an implementation repeats the interface's
header [MOD-15].

**Proofs.** No statement of the theorem table changed, and `FnRead` is as it
was. `TokRel.fnArg` now relates two callables by `StokRel`. A function
argument that finds an ordinary function is no function parameter, which would
compete with it (`Side.callable_path`), so `functions_agree` still compares
identities. `member_unresolved` holds for every member path. The proof check
passes on `37d8f8a94` (run 51104234551).

### The two boundary statements (#1658)

`TypeProof/BoundaryTypes.lean` proves both. `boundaryConstsQuiet` applies
`boundaryConstsQuiet_of` to the slot cover and the group part.

**`BoundaryConstTypes` was false as first stated.** It asked that the
definition and the interface declaration expand to one const parameter type at
each position. The record formats and the modeled chapters let a const
parameter's type be any type, a nominal with const arguments included.
`elabCTerm` keeps the written name of a named const below zero, since no
literal argument holds its value. In `NegativeConst`
(`Fixtures/RootArgumentsProbe.lean`) the interface record writes `const base:
i32 = -1_i32;` and `fn f<const n: i32, const q: Counter<n + least>>()`, the
definition `Counter<n + low>`, and `least` and `low` are two aliases of
`base`. At `8d05ed8cf` MOD-15 found one header and no judgment of the module
reported anything, but the two types of `q` held `.named "least"` and
`.named "low"`. With `base` at 1 they were equal. The guards passed there
([run
51097503361](https://github.com/Ming-Research/Whitefoot/actions/runs/51097503361)).

**That counterexample is gone since #1738.** CONST-1 condition 4 now judges a
term outside `u64` at the const argument that writes it, beside a const
generic too. The module of `NegativeConst` is refused at both headers, so it
no longer passes the modules premise, and the fixture's guards state those
two reports.

**The statement now speaks of integer types.** At each position one of the two
has a const parameter of an integer type exactly when the other has one of the
same type. Its one reader, `Facts.constInteger`, already holds that the
receiver of a supplied argument is an integer type, so it loses nothing.
The statement stays narrow after #1738: the wider one would need two related
written types of any form to elaborate alike, for a fact nothing reads.

**The proof.** An integer type elaborates only from one primitive token
(`prim_of_int`), which MOD-15's normal form keeps and every scope reads alike.
`InterfacePair.params` then relates the two expanded lists position by
position: a group introduction's parameters come from one interface scope and
one pattern of binders, and the other kinds give one parameter each.

### Layout cycles (#1064)

The questions are whether a walk decides both returns to its start and
cycles reachable below it, and whether its report meets TYPE-2 condition
4 together with MOD-8. Compare with the steps of the layout row and
the written fields in record order. A missing return, a return through
a fixed pair, a prefix in the cycle, a different eligible field, or a
module verdict changed by a foreign implementation rules out a design.
The tests here use the draft model's records, not the Rust compiler.

#### The path and the two queries

[The first run](https://github.com/Ming-Research/Whitefoot/actions/runs/50569067467/job/156036504729)
at `2f935334d` failed the guards in `Fixtures/TypesTesting.lean` at 67
and `Fixtures/Chapter6Testing.lean` at 128 and 134. Root stores D2 of
Root. D10 takes one step to its argument, and each earlier declaration
takes one plus twice the next length, so the first return takes 512
steps. The other failures were the closed reset in `Reset<T>` and the
site of the second `next` of two enum variants. The chain ending at
u8 and the reset behind Box passed. The earlier comparison in
[A path, a row and an instance](#a-path-a-row-and-an-instance) explains
the distinction between scope depth and field count.

The [comparison for #1063](https://github.com/Ming-Research/Whitefoot/actions/runs/50567827070/job/156032620711)
at `8a522128e`, `Fixtures/ModuleLocality.lean`, kept Start and all its
wrappers fixed. Changing one private field of another selected module
from u8 to six nested Options of u8 gave
`(65, 3, none, some 512, none)` and `(65, 7, none, some 512, some 512)`
for key count, field depth, the reference walk at 511 and 512, and the
decision. The expression in `Declarations.lean` gives 66 × 5 = 330 and
66 × 9 = 594. Neither projecting away the private field nor increasing
that multiplier establishes completeness.

[The combined run](https://github.com/Ming-Research/Whitefoot/actions/runs/50571375666/job/156043873072)
at `134fae282` failed the build and the runs stage. In
`Fixtures/ModuleLocality.lean` the deeper variant gave exactly the
expected site, Start.next. The shallower variant failed at 107 and
the comparison of both reports failed at 111. The checks on the
selected modules and the client's view passed. The retained guards compare
the entire report on both variants against the sequence of owners built
by the doubling recurrence below.

In the same build the finite trial in `Fixtures/LayoutCycles.lean`,
lines 134–196, passed its guards. It expands a full type once, putting
its children ahead of pending siblings with a reversed list of indexed
steps. An incoming edge is checked against its own ancestors before
consulting the visited list. Exhaustion of the trial's 20 removals
fails either expectation. These are small comparisons only.

| Input | Return to the start | Any cycle below it |
| --- | --- | --- |
| S of T storing S of u8 | none | one prefix edge, one S owner |
| S with first field C, second field S, and C storing C | S at index 1 | C at index 0 after one edge |
| S of S of u8, S storing its parameter | untested | none |
| S of T storing Box of S of u8 | untested | none |
| Two byte fields | untested | none on revisiting the byte |

The earlier `layoutFollow` trial detects a declaration hit without
expanding a long chain. A hit in a closed reset does not tell which
instance returned. To use that summary for both queries would require
retaining and composing witnesses through parameter exits, then
recovering the actual field ordinals and substitutions. The walk in
`LayoutSearch.lean` keeps them directly. It stores the reached instances
and paths, which can be much larger than a declaration summary. Even
the report of the long return needs every nominal occurrence.

#### Cost of the layout witness

For the `nestedLayout` family in `Fixtures/ModuleLocality.lean`, let
`n` count the wrappers including the last one that stores its parameter.
One wrapper takes one step to its argument. Adding a wrapper changes
that length from `h` to `1 + 2h`. Including `Start.next`, the first
return therefore takes `2^n` steps. Every instance on this path has
one successor. A repeated instance before that return would trap the
walk in a loop missing Start, so all `2^n` owners are distinct as
instances. At nine wrappers, site selection can use ten source-field
keys, while `cycleNames` still emits 512 entries.

This exponential growth conflicts with the design decision
`checking-work-never-grows-exponentially`. Even a compact detection
summary would have to produce the ordered TYPE-2 payload on this
rejection. In `layout-expansion-cost` version 1 the architect chose
option 1 for the owner. The model keeps the complete witness under the
current draft. Both time and space can grow exponentially despite the
termination proof. As recorded in `001b12bc0` and
[Cost of visiting instances](#cost-of-visiting-instances), the separate
expansion work following #1088 owns the structural restriction and the
cost proof for both accepted and rejected programs, including obtaining
the rejection witness. No additional restriction or budget enters this
layout judgment.

#### The module and the field

Here is the source sketch of `client` in `Fixtures/LayoutCycles.lean`.
The graph lists data before the root, which depends on data. The
interface `data/module.wfm` declares Wrap.

```whitefoot
public struct Wrap<T> { value: Option<T>; }
```

The implementation `main.wf` supplies the type that closes the cycle.

```whitefoot
struct S { w: pkg::data::Wrap<S>; }
```

In the combined run the single-successor checks gave
S → Wrap<S> → Option<S> → S. Wrap<T> itself reaches Option<T> then T
and stops. The lookup at `value` found the prelude Option. Both `w`
and `value` qualify and data's interface comes first by MOD-2, even
though its field has the larger byte offset. Replacing S as the
argument by u8 gives acceptance and leaves data's `ScopeView` unchanged.
The guards at 78–85 confirmed that the old model reported at `w` with
the names S, Wrap, S and that a direct self-field got no repair. The
requirements at 61 and 72 failed. The first run of the site example
at `af73bcb56` also lacked the fixture import. Coverage passed after
the import in [the second run](https://github.com/Ming-Research/Whitefoot/actions/runs/50570908895/job/156042387252).

The original `LayoutCyclesBelow` equates the reporting module with
the selected field's module. Every return here must include
`Wrap.value`. The forward direction would therefore require a fault in
data. In the byte variant there is no cycle anywhere, so the converse
permits none. This contradicts the equal-view requirement of
`Chapter6ReadsOnlyInterfaces` for a faithful module check. A source
verdict belongs to the module checking its own starting declaration.
Its diagnostic can point into a dependency's interface. Keep the
global comparison of the fields of the cycle and separate the two
module arguments. Selecting only a local field would pick `w`.

The original `CycleReport` also conflicted with TYPE-2's Rejection
line. Equality to `condRej` forced `repair := none` by `Typing.lean` and
`Modules/View.lean`. `CycleDiagnostic` requires the same rule, condition,
site and ordered names and a present repair, represented by `Repair.given` in
`Judgments.lean`. DIAG-5 owns the alternatives. The reset guard at
`2f935334d` also forced absence and has been corrected accordingly.

#### Repeated fields in one report

The two existential tests of `CycleField` in `TypeProof/Domains.lean`
can use different steps. One asks whether a program declaration and
field ordinal occur together on the cycle. The other asks whether a
name in that source field resolves to any nominal identity on the
cycle. Neither test counts occurrences or compares actual arguments.
The payload `cycleNames` does count occurrences and preserves order.

After splitting off the prefix, `LayoutReports.lean` uses the complete
indexed cycle for replay and the payload. For site selection alone,
`identities` and `keys` collect distinct nominal identities (including
prelude owners) and distinct pairs of program identity and field
ordinal. Both preserve first occurrence order.
Each pair contributes every matching original declaration record with
that ordinal, in record order, even on raw inputs with duplicate keys.
`fields` resolves the field in each such record once. The fold in
`first` compares eligible fields by record ordinal and start byte,
keeping the first candidate on a tie.

In `Fixtures/ModuleLocality.lean`, `nestedLayout` has one field each
in Start and D0 through D8. The 512 steps therefore give ten distinct
field keys before name resolution. D8 writes only T. The report still
needs 512 ordered owners after the condition. These counts follow
from the fixture, without a timing claim. Keeping the two lists costs
space and membership checks even if all the fields are distinct.
[The reporting proof](#reporting-proof-1564) gives the two membership
equivalences with `CycleField` and the minimum the fold keeps. For
#1558, compare corresponding records in order
within each key so the choice on ties is preserved.

#### What supplies termination

`PartTypesFinite` gives a proposition with an existential list.
`GeneratedProof.level` enumerates vectors of subterms and
`GeneratedProof.Bounds.height` uses classical reachability. Computing
the whole product just to count pending work would include combinations
no field asks for. A proof of finiteness can instead justify recursion
on the actual worklist, provided it also covers raw inputs.

The original premises of `LayoutCyclesBelow` do not give that last
fact. At `134fae282`, lines 87–132 of the trial, the hand-built Grow
record has a field `more` of type Grow<Grow<T>>, a field of type T and
an incomplete use of Missing. The guards checked the one selected
module, clean TYPE-6 inventory, failure of source shape and argument
checks, unique identities and texts, and the projected fields. The
fixed declarations are the usual prefix (see the fixed-field proof in
`TypeProof/ModuleFields.lean`). The only added declaration takes one
type parameter and no consts. Both applications use that arity, the
only parameter is 0, and the failed elaboration contributes unit by
`elabTy!`. The Lean example in `Fixtures/LayoutCycles.lean` proves
`Declarations` for that projection, including the fixed prefix.

Recording the first field in main.wf gives an FN-6 report. Moving
only its recorded site outside the unit gives none. The file filter
in `moduleStaged` at that revision explains the difference. At every
argument X the first step from Grow<X> adds one Grow and the second
selects X. The first two expansions and the two-step return were
checked. Induction on the number of first steps gives unbounded
nesting. A traversal skipping the growing field would miss the only
way out of Grow<T> onto a cycle. This refutes the inference to finite
instances and to `Formed`. It does not show that a parser emits this
record or that every algorithm for the raw cycle question is impossible.
The trial comparisons that asserted defects remain at that commit.

#### Which module reports a recursive argument

Removing the incomplete field leaves `Grow<T>` with `more: Grow<Grow<T>>`
and `value: T`. The hand-built record in `Fixtures/LayoutCycles.lean`
keeps the site of `more` in `data/sign.wf` and the declaration in
`main.wf`. All names are single names, so `SourceRecord.paths` needs
no qualified use. The guards check source shape, paths, TYPE-6, the
argument check, the two-step layout return and the exclusion of `more`.
The site alone cannot establish which module supplied the argument.
At `ef2e5be3f`, `moduleStaged` selected FN-6 reports by membership of
the site file in the module's records. The two cases for
`checkGrowthOwner` distinguish a file absent from the unit from a file
belonging to another selected module.

At `ba0bd5b33`, `moduleChecks` built FN-6's graph from its suppliers'
templates, all unit modules in `moduleStaged` and the target alone in
`ModuleInput.checks`, and `fn6Faults` judged only the edges whose source
was a declaration of the module being judged. The written graph of
[#1060](#the-written-graph-1060) replaced that reader. `moduleChecks`
now reads `WrittenGraph.build` over the judged module alone, the
single-module dependency relation of `GraphDecides`, so a dependency
belongs to the module whose scope writes it, whatever file its recorded
site names. Both cases of `checkGrowthOwner` pass with that graph. A written
cycle stays in one module under the premises of
`writtenCyclesStayInModule_of_lookup` in `TypeProof/WrittenCycles.lean`,
so the unit-wide graph returns along the same paths.
`ModuleRecursionSources` states the equality of the two readers' reports
as `Recursion`; #1561 proves it ([below](#fn-6-on-a-restricted-input-1561)).
The rejection retains the supplied site.
Both cases with complete fields have an FN-6 rejection in the declaring
module, so neither witnesses a missed cycle under `PassesFN6`. The raw
layout search still records the obstruction independently of that
rejection.

#### FN-6 on a restricted input (#1561)

`moduleRecursionSources` in `TypeProof/RecursionSources.lean` proves
`ModuleRecursionSources`: on a checked unit, for each unit module `m`
with `Lookups`, FN-6's report list from `m`'s restricted input equals the
original program's, element by element. It does not use the restricted
judgment's success, so it gives more than both lists being empty.

**A defect found first.** `WrittenGraph.templates p ms` kept
`p.unitModules.filter ms.contains`. The restricted input of a library
module that a source bundle selects does not contain the bundle's records,
which select that module, so its own unit list lacks the module and its
FN-6 graph was empty. `RecursionInputs.growsInX` in
`Fixtures/RecursionInputs.lean` puts
`struct P<T> { rest: Box<P<Option<T>>>; }` in the interface of such a
module `x`: the original judgment reports FN-6 and the restricted one did
not ([run 50637507910](https://github.com/Ming-Research/Whitefoot/actions/runs/50637507910/job/156249999869)).
`templates` now reads the modules of `ms` directly. Composition passes
`p.unitModules`, so its result is unchanged; `mem_templates` and
`mem_build` take the premise that `ms` lists unit modules. With the
correction reverted at `8a1cea110`, the guards for `growsInX` and the
forwarding chain below fail ([run 50843322687](https://github.com/Ming-Research/Whitefoot/actions/runs/50843322687/job/156920958180));
with it they pass ([run 50851541453](https://github.com/Ming-Research/Whitefoot/actions/runs/50851541453/job/156949620888)).

**Route.** Write `onto q sc` for a scope read in program `q`.
`TypeProof/RecursionGraph.lean` shows that `build`, its requests,
supplies and `faults` commute with reading every template's scope in
`q`, given that each template writes the same edges and calls the same
formals there (`Same`) and that headers agree; `restricted_faults`
concludes the equality of the report lists. `TypeProof/RecursionReads.lean`
proves those premises at every kept scope from #1557's readers:
`lookup_onto`, `groupTarget_onto`, `introductionOf_onto`, `const_onto`,
`ty_onto`, `fnArgTarget_onto`, `fnBinders_onto`, `scopeOf_onto`,
`groupScope_onto` and `Reached.kept`. `FullArguments.read` carries over by
induction on `Expands`, since every token a kept declaration writes is
covered in its record. `TypeProof/RecursionSources.lean` maps the
templates of `[m]` from `Lookups.own` and keeps every built dependency's
scopes. No fallback was needed.

**Elaboration.** Once `templates` iterated `[m]` directly, unifying
`GraphOps.faults decision` with `faults`, or a `ModuleChecks` field with
`faults`, unfolded `faults` and timed out (`Graph.lean`'s `decides`,
[run 50843323572](https://github.com/Ming-Research/Whitefoot/actions/runs/50843323572/job/156920996803)).
Rewriting with the definitions' equations first removed it. Likewise
`rfl` between two `Discovery.through none` terms made the kernel compare
their unreduced readers and time out; the equations of `through` close it.

**Cases.** `Fixtures/RecursionInputs.lean` compares the restricted and
original FN-6 lists for every unit module and checks each report:

- `growsInX`: one report in `x`, at the field's type.
- `forwardsInX`: #1060's `nestedRecursion` (`f` passes itself to `h`, `k`
  forwards it back through its formal `work`) in a bundle-selected module
  `x`: three reports in `x` at the supplying call, one per changed
  argument, and none in the bundle module.
- `twoModules`: the root module writes `g<T>` calling `g::<Option<T>>`
  and passes its own function to module `data`'s generic `apply`: one
  report in the root module, none in `data`.

`Fixtures/LayoutCycles.lean` checks the same equality for `outside` and
`foreignSite`, whose recorded sites name a file outside the unit or
another module's file.

#### A const parameter inside a recursive type argument

The source sketch below corresponds to `constLayout` in
`Fixtures/Chapter6Testing.lean`. The Lean record ran through `runProbe`.

```whitefoot
struct A<const n: u64> { b: B<n, A<n>>; }
struct B<const n: u64, T> { a: A<n>; }
```

The [regression run](https://github.com/Ming-Research/Whitefoot/actions/runs/50581518023/job/156075513194)
at `97fee8e36` returned `accept`. The reference walk returned to
`A<n>` through `B<n, A<n>>` in two steps. The guarded walk recorded
the excluded field `b`. The old FN-6 check counted only type parameters
inside the argument `A<n>`, so it missed the const parameter and
admitted the edge. This left the program without either rejection.

The projected type check in `TypeArguments.lean`, `Ty.closed`, served
both the old `EdgeArg.admitted` and `LayoutSearch.typeOK`. It checks
the const expressions at each nested nominal using `CArg.closed`. The
written graph's `admitted` uses `Argument.closed`, which descends into
the same const expressions.
FN-6 must reject the open argument at `A.b` with a repair. Changing
the inner argument to `A<2>` permits this edge under FN-6 and leaves
the layout cycle for TYPE-2 to reject.

In `threeNominals` the written cycle is A → B → C → A. The last
field stores a Box, so only FN-6 rejects. The [first report](https://github.com/Ming-Research/Whitefoot/actions/runs/50584836879/job/156085721511)
gave A, B and the argument `Array<u8, N0>`, losing C. At `ba0bd5b33`
`fn6Faults` started the breadth-first walk `bindingCycle` at each
edge's destination and searched for its source. The written graph
takes the return route from `GraphPaths`, and `report_sound` gives the
closed sequence of names in `ReportsChange`, including both occurrences
of the source for a self-edge. The final entry is the compact form
`ArgumentTable.render` of the changed argument, so the regressions for
`threeNominals`, `constLayout` and `checkGrowthOwner` compare that form.

#### Which declaration supplies a dependency

`Inventory.find?` in `Types.lean` selects the first row with the
requested identity. `layoutFieldSteps` follows that choice through
`declOf`. The projected dependency graph must do the same at every
vertex, including intermediate vertices of a return path. A missing
key has no outgoing arcs. The raw comparison for #1558 has no
uniqueness hypothesis.

At `5557cbda4`, `Fixtures/TypesTesting.lean` compares these inventories
using the reference layout operations. The first has the first two
rows. The second appends the last row.

| Declaration | Field type |
| --- | --- |
| `A<T>` | `B<B<T>>` |
| `B<T>` | `B<T>` |
| `B<T>` | `A<u8>` |

Both take `A<T>` to `B<B<T>>` and the latter to itself. Moving the last
row ahead of the first B changes the successor of `B<B<T>>` to `A<u8>`.
The added guards passed in [run 50573668826](https://github.com/Ming-Research/Whitefoot/actions/runs/50573668826/job/156051095118).
The build still failed the same seven baseline guards.

Taking arcs from all rows would add a path from B to A only in the
appended case, excluding A's field because the outer B receives `B<T>`.
The production guards require `fieldBlock` to retain A's field in both
inventories and `search` to recover the same one-edge prefix and
one-edge cycle. The `viaC` case varies a shadowed intermediate row and
checks the recorded path back. The separate `CycleField` judgment considers every
matching original source record when choosing the diagnostic site.

#### Agreed scope and division of piece 16

On #1064 the architect chose option 1 for `cycle-contract` version 1
and option 1 for `split` version 2.
The [baseline at 09cbc6cc2](https://github.com/Ming-Research/Whitefoot/actions/runs/50571820471/job/156045300097)
had seven failing guards across TypesTesting, Chapter6Testing,
LayoutCycles and ModuleLocality. The runs stage repeated the two
ModuleLocality failures.

`LayoutCyclesBelow` retains its inputs. For a cycle below an open
nominal, the forward conclusion gives a report in the module checking
that nominal or a recorded obstruction on an inventory that is not
`Regular`. The obstruction identifies a reachable owner, an original
field ordinal, a nominal occurrence at the head or inside the field
type, its non-bare argument containing a parameter, and a written
dependency path back to the field's declaration. It witnesses why
the finite traversal excluded the field. It proves neither infinite
growth nor absence of a cycle.
Only a real cycle justifies a TYPE-2 report, including on raw records.
The regular-input corollary yields the report without this alternative.
`LayoutCycleDecides` keeps its original type.

1. **#1064** corrects the executable walk and report, proves termination
   on arbitrary inventories, and checks the regressions. It states the
   next three obligations and proves their implications to the two
   shared results in `TypeProof/Cycles.lean`. Termination uses none
   of the three premises.
2. **#1562, `LayoutFieldsRetained`**: regularity rules out any
   exclusion. `layoutFieldsRetained_of` proves it from three premises
   ([Field retention](#field-retention-1562)).
3. **#1563, `LayoutSearchExact`** must prove replay, completeness for retained steps, the
   reachable obstruction alternative for missed cycles, and agreement
   under equal relevant inputs. It treats exact returns and cycles
   reached through a prefix separately.
4. **#1564, `LayoutReportsExact`**: a selected replayable cycle gives the
   required staged diagnostic and every report comes from such a
   cycle. It covers positions, repairs and agreement under equal
   resolved fields and source order. `layoutReportsExact` proves it
   ([Reporting proof](#reporting-proof-1564)).

All three proof items depend on #1064 and can merge independently.
`layoutCycleDecides_of` takes the first two statements.
`layoutCyclesBelow_of` takes all three and joins replay to the
diagnostic for the same returning segment. `layoutSearchExact` proves
search ([Layout search](#layout-search-1563)) and `layoutReportsExact`
proves reporting ([Reporting proof](#reporting-proof-1564)), so
`layoutCycleDecides_of_fields` and `layoutCyclesBelow_of_fields` take
only `LayoutFieldsRetained` (#1562), whose premises `Composition.lean`
supplies.

#### Consumers of the shared statements

**Module inputs (#1558).** `layoutFaultsAgree` takes just
`LayoutSearch.Agreement` and `LayoutReports.Agreement` on two
explicit inventories.

`moduleChecks` takes the nominal declarations its inventory was built
from, and TYPE-2's starts and source fields read that list:
`Program.nominals` in `moduleStaged` and `ModuleInput.nominals` in
`ModuleInput.checks`. Reading `Program.nominals` of the restricted
program lost every report whose module that program's bound unit does
not list. After the merge of #1558, the guards in
`Fixtures/ModuleLocality.lean` for `Loop` in a library module, directly
selected or with an empty bundle, and for the two modules sharing a
directory found no TYPE-2 report.

`moduleChecks` also takes the order of those records, which picks the
first eligible field: `Program.unitOrdinal` in `moduleStaged` and
`ModuleInput.order` in `ModuleInput.checks`. A module program's unit reads
no record, so its input forms the same unit. A bundle's selection reads
the bundle's records, which a library module's input lacks; that input's
unit omitted the module, every file tied and only byte offsets decided.
`ModuleInput.order` places each library module by the library's row
order, the relative order of any selection. #1558 still has to show
that it agrees with the bound unit on the eligible fields, as
`LayoutReports.Correspond` requires.

* #1563 takes agreement of nominal lookups, including absence, on a
  set closed under the selected rows' written fields and nested
  arguments. It supplies agreement of the recursive arc decisions.
  The traversal chooses dependency paths in field and argument order
  so unrelated inventory rows cannot choose different witnesses.
  Equal starts, ordered indexed successors and field decisions on
  reached instances then give equal searches.
* #1564 takes equal local starts and search results, corresponding
  original fields, equal resolved identities and the same relative
  source order of the eligible sites. It supplies equal ordered
  reports, including the selected site and repair. Absolute file
  ordinals may differ between the inputs.
* #1064 composes these two clauses independently of field retention.
  #1558 composes them with the table agreement over the input
  equalities, which the statement `ModuleTableInputs` supplies and
  `moduleTableInputs` proves (see "Module tables on the restricted
  input (#1558)" below).
  Requiring `Declarations` from the report transfer here would assume a
  downstream result. `layoutSearchAgreement` in
  `TypeProof/CycleSearch.lean` proves the search clause and
  `layoutReportsExact` in `TypeProof/CycleReports.lean` the report
  clause.

**Open roots (#1322, O5189).** In `TypeProof/RootCycles.lean`,
`rootCycleTransfer_of` uses the third conjunct of `ModuleVerdictSources`
(`Regular`) with `layoutReportOfRegular` from `Chapter6Statements.lean`
to eliminate the obstruction alternative. `RootCycles.cycle_staged`
places the report among the semantic rejections of the module checking
the nominal, contradicting that module's empty list. The selected field
can belong to a different module. `RootCycleTransfer` and the proof's
external premises are unchanged.

#### Proof route and reuse

* In `LayoutSearch.lean`, `dependencies` uses only the fields selected
  by `Inventory.find?`. Each declaration has an arc to every
  nominal occurrence in its elaborated field types, including those
  inside arguments. A parameter field introduces no application.
  On an arc with a path back, require each projected argument to be
  a bare parameter or free of parameters, including const indices
  under operations and inside types. `saturate` extends paths until
  their vertices are closed under these arcs. `fieldBlock` records a
  failing application, its argument and the reverse path back. This
  is a sufficient condition for finiteness. Only FN-6 judges ordinal
  and kind and issues a recursion rejection.
* `TypeLayers.lean` shares the rank and vector lemmas with
  `TypeProof/Generated.lean`. For all inventories the retained steps
  have a finite `cover`. The rank counts rows whose identities strictly
  precede the declaration in the dependency graph. Begin with the
  root, written subterms, parameters and closed images under empty
  substitution. On a returning arc each argument is copied or reset.
  On any other arc its receiver has greater rank and can use one more
  layer of substitutions. Bound **arguments of every nested nominal**
  by that nominal's rank. Inherited subterms retain their bounds. A
  field selecting a parameter and a repeated-element cell select a
  subterm. The vectors have bounded arities from the finite syntax.
  Each `levelAt` has finitely many images including folded constants.
  The cover occurs only in the proof of termination of `walk`.
  A new expansion decreases the number of unseen members. Removing
  a visited frame decreases the pending list at the same number.
* For #1562, prove retention under `Regular` using the source projection
  of `TypeProof/PartTypes.lean`, the written cycle proof and
  `GeneratedProof.cycle_admitted`. Apply #1060's `WrittenEdges` only
  under `Formed`. Use the shared `Ty.closed` check for const indices
  inside types as well as type parameters. A returning arc between
  program declarations projects from a written use. Fixed declarations
  lead only to fixed types or parameters.
* #1563 replays successful returns against `layoutCycles` and
  `LayoutTrace`, converting a field trace into reachability with
  `RootCycles.fieldSteps_fst`, and shows that a missed cycle requires
  a reachable excluded field even on raw records
  ([Layout search](#layout-search-1563)).
* For #1564, see [Reporting proof](#reporting-proof-1564).
* For traversal agreement, replay the same pending frames on the two
  inputs. The proof-only covers and their cardinalities may differ.

#### Reporting proof (#1564)

`TypeProof/CycleReports.lean` proves `LayoutReportsExact` as
`layoutReportsExact`, with no open premise. It uses only the traces and
reporting of #1064 and the proved `lookupByRoleOnly`. Its route:

* **A written field on every returning cycle.** `step_kind` sorts each
  layout step:
  - a step from a program declaration's field whose elaborated type
    starts with a nominal (`Written`);
  - a step into a type argument of its owner, which is strictly
    smaller by `sizeOf`;
  - a step to a type with no layout step.

  A fixed declaration's field is a parameter, an integer or a leaf,
  by the `rfl` table of `PartTypes.fixed_step`, now public. A program
  field that is a parameter enters an argument or reaches a bare
  parameter, and any other non-nominal field reaches a type with no
  step. On a nonempty `LayoutTrace inv u cycle u`, every child owns the
  next step, so `written_step` rules out the third kind. If every step
  were of the second kind, `trace_size` would give `sizeOf u` plus the
  cycle's length at most `sizeOf u`. Substitution keeps the field's
  head, so the head's identity is the owner of the next step.
* **Back to the written field.** `program_entry` gives the declaring
  record, and `elaborate_allFields` shows that the elaborated fields are
  the written fields in `writtenFields` order, mapped one by one. So the
  step's ordinal indexes the written field, which keeps apart two
  variants' fields of one spelling. `type_site` with `lookupByRoleOnly`
  moves the elaboration to the field's own site.
  `PartTypes.named_head` now also gives the head's identity
  (`TargetNames`, through `namedTy_target`), so the written first name
  resolves to that owner (`NamesNominal`). Hence `CycleField` holds,
  and by the membership equivalence the eligible list is nonempty.
* **The first minimum.** `first` folds with `pick`. For any strict weak
  order (`earlier_trans`, `earlier_cotrans`), `fold_least` and
  `fold_keep` give `first = some c ↔ FirstAt`. `first_least` turns
  `FirstAt` into minimality over every `CycleField`, which
  `CycleDiagnostic` asks for in the bound unit's order.
* **Issued reports and stage.** `issued_law` reads `faults` through
  `mem_dedup`, which needs the new `LawfulBEq` instances for the derived
  equality of `Site` and `Rejection`. `RootCycles.cycle_staged` places
  the report in the semantic stage of the module checking the start.
* **Agreement.** Records equal on the cycle's keys give equal
  `eligible` lists (`eligible_congr`). A fold whose comparisons agree on
  its elements gives the same result (`fold_congr`). So equal searches
  give equal `faults` whatever the absolute file ordinals.
* **Join.** `layoutCyclesBelow_of_fields` applies #1563's
  `layoutCyclesBelow_of_parts` to `layoutReportsExact`, so
  `LayoutCyclesBelow` takes only `LayoutFieldsRetained` (#1562).
* **Shared lemmas.** `dedup_nodup`, which `ClosureWalk.lean` and
  `ModuleLookups.lean` each proved privately, is now one generic
  theorem in `TypeProof/Instances.lean`. `ClosureWalk.lean` and the
  reporting proof use `EntryChange.flatMap_agree` of
  `TypeProof/ReadCongruence.lean` instead of a private copy.

### Module tables on the restricted input (#1558)

`TypeProof/ModuleTables.lean` proves `moduleTableSources_of :
LayoutSearchExact → LayoutReportsExact → ModuleTableInputs →
ModuleTableSources`. It uses only `.agreement` of #1563's and #1564's
statements, and `layoutReportsExact` proves #1564's.
`TypeProof/ModuleTableInputs.lean` (#1619) proves `moduleTableInputs` and
`moduleTableSources`, the latter from `layoutSearchExact`,
`layoutReportsExact` and `moduleTableInputs`, so both are `L3 proved` in
`theorems.txt`.

#### Route

* `FixedPoint.ordinary` and `FixedPoint.placement` read `Declarations`
  only for the bound on field type parameters. They now take
  `FieldParams`: every field names only its declaration's type
  parameters. `fieldParams_of` derives it from `Declarations` for
  `summaryFixedPoint`, whose statement is unchanged.
* `Agree a b rel` holds when, on a set `rel` that contains `Option` and
  is closed under the types its rows' fields name, both inventories give
  each identity the same rows. Every read of a summary or placement
  round at a type naming only `rel` identities then agrees: the row, the
  declaration, the Parts, Drop, Copy, `==`, Placement and Layout cells,
  the step types and the const exclusion.
* Each table is `iterateRounds` to its own bound, stopping at its own
  fixed point. `stable_iter` turns a stable iteration into the pure
  iterate at any later round, without BEq laws. With `FieldParams` on
  both sides, both tables equal the pure iterates at the larger bound,
  and those agree at every `rel` key by induction on the round
  (`summaries_agree`, `places_agree`).
* `layout_agree` gives TYPE-2's faults on both inventories through
  `layoutFaultsAgree`, from the closure under `Arc`, `Known` starts and
  `CorrespondOn`.
* `Sources pr l3 p m` collects the input's facts: `agree` on `key p m`,
  `FieldParams` of both inventories, the interfaces' const item types,
  equal starts and `CorrespondOn`. `tables_of` derives `Tables` from it.

#### The supplier's TYPE-6 check

`agree` needs each field type of a `key` row to name only `key`
identities. `key` admits a foreign identity only when no implementation
record of its module declares a struct or enum of that name
(`Interfaces.lean`, `key`). That fact is the module's own TYPE-6 check,
`LocalChecks.inventory` on its own input. `Checked.modules` gives every
unit module's `LocalChecks`, so `type6Clean` holds of each supplier, and
`named_unique` and `iface_block` in `TypeProof/InputNominals.lean` read
it from there. `ModuleTableSources` and `ModuleTableInputs` therefore take
only the judged module's own `Lookups`. #1558 had stated them with the
lookups of every unit module, and #1063 narrowed them.

The control in `Fixtures/ModuleLocality.lean` redeclares x's interface
struct `W` in x's implementation record with one more const parameter.
x's own TYPE-6 reports are not empty. The whole inventory has the key
`(W, consts [false])`, the bundle module's input lacks it, and the copy
summaries at that key differ.

#### Fixtures

On the input's explicit inventory, nominals and order:

* the selected direct query of x gives the whole program's report;
* the unselected one gives one report, at `Loop.next`;
* both private depths of the 512-step path give the whole program's
  report.

The summary and placement tables equal the whole program's at every key
of the input on both depths, on `acrossRecords` and on `withLoop`
direct. The trial that reads `i.program.nominals` in the library guard
failed at that guard
([run 50634881864](https://github.com/Ming-Research/Whitefoot/actions/runs/50634881864)),
and its revert passed
([run 50634879225](https://github.com/Ming-Research/Whitefoot/actions/runs/50634879225)).

#### How `ModuleTableInputs` is proved (#1619)

`moduleTableInputs` builds `Sources` from `Checked`, the module's own
`Lookups` and its `Expansions`, reusing #1560's lemmas (`found_key`,
`bind_good`, `raw_covered`, `params_eq`, `bang_written`, `own_retained`,
`stdRoot_read`, `view_read`, `type6Clean`):

* **One induction over item elaboration.** `TypeProof/ElabProducts.lean`
  proves once, by induction on `shapeItems` fuel and `bindingShapes`
  depth, that every type elaboration produces satisfies a predicate
  whose leaves (`Leaves`: named, primitive, `run` and interface
  introduction) hold. `items_known`, `step_known` and `binding_known`
  keep their statements as its `Known (key p m)` instance; the field
  parameter bound is the second instance.
* **Field parameter bound** (`TypeProof/InputParams.lean`). It needs only
  the source shape: a field's parameters come from its own declaration's
  generics, and a binding has no generics, so what a binding expands to
  names no parameter. `fieldParams_ofNominals` gives `FieldParams` of any
  inventory built from a program's nominals whose declarations pass
  `shape`, so `whole_params` and `input_params` share one proof. The
  input's bound does not follow from the whole program's through `agree`:
  the input also has rows outside `key`, such as an interface struct its
  own implementation redeclares.
* **Rows, fields, starts and items** (`TypeProof/InputNominals.lean`). At
  a `key` identity the input's nominal triples are the whole program's
  (`triples_agree`), each is retained, and it elaborates alike
  (`elaborate_eq`, from `Expansions.scopes` and `params_eq`), so the rows
  agree. Fields and the interfaces' const item types name only `key`
  identities by `bang_written`; the fixed rows name no program identity
  (`rfl` tables). The module's own triples give equal starts.
* **Site order** (`TypeProof/InputOrder.lean`). A cycle found from a
  start passes only `key` identities: the search's replay
  (`layoutSearchExact`) gives a trace, every owner is reachable from the
  start, and `Agree.reachKnown` keeps it in `key`. Their candidate sites
  are read alike, resolved names by `Lookups.names`. Every candidate's
  record belongs to a unit module. A module program's input forms the
  program's bound unit. For a bundle, the selected library modules are a
  sublist of the library's registered rows, which are distinct once the
  library graph forms, and library modules cannot share a record key:
  they all lie under the library root, so distinct paths give distinct
  directories. So the input's order, over every library module, compares
  any two candidates' records as the bound unit does.

### Field retention (#1562)

The question was whether `LayoutFieldsRetained` in `TypeProof/Cycles.lean`
holds: whether in a `Regular` inventory the finite traversal's guard
`fieldBlock` excludes no field. The guard excludes a field only at an
application with an argument that is neither a bare parameter nor
closed (`badArgs`), and only when `route` finds a dependency path from
the applied declaration back to the field's owner.

`TypeProof/CycleFields.lean` proves `layoutFieldsRetained_of` from
`ExpandedArguments`, `WrittenEdges` (#1060) and
`Modules.AcceptedGraphAcyclic` (#1672). The last premise, with the proved
`LookupExtendsResolve`, gives `WrittenCyclesStayInModule` through
`writtenCyclesStayInModule_of_lookup`. `WrittenEdges` with `PassesFN6`
gives the absence of `Invalid` edges. All three are proved, and the
composition (#1043) applies them. The executable traversal, its guard and its obstruction evidence
on raw records are unchanged.

* **Routes.** `TypeProof/CycleRoutes.lean` proves
  `LayoutSearch.route_dependencyBack`: every path `saturate` stores
  satisfies `DependencyBack`, since `frontier` extends a path only along
  an arc. The proof uses the functional induction of `saturate`. The
  file imports only `Domains` and `LayoutSearch`, so #1563 can read the
  same lemma for `LayoutObstruction`.
* **Fixed rows.** A table checked by `rfl` shows that every application
  node of a fixed field has only bare parameters or closed arguments and
  names no program declaration. A dependency path therefore never
  leaves the fixed rows, and a fixed owner keeps every field.
* **Program rows.** Every nominal node of an elaborated program field
  is the type part of a nominal subterm of a written use, nested
  arguments included. The outer type follows `PartTypes.named_head` and
  `expanded_type`, as in `read_field`. The prelude `Run` uses the run
  clause of `WrittenExpansions`. The nodes inside come from
  `RootFields.part_node`. `RootFields.field_shape` rules out a field
  written as a window: under `SourceFormat` a field type starts with a
  primitive or a name, and only a leading `.run` token elaborates to
  `.run false`. An inventory arc between program rows is therefore a
  `WrittenArc`. A route back gives a written walk, and
  `GeneratedProof.cycle_admitted` makes each written argument forwarded
  or closed. A forwarded type argument projects to `.param`. A closed
  argument projects to a type that `Ty.closed` accepts, const indices
  included, so `badArgs` is empty.

`PartTypes.named_head` and `PartTypes.bind_result` became public for
this proof. `RootFields.field_arg` was not reused, because it takes
`ModuleReports`, which `Regular` does not give.

### Layout search (#1563)

`TypeProof/CycleSearch.lean` proves `LayoutSearchExact` as
`layoutSearchExact`, with no premise and for every inventory, including
raw records. No executable definition changed, and the guards of 16.1
in `Fixtures/LayoutCycles.lean`, `Fixtures/TypesTesting.lean` and
`Fixtures/ModuleLocality.lean` still run unchanged.

**One relation for the walk.** `walk` recurses on a decreasing cover
and carries the pending invariant as an argument. The proof replaces
it by `Explores`, an inductive relation with one rule for each step of
`walk` and the number of steps as an index. `walk_of` shows that a
derivation gives the result of `walk` for any pending proof, and
`explores` that a derivation exists. Every later argument is an
induction on derivations, and `explores_append` splits the run of
`xs ++ rest` into the run of `xs` and the run of `rest` that follows.
The step count orders the subtrees for the argument below the start.

**Invariants.**

* Soundness (`Placed`, `Sound`): each pending frame's reversed path is a
  trace from the start through retained steps, and its owners are
  distinct and already expanded. A recorded obstruction is an excluded
  field of an expanded instance, so `LayoutObstruction` follows from
  the trace to its owner and from the stored route.
* A run that ends without a return (`fin_facts`): every pending frame
  was inspected without a hit, every expandable current instance was
  visited, and each visited instance pushed all its retained children.
  Its visited set is therefore closed under retained steps into
  nominal instances, and it records an obstruction once it expands an
  instance with an excluded field.
* Below the start (`Settled`, `SingleOK`): after the subtree of a frame
  whose owners are `P`, the visited instances outside `P` are closed
  under retained steps, stay outside `P`, and lie on no retained cycle.
  A child in `P` is a hit, because the hit test precedes the visited
  test. When an instance finishes, its children are settled, so a cycle
  through it would have to leave the settled set.

**Results.** An exact hit replays as the reversed path of its frame,
and its distinct owners make it a path of `layoutCycles` of its own
length (`cycles_mem`), which `RootCycles.cycles_found` alone did not
give. A hit below the start splits the path at the first step owned by
the current instance. A retained return to the start needs a visited
owner whose child frame was inspected without a hit, which is
impossible. A missed cycle has a first excluded step; its owner is
reached by retained steps, so it was expanded and the search ends
blocked.

A child that is not nominal, such as `u8`, has no layout steps and no
successors, so it lies on no cycle; the proofs set it aside instead of
requiring it to be visited.

**What `excluded` does not state.** Item #1563 asked for the first
excluded reachable field. The shared statement of #1064 requires only
a reachable excluded field with its dependency evidence, and has no
minimality clause. The search returns the first obstruction in
traversal order, and agreement fixes that choice on two inventories
with the same relevant records, so no further statement was added.

**Agreement.** `saturate` reads `dependencies` only at the vertices it
has stored, so on lookups that agree on a closed relevant set its
routes, and hence `route` and `fieldBlock`, agree (`fields_agree`).
Equal lookups and field decisions give equal edges through the indexed
form (`order_agree`), and equal edges at reachable instances give the
same derivation on both inventories (`search_agree`).
`layoutSearchAgreement` exports the clause for #1558.

**Routes.** A stored obstruction carries the route of `fieldBlock`.
`LayoutObstruction` reads it through `route_dependencyBack` of #1562 in
`TypeProof/CycleRoutes.lean`, which stays the one proof of that fact in
`proof/`.

**Premises.** `layoutCycleDecides_of_fields` gives
`LayoutCycleDecides` from `LayoutFieldsRetained` (#1562) alone, and
`layoutCyclesBelow_of_parts` gives `LayoutCyclesBelow` from
`LayoutFieldsRetained` and `LayoutReportsExact` (#1564).
`layoutReportsExact` proves the second, and `layoutCyclesBelow_of_fields`
in `TypeProof/CycleReports.lean` takes `LayoutFieldsRetained` alone,
whose premises `Composition.lean` discharges. `moduleTableSources_of` (#1558) also
takes `LayoutSearchExact` and `LayoutReportsExact`, which
`layoutSearchExact` and `layoutReportsExact` supply.

### Evaluated values (#1320)

`ExternalResults` and `RowsInDomain` in this section are premises that
#1043 removed with the supplied operation results
([Composition](#composition-1043)).

The question was whether item 5, `RootValuesConcrete` in
`TypeProof/Roots.lean`, holds as #1272 stated it. It takes
`ExternalResults` but not `RowsInDomain`. A Lean counterexample in the
current model, or a proof route from `ExternalResults` alone, would
answer it. The answer is a counterexample whose cause lies in the model
rather than in the missing premise.

**A result supplied for operands the call does not have.**
[`proof` run 50568954659](https://github.com/Ming-Research/Whitefoot/actions/runs/50568954659)
passed the guards in `proof/Fixtures/RootValuesProbe.lean` at
`0ded2e02f`. `bodyTy` in `Typing.lean` types statement `j` with the
locals bound before `j`. `ExternalResults` checks the supplied results
with the final context. In the operation branch of `callTy` the list of
operand types keeps only the owned atoms that typed, so an atom naming a
local that is visible but not yet bound drops out. The supplier is then
asked about a shorter list than the call writes.

| Program in main | Operand list at the walk | Result supplied there | Final context |
| --- | --- | --- | --- |
| `let v = value { give imin(v, 1_u8); };` | `[u8]` | `.param 0`, or `Slots<u8, 1 / 0>` | `v` has that type |
| the statement `let z = imin(x, 1_u8);` recorded in block 0 before `for x in 0_u64..3_u64` opens it | `[u8]` | the same | `z` has that type |

Both supplied tables agree with `opRowType` at every list the final
context gives, so `externalResults` is true. The module stage reports
nothing, L13's check accepts, and the type is in `valueTypes` and in the
entry's `typesOf`. `opRowType` gives no row for `imin` at `[u8]`. With
`l3Fixture` the first program binds `v` to `u8`, the fixture's first
operand. OP-7 selects a row by all the operands a call writes
(`spec/next/kernel-spec.md`, line 1546).

A borrowed operand drops out the same way. In
`let a = 1_u8; let z = imin(&a, 1_u8);` the walk binds `z` from the list
`[u8]`.
[`proof` run 50571680411](https://github.com/Ming-Research/Whitefoot/actions/runs/50571680411)
passed these guards at `eae5771a6`. Here `externalAt` drops the
reference too and asks the table at the same `[u8]`, so a wrong row
fails `ExternalResults`. The call still takes a result for a list that
OP-7 never selects.

Two model facts make a local visible before the walk binds it.
`Region.coversStmt` in `Names.lean` covers every later statement of a
block for `.afterStmt`, the inner block of a value initializer included.
TYPE-6's table (`spec/next/kernel-spec.md`, after line 994) makes a local
binding visible after the complete statement that declares it. That is a
defect of the model's fidelity. `.inBlock` also covers a block without
regard to the statement's place in the record, and `SourceFormat` does
not order statements. That case arises only from a hand-built record.

**Corrections compared.**

* Give an operation call a result only when every operand types, and
  have `externalAt` check the supplied result under the same condition.
  This follows OP-7. Then a result taken at statement `j` reads only
  locals the walk has bound, whose entries are a prefix of the final
  locals. So it equals the result the final context gives, and
  `ExternalResults` checks it. Neither visibility nor statement order
  enters the proof.
* Correct the value initializer's region and add statement order to
  `SourceFormat`. This also closes both cases, but the proof would then
  relate every resolved local to the statement that binds it, and
  `ModulesPass` would grow a premise.
* Add `RowsInDomain` to `SuccessfulRootsHold`. `heapWalkDecides_of` in
  `TypeProof/PartsWalk.lean` reads applied and scoped roots from
  `SuccessfulRootsHold` without `RowsInDomain`, and the success clause
  of `ActualEntryChecks` (`TypeProof/Interface.lean`, lines 50–57) does
  not take it. The premise would reach that clause. It also does not
  remove the first case, since that case arises from walk order and not
  from the table.

The first is chosen. The region correction is kept as a separate
fidelity fix.

**What the domain conjuncts need.** In `ScopeTypes.lean` the value
induction uses `RowsInDomain` only for an operation's result (lines 773
and 884) and for a prelude signature's results (line 821). A prelude
signature's parameter types reach no `ValueType`. `callTy` returns the
results and `checkArgs` returns nothing. `preludeResults` reads no locals.
Under the first correction, `ExternalResults` and the prefix property of
the walk give the operation case. That leaves a lemma that `opRowType`
keeps its inputs' domain and a lemma that a result template keeps the
domain under substitution.

**Runs.** `typePart` in `TypeProof/Expansion.lean` gives no run, so
instance arguments hold none. `writtenType8Faults` in `Chapter6.lean`
judges call, construction, binding and entry arguments, raw function
items and signatures. It is part of `argumentReports`, which
`DeclarationReports.arguments` requires to be empty. `headerFaults`
judges headers and fields. `TypingState.noRun` turns an empty
`noPlaceForms` into the absence of a run. `atomTy` refuses an owned run at
a read or a move, and a result template refuses a run. The fixed prelude
and host fields and a const item's type, which CONST-2 admits, remain
to be shown run-free. These are readings, not probes.

**Literal const arguments.** `subst_comp` in `TypeProof/Subst.lean` is
the composition law, folding included. The fifth clause of
`EncodingFaithful` relates an `Expands` derivation to `expandArgs`, so a
call's substitution in the caller and the requested instance's arguments
agree. `ViewOf` gives a `Needed` witness for each program nominal of a
root. `Requested.nested` with `FieldProjection` covers a receiver that is
itself a field. `RootChecks` and `WrittenEvaluation` then give the
literal at each written slot.

**Revised size.** These are estimates in lines of Lean. The corrections
with their guards and the proofs they touch (`ScopeTypes.call`,
`TypingState.growsCall`, `EntryCongruence`) come to 150–300. The proof
comes to 1,800–3,400. It comprises the prefix and monotonicity lemmas, the
value induction rewritten to take the supplied results at their uses, the
operation-row and template lemmas, run-freeness and literal tracing.

**Division of item 5.** The architect chose two items in order (answer 1
to `split` on #1320). #1320 owns the two corrections, the region fix and
the guards of `RootValuesProbe.lean`. A later item proves
`RootValuesConcrete` on the corrected model. That proof keeps one value
induction in `ScopeTypes.lean` and gives it the supplied results at
their uses. `ScopeTypeSources` derives them from `RowsInDomain`, and the
new proof from `ExternalResults` with the walk's prefix property.

### Whole constant reads and evaluated types (#1552)

The question was whether the type of a constant with a closed arithmetic
argument agrees with its value at a call and at a root. The guards in
`proof/Fixtures/RootValuesProbe.lean` check the source grammar separately
from the hand-built chapter 6 records. They exercise the judgments below
without establishing every premise of `SuccessfulEntry`.

```wf
struct Marker<const n: u64> { size: u8; }
const item: Marker<2 + 2> = Marker<2 + 2>(size: 1_u8);
fn inspect(v: Marker<4>) -> r: unit pure { return unit; }
```

With `inspect(v: item);`,
[`proof` run 50582461735](https://github.com/Ming-Research/Whitefoot/actions/runs/50582461735)
at `3b560f777` reproduced TYPE-5 condition 4 at `item` in both
`checkArgs` and the program verdict. The expected argument was 4 and
the actual one was the sum. Changing both occurrences in the constant to
4 passed and changing both to 5 gave the expected rejection. In a body
with `let x = item;` the sum survived in the binding and in `valueTypes`.
The empty substitution of `AtInstance` already yielded 4. The connection
to `TypeRoot` is `valueType_iff` and the definition in `TypeProof/Sources.lean`.

With a generic `inspect<const k: u64>(v: Marker<k>)` and
`inspect::<2 + 2>(v: item);`,
[`proof` run 50584370307](https://github.com/Ming-Research/Whitefoot/actions/runs/50584370307)
at `0f9d9c966` showed the reverse mismatch when the constant used 4.
The call with the sum on both sides passed.
[`proof` run 50585031231](https://github.com/Ming-Research/Whitefoot/actions/runs/50585031231)
at `44b2dab2a` isolated the comparison by passing the pair from
`sourceSig` and `atomTy` to `expect`. Evaluating the actual alone
reproduced the mismatch. Evaluating both sides gave no diagnostic.
These probes included a failing acceptance guard to expose the discrepancy.

Under CONST-1, CONST-2, FN-2 and TYPE-5, `placeTy` now takes the empty
substitution when reading a named constant. Its declaration retains the
written term. A substituted parameter can also supply a closed operation,
so `expect` evaluates both sides before comparing the mode and type.
The permanent guards failed on the two calls and the unannotated binding
in [run 50585959842](https://github.com/Ming-Research/Whitefoot/actions/runs/50585959842)
at `96a820259` and passed in
[run 50587133235](https://github.com/Ming-Research/Whitefoot/actions/runs/50587133235)
at `2c1e5d776`. Both controls with unequal capacities still report
condition 4 with the two types in order. The comparison still separates
`n * 2` from `2 * n`, `n + 0` from `n` and `4 / 0` from `4`.

**The proof.** `rootValuesConcrete_of` in `TypeProof/RootValues.lean`
derives `RootValuesConcrete` from `ConstsTraced`, `BoundaryConstsQuiet`,
`ModuleVerdictSources`, `ExpandedArguments` and the first part of
`RootFieldsConcrete`. It applies the value induction `Scope.values`, which `scopeTypeSources_of` also uses,
to the property `Ready`. An open type has this property when it lies in
its declaration's domain and its substitution at the instance is
concrete, with a `Needed` witness for each program nominal in it. The
witness lets a field selected from a value take its type from the
request that fixed the receiver's arguments (`Requested.nested`).

The induction asks for an operation's result only where the walk typed
every operand. `Extends` in
`TypeProof/TypingPrefix.lean` carries those operand types to the final
context, where `opRowType` gives the same row. A prelude call's results are checked by `preludeResults`
in the prelude's scope. `TypeProof/RootRows.lean` shows that a scalar
row returns an input or a fixed template, and that a prelude result
template introduces only fixed heads. The statement order of the records does not
enter, so the `loopFirst` control keeps its meaning.

A call to a source function reads the signature of the declaration that
lookup selects, `boundaryScope`, and the callee is reachable at the
caller's substitution (`Reading.sourceCall`). Interface and member
signatures are read in their own declarations, with the introduction's
binders substituted in order.

**Const parameter types.** A body reads a const binder at its declared
type. CONST-1 refuses a type there that is not an integer type, so
`IntegerReceivers.param` gives the range at the declaration (#1043). Until
then the model accepted such a declaration, and `RootReceivers.lean`
traced each const position to the application that wrote it. The head that
the record reads there selects the declaration
lookup selects, whose header holds the receiver, and `lookupBoundary` in
`TypeProof/RootBoundary.lean` shows that this is `boundaryScope`. A
function with a separate interface declaration has its definition in a
different record. `BoundaryConstTypes`, proved in
`TypeProof/BoundaryTypes.lean` (#1658), states that under MOD-15 the two
headers have const parameters of the same integer types.

**A shared counterexample.** Before #1554, `BoundaryConstTypes` failed on
#1554's witness for `BoundaryConstsQuiet`, for the same cause.
In that program, an interface group introduction names a binding, the
interface declaration writes the binder `T` and the definition writes `t`.
`expandParams` classes a binding introduction's binders by spelling.
The `BindingGroup` guards in `proof/Fixtures/RootValuesProbe.lean` show
that `mod15` is empty and that the instance scope is the definition while
the boundary scope is the interface declaration. At position 0,
`slotReceiver` gives a receiver for the definition and none for the
interface
([`proof` run 50619873865](https://github.com/Ming-Research/Whitefoot/actions/runs/50619873865)
at `a872bbb50`). #1554's FN-3 correction refuses an introduction that names
a binding, so the witness no longer passes the modules premise of either
statement. A second counterexample, in types that are no integer type, led
#1658 to narrow the statement
([its section](#the-two-boundary-statements-1658)).

`rootValuesConcrete` in `Composition.lean` applies it to the proofs of its
premises.

### Instance finiteness (#1061)

#1061 found four defects of the shared statements and the model, fixed
them, and divided the rest of the proof into parts 13a to 13f, each a later
item that takes the others' statements as premises.

**The standard library's graph was never judged.** `boundUnit` selected
`std` modules without forming the standard library's graph, so two `std`
modules whose rows name each other could recurse through one another with
no module's FN-6 judgment seeing the cycle, and generate infinitely many
instances. MOD-10 judges that graph "by the rules of this chapter as every
package is". `stdFormation` in `Modules/Graph.lean` now forms it whenever a
program selects a `std` module, after the program's own graph. The guards at
the end of `proof/Fixtures/Modules.lean` failed before the fix (MOD-1 for
rows that name each other and MOD-10 for a `std` graph that binds a package,
[run 49640294517](https://github.com/Ming-Research/Whitefoot/actions/runs/49640294517))
and pass after it, with every conformance case's verdict unchanged
([run 49640290337](https://github.com/Ming-Research/Whitefoot/actions/runs/49640290337)).
Part L13's `Modules.StdVerdictIndependentOfProgram` takes as a premise that
the `std` graph binds no package; an accepted program now gives it. #515
proves the statement in `Modules/Locality.lean`.

**Witnesses against `InstancesFinite` as #505 merged it.**

- (a) It did not require a bound unit. When `boundUnit p` fails,
  `unitModules` is empty (`Modules.Program.unitModules` in
  `Declarations.lean`), so `Formed` and
  `PassesFN6` hold vacuously and `Generated` is empty, since `ScopeOf`
  requires a unit module (`TypeProof/Dependencies.lean` 13). But a bundle's
  entry and its calls are found without the unit: `namedEntries` gives
  `main` (`Composition.lean` 388) and `definitionOf` reads the records
  (`Composition.lean` 220). Any call `main` writes breaks the last conjunct
  of `FiniteInstances`. The statement now takes
  `∃ u, Modules.boundUnit (p.typed pr l3) = .ok u`, the form `ModulesPass`
  gives, and `typedUnitOk` gives the raw program's bound unit from it.
- (b) A bundle used to select `std` modules from `RecordView.paths`, which
  included the calls that typing supplied. A call to `std::x::f` by itself
  selected `std::x` only after typing. Yet the inventory used for typing
  already needed the unit. The probe on `7ffa330ba` showed both selections
  and the target of `resolveFn`
  ([run 49640301056](https://github.com/Ming-Research/Whitefoot/actions/runs/49640301056)).
- (c) Function arguments and the functions of binding entries could be
  absent from the path list both before and after typing.
- (d) When both `x` and `x::f` were registered, the longest registered
  prefix of `std::x::f` selected the child even in a call to the function
  declared in `x`. The same probe showed this.
- (e) The type of a constant a declaration reads can itself supply a
  function argument. It needs the aliases of the constant's own record.

**Selection of written targets (#1262).** The answer to
`call-targets-selected` deferred the repair of (b) to (e) to a separate
item and gave #1061 a temporary premise. The guards in
`proof/Fixtures/Modules.lean` reproduced the omissions, the collision and
the loss of the declaring record on `301d526d0`
([run 49660600020](https://github.com/Ming-Research/Whitefoot/actions/runs/49660600020))
and passed on `35b1acf90`
([run 49663798527](https://github.com/Ming-Research/Whitefoot/actions/runs/49663798527)).
The two-record guard uses distinct declaration domains with the same
spelling in the record model. GRAM-2 distinguishes IDENT and TYPEID.

`Modules/Written.lean` supplies both selection and typing with the
declaration's written calls and argument tokens. In `Modules/Graph.lean`
a bundle uses the record's own aliases. A module alias can use the whole
registered path. A call uses the module prefix, which can itself extend
an alias. MOD-1 puts dependencies first, so `stdClose` scans the rows
backwards and prepends each selected row. `Modules/Selection.lean` proves
the order, closure and exclusion of unrelated rows. Even on malformed
graphs the scan is nonempty exactly when a requested row is registered.

The bundle has no graph bindings. Its synthetic package uses `[]` unless
that is the library's directory, in which case it uses `["<bundle>"]`.
This keeps even the two root modules distinct. An alias can reach an enum
variant only through two final TYPEIDs, so a missing lowercase submodule
does not select its parent. The guards for both cases failed in
[run 49680224699](https://github.com/Ming-Research/Whitefoot/actions/runs/49680224699).

`Modules.closedWorld` covers the targets of aliases in their own role and
resolved declaration uses in selected records. In `TypeProof/`,
`SelectedNames.lean` follows lookup to the actual declaration's record.
`SelectedItems.lean` tracks paths through prefix parsing and
`SelectedArguments.lean` accounts for substitution. `SelectedCalls.lean`
combines these results in `allCallTargetsSelected`, which supplies
`L3.CallTargetsSelected` for every program, including functions in the types
of constants read by unit declarations. With no bound unit there is no
`ScopeOf` witness. `InstancesFinite`, `GeneratedFinite` and `CallsCovered`
can now use this theorem directly. The bound unit required in (a) remains
necessary for entries.

**`Regular` did not carry `Formed`.** `PartTypesFinite` reads `Regular`, and
`WrittenEdges` relates the FN-6 report to the written graph only under
`Formed`, so `Regular` now asks for `Formed` of the same program.

**The parts.** Part 13a speaks of written arcs, not of `DependencyOf`: a
cycle of calls through a function argument may cross modules with an
acyclic module graph (module B's `g` passes B's `h` to module A's `apply`,
and `h` calls `g`). The argument such a cycle grows is still written in one
module, by the supplier, and `Generated` closes only over written terms.
In `Generated.lean`, rank counts strict predecessors along written arcs.
An arc on a cycle is one module's `Arc` (13a), whose arguments
`WrittenEdges` admits. Forwarding and closed arguments fit in the same
layer of substitutions. An arc off every cycle raises rank and allows
one more layer. Each layer enumerates finitely many substitutions and
their subterms, including the results of folding const expressions.

Part 13c uses `allCallTargetsSelected` when following
`Inferred.signature`, since `boundaryScope` itself reads a function
signature without checking membership of its module. The proof of
`PartTypesFinite` still uses `FieldGenerated`, the terms the unit's
nominals generate through their fields alone.

| Part | Statement | Its prover's premises | Bound unit | Proof |
| --- | --- | --- | --- | --- |
| 13a | `WrittenCyclesStayInModule` | `LookupExtendsResolve`, `Modules.AcceptedGraphAcyclic` | Requires a formed bound unit. | `WrittenCycles.lean` |
| 13b | `WrittenUsesFinite` | None. Expansion is single-valued. | An empty module list gives no scopes. | `WrittenUses.lean` |
| 13c | `GeneratedFinite` | 13a, 13b, `WrittenEdges` | With no unit module `Generated` and `FieldGenerated` are empty. | `Generated.lean` |
| 13d | `CallsCovered` | None. `trace_written` uses `allCallTargetsSelected` and `subst_kind` proves kind preservation directly. | Requires a bound unit since otherwise an entry can be reachable while `Generated` is empty. | `Calls.lean` |
| 13e | `PartTypesFromFields` for every `Applied` type | `ExpandedArguments`, `LookupByRoleOnly` | An empty unit leaves only the fixed rows in `Inventory.ofProgram`. | `PartTypes.lean` with `Finite.lean` and `Subst.lean` |
| 13f #1273 | `InstancesFinite` and `PartTypesFinite` | Applies 13a to 13e with `typedUnitOk` and `successors_of_view`. | Only `InstancesFinite` requires a typed bound unit. | `InstanceFiniteness.lean` |

**The target of a prelude lookup (#1274).** With `("Some", .enumVariant)`
in `prelExtra`, the old second disjunct of `LookupExtendsResolve` held
even for a target `.decl (.decl m "Some") d` in a module the record
cannot name. This is a witness to what the disjunct allowed. The actual
`moduleCandidates` in `Names.lean` pairs each extra with
`.prelude name .typeName`. The disjunct now requires that target, so a
program declaration must come from resolution. Part 13a's
`writtenCyclesStayInModule_of_lookup` in `TypeProof/WrittenCycles.lean`
follows each lookup at its own site, including in a binding or interface,
without comparing roles.

**Joining the proofs (#1273, part 13f).** For each entry, 13d places
every reachable function in the finite set of generated terms from 13c.
Projecting those terms to function instances and restricting the result
to `Reachable` gives an exact enumeration. Inferred terms and `Needed`
keys are subsets of the generated terms. The induction on `Requested`
keeps the declaring scope of each demand alongside its key so that the
next nested request can instantiate a field of the parent. Appending one
call to the walk gives its generated target, 13d supplies the dependency
edge, and `successors_of_view` gives the exact successors.

The examples in `proof/Fixtures/TypeInterface.lean` check both implications
with just the external premises in the piece table. `InstancesFinite` has
no open premise since #1672 proved `Modules.AcceptedGraphAcyclic`.
`partTypesFinite` in `Composition.lean` gives `PartTypesFinite` its
premises.

**Owned parts (#1278, part 13e).** `partTypesFromFields_of` uses
`LookupByRoleOnly` to move successful elaboration from the inventory's
default site to the field's written site. `ExpandedArguments` then relates
the field to its expanded arguments and commutes `typePart` with substitution.
For a program nominal with formal arguments, the projections of
`FieldGenerated` cover the continuing paths, with one extra layer of
`Option` for map entries. Terminal fields fit in the finite list of
immediate children. The fixed prelude and host fields lead to arguments
or leaves. After substitution a path can continue at a parameter inside
its actual argument, whose parts are finite by structural induction.
The induction uses only `Applied` and allows unevaluated const operations
in parts. Part 14.3 (#1264) extends both 13e and 13f to this same domain
at the root, so the join in #1273 passes the `Applied` premise straight
through to 13e.

**A second target for a field name.** In `groupFieldScope` in
`proof/Fixtures/Chapter6.lean`, the record aliases `Box` to the interface
`G` and the holder introduces `G<T>`. Supply `("Box", .nominalType)` in
`L3Params.prelExtra`, whose Lean type permits any declaration class.
Previously `expandArgs` forwarded `T` for `Box<T>` under FN-3 while
`elabTy` could read the field as the prelude type `Box<T>`. This breaks
the correspondence between the field and its written use. The example
concerns model inputs, without claiming that the program passes all checks.
Under PRE-1 and TYPE-6, part L13 supplies nominal names and the extra
table supplies constructors and built-in bounds. `moduleCandidates` now
adds independent prelude candidates only in those two domains. The alias
still forwards the group in argument position. In type position the only
available class is interface, so TYPE-5 condition 1 rejects the name.

#### Written uses (#1275)

`TypeProof/WrittenUses.lean` proves `writtenUsesFinite` directly.
`expands_functional` inducts on a derivation of `Expands`. A written
list has at most one expanded list, so membership in that list gives
a finite cover for `ItemAt`, even when a group supplies several items.
The declaration records, calls, generic positions, members, written
items and constant sources give the remaining finite indices. The shared
`Cover.finiteSet` in `Finite.lean` selects the distinct members. A signature item
occurs at the declaration site, including a member read through a group.

At [the witness commit](https://github.com/Ming-Research/Whitefoot/commit/21a523902f56a62d81f897ef622d6ed8eca24a2c)
the [proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/49660880129)
verified two expansions of the same `B` in `Option<B, u8>`. The type
lookup found the function's type parameter and `Expands.atom` yielded
`[.typeParam 0]`. The group lookup found the empty binding of a
zero-member interface and `Expands.binding` yielded `[]`. FN-3 expands
the group first. The P4 correction above excludes the atomic derivation.
`Fixtures/TypeInterface.lean` checks both lookups and the empty expansion.

The [model probe](https://github.com/Ming-Research/Whitefoot/actions/runs/49663599880/job/152968577552)
found both lookups in two scopes. In one module `type6Inventory`
reported TYPE-6 condition 5. With an alias of `pkg::data::B`,
`type6Inventory` and `moduleStaged` returned empty lists for both
modules. The module check rejected the alias under MOD-4 because the
type parameter would shadow it. The uniqueness proof applies to both
scopes independently of those rejections.

### Checking the instances of one entry (#1265)

**Two different failures.** At `4a001abd7`,
[proof run 49687664233](https://github.com/Ming-Research/Whitefoot/actions/runs/49687664233/job/153053046403)
failed in `proof-build-cached` with exit 1. The two failing expressions
were at lines 65 and 109 of the temporary
`proof/Fixtures/EntryChecksProbe.lean` in that commit. The probe checked
the bound unit, empty lists of tagged judgments, MOD-15, the entry and
the completed executable closure. These are model examples. The guards
do not construct proofs of `ViewOf` or of the inductive call paths.
The temporary import and file are removed after the comparison. The
regressions for the repair must ask for the independent report and the
correct treatment of the forwarded name, respectively.

* In `mixed`, the signed constant `neg` is −1. Start at `f<1>`, which
  calls `g<neg + n, 0>`. The first argument has a term outside `u64`
  [CONST-1]. In `g<m, k>` the call `h<k - 1>` fails independently.
  The closure contains the key with the residual operation and zero.
  The instance reader recovers both arguments. The guard on
  `questionsAt` checks exactly condition 4 at the call in `g`, with
  `k - 1`, `-1` and `u64`. The comparison with `chapter6InstanceCheck`
  failed. In `Chapter6.lean` at that commit the guard on the **whole**
  const vector drops the second check because the first still holds
  a name. Closed means free of parameters in `TypeArguments.lean`.
  An expression can be closed and still contain a name. The empty
  entry key passed the comparison. A const-only key with tokens also
  takes the TYPE-9 branch, whose condition tests the whole token list.
* In `separate`, only the file of `f` has the alias `neg` for the signed
  constant. The caller reports CONST-1 on `neg + n`. The reached
  `g<m>` forwards `m` to `h`. Its sole slot has an integer receiver and
  elaborates to parameter zero. The local questions are empty. Looking
  up the substituted expression in that slot's file gives no value.
  Hence even with slot coverage the local implication from silence to
  `ConstSuccess` would demand an evaluation that cannot be supplied.
  A name that belongs to the input must never be resolved again using
  a file that happens to receive that input [MOD-4].

Since #1738 CONST-1 also refuses `neg + n` in the module that writes it.
The guards on `separate` state that report. `mixed` now passes `n - 2` at
`n = 1`, whose terms lie in `u64`, so its module still passes and only the
instance fails.

**Scope.** The architect chose nine parts in answer to `split` on
#1265. The first part owns the corrections, their regression cases,
the success implication for actual arguments, the statements below
and the proof by composition. Parts 2 to 8 can proceed in parallel
using the shared statements as premises. Part 9 supplies the report
and success proofs and applies the composition to the proved parts
([below](#reports-success-and-the-composition-1341)).

**Correction.** Keep the point of failure at the source of
the invalid argument. Check each symbolic slot for which the parameters
it reads have self-contained substitutions. A name written in the
slot itself still uses the slot's own lookup. Test the input positions
before substituting, including inside both operands and after FN-3
forwarding. This preserves the independent error in `mixed` and avoids
looking up a foreign name in `separate`. Dropping the vector guard
alone leaves the second problem. Copying the guard into the statement
loses the first report. Both functions and nominal fields read
`constQuestions`.

`CArg.inputsReady` inspects the elaborated expression before
`CArg.subst`. A literal or a locally written name needs no position
in the input vector. A parameter needs a present argument with
`CArg.isValue`, and an operation needs both operands. A residual
operation on literals can itself give a fault such as division by
zero. It is safe to evaluate without looking up a foreign name.
An unavailable operand blocks only the slot using it. In
`Fixtures/EntryChecks.lean` a second file has its own alias of the
same spelling for a different negative constant. This distinguishes
correct treatment of the input from a lookup that happens to find
nothing in the original example.

**Operand range at substitution.** With the same unavailable first
argument and `k = 0`, `k * 18446744073709551616` must report the
right operand under CONST-1 condition 4. On `ab535de04` the
[regression run](https://github.com/Ming-Research/Whitefoot/actions/runs/49713018147/job/153137889841)
failed that diagnostic and both operand orders in `CArg.subst`.
The product with `18446744073709551615` passed. Checking only the
product folded both expressions to zero. `CArg.foldOp` now checks
both operands before arithmetic and the result afterwards. A failed
operation keeps its operands for `evalConstArg` to diagnose.

**Evaluation and the reported site.** At `2033d70ba`,
`localConstQuestions`, `ConstSuccess` and `CheckedConsts` use the
instantiation span for lookup. In `Names.lean`, `lookup` and
`NameScope.candidates` use the lexical point, path, domain and admitted
classes. For a failed lookup, `missRejection` reads the site for its
diagnostic. Use `slot.source`, `slot.point` and `slot.sites.argument`
for the symbolic test, elaboration and named const evaluation. This
matches `ConstCoverage` and the `WrittenEvaluation` statement for #1318
in #1272 at `e120afc30`. The proofs can use the same elaborated term
and evaluation directly without a lemma changing the site.

Continue to judge the symbolic expression on each instantiation with
its forwarded values. In the instance path, call `const4Fault` at the
argument and set only the resulting rejection's site to
`slot.sites.instanceSite.getD slot.sites.argument` [CONST-1 condition 4].
Keep the formation path and the operand sites of resolution errors.
The guards for `checkReportSite` in `Fixtures/TypeInterface.lean` distinguish
the argument at 17–22, the template's instantiation span at 16–23
and the two requests at 40–50 and 80–90 [MOD-8]. One case has no
separate instantiation span. Changing the span alone must
preserve the value or fault and both request locations.

Keep the correspondence between failures and reports for every
reachable instance. Require the positive evaluation conclusion on a
literal input vector and prove that the condition holds for **every**
reachable function and requested nominal on a successful entry. This
uses the successful-root arguments about written evaluation and literal
propagation, independently of the schedule. Local silence on a path
that already failed elsewhere cannot supply this premise. Keep
`EntrySuccess` and the equivalence with an empty report list unchanged.

**Successful entries and the supplied types.** This part and the premise
of the composition below describe the statements while they took
`ExternalResults`, which #1043 removed ([Composition](#composition-1043)). In #1272 at `f468bde21`
(also `6f901abcd`), `Fixtures/Roots.lean` lines 252–270 change the
const receiver of `slots_new` to `unit`. The `badReceiver` guards
check an empty `moduleStaged` list and a slot for `4` with that
receiver. The result still contains `Slots<u8, 4>`. There is no
integer range for `unit`, and `externalResults` is false. These
checks illustrate the missing input to `WrittenEvaluation`. They
do not establish all the premises of `ModulesPass` or disprove
`EntryChecksExact` in isolation.

Use the same original program throughout the successful-entry
corollary. Given a faithful encoder, `passed : ModulesPass pr l3 sel p u`,
`inputs : ExternalResults pr l3 p`, its `ViewOf`, the entry and
`EntrySuccess`, form `e : SuccessfulEntry` as in
`successfulRootsHold_of_parts` in `TypeProof/Roots.lean`. For
`instances : RootInstanceChecks` (#1317), `written : WrittenConstsEvaluate`
(#1318) and `arguments : RootArgumentsLiteral`, the applications are

```lean
have checks := (instances e).1
have evals := written pr l3 sel p u passed inputs
have literals := arguments e checks evals
```

Project the literal inputs for every reachable function and each
requested nominal and apply the local implication. The first two
statements alone cannot yield the induction along calls. None of
these steps needs a completed nominal schedule. Keep #1272's
intermediate placement and pending signature checks. Its guard on
all incoming values in `CheckedAt` would exclude the `mixed` case.

On a base without those statements, isolate the two steps needed
from literal propagation. At a successful entry, literal arguments
of a reachable caller give literal arguments of each callee and of
each nominal it requests. Start with the empty root, carry the prefix
of the path through induction on `Walk`, then project the constants
of the resulting lists. The two steps follow by specializing
`EntryLiterals` once that interface is available. For functions,
recover silence of `constQuestions` from the equality with the
template questions and success. For nominals, use the first summand
of `nominalFaults` for every request, including those later merged.

**Const arguments at an instance (#1342).** The two proofs use one
[`ConstApplicationSources` statement](../../../proof/Whitefoot/TypeProof/Sources.lean).
The architect chose separate proofs in question `const-source-owner`.
#1379 combines three statements about the same program under `ModulesPass`.
Their separate proofs supply the premises of that composition.
#1342 states those facts and uses them in
[`entryConstChecks_of`](../../../proof/Whitefoot/TypeProof/EntryConsts.lean).
#1341 uses these results to discharge the local conditions before
composing the instance checks. No chapter premise is left (#1307).

* `constApplication_of_mem` in
  [ConstSources.lean](../../../proof/Whitefoot/TypeProof/ConstSources.lean)
  locates a collected slot's root and head, even in a partial record.
  The count from `takeItems` identifies the application at that head.
* For an elaborated symbolic expression, `ConstApplicationFacts` gives
  agreement of the head lookups, the local group and binding inputs
  and an expansion of the written items. For a collected slot it also
  gives a declared const parameter at the expanded position. An
  arithmetic fault alone cannot establish this last fact.
* In the direction from a report, `written_of_slot` uses the receiver
  equivalence from piece 9b, then its typed expansion equivalence.
  In the other direction `slot_of_written` starts with the application
  in `WrittenConst`. Both use the reports of the source module, including
  for an introduced interface. Only the expression's own referenced
  parameters must have available inputs.
* `entryConstChecksAt` also covers a reachable function whose signature
  has no body. `entryConstSuccess` projects the literal arguments and
  empty reports of that entry directly for each function and request.
  `entryConstChecks_of` takes the successful-root statement
  `WrittenConstsEvaluate` and obtains `WrittenEvaluation` from that
  program's module verdict. The proof uses
  `instanceScope` for the same selection as the executable check.

**What may be shared.** The same run reported no failure in the
`both` example. Two calls supply `Holder<fn act<Left>, 0>` and
`Holder<fn act<Right>, 0>`. The parent keys agree after erasure.
Both give the same field fault at `n - 1` with the original program
restored. Substitution into `Inner<fn work>` retains different full
callback arguments. The proof terms at the end of the probe exhibit
both leaf types as subterms of the original parent applications. This
distinguishes equality of the fault lists from equality of the full
requests. The example uses a bundle. The graph case still needs the
transport proof for replacing entries.

**Interfaces for the composition.** `TypeProof/InstanceChecks.lean` gives
the contracts for the eight proofs. Each computational operation is a parameter with its
own correctness statement. The same operations must flow from argument
expansion to the inspected rows. The schedule is fixed before quantifying
over programs, entries and fuel, as `EntryChecksExact` requires.

| Part | Conclusion supplied to the composition |
| --- | --- |
| 2. Const arguments | `CheckedConsts` for each reachable function scope and every requested nominal, including interface forwarding. |
| 3. Function instances | Readback and equality with the template questions at each reachable key, including the case with no available scope. Together with part 2 this gives `CheckedAt` before scheduling. |
| 4. Expansion (#1344) | `FullArguments.lean` proves `fullArgumentsRead`. The returned list agrees in both directions with `Expands`. |
| 5. Request sources | `entryRequestOps` enumerates call edges, direct requests and one field step. `ReadsArguments.exactly` and transport of expansion between scopes equal after clearing entries give equal reader results, including failed reads. The mapped demand lists retain the full arguments and the original request site. |
| 6. Closure rows | Recover reachable full instances along the recorded parent edges. One faithful view must relate the whole list to its keys. |
| 7. Request coverage | Given genuine requests, direct keys from the recovered rows and field closure from retained representatives cover all `Needed` keys. Requests with equal keys give equal template faults. |
| 8. Schedule | Prove the fuel bound, stability, uniqueness and closure for `inspectedNominals`. For each actual visit, prove `RequestAt` at its recorded index in every faithful view. |
| 9. Reports and success | Given function and nominal coverage and fault equality, prove `CheckedReports` and both directions of the `EntrySuccess` equivalence for that run. |

**Function readback and exchange operands (#1343, #1272).** In
[`61f1b8c1d`, proof run 49738932995](https://github.com/Ming-Research/Whitefoot/actions/runs/49738932995/job/153222698019),
`Fixtures/EntryChecks.lean` lines 120–121 failed. At the fixed key
`exchange::<Slots<u64>>`, the reader decoded the argument but returned
no reports for `swap(first: target, second: incoming)`. Removing the
call or substituting `ConcurrentHashMap<u8>` gave no reports as expected.
The probes inspect the key directly and make no reachability claim.

Both readers then used `fnPlaces`, which omits the exchange in the body.
The references take no place [TYPE-8]. The call supplies the exchange
operand [FN-2, TYPE-9], as in `type9-neg-generic-runtime-content-swap`.
The same two assertions failed again at lines 136–137 on `463b09cb0`
in [proof run 49773272476](https://github.com/Ming-Research/Whitefoot/actions/runs/49773272476/job/153337215587).
#1272's `functionQuestions` collects the exchange operand of a call
for both readers. `Fixtures/EntryChecks.lean` keeps the two controls
and checks the instance against the diagnostic of the concrete
signature, independently of the readers' agreement:

```lean
#guard exchangeReports true slotsU64 == some [swapFault]
```

The two assertions failed once more on `463b09cb0` in
[proof run 50478162136](https://github.com/Ming-Research/Whitefoot/actions/runs/50478162136/job/155754164891)
and passed, with both controls, after the merge of #1272 on `e031ea63a`
in [proof run 50478164466](https://github.com/Ming-Research/Whitefoot/actions/runs/50478164466/job/155754173545).

**The premise of the composition.** At `52f7cc7b2` the current
`ViewSources` statement gives a view from `ModulesPass` alone.
On that base, isolate the proof for a fixed program with its view
and use the existing producer at the boundary. In #1272 at
`f468bde21`, `ViewSources` and `ScopeTypeSources` require
`ExternalResults` for that program. In `TypeProof/Closure.lean`
lines 81–83, `EntryChecksExact` still omits the premise. Its proof
cannot use evidence introduced later by its consumer.

With #1272's interface, change the statement in the same integration
as the call at line 326. The proposed type of `EntryChecksExact` is

```lean
∃ visit : NominalVisits, ∀ pr l3 sel p u, ModulesPass pr l3 sel p u →
  ExternalResults pr l3 p → ∀ r, Entry pr l3 p r → VisitsAt visit pr l3 p r
```

In `entryChecksExact_of_parts`, fix the one schedule, introduce the
program and its two proofs, then use `view pr l3 sel p u passed inputs`
from `⟨enc, faithful, view⟩ : ViewSources`. Use the same evidence in
the part statements that need the supplied types. `ClosureKeys`
quantifies over views and cannot supply one. Use the witness to
combine part 8's actual rows with part 2 and the `fullArgument`
clause of `ViewOf`. Soundness gives one direction of key membership
and part 7 gives the other. This constructs `CheckedNominals` for
part 9, while preserving provenance for every faithful view.

In `acceptedClosureEnds_of_parts`, the program clause of #1272's
`AcceptedClosureEnds` introduces `u passed inputs`. Apply
`visits pr l3 sel p u passed inputs` there, alongside
`(views pr l3 sel p u passed inputs).1` from `TypedViewSources`.
Pass the resulting per-entry statement to both `all_end` and
`coverage`. No premise asserts that all programs have correct
supplied types. The condition stays outside the executable checker,
MOD-9 independence and the implication from acceptance to finished walks.

Finiteness enters only the eventual completion clause. In particular,
`reached_scope` in `PartsWalk.lean` at `2bd528d58` gets the receiver's
module from the dependency clause of `FiniteInstances`. Coverage of
an already completed walk cannot assume that premise.

**Full argument reading (#1344).** `FullArguments.read` takes the nominal
identity from elaboration and reads the children from the original tokens.
The two applications in `NestedActual` in `Fixtures/TypeInterface.lean`
have the same type projection and select different function parameters.
Token partition bounds local descent. Each binding starts a fresh local
descent in its own record, once for the application and once for the
entries in member order.

Within a read, a declaration can be discovered once and completed once.
The table shares its complete result at all uses. The bound counts every
stored declaration under the bundle identity and every split of its file
directory into package and module path. This covers even a scope outside
a verified module graph. Only requested bindings enter the table.

At a blocked root every pending declaration has been tried without
progress. Induction on `Expands` shows that a derivable list then returns
its arguments or needs an undiscovered declaration. A pending binding
with a derivation would either discover such a dependency or complete,
and a blocked root itself discovers nothing. Thus every derivable root
returns. The [uniqueness proof](#written-uses-1275) identifies its exact
ordered result. The public reader's `none` rules out a derivation.

The request probes in `Fixtures/TypeInterface.lean` use this reader
with `entryRequestOps`, including on graphs with entries cleared.

**Row recovery and the proposed schedule for the later parts.**

1. In `TypeProof/EntryRows.lean`, `entryRowsRecovered_of_viewSources`
   fixes one encoder before choosing the reader for all programs.
   `EntryRows.liftRows` builds an array in discovery order. Bind
   `rows pr l3 q vs` once per closure to share the array across lookups.
   Each parent is already in the array. Its first enumerated call
   matching the child's packed key supplies the full child. The call
   equivalence in `ViewOf` gives existence through `successors_of_view`.
   `Enumerates` transports the selected call from the program with its
   entries cleared to the original program, including its actual site.
   The prefix proof keeps every earlier parent and call intact.

   `Recovers.representatives` uses `ClosureKeys` in the recovery view
   to pair each reachable instance with a reachable representative
   having the same packed key. `CompleteRows.reachableAt` gives each
   view a reachable witness at the same index. It leaves the request
   at that index to the proof of `VisitSources`.

   In `Fixtures/EntryChecks.lean`, `sameSite` calls `g` twice at
   one site with callbacks `a` and `b`. Both leaves have the same types
   and no calls. Exchanging their keys preserves the observed set of
   calls at that site and preserved the encoder laws before #1281.
   A single full instance cannot pack to the first key under both
   assignments. With #1281, `EncodingFaithful` also fixes the callback's
   key. In `g::<fn a>` it must be the root key of `a`. The fixture still
   checks every earlier law and proves that exchanging the concrete
   keys violates the new one (`exchangeFails`).
   The [regression run](https://github.com/Ming-Research/Whitefoot/actions/runs/49704841097/job/153110821459)
   rejected a single view for recovery on `4bdc8f6cd`. For each actual
   inspection, `VisitSources` keeps the index and full request fixed
   across views. Each view supplies its own requester there. Part 7
   needs only a reachable requester for each retained demand.
2. Enumerate **all** nominal subterms of a substituted result before
   discarding duplicate keys. For coverage, strengthen the induction to
   all nominal subterms of the input arguments. In
   `TypeProof/Generated.lean`, `GeneratedProof.origin` splits off
   subterms copied from those arguments. For a written head, repeat the
   substitution at the representative and prove that the complete terms
   agree. Apply this argument along calls
   and again along fields. A nested request inherits the outer site.
   For faults, prove uniqueness of the declaring record by TYPE-6,
   then use the two projections in `nominalFaults`. The request site
   is attached afterwards.
3. Mark a key on insertion into the queue, across all rows of
   this entry. Charge a step to processing a fresh key.
   `FiniteSet (Needed …)` bounds the terms, and since the keys are complete
   terms (#1284) also the number of inspections, including ones that produce no report.
   Prove stability of the complete array from queue exhaustion. No
   finite-set premise enters the proof for a run that has ended.
4. Read the rows actually produced by `Modules.inspectVisits`. For a
   non-root row use the tail equation of `BreadthFirst` to obtain a
   parent, then `mem_succsOf` in `TypeProof/Instances.lean` to find a
   real call. Show the search in `requestingCall` returns such a call.
   Mapping preserves the number and order of the faults. Flattening
   these rows gives the success equivalence using both directions of
   coverage and the fault equality from step 3.

The number of different keys as a function of source size is a
separate question.

#### One requesting row in every view (#1348)

Can two interpretations of the same typed calls disagree about the
full nominal request at one row? The distinction in part 6 above does
not by itself settle part 8. In the model at `cd8049021`, the answer
is yes, conditional on the view producer the composition already takes.
The example concerns records admitted by the model. It makes no claim
that a parser assigns the same span to two written calls.

**Kernel result.** [The probe at 115e135b5](https://github.com/Ming-Research/Whitefoot/blob/115e135b5cb3be9b1023d395a5ec24b2c773d831/proof/Fixtures/EntryChecks.lean#L316-L935)
passed [proof](https://github.com/Ming-Research/Whitefoot/actions/runs/49729698674/job/153192620552).
Its final example proves

```lean
ViewSources → FullArgumentsRead → EntryRequestsEnumerated →
  EntryRowsRecovered → ¬ EntryVisitsScheduled
```

The four premises are open inputs to `entryChecksExact_of_parts` on
that revision. The result rules out proving all five statements together.
It does not independently construct a global faithful encoder or disprove
the scheduling implication in isolation. The proof uses `decide +kernel`
for the concrete reductions. The small `withHolder` case remains in the
fixture. The linked proof is specific to the old statements.

* `source` and `premises` give the module and entry evidence, including
  unfilled records, paths and shapes for both files and a selector
  satisfying `SelectsByContent`. The first view comes from `ViewSources`.
  The closure contains `main`, `g<fn a>`, `g<fn b>` and `exit_status`.
  Both calls to `g` have span 800–805. Its body constructs
  `Holder<fn work>` at 205–215.
* `exchanged_faithful` and `swapped` give the second interpretation.
  `closureWalkExact` places every reachable key in the checked list.
  Exchanging the two keys preserves call membership in both directions
  at each site and preserves the type list at each key. The other
  conjuncts of `ViewOf` are independent of the encoding.
* `reachable` inverts the written calls. `onlyHolder` inverts all four
  constructors of `Requested`, including the signature of the pending
  function. The exit type is a host type. No argument, inferred item
  or field yields a second source. A request identifies its caller by
  the full argument of `Holder`. The two possible terms have one erased
  key. Neither full term has a fixed requesting index across the two
  views (`noCommon`).
* `incompatible` applies to **any** inspection list. The recovered row
  at index 1 must name `g`. Its construction supplies a direct request,
  so `VisitClosure.seeds` forces a visit. `VisitSources` rules out every
  such visit. `finite` covers `Needed` by the two full terms. `conflict`
  uses the larger of the closure fuel and the promised schedule bound,
  with stability of the completed closure. Returning unfinished forever
  cannot satisfy the statement.

**Two repairs.** [The comparison at a8b360ba8](https://github.com/Ming-Research/Whitefoot/blob/a8b360ba817d510597553470697bc5f8386a544b/proof/Fixtures/EntryChecks.lean#L937-L984)
passed [proof](https://github.com/Ming-Research/Whitefoot/actions/runs/49730409525/job/153194923327).
Both arguments start with the same invariant. Each retained demand,
restored to the original program, is requested by the full instance
recovered at its index.

1. `shared` uses the witness of `Recovers` once for the whole list.
   This suffices for the genuine requests in part 7. It would change
   `VisitSources` and the provenance promised by `CheckedNominals` to
   part 9 and `EntryCoverage`. Choosing an encoder per visit would give
   an even weaker result.
2. `anchored` proves the existing `VisitSources` when each view uses
   the same key for each reachable instance. The very same requester
   then works in every view, even if its full arguments cannot be
   reconstructed from the key. The equation concerns the forward map
   only. It has no finiteness or entry-success premise.

The second approach was selected for #1348. The merged #1281
(`TypeProof/Expansion.lean` at `92f4c7f6d`) provides a concrete
`L3.encoding`. Its callback law excludes exchanging the two concrete
keys in this example (`exchangeFails` in `Fixtures/EntryChecks.lean`).
The `withHolder` guard now uses `FullArguments.read`, `entryRequestOps`
and `EntryRows.liftRows` with that encoding to look for the corresponding
full demand at the construction site in each of rows 1 and 2.
The old contradiction is specific to the earlier laws. Readback alone does not establish
equality of token lists. The comparison proves that the primitive heads
`u8` with arities 0 and 1 both decode to the same type, without claiming
that the typed view emits the second spelling.

`ViewOf` now requires `enc.pack i = encoding.pack i` at each reachable
`i`. The producer of `ViewSources`
([#1271](#the-proof-of-the-view)) discharges this clause by reflexivity
for the concrete encoder. `ViewOf.agree` transports the requesting instance across
views. The laws for arbitrary inputs in `EncodingFaithful`, the
identity of nominals, the call and type equivalences, and the schedule
and report statements stay intact.

`TypeProof/EntryVisits.lean` seeds one queue in row order. A cursor
advances past one retained request at a time. The proof reconstructs
the direct requests followed by the field requests of the processed
prefix. Looking up a key in that stream selects the same full request
as looking it up in the queue. `EntryVisits.first_at` carries this
fact through grouping by row and restoration of the program to the
actual inspections. Grouping can change the order between rows.
`Needed` bounds the number of steps. Only the
eventual completion argument uses its finiteness.

#### Reports, success and the composition (#1341)

`TypeProof/EntryReports.lean` proves `EntryReportsExact`. By the tail
equation of `BreadthFirst` only row 0 has no parent. At any other row the
parent is an earlier row and `mem_succsOf` gives a call of the row's key.
Hence the search in `requestingCall` succeeds, and the call it returns is
one the parent makes. A parent may call the same key several times, so
`ReportedAt` speaks of the call the search selected. Each inspection maps
its faults in order, which gives `ReportsFor` with one report for each
fault, at the root and below it.

An empty report list clears every row and every visit. The closure's keys
give each reachable instance a row. `CheckedNominals` gives each request a
visit with its term, and `SameFaults` carries the empty fault list from
that visit to the request. In the other direction each row is a reachable
key and `RequestAt` makes each visit a request of a reachable instance.
The proof uses neither the walks' completion flags nor `FunctionsChecked`,
which the statement also offers.

`entryChecksExact` in `TypeProof/Composition.lean` joins the nine
parts. The headers of constructions were its last premise, and
`constructionHeaders` gives them (#1307).

The guards on `entryReports` in `Fixtures/EntryChecks.lean` compare whole
ordered lists written by hand. They cover nominals that fail at the root,
a function and a nominal that fail below it, two failures on one path, a
key with several callers and two entries that pass. After the module checks an
entry function has no generic argument that could make its own check
fail, so the root case uses the nominals it requests.

### Symbolic const arguments after module checking (#1379)

At `120445b1d`, piece 9b still separates reporting from recovering a
receiver. The consumer on #1342 at `1d8b7ed1e` states
`ConstApplicationSources` in `TypeProof/Sources.lean`. Given `ModulesPass`,
it asks about every selected declaration, including signatures. For a
slot that elaborates to an open expression, either collected or supplied
by `WrittenConst`, it needs agreement at the head, local source inputs
and a full expansion of the particular list. In the collected case it
also needs a declared const parameter at that position. The consumer's
`written_of_slot` first recovers the application from the collector.
It uses the declared parameter to recover the recorded receiver. Starting
the proof from an already typed slot would lose exactly this direction.

#### Observations

In [ConstSources.lean](../../../proof/Fixtures/ConstSources.lean),
`CallHeads` writes `n` in a function with `const n: u64`. Each row below
has complete unfilled records with the paths and shapes checked by
`SourceRecord`. [VerdictInputs.clean](../../../proof/Fixtures/VerdictInputs.lean)
checks successful formation, empty chapter 5 and 6 reports across the
selected modules and an empty unit verdict. The records passed these
checks. The open expression was parameter 0 and the receiver was absent.
Indices start at zero. These are executable record tests. They do not
check the compiler or prove a negation in Lean.

| Written change | Position | What the judgment loses |
| --- | --- | --- |
| `Pair<u8, n>()` becomes `Pair<n, u8>()` for `Pair<T, const k: u64>` | 0 | Relative order of the two kinds |
| Insert `fn pick` before `u8, n` in the same construction | 2 | A function argument taking a position |
| Append `n` to `cvt::<u8, u64>(1_u8)` inside the argument list after `::` | 2 | An item that cannot elaborate as a type |
| Call a function parameter as `pick::<n>()` | 0 | The list after the callee |
| Call an introduced member as `G::pick::<n>()` | 0 | The list after the member |
| Supply `::<n>` on a direct `swap` of two references | 0 | A written argument on an implicit header |

The [first run](https://github.com/Ming-Research/Whitefoot/actions/runs/49737724480/job/153218755997)
at `fb743ccee` exposed the reversed construction and the conversion.
In [run 49740070948](https://github.com/Ming-Research/Whitefoot/actions/runs/49740070948/job/153226389374)
at `e06ce5444` the only Lean errors were the rejection guards at lines
569, 580, 602, 604, 606 and 630. These cover all rows except the inserted
function, plus a synthetic missing signature. A temporary copy of
#1272's `externalResults` at `c3fc6be8f` held on all six. It inspects the
same filtered operation arguments, accepts an absent receiver and skips
a missing prelude signature. The shared statement above has no such
premise.

After #1344 merged, [run 49741176493](https://github.com/Ming-Research/Whitefoot/actions/runs/49741176493/job/153229986400)
at `805130ba7` failed the six source rejection guards at lines 570, 581,
603, 605, 607 and 677 and two synthetic ones at 631 and 685. The separate
`readKinds` guards found a complete expansion on every row. In particular
the first two gave `[const, type]` and `[fn, type, const]`, and the
conversion gave `[type, type, const]`. The temporary supplier copy also
had a name collision on `Program` at line 78 in this run. Its dependent
errors give no further evidence about #1272. The temporary probes are
preserved at the two commits. The six source guards failed on that revision.

The synthetic tests vary the supplied prelude. Advertising callable
`apply` with no signature leaves `apply::<n>()` without a receiver.
Adding the signature gives the same call a `u64` receiver. The fixture's
`BoxSlots` constructor has no owner in the inventory and also passes
with `n`. PRE-1 requires complete language-defined records. These tests
concern the supplier boundary. #766 at `5e33749e9` derives names and
signatures from the same declarations in `Prelude/Records.lean` and
checks direct implicit arguments in `Typing.lean`. The prelude's classes
and signatures are now fixed definitions that no supplied table extends, so
`BoxSlots` has no class
([Agreement with the draft](#agreement-with-the-draft-1307), items 4 and 6).

#### Where to check the arguments

`constructionTy` in [Typing.lean](../../../proof/Whitefoot/Typing.lean)
and `initializerArgumentFaults` share `constructionFault`. It compares
the expanded kinds with the selected declaration's ordered header
before separating types and consts. One forwarded `G<U, m>` and one
concrete binding each supply two positions. Both give position 1 with
receiver `u64`, respectively parameter 1 and literal 1. Counting written
groups would reject both.

The paired test for #1386 keeps `Pair<B>()` and the receiving header
fixed. The zero-member interface takes a type then a const, bound to
`u8` and `1`. The other program reverses both the interface parameters
and their actuals. Each binding matches its own interface [FN-3].
Both uses write one group and expand to two arguments. Only the second
supplies `[const, type]` to `Pair`.

[Run 49783432195](https://github.com/Ming-Research/Whitefoot/actions/runs/49783432195/job/153372294277)
at `e42c36a8d` adds just this test to `9de19529f`. Both declaration
checks, both expansion readers and the ordered use passed. In this pair
only the guards at lines 686–687 failed. The reversed use passed module
checking and had no selected TYPE-5 rejection. The other failures in
that job include the earlier counterexamples. With the ordered comparison
in place, both uses gave the expected verdicts in
[run 49783437331](https://github.com/Ming-Research/Whitefoot/actions/runs/49783437331/job/153372312103)
at `bfadb021d`. That build still failed the member and empty-list
checks below.

#### Reading the constructor's declaration

Merge `31266b5df` brings in #1342's declaration statement and both
consumer examples from `cbdff0c07`. The [proof job at
`9bbf73315`](https://github.com/Ming-Research/Whitefoot/actions/runs/49746467797/job/153247209364)
failed only in `Fixtures/ConstSources.lean`. The six rejection guards
above failed at lines 510, 521, 545, 547, 549 and 576. The three other
failures isolate two reads of the same prelude constructor.

| Check at that commit | Observation |
| --- | --- |
| Ordinary `None<u8>()` and `None()`, lines 595–596 | The first module passed and the second was rejected. |
| Initializer record format and resolution, lines 597–607 | Both records passed the format guards. The explicit application resolved to variant `None` of `Option`, with header `[.ty]`. |
| Initializer argument check, lines 608–610 | The explicit application produced a fault and the missing argument did not produce the expected semantic TYPE-5 at the constructor. |
| Public `Pair` via a qualified path and a file-local alias, lines 638–639 | Both selected the same declaration and ordered header, accepted both arguments and rejected a missing const at the same site. |
| CONST-2 value reader, lines 642–646 | It failed to return a construction of `Option<u8>` carrying variant `None`. |

The initializer probes isolate the readers. They do not measure a full
module verdict for those initializers. Draft TYPE-6 writes a prelude
variant alone. CONST-2 requires its exact enum instance and variant.
[The existing draft case](../../../tests/conformance/next/cases/const2-pos-prelude-enum-consts.wf)
writes both `True()` and `Some<u8>(value: 9_u8)`.

At the failing revision, `initializerArgumentFaults` resolved the owner
but looked up parameters under the spelling `None`. Separately,
`cvalueOf` elaborated that spelling as a type and copied the absent
member token. [Typing.lean](../../../proof/Whitefoot/Typing.lean)
now shares `typeCallee` with [Chapter6.lean](../../../proof/Whitefoot/Chapter6.lean).
A source variant alias supplies its enum reference and variant name.
A bare prelude variant uses `Prelude.variantOwner`. A complete prefix
whose head or argument elaboration fails yields `CValue.unresolved`.
Its children still supply the IDENT dependencies and take part in
renaming. Evaluation cannot succeed. An incomplete prefix still has
no read. In `instantProgram`, #1058 restores the package enum as the
declared type. The enum alias alone selects no constructor. TYPE-6 at resolution
precedes the resulting CONST-2 candidate at the semantic stage [DIAG-4].

[Declarations.lean](../../../proof/Whitefoot/Declarations.lean) supplies
`L3.constructionHeader` on the resolved identity, with the source header
expanded in its declaring scope. A missing declaration yields `none`.
`L3.nominalHeader` projects the kinds for instance checks. Both an empty
introduction and a nongeneric declaration give `some []` there. Only the
former requires a written list at a construction. Runtime capacity omission
remains a type-application rule. [Expansion.lean](../../../proof/Whitefoot/TypeProof/Expansion.lean)
proves that kind rendering preserves and reflects list equality.
`EncodingFaithful.expandedKinds` recovers typed positions from the
encoding's diagnostic spellings. The receiving integer type still
comes from `ReceivesConst`.

#### Initializer occurrences and expansion

[Written.lean](../../../proof/Whitefoot/Modules/Written.lean) keeps
`constRoots` and `rawItems` in prefix order, including the head. This
preserves the root, token, raw function and qualified path occurrences.
`expansionItems` uses the same non-initializer items, then gives each
actual in `c.bare` its own item at `(none, c.site)`. A declared type
keeps its own occurrence. In particular the variant spelling in
`None<u8>()` need never elaborate as a nominal type.
[Dependencies.lean](../../../proof/Whitefoot/TypeProof/Dependencies.lean)
uses this list for `WrittenItem` alongside binding entries.
`Construction` and `InitializerChecks` retain the whole outer application,
including its empty list. Entry discovery and the finiteness proof
enumerate both sources. `raw_const_root` in
[ConstSources.lean](../../../proof/Whitefoot/TypeProof/ConstSources.lean)
links the old stream to the roots without an expansion premise.
These are the inputs to #1283's general binding and application proofs.

#### Operation and bound-call judgments

The old conversion reader discarded arguments it could not elaborate
as types. `callTy` now requires a complete expansion and `operationTypes`
checks the type positions and the family's written arity from `Op.arity`
before asking for a result. An empty expansion can leave a valid type
pair intact. Failed expansion supplies no shortened list. OP-7 reports
an inadmissible written argument at the call. OP-10 disallows written
arguments on direct exchange even if a signature is supplied. Raw
function arguments and binding entries still use their explicit headers.

The approved judgment for #1386 (argument-rejections, option 1) checks
the count and each corresponding kind after FN-3 expansion. TYPE-5
condition 6 rejects a mismatch at the construction in the semantic
stage. For example, `Pair<n, u8>()` supplies a const and then a type
where the declaration expects a type and then a const. The counts
agree. Check both ordered lists before projection, independently of
the diagnostic text. The additional requirement in `809a1288d` to
print both lists in the payload remains a proposal. The joint revision
checks the ordered comparison independently of that rendering.

FN-5 condition 3 rejects further generic arguments on a call through
a function parameter or a bound interface member in the semantic
stage. Under GRAM-5 the complete callee in `G<U>::pick::<n>()` is
`G<U>::pick`. The qualifier `G<U>` selects the introduction. The payload
gives the condition, that callee and the additional written argument
`n`. The same call without `::<n>` remains a control. A second case
with `::<u8>` tests the written list without a const slot. Its callee
has a span distinct from the call and its extra arguments. Testing
only for a candidate in `reports` cannot show what `unitVerdicts`
selects.

The [pre-change proof run](https://github.com/Ming-Research/Whitefoot/actions/runs/49776084848/job/153346950377)
at `9de19529f` failed the diagnostic guards, including the separate
span for `pick` and both `tagShape` payloads. Those two payload guards
tested the proposed rendering. Their failure alone says nothing about
whether the initializer was rejected. The run also failed the
prelude and source alias value checks and the initializer enumeration
checks. The [preceding run](https://github.com/Ming-Research/Whitefoot/actions/runs/49773856198/job/153339224558)
at `192bb1c15` had the same six original failures and the three
initializer failures. These are Lean record checks. The compiler and
the conformance verdicts are unchanged.

#### Member selection and empty introductions

The traces at `f645ec464` predicted two gaps. The
[proof job at `bfadb021d`](https://github.com/Ming-Research/Whitefoot/actions/runs/49783437331/job/153372312103)
failed only in `Fixtures/ConstSources.lean`. Lines 699–726 account for
nine failed guards and lines 939–941 for three. The diagnostic printout
at line 1130 records both the candidates and the selected rejection.

**Selecting a bound member.** In [Typing.lean](../../../proof/Whitefoot/Typing.lean),
`typeCallee` identifies an interface before `memberCall` looks up the
member and selects an introduction. At `bfadb021d`, `callTy` emitted FN-5
condition 3 between these steps. With one introduction and a missing
member, `G::missing::<u8>()` got condition 1 as well. With two
distinct introductions and no qualifier, `G::pick::<u8>()` got
condition 2 as well. For a callee and call starting at the same byte,
[the fixture selector](../../../proof/Fixtures/Select.lean) compares
their end offsets before any payload field. Condition 3 won at [50, 60)
and [50, 57) respectively. Without the suffix, conditions 1 and 2
each marked the entire call at [50, 75). Replacing `u8` with `Missing`
selected TYPE-5 at [63, 70) in both programs, while the staged reports
still included the inapplicable condition 3.

Only a selected member now takes the extra-argument check [FN-5].
`memberCall` retains the original failure for the other calls.
`boundCalleeSite` locates all three FN-5 reports. The guards compare
the complete staged reports and the selection in `unitVerdicts`.
An explicit `G<U>::pick` among the same two introductions gives the
positive control and, with the suffix, condition 3.

`CallHeads.program` takes the call's root index from the header length.
In `markedFormal`, the enclosing result and the result in `unitSigW`
both precede the call in [`constHeader`](../../../proof/Whitefoot/Modules/Written.lean).
The old `(1, 0)` marked the nested result. The guards check the
`.fnArg` head at `(2, 0)` for that record and `(1, 0)` for the member
calls, including the point, path, remaining tokens and recorded span.

**A generic list that expands to zero parameters.** Consider
`interface I {}`, `binding B : I {}` and `struct S<interface I> {}`.
FN-3 admits the empty binding. The earlier [empty-group experiment](https://github.com/Ming-Research/Whitefoot/actions/runs/49660880129)
established the expansion of such a binding in a different scope.
Here the introduction supplies no binders or members. In
[`Declarations.lean`](../../../proof/Whitefoot/Declarations.lean),
`expandParams` gives `[]`, and both `expandArgs []` and expansion of
the single item `B` give a successful empty list. At `bfadb021d` both
the expression and the initializer `S()` gave empty reports and no
selected rejection. [`initializerArgumentFaults`](../../../proof/Whitefoot/Chapter6.lean)
also missed the required list independently. The other two rows
passed in both contexts.

| Declaration | Construction | Written actual items | Expanded kinds | TYPE-5 condition 6 |
| --- | --- | ---: | --- | --- |
| `S<interface I>` | `S()` | 0 | `[]` | Missing list |
| `S<interface I>` | `S<B>()` | 1 | `[]` | Pass |
| `Plain` | `Plain()` | 0 | `[]` | Pass |

The declared constant type stays `S<B>` in the first two rows.
GRAM-2 requires at least one item in a written list. The resolved
source declaration's unexpanded `header.generics` tells whether
the list is required. `constructionFault` checks that fact alongside
the expanded kinds. It is a spelling check on the use
[TYPE-5]. The two expanded lists still describe the same instance
[FN-3].

#### Joint check with #1386

At `04d3fc73dc5cc6ac141ddac67b04bf02d419665a`,
[proof](https://github.com/Ming-Research/Whitefoot/actions/runs/49787782565/job/153387244325)
and [static](https://github.com/Ming-Research/Whitefoot/actions/runs/49787782565/job/153387244709)
both passed in run 49787782565. The draft differs from `809a1288d`
only by omitting the proposed TYPE-5 payload requirement. The proof
build checked the matching coverage marks and compiled the guards in
`ConstSources`, `VerdictInputs` and `TypeInterface`.

* All six source counterexamples above were rejected. The two valid
  groups in the `Pair<B>()` comparison gave opposite verdicts at the
  construction. The three empty-list cases matched the table in both
  expressions and initializers.
* Missing and ambiguous members gave only conditions 1 and 2 respectively
  at their callee spans, with or without `::<u8>`. A missing type inside
  that list still took precedence. The selected member and the function
  parameter each gave condition 3 for a further written list.
* Both spellings of the public `Pair` selected the same header and
  agreed on the module verdict after changing the private field type.
  Both spellings of `Signal::Ready` produced the same enum value. Failed
  constructions retained the dependency on `seed` through renaming.

The theorem table and standard axiom check passed. The build checked
the conditional composition below and its use by `entryConstChecks_of`.
At that stage the three inputs and `ConstApplicationSources` were open.

At `d42536e08` the [control on the original model](https://github.com/Ming-Research/Whitefoot/actions/runs/49794173596/job/153409201214)
kept the same const position and receiver for a direct call to
`leaf::<u8, n>` and for that function passed to `take`. The qualifier
in `G<U, m>::pick::<n>()` kept its own `u8` receiver for `m`, but
the FN-5 condition 3 guard for the added `n` failed. The other three
failures were the value of a correct `Some<u8>` initializer and the
checks for a single CONST-2 report with a wrong field name or a
`u16` payload. The expression with the same wrong payload already
reported TYPE-5 condition 4 at the operand. At `54f3ac82c` the
[proof build](https://github.com/Ming-Research/Whitefoot/actions/runs/49794171614/job/153409210512)
passed all these guards.

#### Which construction rejection reaches the caller?

Joint run 49787782565 establishes rejection of all three bad uses of
`Pair`. Its guards check the selected rejection for only one of them.
Inspecting [CallHeads](../../../proof/Fixtures/ConstSources.lean) at
`04d3fc73d` and `54f3ac82c` gives the same coverage. The declaration
expects `[type, const]`. Each use has the construction site `cat 50 62`
in the fixture record [TYPE-5, condition 6].

| Use | Expanded kinds checked by both readers | Check of the diagnostic at those revisions |
| --- | --- | --- |
| `program (makePair true)` | `[const, type]` | `mismatch` finds a semantic candidate |
| `insertedFunction` | `[fn, type, const]` | `mismatch` finds a semantic candidate |
| `pairUse true` | `[const, type]` | `rejectedConstruction` checks the selected rejection and its semantic report |

The distinction matters even with successful formation. A nonempty
report list makes [`clean`](../../../proof/Fixtures/VerdictInputs.lean)
false before it consults the selection. A different rejection could
therefore win while both `!clean` and `mismatch` hold. Conversely, on
the original model at `805130ba7`, the failed `!clean` guards at lines
570 and 677 imply that both unit verdicts were empty by the definition
of `clean` at that commit. This deduction from run 49741176493 gives
the earlier behavior of the first two uses. The reversed binding has
its own failed selection guard in run 49783432195.

All three programs now have separate `rejectedConstruction` guards
at `constructed.wf` bytes [50, 62), alongside the expansion checks
and the existing slot and candidate guards. Each tests the rule,
condition and full site returned by
[`unitVerdicts`](../../../proof/Whitefoot/Modules/Composition.lean)
and finds that very rejection tagged `.semantic` in the reports.
Each expansion is checked independently of how the payload is printed.

On the original model at `442ea23a6`, the [proof build](https://github.com/Ming-Research/Whitefoot/actions/runs/49797476833/job/153420629919)
failed exactly those three selection guards at lines 534–536. At
`bc0643f1f5f4a1d42a7a17b50218b4a47c24f35a` the joint
[proof](https://github.com/Ming-Research/Whitefoot/actions/runs/49797480328/job/153420643256)
and [static](https://github.com/Ming-Research/Whitefoot/actions/runs/49797480328/job/153420643739)
checks passed. Each of the three isolated programs selected semantic
TYPE-5 condition 6 at the construction.

If another report wins, compare the staged reports with the selected
value. Frontend reports across the unit precede the semantic reports,
which are considered in bound module order. Within a selection,
[`fixtureSelect`](../../../proof/Fixtures/Select.lean) compares stage,
file ordinal, start, stop and rule order before its remaining tie
breakers. DIAG-4 fixes precedence at the same offending use and leaves
the order between distinct semantic nodes to the implementation.

#### Independent lookups and erased function arguments

The review controls at `191b50b85` add a second error to the construction
and exchange examples. A missing operand base still requires TYPE-5
condition 2 at the place, even when the call cannot produce a result.
A private field in an imported struct requires only the resolved owner
for MOD-5. The separate conversion control records a narrow site for
`Missing` in `cvt::<u8, Missing>`. A second TYPE-5 condition 1 at the call
would win on its earlier start. The guard checks both the complete list
of resolution reports and the selected site.

For CONST-2 the declared type uses `Tagged<fn pick>`. The initializer
tests vary a function directly, inside another function's arguments and
under a nominal argument. They also vary a type supplied to a known
function. FN-3 checks raw arguments independently, so module rejection
alone cannot show that evaluation failed. The guards inspect the retained
field and dependency on `seed`, the renamed dependency and the absence
of an evaluated item. The successful controls check the aggregate value.

At `191b50b85` the [initializer trace](https://github.com/Ming-Research/Whitefoot/actions/runs/49802064100/job/153436552833)
showed FN-3 at the application and both `seed` and `item` in the evaluated
environment despite the missing function. The separate diagnostic trace
failed to elaborate because the stage was ambiguous. At `144393a00`
the [proof build](https://github.com/Ming-Research/Whitefoot/actions/runs/49802060253/job/153436537677)
passed the lookup, access and failed-value guards. Its one remaining
failure was the combined positive control. Both revisions declared a
helper named `wrap`, a reserved mode word [OP-7, TYPE-6 condition 1].
The comparison starting at `5d5d1dbc4` uses `relay` and checks each of
the four successful initializers separately.

The [pre-fix run](https://github.com/Ming-Research/Whitefoot/actions/runs/49804183262/job/153443828707)
at `5d5d1dbc4` passed all four positive controls and failed eight guards.
The [proof build](https://github.com/Ming-Research/Whitefoot/actions/runs/49804184444/job/153443832796)
at `78a0a81ebeaf901f1c456d9ecd788f32aa18cbca` passed the same guards.
Only the diagnostic printouts were removed from the fixture.
[Static checks](https://github.com/Ming-Research/Whitefoot/actions/runs/49804184444/job/153443833412)
also passed on that revision.

| Use | Before the fix | After the fix |
| --- | --- | --- |
| Reversed `Pair` with a missing field operand | Only semantic TYPE-5 condition 6 | TYPE-5 condition 2 selected at [66, 73), condition 6 retained |
| Explicit `swap` type with a missing borrow base | Only semantic OP-10 | TYPE-5 condition 2 selected at [60, 67), OP-10 retained |
| Imported `Pair` with a private field and reversed arguments | Failed the MOD-5 selection guard | MOD-5 selected at [50, 79), condition 6 retained |
| Conversion with a missing type | Both [50, 75) and [60, 67) reported, [50, 75) selected | One resolution report, TYPE-5 condition 1 at [60, 67) |
| Three missing function names and one missing type inside a function argument | Four failed guards, with `item` evaluated in the direct function trace | All four retain the child and fail evaluation. Each missing function selects FN-3 condition 1. |

#### Lookup sites inside rejected calls

The [trace at `3e94021db`](https://github.com/Ming-Research/Whitefoot/actions/runs/49827692982/job/153527019017)
shows why the selected rejection and the staged reports both matter.
In `Pair<Option<Lost>, 1>()`, typing the expression and reading the
initializer each produced TYPE-5 condition 1 twice. The report on the
construction [50, 73) won over the one on `Lost` [62, 66) by byte start
[DIAG-4], even though the two lists had opposite orders. The initializer
also had a semantic CONST-2 report. Both construction checks now use
expansion to decide whether they can check the argument kinds. The
token walk reports each failed lookup at its written use.

In `G::absent(x: lost)` and `G::absent::<u8>(x: lost)`, the only report
was FN-5 condition 1 at [50, 59). Even without a member signature,
the operand has a place base to resolve [TYPE-5 condition 2]. The
[four guards at `4b60951f2`](https://github.com/Ming-Research/Whitefoot/actions/runs/49830882021/job/153538242935)
require a single resolution report in each program and its selection
at the name. The operand sites are [63, 67) and [69, 73). Separate
checks retain condition 1 and exclude condition 3.

The calls of a source function and of a prelude function with a
signature still reported a failed lookup in the written list at the
whole call, as the construction had. `expandArgs` reports only failed
type and const name lookups, and only at the site it is given.
Chapter 6's `applicationFaults` walks every name of these lists, which
`constRoots` lists for each call, and reports it at its written site.
Both calls now use the expansion only to decide whether the list can
be checked. The destructuring reader shared that report, but a struct
destructuring writes no generic list [OWN-13] and
`SourceRecord.shape` refuses one, so no source record reached it. It
reads the expansion the same way. On the same paths a call that
yields no signature skipped its operands: a failed expansion, an FN-2
kind mismatch, a callee whose lookup fails and a prelude function with
no signature. Each now resolves its operands' place bases
[TYPE-5 condition 2]. The guards after `missingType` in
`Fixtures/ConstSources.lean` check each case and the refused
destructuring list.

#### The four parts and their shared statements

The split selected for #1379 leaves the executable corrections, regression
cases, three statements and their conditional composition in the first
part. The other three parts prove one statement each. They can start
from the first merge independently. #1341 supplies the result of the
composition to #1342's `entryConstChecks_of`. The composition itself needs
just the three statements.

The statements in [ConstApplications.lean](../../../proof/Whitefoot/TypeProof/ConstApplications.lean)
share the quantifiers of #1342's
`ConstApplicationFacts`. Fix `ModulesPass pr l3 sel p u`, a selected
module and a declaration of that module, and use their `NameScope.of`.
Fix one slot whose elaboration at its own argument site succeeds, with
an open or a closed expression (#1318). Keep the disjunction of collection and
`∃ ty, WrittenConst sc slot ty`. For **each** `ConstApplication` at the
slot's root and head, retain its point, site, domain, path and items.
For these same data the three obligations are as follows.

| Statement | Additional input for this application | Result |
| --- | --- | --- |
| `ConstApplicationExpansions` | None | `∃ xs, Expands sc pt s items xs` |
| `ConstApplicationPositions` | Any such `xs` and its derivation | `ConstSourceInputs sc pt (constDeclarations sc.p) items` and `∃ c, xs[slot.position]? = some (.constant c)` |
| `ConstApplicationReceivers` | The same derivation and the constant at that position | `ConstHeadAgrees sc pt s dom q` and, if collected, `∃ ty, ReceivesConst sc dom q slot.position ty` |

`constApplicationSources_of_parts` chooses the witness once, applies the
second and third statements to it and returns the four conjuncts in
#1342's order. Requiring
each part to find its own list would force another proof that the lists
coincide. The position statement needs only the kind at the index.
The existing site and elaboration evidence stays with the slot. On the
written branch, `WrittenConst` already supplies `SuppliesConst` and
uniqueness of the application at the root and head identifies its items.
On the collected branch, piece 9b's first equivalence supplies that
relation before receiver agreement is known.

The parallel branches affect distinct parts of this boundary. At
`824bdcc64` #1270 preserves the root numbering with `applicationRoots`
and `isTypeRoot` and reads prelude signatures in `preludeScope`.
At `632540e86` #1281 retains `expandArgs` and resolves nested functions
with `resolveFns` for the call view. At `609c388f8` #1328 checks the
interface record and resolves a variant through its owner. At
`3fb527e0e` #766 checks the explicit list in `Prelude.inferredArgs`
before inferring direct arguments. At `d264465c7` #1272 still uses
the filtered type list in `externalAt`. Reconcile that projection with
the operation judgment when both are present. These are branch readings,
with no integrated proof result yet.

At `6fcc83c08` the shared base includes #1281 and #1328. The other
branches still have separate consumers. At `5c5f6cff4`, #1270 moves
`L3.inventoryScope` beside `scopeOf` with the same definition and keeps
the order of application roots. At `28500cbbb`, #1283 still reads
`rawItems` for `WrittenItem`. Its proofs need the initializer children
in `expansionItems` above. At `119e8805b`, #1272's `externalAt` still
filters operation arguments. Agreement with the supplier concerns
the list that `operationTypes` returns after complete expansion.
At `785dccaa0`, #766 checks the direct list inside `inferredArgs`
after finding the signature. The direct exchange rejection here
also covers the missing-signature control.

Main `59404adc8` contains #1272. Its merge here keeps
`L3.inventoryScope` in `Declarations.lean`, beside the construction
header that reads it, and #1272's `boundaryScope` and `instanceScope`
in `Chapter6.lean`. `externalAt` in `TypeProof/Sources.lean` now
compares the supplier with the operation row at the list `callTy`
passes, the result of `operationTypes` on a complete expansion. Where
that list is absent, `callTy` asks the supplier nothing, so the premise
has nothing to check. The filtered list could name types `callTy` never
passes: for `cvt::<u8, Missing>` it kept `[u8]`, while `callTy` passes
no list. The guards after `conversionRow` in
`Fixtures/ConstSources.lean` check both directions: a supplier wrong
only at the list a binding supplies to `cvt::<B>` fails the premise,
and one wrong only at that surviving `[u8]` passes it. The exchange's TYPE-9 placement question now comes from
`intermediateQuestions` in `Chapter6.lean`. It is still asked when
OP-10 rejects written arguments on a direct `swap`, as a separate
question about the operand's type. The example after
`constApplicationSources_of_parts` takes #1272's `WrittenConstsEvaluate`
in place of the removed `WrittenValues`.

#### Obligations of the three subsequent proofs

1. Relate each root and head of `DeclView.constRoots` to its own
   judgment. Use complete item boundaries and #1283's binding and
   application results at that declaration. A `WrittenItem` can be one
   child of a reconstructed call. Recover its siblings, handle the
   referent wrapper and transport expansion across sites.
   `FullArguments.absent` characterizes failure. It cannot establish
   success from module acceptance. The incomplete `shortField` above
   already rules out using unrestricted `ArgumentsPass` for this step.
2. Derive `ConstSourceInputs` along the actual path. Use token shape and
   the introduction's order for binders. Resolve forwarded const names
   locally. At a binding compare group and nominal lookup in its writing
   scope. Exclude a return to that scope on the expanded path, remove
   its key for descendants and keep it for siblings.
3. Piece 9b gives a slot for every expanded const. For the converse,
   use the receiver-independent equivalence in `ConstExpansion` to obtain
   `SuppliesConst` for the collected slot. Induct through its direct,
   later, forward and binding cases with the local inputs and expansion.
   Earlier siblings add their entire expansion width, forwarded binders
   precede members and binding arguments precede entries. This places a
   const at the exact index.
4. Match TYPE-6 to L13 for that head. `LookupExtendsResolve` allows
   several module domains and extra prelude classes. Specialize it to
   the role and use the module inventory and access checks to exclude
   competitors. Compare ordered kinds in the selected declaration's
   scope to recover `ReceivesConst`. A permitted omitted trailing
   capacity cannot change an existing index. Keep the independent
   reporting guarantees of piece 9b on arbitrary records.

#### A callable name without its receiving declaration (#1385)

At `c3013d536`, [the proof job](https://github.com/Ming-Research/Whitefoot/actions/runs/50568377736/job/156034340189)
checked `CallHeads.PreludeReceiver` in
[`ConstSources.lean`](../../../proof/Fixtures/ConstSources.lean).
The model records describe a function with `const n: u64` calling
`slots_new::<u8, n>()`. Both inputs advertise the same callable. The
second deletes only its signature from `l3Fixture.prelSig`.

| Input | Source record checks | Module reports and verdict | Expanded argument at index 1 | Collected receiver |
| --- | --- | --- | --- | --- |
| Fixture signature | pass | empty, no rejection | `.constant (.param 0)` | `u64` |
| Signature removed | pass | empty, no rejection | `.constant (.param 0)` | absent |

The guards check the record shape, the actual module judgments, the
call root and head, the slot's elaboration and the full reader's result.
The Lean example proves that no type satisfies `ReceivesConst` for the
second call. Resolution still selects the prelude function. In
[`Typing.lean`](../../../proof/Whitefoot/Typing.lean), `callTy` checks
the operands of a non-exchange prelude call with no signature and returns
no result. In [`Sources.lean`](../../../proof/Whitefoot/TypeProof/Sources.lean),
the callable prelude branch of `ReceivesConst` requires that signature.
This is executable evidence for the failing input and a proof of the
missing receiver, not a kernel proof of the negation of
`ConstApplicationReceivers`.

[PRE-1](../../../spec/next/kernel-appendix.md) gives `slots_new` its
complete signature. A writer cannot remove it. #766, merged after that
run, derives both the callable entries of `moduleNames` and `signature`
from `Prelude.functions` in
[`Prelude/Records.lean`](../../../proof/Whitefoot/Prelude/Records.lean),
and `L3Params.prelSig` reads that lookup. The second input above can no
longer be stated. The fixture now derives a signature for every callable
in `moduleNames` and keeps the call as a control, with the symbolic `n`
and with the literal 3.

A mismatch at a prelude operation needs the call's own typing.
`TargetOf` covers a prelude callee only where it is the exchange or
`L3Params.opKind` gives it no kind, so the last clause of `DirectChecks`
says nothing about a callee that the supplier classifies as an operation.
`callTy` still compares the written kinds with the PRE-1 header there.

**A construction whose head declares no parameter.** In `RunMember` of
[`ConstSources.lean`](../../../proof/Fixtures/ConstSources.lean),
`let x = Run<3>::V();` passes the source record checks. The full reader
returns the constant at index 0, and the collected slot has no receiver.
The same holds with a symbolic argument. An example proves that no type
satisfies `ReceivesConst` at that head. The same call on an enum with a
`const` parameter receives `u64`. This is the construction with no header
that #1415 found, now with an argument. Its module had no report
([proof run 51269242742](https://github.com/Ming-Research/Whitefoot/actions/runs/51269242742)
at `45e6bb7b3`) until TYPE-5's condition 8 rejected it (#1307). The guards
now read that report, and the receiver proof uses `constructionHeaders`,
which condition 8 gives.

**A const argument after the member.** `extraProg "Run"` in the same
fixture is `Run::V::<3>()`. The argument's head is the path `Run` read as a
callable, which module resolution does not find, so `ConstHeadAgrees` fails,
and an example proves that. TYPE-5's condition 8 rejects this construction
too. On `Chosen`, which has a header, condition 6 refuses the argument.

**A construction through an alias of a variant.** With
`Picked = pkg::Chosen::V`, where the enum `Chosen` has a `const`
parameter, `Picked<3>()` names a variant, which receives no argument.
MOD-4 refuses the alias because the enum is generic. `DeclView` held that
fact twice, as the field `generic`, which MOD-4 read, and as
`header.generics`, which TYPE-5 reads, and no source record check compared
them. A record with a `const` parameter and `generic := false` had no
report and no receiver, although `Chosen` has a header
([proof run 51287374378](https://github.com/Ming-Research/Whitefoot/actions/runs/51287374378)
at `f51b48069`). `DeclView.generic` is now computed from `header.generics`,
so that record cannot be written, and `picked` in `RunMember` has the
MOD-4 report.

#### The receiver of each const argument (#1385)

[ConstReceivers.lean](../../../proof/Whitefoot/TypeProof/ConstReceivers.lean)
proves `ConstApplicationReceivers` (`constApplicationReceivers`), and from
it `ConstApplicationSources` (`constApplicationSources`).

- **Lookup.** `Listed.agrees`: where a type can receive a const at a head,
  module resolution and TYPE-6 lookup select the same declaration. MOD-4
  and the inventory conditions of TYPE-6 leave no local declaration and no
  second target of the spelling.
- **Form of the head.** `head_place` finds, from the place of a head in a
  root's tokens, whether it is an item of a written type, a binding's
  interface, a construction, a call or a binding entry.
- **Receiver.** Each form has a check of the kinds of the whole list
  against the header of its head: FN-2, FN-3 and FN-5, and TYPE-5 for a
  construction. The kind at the argument's index then gives the parameter,
  whose type is the declared one, or `u64` for a prelude capacity. A list
  that omits a runtime capacity is shorter and moves no index.
- **Calls.** The report of a call is empty in an accepted module, so its
  callee is found, is no operation, function parameter or member where it
  has a const argument, and constructs no opaque prelude type.

`Known.receives` states the result for one declaration without
`ConstructionHeaders`: the argument has a receiver, or the declaration
constructs a nominal without a header. `Known.headed` excludes the second
case by `constructionHeaders` (#1307). `constApplicationHeads` then gives
the agreement of the two lookups at every const argument, and
`writtenConstHeads` gives it for each `WrittenConst`.

**Premises.** `ConstApplicationReceivers` and
`ConstApplicationSources` leave none. `entryConstChecks_of` also takes
`ModuleVerdictSources` and `WrittenConstsEvaluate`, the second of which
follows from `ConstApplicationSources` and `ConstNameValues`, both proved.
`InventoryConditionsGiveOnce` is proved. An example at the end of the file
applies them.

### Module inputs (#1063)

`Chapter6Statements.lean` asks for two different comparisons. For any
two programs, any module and fixed suppliers, equal `ScopeView.of
closureScope` must give a permutation of each judgment's entire list
of rejections, including repeated sites. This is the premise of
`ModuleVerdictReadsOnlyInterfaces` in `Modules/Statements.lean`, which
#515 proves in `Modules/Locality.lean`. For a
change of the own graph's entries with both graphs formed, each list on
the typed inputs must agree in order (`TypeProof/Sources.lean`,
`EntryJudgmentsIndependent`). Neither comparison assumes acceptance.
The reachable interfaces include the ones needed to read a dependency's
declarations. MOD-5 still controls which names a writer can use directly.

#### Equal views with different reports

These are hand-built L13 records in `proof/Fixtures/ModuleLocality.lean`.
The [proof job on d39f75498](https://github.com/Ming-Research/Whitefoot/actions/runs/50569158728/job/156036806206)
failed exactly the guards at lines 98, 125, 161 and 196 in that revision.
Each comparison checked view equality before inspecting the reports.
The experiment used the chapter 6 judgments before DIAG-4 selection.
The table and the next two sections describe that revision. The fixture
now numbers these pairs 5, 6, 3 and 4.

| Pair | Change outside the view | Reports in the queried module, before and after | Control |
| --- | --- | --- | --- |
| 3, root | Forward `T` or pass `Option<T>` in a recursive call in `data/sign.wf` with the same misplaced `main.wf` site | Zero then one FN-6 | With the proper site only `data` reports the growing call, once |
| 4, standard library module `x` | Omit or include a bundle call selecting `std::x` | Zero then one TYPE-2 at `Loop.next` | The unit changes from the bundle alone to the bundle with the library dependency and `x` |
| 5, root | Change an unrelated private field in selected `data` from `u8` to six nested applications of `Option` to `u8` | Zero then one TYPE-2 at `Start.next` | Both units contain the same two modules in order |
| 6, root | Change the modifier of private `data::Hidden` to `nocopy` | No report then OP-7 at offset 52 | The ordinary operation supplier gives no reports in either program |

Pair 3 exercises the file filter on unit-wide `fn6Faults` in
`moduleStaged` in `Chapter6.lean`. It makes no claim about a parser producing a
misplaced site. Pair 4 asks directly for the judgment of `x` even when
the bundle does not select it. Its own interface contains
`struct Loop { next: Loop; }` in both inputs. `Inventory.ofProgram` in
`Declarations.lean` follows `unitModules`, so `layoutCycleFaults` skips
the missing key. MOD-10 still requires a build to skip unselected
modules. A direct query's answer and the choice to ask it are separate.

Pair 5 keeps every field in its own file. `Start.next` stores
`D0<Start>`. Each of D0 through D7 stores two nested applications of
the next constructor to its parameter. D8 stores the parameter. From
D8 through D0 the lengths are 1, 3, 7, ..., 511 by doubling and adding
one. The first field of Start makes 512. In the
[instrumented run on 8a522128e](https://github.com/Ming-Research/Whitefoot/actions/runs/50567827070/job/156032620711),
`layoutCycles` found nothing at 511 and a path of length 512 at 512
in both inventories. The two inventories had 65 keys and field depths
3 and 7. The bound in `decideLayoutCycle` was 66 times 5 or 66 times 9,
giving 330 or 594. Only the latter found the cycle. This disproves
locality even with the ordinary supplier and fixed selection. The run
does not establish every premise of `LayoutCycleDecides`. Piece 16
needs a complete decision and the first eligible field of the cycle.
Merely removing the private declaration would leave both walks short.

In pair 6 a fixed artificial `opResult` returns the private type for
`imin(1_u8, 2_u8)`. The caller compares the result with itself.
`Typing.exprTy` consults the equality property of the injected type.
`externalResults` was false on both programs. That check was a premise
of later results, absent from both the locality statement and
`ModulesPass`. The observation concerns the Lean input domain of that
revision and does not show that an OP-17 row supplies this type. #1043
removed the supplier.

The `importedLimit` control reads an interface constant through an
alias in an array length and a local initializer. Adding an implementation
record increases both `declCount` and the record count. The correct
`u64` initializer gave no report on either input and the wrong `u8`
one gave CONST-2 on both. This checks one use of each bound. It leaves
the general recursion argument open.

#### What projecting the records alone loses

The second experiment on d39f75498 kept the present own records and
reachable interfaces from the view, cleared the own entries and ran
the same judgments, including the old unit selection and walk bound.
Both projected roots in pair 3 had zero FN-6 reports. Both queries in
each of pairs 4 and 5 also had zero TYPE-2 reports. In pair 6 both
projected root lists were empty. Typing each projection separately
also gave empty combined chapter 5 and 6 lists at both modules, while
the original restricted input still gave OP-7. This experiment did
not prove `ModulesPass` for the projected programs.

At that revision the proof in `TypeProof/ModuleReports.lean` recovered
`moduleStaged` on the erased program directly from the two filters.
The projection breaks that inference. Its public result requires the
original program's reports, including the exact TYPE-9 questions
(`TypeProof/Domains.lean`, `DeclarationReports` and `OriginalReports`).
`TypeProof/ModuleVerdicts.lean` uses those reports to derive `Formed`,
`PassesFN6` and `Regular`. Assuming any of them for this transfer would
be circular. `WrittenEdges` only supplies `GraphDecides` under `Formed`
for unit members. It cannot establish the comparison on arbitrary inputs.

#### Switching the judgments

The input, its judgments and the transfer of a passing verdict back to
the original reports are in
[Restricted module checks](#restricted-module-checks-1555). Until #1063
the judgments in use read the whole program. At `f45aee9b8` one guard
failed, the library module asked about while the bundle does not select
it, with no TYPE-2 report
([run 51069079008](https://github.com/Ming-Research/Whitefoot/actions/runs/51069079008/job/157684710071)).
The other three pairs already passed. The misplaced FN-6 site passes since
the written graph of #1060, the long layout cycle since the search of
#1064 and the supplied private type since the operation reads of #1559.

* `chapter6Judgments` was defined in `ModuleInputs.lean` from
  `ModuleInput.judgment`, and is now in `ExpansionLimit.lean` with FN-12's. No statement changed its text, and the
  composition starts from `ModulesPass`.
* `moduleReportSources` follows from the composition, no longer directly
  from the two filters. `inventorySources_of` in `Names.lean` and
  `rootCycleTransfer_of` in `RootCycles.lean` need it, and the
  composition imports both files, so they take `ModuleReportSources` as a
  premise. No proof in the composition uses either result.
* The guards that compare the judgments with the whole program read the
  latter from `type6Inventory` and `moduleStaged`, since comparing with
  `chapter6Judgments` would compare a list with itself.
* No conformance verdict and no fixture's expected report changed.

`ModuleReportSources` transfers only a passing verdict, so no theorem
ties the whole program's reports to the judgments on a rejected program.
The guards that state what a module's check reports therefore read
`moduleReports` or `bindingCycleReports` in `Fixtures/Modules.lean`,
which tag the reports of `chapter6Judgments`. A control, `b52df1ddc`,
cut each judgment's list to its first report. Every module under
`proof/Whitefoot` still built, `ModuleInputCompose.lean` included, so the
theorems do not see the loss, while 22 fixture checks failed. Of these,
13 had read `moduleStaged` before: 6 in `BindingApplicationProbes.lean`,
5 in `Chapter6Testing.lean` and 2 in `ConstSources.lean`
([run 51072417738](https://github.com/Ming-Research/Whitefoot/actions/runs/51072417738/job/157696150937)).
That commit is on no branch. Two uses of `bindingCycleFaults` stay on the
original program, `argumentsPass` in `ConstSources.lean` and `ready` in
`TypeInterface.lean`, which test the premises of `ArgumentsPass`.

#### One record in two module scopes (#1384)

The second obligation above cannot use the file and declaration alone
to count visits. [SharedRecord](../../../proof/Fixtures/ConstSources.lean)
gives the program as Lean records. The outer graph registers `child`
and the library root is that same directory. The library graph registers
its root. Each graph also registers its own `s`. The two modules reading
`child/module.wfm` therefore resolve the same `pkg::s::X` differently
([recordsOf and recordRoot](../../../proof/Whitefoot/Modules/Graph.lean)).

| Module reading the binding | Binding | Its argument |
| --- | --- | --- |
| Outer `child` | `B` | `pkg::s::X` |
| Outer `s` | `X` | `std::B` |
| Library root | `B` | `pkg::s::X` |
| Library `s` | `X` | `3` |

All four [binding references](../../../proof/Whitefoot/TypeProof/NominalOrigins.lean)
are distinct. The field of `Owner` uses `Pair<B, n>`. The guards check
source records, recorded interfaces for the selected modules, clean
module judgments, and both slots at root and head zero. The second
slot elaborates to the open parameter at index zero. The full reader
returns the literal 3 followed by that parameter, which gives the
expansion by [FullArguments.reads](../../../proof/Whitefoot/TypeProof/FullArguments.lean).

In the original model, the Lean example proved the negation of
`ConstSourceInputs` for this list. The old `constDeclarations` contained
one copy of `B`. The first descent removed it and the third needed it
again. Even the open slot after `B` requires inputs for the entire list
in `ConstApplicationPositions`.
[Proof run 50568414877](https://github.com/Ming-Research/Whitefoot/actions/runs/50568414877)
at `5722b24e5` checked the guards and the negation. The module verdicts
are executable evidence. The example does not prove the negation of the
universally quantified statement in Lean.

The repaired [local inputs](../../../proof/Whitefoot/TypeProof/Sources.lean)
and [source collector](../../../proof/Whitefoot/Generics.lean) share
the full reader's [finite cover](../../../proof/Whitefoot/BindingKeys.lean).
`source_key` reconstructs each selected scope and proves membership.
`key_count` identifies the cover length with `FullArguments.bound`, so
the collector can use the number directly without enumerating scopes.
The fixture now proves the positive judgment for both visits to `B`.
Adding five links to the shared record gives fourteen binding steps in
thirteen declarations. With the old bound, both the literal followed
by an open parameter and [the two closed
slots](https://github.com/Ming-Research/Whitefoot/actions/runs/50572530186/job/156047530149)
failed their guards. In the latter application each use of `B` has its
own token and both trace to token 1 of root 0 in the library's `X`.

#### From expansion to positions (#1384)

[ConstPaths.lean](../../../proof/Whitefoot/TypeProof/ConstPaths.lean)
follows just the singleton name items which contribute binding arguments
to this application. A nested nominal or function has a separate head.
Induction on `Expands` proves accessibility of every selected key.
Any child is selected in the expansion of the binding's own arguments
at point `none`. A cycle would give the same cycle starting at a child,
contradicting accessibility. Removing the parent therefore leaves every
descendant available. The tail of the list retains the original cover.
An empty generic header excludes local type parameters competing with
the interface, and also excludes new introductions in the binding.

[ForwardedTokens.lean](../../../proof/Whitefoot/TypeProof/ForwardedTokens.lean)
uses source shape after the root's first token, including in reconstructed
applications. A type path ends in a type spelling. An IDENT cannot begin
with an uppercase letter because the lexer would form an upper token.
Thus the spelling comparison in `introductionOf` determines the ordered
binder items. Each const binder is a visible header candidate. Its token
would give a resolution report on failure, so the unique candidate is
the local binder.

[SuppliesConst.position](../../../proof/Whitefoot/TypeProof/ConstSources.lean)
adds the inverse to the trace correspondence of piece 9b. It counts the
full width of each preceding item. Only positions before the forwarded
members or binding entries can carry a trace into that group. The
`mixedGroups` fixture places a function before two such groups. Its
constants occupy positions 2, 5 and 7. A collected slot yields the trace
regardless of its receiver. For a written slot the root and head identify
the same application, so its supplied position suffices. The independent
lookup and fault guarantees on partial records still hold.

[constApplicationPosition](../../../proof/Whitefoot/TypeProof/ConstPositions.lean)
uses neither slot elaboration nor openness. It gives the position and local
inputs for both origins under `ModulesPass` and the given expansion.
The specialization `constApplicationPositions` uses only proved lemmas,
including `constArgumentSources` and `moduleReportSources`. It leaves
no chapter premise. In particular it does not use
`BindingCycleChecks`. The composition of #1341 also uses
`ConstApplicationExpansions` (#1383) and `ConstApplicationReceivers`
(#1385), both proved.

#### Expansion at the selected const application (#1383)

[constApplicationExpansions_of](../../../proof/Whitefoot/TypeProof/ConstExpansions.lean)
proves `ConstApplicationExpansions` from two statements of #1418:
`ArgumentExpansionExists` for the written items and their whole lists,
and `ParameterHeadExpansions` for the items on a head whose expansion
reads none of them. `constApplicationExpansions_of_checks` supplies both
through `argumentExpansionExists_of` and `parameterHeadExpansions_of`.
Its premises `BindingCycleChecks` and `ApplicationReportChecks` are both
proved, so `constApplicationExpansions` has none. `constApplication_read` adds that
`FullArguments.read` returns that expansion, the only one the list has.

`ModulesPass.expansionWitnesses` recovers `ArgumentsPass` from the
original module reports (`moduleReportSources`) and the name resolution
`moduleResolutionSources_of_inventory inventoryConditionsGiveOnce`. Both
are proved. The source shape supplies `CompleteRecords` to
`ArgumentExpansionExists`. Both inputs matter. In `shortField`, the head announces two items but only one
follows it. The argument checks pass, the shape check fails, and the
reader finds no expansion of the field.

`items_at_head` follows the selected token in an expanded list.
It keeps the tokens of earlier siblings in the offset and puts the
trailing tokens back after the selected item. At a non-nominal atom,
`headItems_of_root` applies `ParameterHeadExpansions` at that root,
offset, point and site. Its guard requires a successful type elaboration,
a type other than `.named`, and an argument with that `typePart`.
The guard excludes a run. The descent into the atom's children uses
the strictly shorter token stream.

The [checked examples](https://github.com/Ming-Research/Whitefoot/actions/runs/50592857899)
cover `Array<u8, n>` and `Box<Array<u8, n + 1>>`. The selected head
moves from token 0 to 1 and the const from token 2 to 3. Its position
in the expanded list stays 1. The reader returns the literal 4 for
`binding B: I<4>` at both the argument and declaration spans, and for
the closed call `f::<4>()` at the call site. In `T<n>`, elaboration
gives the type parameter and the child list reads as one const parameter.

`root_items` takes each root's list from one of #1418's witnesses. The
table distinguishes whole applications from types that enclose them.

| Source root | Evidence for the selected list |
| --- | --- |
| Binding interface | `BindingResult` at the argument span, transported by `expansion_at` to the declaration |
| Parameters, results, nested signatures, fields, const declarations and const formal types | Written expansion and the TYPE-5 and FN-3 exclusions below |
| Initializer construction | `InitializerResult` for its own call and site |
| Explicit call arguments, constructor arguments and member qualifiers | The two ordered lists of the written call at its statement and site |
| Binding entry | Written function item including its qualifier and trailing arguments |
| Literal suffix or destructuring | Source shape permits no arguments on the head |
| Nested application | The enclosing derivation and the token offset in its original root |

##### Probes at heads that omit their children

The witnesses of `ArgumentExpansionExists` expand each written item, each
binding's application and each initializer's construction list. An
application's own derivation holds the derivations of its items, except
where its head reads none of them. These hand-built records in
`Fixtures/ConstSources.lean`, namespace `Heads`, test those heads.
Each passes `VerdictInputs.sourceRecords` and has one const slot.

| Record | Module verdict | `FullArguments.read` of the items | Run |
| --- | --- | --- | --- |
| `struct Holder<T, const n: u64> { x: T<Run<u8>, n> }` | refused, FN-2 at `T` | none | [8500d01f6](https://github.com/Ming-Research/Whitefoot/actions/runs/50571713633) |
| the same, with `g` stored with the qualifier `u8` after `n` | clean before #1418; refused by the source-record check after it, FN-3 at `g` | none | [d3c63a5b8](https://github.com/Ming-Research/Whitefoot/actions/runs/50570618689), [cb2cafc3d](https://github.com/Ming-Research/Whitefoot/actions/runs/50572666137), [after #1418](https://github.com/Ming-Research/Whitefoot/actions/runs/50630782045) |
| `struct Holder<interface G: G<m>> { x: G<m> }` | refused, TYPE-5 at the field | one const parameter | [verdict](https://github.com/Ming-Research/Whitefoot/actions/runs/50571713633), [reader](https://github.com/Ming-Research/Whitefoot/actions/runs/50592857899) |
| `f::<Run<u8>, 3>()` and `Wrap<Run<u8>, 3>(v: 1_u8)` | refused, TYPE-8 at the call | none for both lists | [verdict](https://github.com/Ming-Research/Whitefoot/actions/runs/50571713633), [reader](https://github.com/Ming-Research/Whitefoot/actions/runs/50592857899) |

At `d3c63a5b8` the build stopped on the guard that expected the second
record to be refused. At `cb2cafc3d` its guards state that it is clean.
The record is therefore a counterexample to `ConstApplicationExpansions`
and to `ParameterHeadExpansions`. The type parameter `T` closes its item
by `Expands.atom`. `fnArgTarget` misses `g` with `.qualified`, which
`missRejection` does not report. Chapter 6's `expandArgs` fails at `g`, so
FN-2 has no list to compare at `T`. GRAM-5 has no place for a qualifier on
a bare IDENT. #1418 added a source-record check of a callable path
against its qualifier count, and an FN-3 report for that miss. On main
`VerdictInputs.sourceRecords` refuses the record, and its guards now say
so. The counterexample no longer holds against either statement.

A run written as a call's type argument makes the item's witness
expand only the run's element (`referentBody`). Source shape excludes
the `.run` token in arguments. TYPE-8 refuses the prelude spelling
`Run<u8>` when it elaborates. A call needs a witness for its whole
ordered list. A failed read cannot supply an empty list.

At an interface application at the head of a root, `Expands.group`
holds no derivation of the binder items. `G` below is an interface with
one const parameter, introduced as `interface G: G<m>` where the root
needs an introduction. Each record passes `VerdictInputs.sourceRecords`.
Guards at `44efc46ff` ([run](https://github.com/Ming-Research/Whitefoot/actions/runs/50576888880))
give the complete report lists.

| Root with the head `G<m>` | Reports |
| --- | --- |
| field type | TYPE-5 condition 1, resolution, at the field |
| value parameter type, result type, const formal's type | TYPE-5 condition 1, resolution, at the declaration |
| an interface member's parameter type, the introduction in the interface's header | FN-3 condition 8 at the interface |
| construction `G<m>(...)` | TYPE-6 condition 8, resolution, at the call |
| parameter type of a function formal's signature, `fn cb(x: G<m>) -> r: unit` | none |

TYPE-5 admits only a primitive type or an ordinary nominal type for a
type name, so the last row needs a rejection. `headerFaults` in
`Typing.lean` elaborated the types of parameters, results, fields and const
formals, but not the signature types of function formals or members.
`applicationFaults` accepts an interface head whose introduction is in
scope. A binding name heading a signature type was accepted in the same way.

`headerFaults` now also elaborates each of `DeclView.signatureTypeRoots` at
its root's site. The reports before the change are from
[`8ba565c28`](https://github.com/Ming-Research/Whitefoot/actions/runs/50579526096).
The reports after it are guards at
[`e45270d1c`](https://github.com/Ming-Research/Whitefoot/actions/runs/50580930295).
`B` is a binding of an interface with no parameters. `P` is an interface
with one type parameter, introduced as `interface P: P<Y>`.

| Signature type | Before | After |
| --- | --- | --- |
| function formal's parameter `G<m>` | none | TYPE-5 condition 1, resolution, at the declaration |
| function formal's result `G<m>` | none | the same |
| function formal's parameter `B` | none | TYPE-5 condition 1 naming `binding`, at the declaration |
| member's parameter `B` | none | TYPE-5 condition 1 naming `binding`, at the member |
| member's parameter `G<m>`, introduction in the interface's header | FN-3 condition 8 | FN-3 condition 8, and TYPE-5 condition 1 at the member |
| function formal's or member's parameter `u8` | none | none |
| function formal's parameter `Box<P<Y>>` | none | none |
| the declaration's own parameter `B` | TYPE-5 condition 1 | unchanged |
| the declaration's own parameter `Box<P<Y>>` | none | unchanged |

An interface application written as a type argument still forwards its
binders (TYPE-6), as the two `Box<P<Y>>` rows show. The model's runs over
the conformance cases give the same results before and after the change.

For header types, a qualified occurrence has the MOD-5 path check at
its own site. For a single name, MOD-4 prevents a local type parameter
from shadowing an alias and TYPE-6 condition 5 prevents it from shadowing
a visible declaration. The definition and the interface each contribute
their own locals. The [shadowing probes](https://github.com/Ming-Research/Whitefoot/actions/runs/50587645979)
cover declared and private definitions. With those checks, a successful
type lookup excludes a group target. At a const declaration without
generics or in an interface, FN-3 also requires an introduction where
none can be in scope. A binding keeps its own application at root zero.

Call roots have a different judgment. Two [controls](https://github.com/Ming-Research/Whitefoot/actions/runs/50589793463)
show why excluding every interface head there would be too strong.
The member call `G<m>::run()` selects the introduced member. Its
qualifier occupies root 1, head 0, with `m` at token 1 and position 0.
The bare construction `G<m>()` normally reports TYPE-6 condition 8 at
the call. Adding just `("G", .structCtor)` to the fixture's
`L3Params.prelExtra` lets the constructor lookup select a separate
prelude constructor while the group lookup still sees the interface.
This second control uses hand-built prelude parameters. Both records
pass module checking and the reader returns `[.constant (.param 0)]`
for the bare list. Neither requires a broader premise on type heads.

### Written const arguments (#1318)

`writtenConstsEvaluate_of` in
[WrittenConsts.lean](../../../proof/Whitefoot/TypeProof/WrittenConsts.lean)
derives `WrittenConstsEvaluate` from two shared statements:
`ConstApplicationSources` (#1379, split across #1383–#1385) and
`ConstNameValues` in `TypeProof/Sources.lean`, the values CONST-2 gives
the names a const argument holds, which #1551 proves. Two `example`s compose the theorem into
`successfulRootsHold_of_parts` and `entryConstChecks_of`.

#### Route

Fix a written argument of a source `src` reached from a declaration at
a literal vector `ρ`, with `constQuestions` empty there.

- `context_record` places `src` among the unit's declarations, so its
  module's staged reports are empty.
- `Scope.writtenConst_of` elaborates the argument in its own source to an
  expression whose parameters lie below the const count of `src`, and
  places that source in the unit.
- `IntegerReceivers.supplied` gives the receiver an integer range from
  CONST-1's judgment of the declaration.
- The substituted vector is literal below that count: it is `ρ` for the
  declaration itself, and for an introduced interface the forwarded
  binders (`constants_forwards`), as many as `introducedConstCount` says.
- `ConstNameValues` gives each name of the argument a value. A name stays
  `.named` only where its value is negative, and the empty `WrittenReports`
  excludes that, for a symbolic argument too (`written_noName`, #1738).
- So each term's substitution is a literal (`term_shape`), and the
  argument's is a literal or an operation that evaluates to a fault
  (`op_shape`). The faults left are those of an operation and of a value
  outside the receiver's range. A symbolic
  argument's fault would be a question of the empty `constQuestions`
  (`local_failure`), and a closed one's a report of the empty
  `WrittenReports`. `evaluates` then gives the literal in the
  receiver's range.

#### Closed arguments

#1379's `ConstApplicationFacts` and `AtConstApplications` held only for
`a.closed = false`. A closed written argument reaches its report only
through `ConstExpansion`'s third clause, which needs the same facts at
its application. #1318 drops the premise from both statements.
#1384's `constApplicationPositions`, merged on main at `23cf406cd`,
introduced the closedness binder without using it, so the merge drops
that binder and changes nothing else in the proof.
`written_of_slot` and `slot_of_written` in `EntryConsts.lean`
lose their closedness argument.

#### Prelude value names

`prelClasses` gave a supplied `.value` name the class `namedConst`.
PRE-1 (`spec/next/kernel-appendix.md:7`) declares no named const, and
such a name would let a const argument stand for a value CONST-2 never
gives. The guards for `f::<K>()` in `Fixtures/ConstSources.lean` check
that the slot elaborates to nothing and that the program's verdict is
CONST-1's condition 1 at the call. `prelClasses` now gives a value
entry no class, and the guard on `valueOnly` states the empty list.
Without that fix, at `2ce015d0c`, exactly these three guards failed
([run 50576042818](https://github.com/Ming-Research/Whitefoot/actions/runs/50576042818));
with it, at `4f15ff778`, the `proof` check passed
([run 50576043416](https://github.com/Ming-Research/Whitefoot/actions/runs/50576043416)).

#### Operand ranges

`CTerm.num` holds an unbounded `Nat` in
[Modules/View.lean](../../../proof/Whitefoot/Modules/View.lean).
`projectRecords` in [SourceFormat.lean](../../../proof/Whitefoot/TypeProof/SourceFormat.lean)
takes the item reader as a parameter, so the model admits written
literals of any size at elaboration. `foldOp_iff` proves that for all
natural operands `CArg.foldOp` folds to a literal exactly when
`CArg.value` returns that value. Both operands and the result must fit
in `u64`. In [EntryChecks.lean](../../../proof/Fixtures/EntryChecks.lean),
#1265's `productAtZero` guards distinguish `2^64 - 1` from `2^64` even
when the product is zero. The adjacent substitution guards check the
oversized operand on either side.

#### Shared lemmas

The proof takes `LookupUnique` and `LookupByRoleOnly` from #1058's
`lookupUnique` and `lookupByRoleOnly` in
[Names.lean](../../../proof/Whitefoot/TypeProof/Names.lean), and
`read_at` in `ConstSources.lean` uses `lookupByRoleOnly`. This work first
added that file with only those two theorems, as at #1058's commit
`820d65e523fd`; merging main took #1058's whole file.

#1058 proves `inventorySources`, so `localName`, `constTerm`,
`scopedAtToken` and `writtenConst` in `ScopeTypes.lean` keep their
`CheckedScope` premises. `Scope.writtenConst_of` reads `CheckedScope` at
each declaration of the unit from `InventorySources`, as `Scope.ofReports`
does, and the empty lookup reports from `ConstArgumentSources` and
`ModuleReportSources`. The group lemmas take the declarations' group
faults, which `ModuleReportSources` gives, in place of their `Readings`.
`scopeTypeSources_of` keeps its statement.

#### What #1551 proves

[ConstNames.lean](../../../proof/Whitefoot/TypeProof/ConstNames.lean)
proves `ConstNameValues` as `constNameValues` from `ModulesPass` alone.
`constNameInt_module` states more: the reader's value is the value
CONST-2's evaluation of the const's own module gives that const.

- The target. `constNameUse` admits `.namedConst` and `.constGeneric`.
  A prelude entry gives neither, a variant gives `.enumVariant` and a
  module no class, so the lookup finds a declaration of kind
  `.constDecl`. `name_located` and `SourceFormat.interfaces` place it in
  a record of its module, and `InUnit.declaration` places that module
  in the unit.
- The declared type. `constantScope` finds the const by its module's
  `InventoryOnce`, so `ctermTy` reads `elabTy!` of the declared type and
  never returns `none` for such a target. A type that elaborates to an
  integer type is written as its keyword (`typeTokens` from
  `SourceFormat.shape`), so `writtenIntTy` gives the receiver's type.
- The shape. `SourceFormat.shape` requires `values 1`, so an integer
  const's `cvalue` is one literal or one IDENT, the two forms the reader
  takes. The fixture `twoValues` shows the case the source format
  refuses: CONST-2 reads the first of two values and the reader none.
- The values. In an accepted module every const item has an entry
  (`all_present`: a pass that adds nothing leaves no item whose IDENTs
  all have entries). Every entry of an environment `evalConsts` builds,
  the module's own by name and another module's by its identity's
  text, is at an integer type the reader's value of that const
  (`env_good`). The interface environments satisfy the same invariant
  by induction on their depth (`interface_good`), with no acyclicity
  premise: `interfaceConstEnv` recurses at decreasing depth, so
  `AcceptedGraphAcyclic` is not needed.
- The bound. One record can be read by several modules: the fixture
  `threeModules` has a directory that is module `b` of the root
  package and the root module of the package at `b`. Reading `k1` in
  the first module follows five consts over three declarations, so
  `namedConstInt` at the fuel `declCount + 1`, four, gave none while
  CONST-2 gave the module 7. `namedConstInt` now uses
  `L3.FullArguments.bound + 1`, the bound #1384 gave the binding reader,
  which counts each record's declarations once for every module split of
  its directory (`bindingKeys`). A chain of the reader enters no
  reference and declaration twice before its literal (`value_path`), so
  that fuel reaches every value (`value_bound`). This changes the model
  only, not the specification, the compiler or a conformance verdict.
  With the fixture and the old fuel, at `cf262d5ac`, the `proof` check
  failed on exactly the guard that reads `k1` in the first module
  ([run 50621759297](https://github.com/Ming-Research/Whitefoot/actions/runs/50621759297));
  with the new fuel, at `93b0992e3`, it passed
  ([run 50621760449](https://github.com/Ming-Research/Whitefoot/actions/runs/50621760449)).
- [Fixtures/ConstNames.lean](../../../proof/Fixtures/ConstNames.lean)
  compares the reader with the module's CONST-2 environment for a direct
  read, a chain within a module, an alias read of another module's
  const and chains that continue in another module, and checks no value
  for a cycle, an unresolved IDENT (with CONST-2's rejection), a `f64`
  const and two written values. The proof and the fixtures passed the
  `proof` check at `baa517fbd`
  ([run 50634632311](https://github.com/Ming-Research/Whitefoot/actions/runs/50634632311)).
  Expecting 8 for the five-const chain failed that guard alone
  ([run 50634630175](https://github.com/Ming-Research/Whitefoot/actions/runs/50634630175)).
- `writtenConstsEvaluate` in `Composition.lean` applies
  `writtenConstsEvaluate_of` to the proofs of `ConstApplicationSources`
  and `ConstNameValues`.
- Size: `ConstNames.lean` has 1,374 lines and the fixture 167, against
  the estimate of 600 to 1,100 for the proof.

### Function arguments in types (#1284)

FN-2 and FN-3 make two applications of one nominal one instance only at
equal types, consts and functions. Until #1284 the model's `Ty` had no
place for the functions, and the type reader skipped them. The model then
accepted a `Tag<fn two>` for a parameter of type `Tag<fn one>`, which TYPE-5
condition 4 refuses, and gave the two instances one key. The six guards of
`Fixtures/NominalFunctions.lean` for these cases failed on `663345a94`
([run 51035501239](https://github.com/Ming-Research/Whitefoot/actions/runs/51035501239)),
and the same programs with equal functions passed.

**Representation.** `Ty.named` holds three lists: types, consts and
functions. A function argument `FnTy` is a function parameter of the
enclosing declaration or a function with its own three lists. Substitution
takes a third list, and neither it nor the constructor has a default.
A `Decl` counts its function parameters. `Applied` and FN-2 condition 1 at an
elaborated type (`instantiationFaults`) compare the count.
The kinds' interleaving is still not in the type, so key identity keeps
its premise `sameKinds`, now at every depth.

**Reading.** `paramHeads` expands a generic list once, before any type is
read. `shapeTy` reads a type's head, types and consts and leaves its
function list empty. `FullArguments.read` starts from that shape, and
`elabTy` takes the type from the full reader's argument, so a function
argument is resolved in one place. Resolving functions inside the shape
reader instead would take one pass over a type, but it would rewrite the
binding recursion and its proofs and leave two resolutions to prove equal.
A type whose shape reads and whose
argument list does not is unreadable without a report of its own, because
FN-3 and FN-2 report at the argument.
Four judgments read the shape where the full type does not read. TYPE-8
judges the written form of a type (`formTy`), and `itemKinds` gives the kinds
of the positions an item fills. FN-2's bounds and PROG-5 are described below.
None of them depends on what an unresolved function argument names. `argumentKinds` collects those kinds for a written list, and every
comparison of a list with a header reads it: FN-2 condition 1 at a type, a
call and a binding entry, FN-3 condition 3 at a binding and condition 6 at a
function argument, TYPE-5 condition 6 at a construction, in a body or in a
const item, and OP-7's written arity. A binding's entries are then compared
with its interface (conditions 4 and 5) also where its application does not
read in full. FN-2 condition 2 judges each argument at its
position (`judgedArgs`), a type that does not read in full by its shape, since no capability depends on a function argument. PROG-5 reads
every type a written item writes, those inside a function argument
included, and takes the same shape (`writtenParts`), each at its own written
site ([item 16](#agreement-with-the-draft-1307)). FN-4 needs the
arguments themselves: it resolves each function of the list before it fills
the formal's signature (`formalAt`), because a signature can name an
earlier function parameter.
Without the shape a field `Run<Tag<fn missing>>` would lose its TYPE-8 report
and `Cover<Tag<fn missing>, u8>` its FN-2 report, and a call, a construction
or a binding with the same list its own. Guards of
`Fixtures/NominalFunctions.lean` hold each of them. No value's type,
substitution, key, layout or instance check takes a type from a shape.

**Uses of a declared type that does not read.** The fault is reported where
the type is written, and what the parameter, result, field or const holds is
then not known. `declaredTy` says so, `MT.unread` is the mode and type of such
a place, and it agrees with every other, so a call, a field read, a `match`, a
construction and an assignment form no report from it. Giving these places the
type `unit` instead made each use a second report at the same stage, which
could be selected in place of the fault. Two judgments still use a const of
such a type. CONST-1 refuses it as a const argument, which has an integer
type. CONST-2 leaves out the items that have no value for this reason
(`ConstProgram.withoutUnjudged`), in a module that reports a declaration or a
cycle of its bindings, whose members give no function to a type. It
does not leave out a const whose value needs a type or a const that does not
read in another module: that const is refused for having no value, beside the
other module's own report. To leave it out, a passing module's CONST-2 would
rest on the reports of every module it reaches, and `const_accept` reads one
module's.

The sections above that report a run or a commit from before #1284 use the
names of that time: `elabItems`, `bindingItems` and `bindingStep` in
`Declarations.lean` are now `shapeItems`, `bindingShapes` and
`bindingShapeStep` in `TypeShapes.lean`.

**Keys.** `Argument.erase` and what was defined through it are gone.
`EncodingFaithful` states `enc.pack i = enc.pack j ↔ i = j` for closed
instances of one function with equal kinds, and readback also gives the
instance's functions (`instanceFns`). `CheckedNominals` compares complete
keys, so `Holder<fn act::<Left>, 0>` and `Holder<fn act::<Right>, 0>` are
two visits, each with its own report. A `TyTok` for a function carries the
declaration's identity, so no type name can equal it.

**Layout search.** A closed function argument is a value of the finite cover
like a closed type, a bare parameter is copied, and an open argument that
is neither blocks a returning arc. In `struct S<fn w>` a field `S<fn w>`
returns to the start, a field `S<fn one>` closes a cycle below it, and a
field `S<fn via::<fn w>>` is blocked and refused by FN-6.

### Agreement with the draft (#1307)

#1307 compared the type model with the draft at 18 places that earlier
works had reported. Each was run as a program in the source format, in the
proof runs
[P1](https://github.com/Ming-Research/Whitefoot/actions/runs/51265921858)
(`68e389425`), [P2](https://github.com/Ming-Research/Whitefoot/actions/runs/51271970644)
(`a31edece9`) and [P3](https://github.com/Ming-Research/Whitefoot/actions/runs/51276157025)
(`3d813d194`) on the unchanged model, and, where the compiler's verdict
matters, in the compiler run
[C2](https://github.com/Ming-Research/Whitefoot/actions/runs/51271973243).
Unless another file is named, the guards are in
[`DraftAgreement.lean`](../../../proof/Fixtures/DraftAgreement.lean). On the
unchanged model
[they fail](https://github.com/Ming-Research/Whitefoot/actions/runs/51307847509)
at each correction of the table and pass at each agreement.

| Item | Result | Evidence |
| --- | --- | --- |
| 1. A returned expression's type and count | Agrees. Typing gives the expression's type, and FN-1 of part L6 compares it with the result (`returnCheck`). | P1, P2; guards that join the two parts |
| 2. The scope of a constant and of a type that another module declares | Agrees, directly and through an alias. | P2; four guards beside a `Cell` and a `k` of the reader's own, and one for a const argument's own type |
| 3. Arguments in a struct destructuring | Agrees. GRAM-4 derives no `Tag<255>(..)` there, and `SourceFormat` requires the record's list to be empty. | P2; two guards on source text |
| 4. A supplied class for a prelude name | Agrees. `prelClasses` and `prelSig` are fixed for every parameter choice. | `ConstSources.lean`; `VerdictInputs.lean` shows that `Box` is no interface |
| 5. The site of TYPE-8 | **Corrected.** `S<Run<u8>>` in a field, payload field, parameter or result was reported at the field or declaration, and is now reported at `Run<u8>`. | P1 |
| 6. A constructor without a declaration (`BoxSlots`) | Agrees. The name has no class and constructs nothing; `slots_new` and `Some` work. | guards |
| 7. `time::Instant` of a package and of the standard library | Agrees. They are two types. | `VerdictInputs.lean` (`instantProgram`); an accepted construction of the package's, and its rejection where the host's is required |
| 8. The site of FN-2's condition 2 | Corrected before, by `applicationBoundFaults` (#1282). | `Chapter6Testing.lean` |
| 9. A binder used before its statement | Agrees. `Region.coversStmt` requires the binder's statement to come first. | P1; guards for a branch and for the block around it |
| 10. A reference used as a value | **Corrected**, see below. Two values of different types are OP-7's in part L5. | P1 to P3 |
| 11. A group introduction that names a binding | The model rejected it; **the draft now states it** in FN-3's condition 3. | `BindingGroup` in `RootArgumentsProbe.lean` and `RootValuesProbe.lean` |
| 12. What MOD-15 compares in a type | The model agrees; **the draft now states** that a name is renamed only where it names a generic binder and that no binding is expanded. | `RootArgumentsProbe.lean`; `memberAndSelected` in `HeaderFunctionArguments.lean` |
| 13. A contract definition's name in an effect row | **Corrected.** `reads(v)` and `reads(n)` corresponded under `define v = n`; a definition is visible in its contract alone. | P1 |
| 14. A construction of an undeclared variant | **The draft now rejects it** (TYPE-5's condition 8), and so does the model. The compiler rejects the four programs. | P1, P2, C2; `RunMember` in `ConstSources.lean` |
| 15. Names of different sorts in clauses and rows | Corrected before, by #1696. | `HeaderFunctionArguments.lean` |
| 16. PROG-5 at every written position | **Corrected.** `Box<u8>` was missed in a member's signature, a function parameter's signature, the arguments of a binding and of its entries, and a nested construction of an initializer. Each is now reported at `Box<u8>`, which inside `Option<Box<u8>>` is the inner type. | P1 |
| 17. A range clause's variable and name | The variable may be renamed, as before. **The draft now states** that the name is compared as written, and the model does so. The compiler refused a range clause even where the definition repeated it unchanged, against the active specification too. #1819 corrected it, and the compiler now makes the same distinction. | P1; guards; the compiler's `mod7-neg-element-clause-name-differs` |
| 18. A definition that is a place | **Corrected.** `define v = n.len` is a definition by one atom [GRAM-5] and corresponds to `n.len` written in place; `n.len + 1` does not. The compiler accepts the first. | P1, C2 |

**References where a value is required.** The model accepted `imin(&a, 1_u8)`,
`r + 1_u8` and an integer match on `r` or `&a`, and reported `a = &a` at the
target. `referenceFault` now judges every such position: a reference binding
whose referent the position admits is TYPE-7's condition 1, and a borrow or
another referent is TYPE-5's condition 4, at the expression. A branch's
condition, a forwarded operand and a returned expression leave the second
case to OP-5, ERR-3 and FN-1.

**Matching through a reference** (found in P3). For `let r = &e;` the model
bound a payload as a value under `match r^`, gave it no type under `match &e`
and `match &r^`, where it also accepted an unknown variant, and accepted
`match r`. OWN-13 binds references in the first three and TYPE-7 rejects the
last, as the conformance cases `own13-pos-arm-scoped-payload-borrows-2`,
`type7-neg-match-borrow-expression` and `type7-neg-match-reference-holder`
state. `selection` gives the selected type and whether the match goes through
a reference, and `armMode` the binder's mode.

**Writing through a local reference.** `let s = r;` was writable whatever `r`
was. `bodyBarriers` now gives the reference bindings through which
SET-1 admits no write at a statement. It starts from the reference parameters
that the row does not write and follows each binding, delivery, match and
rebinding assignment along the body's paths. At a join and at a loop's header
one path that enters with a read-only reference is enough (REF-1), and an
assignment that rebinds the variable on every path ends it. It records
whether a write is admitted, not the path sets themselves.

**The operands of a row.** A shift and a rotation have operands of two types,
`T` and `u32`. `rowOperandFaults` therefore asks for each position which types some
row takes there, and beside the first operand's type for a later position,
whatever the other operands are.

**Differences from the compiler.** They concern which rule is cited, never
whether the program is rejected, and the draft decides each. They were read
in the compiler's source and not run.

- An integer `match &a`: the compiler cites TYPE-7. The draft's condition 1
  names a reference binding only, so TYPE-5 applies.
- `if r` with `r` a reference to an enum other than `Bool`: the compiler
  cites TYPE-7, and the draft OP-5, which requires `Bool`.
- `propagate r`: the compiler cites TYPE-7 for every referent, and the draft
  only for the success-or-failure enum.

### Composition (#1043)

[`Composition.lean`](../../../proof/Whitefoot/TypeProof/Composition.lean)
applies each piece to the proofs of the statements it reads, in the order
they depend on each other. Every statement of part L3 has one named theorem
without a premise, and none has a file under `proof/Whitefoot/open/`.
Four parts needed a proof of their own.

- `actualCellsLawful` (`ActualCells.lean`) takes `segmentOps` as the reader
  and compares the owned parts of `actualCells` with `ownedStepTys` for
  each Parts cell.
- `actualEntryChecks` runs with L13's parameters built from the program's
  own inventory. `paramsInventory` in `ScopeCongruence.lean` proves that
  the inventory does not read them, so the rows L13 reads are the property
  table's. #1268's change of entries uses the same lemmas.
- `callArgumentsTyped` (`CallArguments.lean`) proves
  `Modules.CallArgumentsDeclared` for an accepted program: the argument
  checks found a header for each function an argument names, at any depth.
- `acceptedClosureDefined` applies it, so `Modules.ComposedClosureDefined`
  holds of an accepted program with no premise about its calls.

#### Operation results come from the table

Typing took the result of an operation from a parameter of the model,
`L3Params.opResult`. Two premises limited it: `ExternalResults`, that the
results used by one program are the table's, and `RowsInDomain`, that every
result keeps the domain of its operands. Neither follows from a program's
acceptance, because the parameter was arbitrary. Typing now reads
`opRowType`, and the parameter and both premises are gone. The parameter
could have stayed with an added check that it agrees with the table. That was
not done, because the check would give the model a verdict that the
specification does not have. What the two premises supplied is proved:

- a row keeps its operands' domain, by the row lemmas of `RootRows.lean`;
- a prelude signature's types are `preludeSignatureTypes`, and its results
  are templates of the signature for each of PRE-1's records;
- a const parameter has an integer type by CONST-1's condition 5, which the
  draft now states. `IntegerReceivers.lean` carries it to each parameter
  that receives an argument, through introductions and the prelude;
- a module's restricted input gives the rows of the whole program:
  `ModuleOperationSources`, now about `opRowType` at types both inputs know.

These fixture controls gave typing a result that no row gives. No program
can state such a case now, so they are removed:

| Fixture | Removed | What stays |
| --- | --- | --- |
| `ModuleLocality.lean`, pair 4 | `supplying`, `readAt`, `tableAt`: a result naming another module's private type, and the read that withheld it | a module's reports do not depend on the modifier of a hidden type, and `==` at two operands of that type gives `Bool` |
| `Views.lean` | `altered`: `imin` returning `Hidden` | `Hidden` is absent from the view of the same program |
| `RootValuesProbe.lean` | `badAt`: a wrong row only at an incomplete operand list, and the two wrong suppliers of `valueOperand` | the same programs with the table's rows |
| `Roots.lean` | `opGiving`, and `slotsResults`, a prelude signature with another result | the template check itself on a good and two wrong results |
| `ConstSources.lean` | `suppliedAt`, `groupedConversion`: a wrong row at one argument list of `cvt` | the conversion reads its row at the complete list only |
| `TypeInterface.lean` | `fixture_rows` and the refutation of `RowsInDomain` | the controls on prelude signatures |

The guards that `externalResults` holds of a program are removed with it in
these files and in the `View*` fixtures.

#### Forms the type model accepted against the draft

The type model accepted the forms below, and refused the selector `all`.
Each is a control in
[`DraftAgreement.lean`](../../../proof/Fixtures/DraftAgreement.lean).

- **Offsets.** `offsetTypes` states the types a subscript's offset may
  take for each base, and both typing and `judgeOp4` read it. An offset of
  another type is OP-4's at the offset, and one that is a reference to such
  a type is TYPE-7's. A base without a subscript is OP-4's at the selector.
  The view gives a selector no site of its own, so the model reports that
  case at the offset's site. A cell is such a base: only its content,
  `b.inner`, is subscripted.
- **What a subscript selects.** A map's subscript was typed `unit`, and a
  segment's, and a page's, as one element. `subscriptType` gives the entry
  `Option<V>` and the run of the segment or page, and a borrow of that run
  forms a run reference (REF-4). A range of paged storage forms `&Run<T>`
  through `rangeReference`. A range of a base with no range kind, such as a
  ring, has no type here and is left to REF-4. `pages` is a selector only
  where the type's Subscript cell holds `page`, and a field name elsewhere
  (TYPE-10).
- **A key set's entries.** `&m^[ks]` with a key set `ks` was typed as one
  entry, `&Option<V>`. `subscriptType` now reads whether the offset is a key
  set and gives `Entries<V>`, as the Subscript cell `key` and PRE-1 state.
- **Where a run selector or a key-set offset stands.** A segment or a page
  that was read, assigned or ranged over was accepted or given to TYPE-7, and
  so was a map read by a key set. `positionFault` states the uses OP-4 admits,
  and both typing and `judgeOp4` read it. A run selector is a borrow's
  complete place, its length's base or a further subscript's base. A key-set
  offset's subscript is a borrow's complete place. Both failures stand at the
  offset's site in the model.
- **The selector `all`** of segmented storage had no type, so `&s.all` was
  refused as an unknown field. It now selects the run of every element where it
  ends a borrow's complete place (REF-4), and stays TYPE-5's elsewhere.
- **Range endpoints** take `u64`. The draft did not say so, and TYPE-5 now
  does.
- **Undeclared offsets** are TYPE-5's at the offset's own site, also after a
  step that fails.
- **Measures.** `len` of a run, or of a segmented run's pages, is no
  target of an assignment (TYPE-2).
- **Writes through a reference to a measure or a readonly field.** After
  `let r = &w.len`, `set r^` and passing `r` to a parameter whose row writes
  it were accepted, and so was a write through the binder of a match on
  another module's readonly field. TYPE-2's condition 3 now rejects them,
  along the same paths as SET-1's read-only references (`bodyBarriers`).

An offset in the view is a literal or a name. A compound offset, such as
`x[p^]` or `x[s.n]`, stays outside the view, so the model judges neither its
type nor its reads.

## Cost of visiting instances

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

The structural rule that bounds implicit expansion is chosen and proved in
[A limit that grows with the written code](../generic-expansion/LIMIT.md).
It retains per-instance checking and direct calls. Each module's own check
judges it, so the family above is refused at nine levels in one module. The
same family with each level in the body of a different module is accepted
and still doubles at every level, which the narrowed goal allows.
`ExpansionCoversInstances` bounds the instances one module's input
generates once the limit passes. `ExpansionWalkBounded` bounds the search
on acceptance and refusal, and the search returns the rejection witness.
These results do not bound all compiler work. No traversal budget changes a
verdict.
