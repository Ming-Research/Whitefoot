# Part L8 of the Lean model: the checker's state

Each work writes only its own numbered note in `LEAN-L8/`. To
correct another note or this record, give its file, heading and the sentence
or row to replace, then give the replacement in the correcting work's own
note. The later correction takes precedence. Search the numbered notes for
the premise or passage when reading its current account.

The current statement inventory comes from `lake exe theorems` and
`proof/Whitefoot/open/`.

The [component audit](LEAN-L8/893.md#component-applications) separates
the ten component proofs from coverage along a run. At a STATE-4 join,
the model looks up an element measure on a version read, including
a reference resolved to that read. A projected slot or an unresolved
reference read does not supply that lookup. The [measure comparison](LEAN-L8/893.md#state-4-below-a-subscript)
distinguishes this limit from a source verdict and from the length of a range itself.
In the [seven source cases](LEAN-L8/893.md#results-on-the-seven-sources)
Rust proves the upper bound of two and never proves one. The provisional
Lean reader fails entry formation and cannot resolve the growth call.
No post-growth join is available to explain the difference.

Item 496 (L8) models the state of chapter 11 of `spec/next/kernel-spec.md`:
STATE-1, STATE-3, STATE-6, STATE-2, STATE-4 and STATE-5, and CALL-6, which
`proof/Whitefoot/coverage.txt` gives to this part. The part is ten files
of the library `Whitefoot`: `StateSetting.lean`, `State.lean`,
`StateSources.lean`, `StateJoin.lean`, `StateCall.lean`, `StateCode.lean`,
`StateStatements.lean`, and the symbolic code of a source,
`StateSource.lean`, `StateSourceEdges.lean` and `StateSourceCode.lean`.
`StateAcceptance.lean` and `StateJudgments.lean` judge a program by these
states, `StateReading.lean`, `StateTypes.lean`, `StatePlaces.lean` and
`StateRows.lean` say when the source is read truly, and `DescribeStatements.lean` states that the symbolic code describes
the machine. Its
proofs are in `proof/Whitefoot/StateProof/`: `Basics.lean` holds the lemmas
every piece reads and the two statements proved so far, `Growing.lean` the
lemmas on a grown state that pieces 1 and 9b read, `Selections.lean` those on
the value of a referent read and on a clause's requested reads that pieces 4b
and 9b share, each piece has a
file for its proofs, and `proof/Whitefoot/CoverCheck.lean` proves that a
cover check reporting no problem gives cover. Its fixtures are
`proof/Fixtures/States.lean`, `SourceStates.lean`, `FirstCaseStates.lean`,
`SecondCase.lean`, `StateCounterexamples.lean`, `JoinPartBounds.lean` and
`JoinRunLengths.lean`. The fixtures and the two whole programs use part L9's
derivation (`ObligationProblem.derives`).
`proof/Runs.lean` decides STATE-1 and the premises the statements take during the runs of
the fragment's cases on part L2's construct-table rows and of the first
concurrent case's two schedules. This note records how the part meets the
other parts, the readings it makes where the text leaves a choice, the
corrections in items 510 and 1212 before the proofs, what each piece proves and may
take, and what the checks cover. It serves the pieces that prove the part's
statements (items 894 to 904 and 893) and the parts that fill its setting.
It is a design record; it is deleted with `spec/next/` at the switch (C13).

## How the part meets the other parts

### The setting

`StateSetting` extends part L7's `RelSetting`, so a fact is an L7 relation
and its truth is `evalRel`, L7's meaning. The fields it adds are what the
state reads from other chapters beyond the relation language:

| Field | What it is | Rule | Part that fills it |
| --- | --- | --- | --- |
| `rangeBinding` | last range base, ordered elements and selecting key sets for an unstored temporary, absent when the setting lacks this history | REF-2, REF-4 | L4 through `StateSetting.withOwnership` |
| `truth` | the prelude's `Bool`, the type of a truth value | appendix A | L13 |
| `typed` | whether a value is a value of a type | TYPE-12 | L3 |
| `range` | an integer type's least and greatest value | TYPE-12 | L3 |
| `rowCmp` | the comparison a comparison row states of its operands | OP-17 | L5 |
| `rowTruth` | the truth row a row is | OP-17 | L5 |
| `rowFacts` | a row's result facts at its operands | OP-17 | L5 |
| `apply` | a row's Result value at machine operands its Domain admits | OP-17 | L5 |
| `measureFacts` | what a measure's Measures cell states in every state | TYPE-12 | L3 |
| `constBounds` | the least and greatest integer a constant's read may select | CONST-2 | L3 |
| `rowPaths` | the paths at or below a reference parameter's referent its effect row names | EFF-1 | L6 |
| `rowWrites` | the entries a function's effect row writes | EFF-1 | L6 |
| `rowOp` | the operation table row a function is the record of, which `rowChanges` and a call's writes read | OP-17 | L5 |
| `rowStored` | what an operation table row gives at its operands: each window it is passed after the call, and the result | OP-17 | L5 |
| `component` | the functions of a function's call-graph component | CALL-6 | L6 |
| `carriedClause` | an invariant a type carries, as a clause over its binder | INV-2 | L11 |
| `theoryContra` | DER-1's theory step over a list of relations | DER-1 | L9 |
| `theorySup` | the least `c` for which the theory step refutes `F >= c + 1`, stated by `TheorySup` | DER-1 | L9 |

L11 is now on main: `Lifted.stated` gives a lifted invariant's clause over
its part, which is what `carriedClause` is for a setting built by
`CarryInputs.setting`. `ChapterInput.chapterSetting` is the setting built from
the parts' own definitions, and [LEAN-L8/1880.md](LEAN-L8/1880.md) says where
each of its fields comes from and which are inputs still to be filled. Every
L8 statement quantifies over all settings.

### The laws

`StateLaws` (`StateCode.lean`) is what L8 takes from those parts as
premises. Each field is a theorem the part named owes for the setting built
from its definitions, `ChapterInput.chapterSetting`;
[LEAN-L8/1880.md](LEAN-L8/1880.md#where-each-law-comes-from) says which are
proved of it and which are open. Every statement that needs one takes
`StateLaws` whole.

| Law | What it says | Owed by |
| --- | --- | --- |
| `theory_sound` | a set of relations the theory step finds contradictory is not all true in any frame that reads the named consts as they fold (`ConstantsRead`) | L9: `theoryFieldsSound` |
| `theory_sup` | `theorySup` is the theory step's least bound (`TheorySup`) | L9: `theoryFieldsSound` |
| `sup_holds` | where `theorySup fs F = some c` and every relation of `fs` is true in a frame that reads the named consts as they fold (`ConstantsRead`), `F <= c` is true there | L9 |
| `row_facts` | a row's result facts hold of its Result value at operands its Domain admits | L5 |
| `row_cmp` | a comparison row's Result value is the truth of the comparison it states | L5 |
| `row_truth` | a truth row's Result value is its combination of its operands' truth values | L5 |
| `row_query` | a query row's Result value is the truth of its domain atom | L5 |
| `row_facts_names` | each name of a row's result facts is a name of its operands or its result | L5 |
| `truth_variants` | the truth type's variants are `False` and `True`, numbered as the machine's truth values (`Owned.bool`) | L13 |
| `measure_facts_names` | each name of a measure's facts is a name of the value measured or of the measure's value | L3 |
| `ranges` | a value of a type with a range is an integer in that range | L3 |
| `range_ordered` | an integer range includes its lower endpoint | L3 |
| `variants` | a value of a type with variants holds one of them | L3 |
| `variants_distinct` | each variant name occurs once in the type's list, by TYPE-6 | L3, from L13's inventory |
| `layout_stable` | Preserving the tag, part count and each descriptor at its old path preserves the support paths and lookup result, including failure, for a slot, group or measure. | L3, with L6's selector interpretation |
| `layout_apart` | In one value, two parts that single steps select are one part of one type or lie apart, and neither holds a word a slot, group or measure lookup reads; and a type with elements has neither fields nor payload fields (`layoutApart`). | L3 |
| `slots_apart` | No slot a row's selector names (`rowSlots`) holds a word a slot, group or measure lookup reads (`slotsApart`). A row may name a slot no subscript selects, as `next` of a window, of which `layout_apart` says nothing. | L3 |
| `steps_fields`, `steps_payloads` | Every field and every payload field of a type is among the steps to its parts (`partSteps`), so a header's walk over the values below an unknown tail misses none. | L3 |
| `measure_inside` | A measure is stored in a word inside its value, never as the whole value (`measurePath` is not `[]`), so a call that writes only a measure leaves the value one of its type's range. | L3 |
| `lookup_reads` | Where `lookupReads` says that a subscript or a measure of a type does not read the word that stores a measure, each word that finds it lies apart from that word. | L3 |
| `slots_beside` | In a type with elements, the words that find a slot or a measure lie apart from the slot sequence (`slotsPath`). | L3 |
| `part_slots` | A field, a payload field or an element whose type has elements keeps its slots below a path of its own (`slotsPath` is not `[]`). Only the private projection is its own slot sequence. | L3 |
| `projection_row_slots` | The elements a row's selector names on the private projection depend only on its length and supplied arguments. | L3 and L6 |
| `projection_slots` | The private type keeps the element type, has no range or variants and uses logical offsets within the projection. | L3 |
| `row_facts_stable`, `measure_facts_stable` | Stable operands and results give stable facts. | L5 for rows, L3 for measures |
| `parts` | a part of a value of a type, along `walkPath`, is a value of the part's type | L3 |
| `measures` | a measure's facts hold of the value it measures | L3 |
| `const_bounds` | a named const's bounds hold its folded value | L3 |
| `parts_distinct` | two steps that name one part of a value are one step, so a write at one offset leaves every other element as it was | L3 |
| `run_slots` | A type a run is formed of has its slots at the part `Layout.slots`. A type that forms ranges has the slot of an offset at that offset, in every value and in the cell L4 reads (TYPE-12, WIN-1). | L3 |
| `slots_aligned` | Where two contents hold the same in the words an offset's slot is found from, the offsets that select a slot in both select one slot exactly where they are equal, whatever the two lengths are. | L3 |
| `support_beside_len` | The words an offset's slot is found from lie apart from the word of the length, which only bounds the offsets. | L3 |
| `slot_within_both` | An offset below the lengths of two contents that hold the same in the words its slot is found from selects one slot in both (WIN-1). | L3 |
| `window_parts` | `next` and `free` hold the slot of no offset below the length, and `last` that of the greatest alone (WIN-2). | L3, with L6's selector interpretation |
| `row_keeps` | An operation table row that does not write a window it is passed whole leaves it an aggregate of its variant and number of parts, with every layout word and every part a step reaches as it was but where its record's effect row writes (OP-17, EFF-1), and an offset below both lengths reaches a part before and after. `rowRefs` says which parameter names which window. | L5, with L6's effect rows |
| `part_present` | a value of a type holds a value at each part a step reaches | L3 |
| `slot_inside` | in a value of a type whose subscript selects one element (`selectsElement`), each offset below the measure `len` selects a slot. The `len` of `Segments` counts segments, which may be empty | L3 |
| `equal_values` | two values of an equality type are equal where the steps into fields and payload fields reach all they hold, no part having elements, and find the same variants and integers | L3 |
| `measure_present` | a value of a type has each measure of the type, in the range of the measure's type | L3 |
| `same_ty`, `same_ty_refl` | a successful `sameTy` establishes equality and comparing a type with itself succeeds | L3 |
| `const_names` | a named const's name holds none of the characters a transfer puts in each name it makes: a space, `#`, `?`, `^`, `&` | L3 |
| `int_no_referent` | an integer type has no referent, so formation refuses a referent selection of a range clause's bound variable | L3 |
| `int_no_element`, `int_no_field`, `int_no_payload` | an integer type has no elements, fields or payload fields, so nothing goes on below a measure ([2031.md](LEAN-L8/2031.md)) | L3 |
| `referent_plain` | a type with a referent has no range and no variants, so a new reference is in its type's range ([2153.md](S5-PREMISES/2153.md)) | L3 |
| `element_len` | a type with elements has the measure `len`, so a range's length read has a type wherever its elements do | L3 |
| `slot_outside` | a subscript outside the measure `len` selects no slot, and that lookup reads only what the measure reads, so the offsets below the length are all a widened position can select. A storage may have slots past `len`, which only a row names (`rowSlots`) | L3 |

The three naming laws (`row_facts_names`, `measure_facts_names`,
`const_names`) are what the transfers need to keep a state well formed:
STATE-2 states each row's and measure's facts, so a transfer cannot drop a
fact that names something else, and a fact reads a named const by its name,
so no node may take that name.

### The derivation

L7's `Derivation` has three fields. L8 fills two of them in
`stateDerivation σ derives`: `State` is L8's `State σ`, and `models` is
`Models`, STATE-1's meaning of a state for an L7 frame. `derives` stays a
parameter, which part L9 gives as `ObligationProblem.derives`
([LEAN-L9/1205.md](LEAN-L9/1205.md)). Every place where STATE-5, CALL-6 or
the local invariant row asks whether a state is contradictory or an
obligation is derived asks `derives`; `contradictoryIn derives st` is `derives st .falsum`. `stateDerivation` is the adapter for `headerRejection`. STATE-4 asks no derivation: it leaves out
an input at whose end the basis decides `1 <= 0` [DER-3], which
`basisContradictory` reads as the setting's theory step on the input's facts
with no condition, the type ranges among them, and it bounds its forms by
the theory step's suprema (`theorySup`).

L8 asks for `DerivesSound σ derives`. An obligation that is derived must
hold in every frame described by the state in which its `rootReads` reach
values (`frameReads`), each reference it reads through points where the state
records (`FrameSources`), and the stores hold the named constants as the
setting folds them (`ConstantsInStore`). `StateDerivationSound` proves it of
`ObligationProblem.derives` for every setting that meets the laws. The lemma
`derivesSound_derivationSound` supplies L7's `DerivationSound` for `StateProof.readsDerivation`. Its states pair an
L8 state with a list of reads. It requires the list to contain the
obligation's reads when deriving it, and every listed read to reach a value
in every frame described by the pair. Restriction to a sublist gives the
read premise of `DerivesSound`.

At an exit L8 asks for `DerivesCountedSound σ derives`, which gives
`DerivesSound`. There a direct count of a range parameter is read from the
argument and needs no element. `exitDerivationSound` proves it of the same
derivation ([#2412](S5-PREMISES/2412.md)).

### Hand-offs

- **Parts L2 and L5: the symbolic code.** The construct table's rows (part
  L2, `Whitefoot/Rows.lean`) are programs that go on from the values they
  read, so L8 does not read them. `SymCode` gives how each point's state
  arises (`Into`: an entry, a step with its acts, a join, a header, a call's
  continuation, a local invariant), and `statesOf` computes every point's
  state from it. `ArrivalsDescribedIn` (`ReadyArrivals.lean`) states that a
  symbolic code is faithful to the machine in one execution: at every machine
  of it, every strand that executes a row next is reached by a `SymRun` at its
  point. `DescribedRunsCovered` turns it, with `StepStaysCovered`, into
  `ArrivalsCoveredIn` of that execution, `Describes` and `CoveredRuns` say the
  two of every execution of a code, and `StateLaws` has no field for it. The construct table's
  parts give only its steps: each machine row taken from an arrival is its
  symbolic step's acts. L8 gives the `SymCode` of L2's `Source`
  (`srcCode`, `StateSourceCode.lean`): its edges are those `sourceRowWith`
  takes (`symEdgesOf`, `StateSourceEdges.lean`), and what typing, the
  declarations and the relations give it comes in as `SourceStateParams`
  (`StateSource.lean`). The fragment's runs instantiate it from the
  fragment's readers (`Fixtures/SourceStates.lean`) and the first case from
  parameters read from its tree (`FirstCaseState.lean`). `RowTakesActs`
  (`DescribeStatements.lean`, open) states that its steps are the
  rows' (the construct table's half of `Describes`);
  [the record of #1881](LEAN-L8/1881.md) compares the two form by form, and
  [that of #1911](LEAN-L8/1911.md) divides the statement into its parts.
  [That of #1913](LEAN-L8/1913.md) says the same of `JoinsAndHeaders`.
  [That of #1914](LEAN-L8/1914.md) says what other sources' steps keep.
- **SAFE-2's assembly (L14 by the skeleton): `ArrivalsDescribedIn` of each
  execution that overlaps no members, and the contract premises.** SAFE-2
  speaks of no other execution, and the assembly takes the premise as
  `StatePremises.inOrder` (`DescribedInOrder`). A `SymRun`'s entry takes the callee's requirements as holding
  (`EntryArrival`) and its continuation the callee's postconditions
  (`PostconditionsAtReturn`), so the premise also says that they hold at
  every real entry and return of such an execution. `piecesDescribe`
  (`DescribeProof/Compose.lean`) concludes `DescribedInOrder` by
  induction on the execution from the open statements of six pieces, which
  [S5-PREMISES.md](S5-PREMISES.md) lists with their items, with
  [its part of #2000](S5-PREMISES/2000.md) for the rows' acts and
  [that of #1824](S5-PREMISES/1824.md) for the objects an execution starts with,
  but for what parallel groups add: [S5-PREMISES/1915.md](S5-PREMISES/1915.md) has the sixth
  piece and the rows that hold in place of that table's. The premises at an
  entry and a return are `EntriesAndReturns`, which `entriesAndReturns` proves
  from the statements listed in the [entry](LEAN-L8/Entry.md),
  [body return](LEAN-L8/BodyReturn.md) and [in-place call](LEAN-L8/InPlaceCall.md)
  accounts. Their proofs have:
  - the written requirements at an entry: part L7's `OwedInstancesHold`
    (second conjunct), from the call's `owedAtCall` derived in the caller's
    state. The assembly uses `readsDerivation` with the reads of the
    obligations at that call and `derivesSound_derivationSound`;
  - the type invariants REL-3 gives as requirements at an entry
    (`InvariantsAtEntry`) and as postconditions at a return
    (`InvariantsAtReturn`): `CallDerivedGivesInvariants` and
    `ExitDerivedGivesInvariants`, from `invariantsOwedAtCall` and
    `invariantsOwedAtExit`. Acceptance derives the first at each call
    (`callRejections`) and the second at each end (`exitRejections`);
  - the reads of an entry's clauses, available in the entry frame
    (`ReadUse.available`, in `EntryArrival`): `ClauseReadsAvailable` states
    it (its reads of an entry are proved, `reads_at_entry`). It includes that a
    passed range has no more elements than its length's type counts ("The reads of the entry's clauses");
  - the written postconditions at a return from a function whose body the
    program gives: L8's `ExitDerivedGivesReturn`, from `owedAtExit` derived
    at the exit in the exit's view (`exitView`: the result binder reads the
    returned value and each parameter its version at entry, as REL-3 reads
    a postcondition), a routed postcondition in that view on its route
    (`State.onRoute`, which `routeState` also uses). For a callee of the
    caller's component this is CALL-6's induction hypothesis;
  - the postconditions of a function whose definition the build supplies:
    none. Its exits owe nothing (`owedAtExit` is `[]`), so they are the
    trusted base's.
  At each call the assembly also gives what `CallReturned` takes of the
  return: every referent read of every return clause, whichever variant the
  result holds, has a source and a value of its type (`CallReadSources`,
  from the resolution and validity L4 supplies), and the store before the
  call holds the constants the activation's entry store holds
  (`ConstantsKept`, which `reaches_keeps_constants` gives). It also gives,
  under every valuation the `SymRun` admits, that each written place is met
  alike by the version and the store (`rowPlaces`), and that the call shows
  no part on which the two differed (`shownAlike`). At a call of an operation
  table row it gives that the call ran as the row's cells say
  (`rowExecuted`) and that the row gives at the versions' operands what it
  gives at the store's (`rowAgrees`). At every call it also
  gives that each written place is apart from what the other roots read after
  the call, as before it (`PlaceApart` at both arrivals), and that each element
  looked up is found as it was (`lookupsKept`). Why these hold along
  a run is argued, not proved, in "The writes of a call (item 1680)".
- **Part L9: the problem of an obligation.** `toProblem` and the
  normalization are not written by part L8.
- **Part L6: effect rows and the component.** `rowPaths`, `rowWrites` and
  `component` are read as given.
- **Parts L3, L4 and L6 supply the store evidence.** `PlaceApart`
  compares each other ordinary placed root whole. For a formal referent
  `protectedApart` uses L6's substituted paths and L4's placement
  and overlap evidence, as detailed in “Overlapping arguments” below.
  At a header L4's `HeaderSummaryCovers` gives membership for each
  selected place of a valid holder. The settled L4 description also
  supplies the range anchors that cover further slices. An empty range
  has no element to witness its base. `SummaryInputs` takes the target identity from the actual
  incoming state. A live binding also needs the captured offsets, the
  ordered capture for a range and agreement with the physical selection.
  An expired binding keeps its stored capture with no selected path.
  L3 gives the typing of present
  contents at their paths, entry snapshots and return entries. Each step
  keeps the entry store.
- **Part L4: a range's elements lie apart.** `captureTyped` asks that no
  element a range captures is another or lies within another, wherever a
  range is formed or passed at an entry. L4 owes it from the slots of one run
  ("A write through a reference", below).
- **Part L4 supplies the reads.** `HeldAt` asks that each name
  `valuesFor` reads holds a content in the arrival's store. `ReadsHeld` asks
  for a clause's reads, a referent's among them, in every covering
  valuation's point frame. For symbolic target selection,
  `ReadsAvailable` uses a covering valuation with `FromHeader` at a
  header or the preceding acts' output constraint at a local invariant.
  Both keep choices made by an enclosing loop.
  OWN-17 excludes consumed places and REF-2 gives the validity that
  `stepDeref` checks against the binding's
  actual root (`ReferenceRoot`). L4's `NoHoleObserved` is the related
  statement. L4 supplies the validity and resolution of the selections in
  `CallReturned` through `CallReadSources`. A pre-call selection uses
  the return history and the earlier store. An unused target can have
  disappeared. Each exit read uses the frame of its own obligation.

## Readings the model makes

- **Every root.** The current `CoversUnder` compares every root's place with the
  version's content and checks every present content with `typedHeld`.
  Where there is an entry version it does both for the entry store too.
  `ModelsUnder` also types the frame's roots, including the result at an
  exit, which can have no place.
- **A value on a path that did not make it.** `nodeContent` computes a
  definition. `evalNode` keeps a value's result only within its type's
  range. `frameEntry` supplies the least integer or the first tag when
  there is no such result. This gives DER-1 and STATE-4 their unconditional
  ranges. `FactsHold` still requires a real content for every value a
  type fact names when the fact's condition holds.
- **Conditions at the fork.** `stateForms` uses the fork's unconditional
  facts other than join bounds and its carried forms, as STATE-4 says: a
  state form comes from a comparison that a fact states under no route, no
  "when G:" and no condition that depends on a join. STATE-4 defines which
  comparisons a relation states: its own, those of a conjunction's members,
  and the opposites of those its negation is over, at any depth
  (`Rel.asBounds`). A guarded fact cannot
  justify an unconditional margin (`ConditionalFact`): with state forms from
  guarded facts too, that section and `UntakenRange` fail (run 51001150535)
  and `lake exe runs` reports a false bound at arrivals of `joinProbe` (run
  51041078591). The checker makes the same distinction (`stated`) and reads
  the same comparisons (`comparisons`) in
  `compiler/src/semantic/kernel/derive/join.rs`. An arm comparison can
  still mention a value made on another path (`ArmOverUntaken`).
- **Facts name values.** STATE-3 keeps facts through writes.
  `Stated.toValues` rewrites names and direct selections over the values
  of the versions read. `State.addRead` checks the resulting names and
  scope. See "Which reads the map must preserve" for the missing checks
  on the source and "Retained facts and return obligations" for the limits
  of ordinary equality and of rereading a reference.
- **A whole-root write.** A write of a value to a whole root gives the
  version whose content is that value, as a binding does; a write of a path
  gives `Ver.write old path w`, read by STATE-3's cases. The read of a whole
  version is its content, a reference included.
- **Known paths.** `entryRoots` stores a `FormalReads` descriptor for
  each formal referent. `versionRead` tests the path of a direct read
  against the row and normalized occurrences. A wider EFF-5 comparison
  grants no additional read. See “Overlapping arguments” for the two
  store comparisons.
- **Literal values.** `State.termOf` gives an integer literal value as the
  literal, so a fact over it reads the constant, and a join puts an input's
  literal in a form as its constant.
- **Names the transfers make.** Each transfer names what it makes by a form
  of its own: a parameter's version at entry `entry x`, a read `valuesFor`
  makes `v` and the encoded version and path (`read v` when an
  alias occupies the name), a reference parameter's value `&x`, a
  constant's version `K` and the constant, an exit view's roots and
  versions `exit` (its roots, and those of a call's view of its arguments,
  also apart from the roots a node reads), and what a join, a header or a call makes the join's,
  header's or call site's name and a space. `State.fresh` keeps an act's
  names out of those forms and off every named const, the formation
  premises keep a join's, a header's and a call's names off the nodes they
  are applied to, and `StateLaws.const_names` keeps a named const's name out
  of every form, since a fact reads a const by its name.
- **A bounded binding.** `join` takes a binding of an integer or truth type
  as a candidate where its remaining inputs pass different versions,
  and STATE-4 says different values. Two inputs that pass one value through
  two versions can therefore give the model an extra candidate. For a
  binding or a measure the join makes a value only when every remaining
  input has an unconditional type fact naming its value (`readPlain`).
  Otherwise the fork's old value is barred from state forms. This keeps a
  consumption or an absent part from introducing an unconditional type
  fact with no content (`JoinedUnheld`, `UnreadPart`). This is read from `join`, with no instance built;
  `State.oneValue`, STATE-3's test that two values are one, is read by no
  transfer and no statement of the part. A test by `oneValue` would add a
  statement for pieces 6 and 7 to prove of it.
- **A measure some inputs read.** STATE-4 bounds each measure that some
  input reads of a value whose inputs pass different values of it. The
  model takes each measure that some remaining input reads of the read of a
  joined root's version along a path, the whole value among them, whatever
  the root's type (`join`).
  - Where every remaining input reads it unconditionally, the join makes the place's joined
    value, that measure of the read of the joined version along the path,
    and bounds it. The joined value has a content at every arrival, because
    the input taken read it.
  - Where some remaining input lacks that evidence, the join makes no joined
    value, and a fact or carried form of the fork that names the measure's
    value at the fork gives no state form (`stateForms`, `barred`). This
    covers an absent measure as follows. Every candidate form of such a place, and
    every state form of a fork fact that names its `x0`, names its joined
    value. The model takes a value to be one a state names, as it takes
    `x0` where the fork names it, and an input that names no value of the
    measure holds no fact of it, STATE-2's measure and type rows entering at
    the read; so that input has no supremum of a form that names the joined
    value, and the rule records no bound of the place and none from such a
    fact. No joined value is made because nothing gives it a content at an
    arrival that took an input which did not read the measure: the part may
    not exist there (a subscript out of range, another variant), and a
    measure's type facts enter with no condition.
- **The parts of a joined value** (item 1754). `join` first makes the joined
  versions and values with their bounds (`joinWhole`), and then bounds the
  parts of each joined version (`verParts`). A part is a term, a path of
  fields, one payload field and a measure over a value a node names, and a
  payload's bound is a fact of the join's source with the holder and its
  variant as its route. A node for a payload would get type facts with no
  condition, which need a content the value lacks when it holds another
  variant. As for a binding, the model does not ask whether the remaining
  inputs pass different values of a part, and where they pass one value the
  bound it records is that value's. The first 512 integers and measures of a
  joined value's type are bounded, and every measure below a subscript
  (`StateSetting.boundsPart`): the setting lists the steps below a type in
  order (`partSteps`) and how deep they go (`partDepth`), and the number is
  its `partCeiling`, which a fixture lowers. It records less than STATE-4 in four
  places. A selection has no range of its type among an input's relations,
  since a value of its own need not be typed in its parts under every
  valuation. A construction's field is a read of its own, as everywhere in
  the model, so a fact of the value it was built of names no part. A value a
  join made may hold every variant (`State.mayHold`). And a value exists at
  the fork where the fork's state names it (`partForms`), so a field of a
  value at the fork that is first read after it gives no relative form.
- **A value read again.** STATE-2's type row enters a value's range wherever
  the value is read, and its row for an operation table row at each step
  that applies the row. The model names an older value again where a read or
  an application gives one value with it (`readVer`, `applyRow`), and that
  names it without adding a fact. So a value first read under a branch and
  read again after the branches meet holds its type facts only under the
  branch's condition. No statement is false by it; item 510's join, which
  reads a place's joined value only where every remaining input holds its
  value's type facts with no condition ("What a type fact says of its
  value"), makes no joined value for such an input, where the rule bounds
  one.
- **A read beside or at a write.** STATE-3 makes the read of a written version
  one value with the value its case gives where the steps of the two paths
  settle the case. `State.oneValue` decides that for every read. A transfer
  gives such a read the older name (`State.olderRead`) except where a join
  looks for the read by its version and path (`State.joinReads`): a part along
  fields alone, or a value that has a measure. Under the older name the join
  would not find the part, and its bound would be lost (`MeasureOfPart`). Nor
  does it do so past a call's write. `State.oneValue` itself compares only
  literals: it settles nothing by an offset that a rule forms as a sum of
  them, such as a slice's element's in its base, nor by what a row of the
  operation table leaves in a window. The state then keeps two names for one
  value, which only leaves a goal open that the draft decides.
- **Contradiction.** STATE-1's "a state with no arrival" is read through the
  derivation: a state `derives` finds contradictory. `ContradictoryHasNoArrival`
  is proved in `StateProof/Basics.lean` from `DerivesSound` alone, the
  frame being the point frame of a covered arrival (`covers_models`).
- **CALL-6's stage.** `RejectionCall6` carries `stage := .semantic`, as L7's
  `Rejection6` does, under the marks of CALL-6's stage line and `Rejection:`
  line.

## The statements

`StateStatements.lean` states these closed `Prop`s:

- the twelve statements of the part's sentences,
  `UninhabitedBodyDerivesAll`, `WriteKeepsCovered`, `EntryCovered`,
  `SourceFactsHold`, `LocalInvariantHolds`, `JoinKeepsCovered`,
  `JoinBoundsHold`, `HeaderCoversEveryIteration`,
  `CallContinuationCovered`, `ExitDerivedGivesReturn`, `StepStaysCovered`
  and `Call6RejectsContradictoryRoute`, with `ContradictoryHasNoArrival`;
- `DescribedRunsCovered`, which takes `StepStaysCovered` to every ready
  strand of an execution, and `JoinBoundsAtArrivals`, which says what that
  gives of the joins' bounds and carried forms;
- the nine the pieces take of one another, `TransfersExtend`,
  `ReadMapMeans`, `ValuesForCovered`, `ValueActsCovered`,
  `StoreChangeKeepsCovered`, `EdgeActsCovered`, `CallWritesCovered`,
  `CallReadMapAgrees` and `UntouchedKeepsCovered`;
- the seven clauses of `TransfersExtend`, each on its own:
  `EntryWellFormed`, `ActsExtend`, `ValuesForExtends`, `HeaderExtends`,
  `CallExtends`, `LocalInvariantExtends` and `JoinExtends`;
- the five parts of `HeaderCoversEveryIteration`, `HeaderOverlayObserved`,
  `HeaderIterationsKept`, `HeaderSummariesAgree`, `HeaderBinderCovered` and
  `HeaderInvariantsCovered` ("Piece 8 split (item 901)").

Proved are `ContradictoryHasNoArrival` and `Call6RejectsContradictoryRoute`
(`StateProof/Basics.lean`), `ExitDerivedGivesReturn`
(`StateProof/Exit.lean`), `ReadMapMeans` (`StateProof/ReadMap.lean`),
`ValuesForCovered` (`StateProof/ValuesFor.lean`),
`DescribedRunsCovered` and `JoinBoundsAtArrivals`
(`StateProof/Described.lean`), `StoreChangeKeepsCovered`
(`StateProof/Edges.lean`), `WriteKeepsCovered`
(`StateProof/Writes.lean`), `CallWritesCovered`
(`StateProof/CallWrites.lean`), `UntouchedKeepsCovered`
(`StateProof/Untouched.lean`), `EntryWellFormed`, `ActsExtend`,
`ValuesForExtends`, `HeaderExtends`, `CallExtends`, `LocalInvariantExtends`
and `JoinExtends` (`StateProof/Extend/`), `TransfersExtend`
(`StateProof/Extend.lean`), and `HeaderOverlayObserved`,
`HeaderIterationsKept`, `HeaderSummariesAgree`, `HeaderBinderCovered` and
`HeaderInvariantsCovered` (`Observed.lean`, `Iterations.lean`,
`Summaries.lean`, `Binder.lean` and `Invariants.lean` in
`StateProof/Header/`). `StateProof/Compose.lean` proves `SourceFactsHold`,
and `StateProof/Components.lean` proves `ValueActsCovered`,
`EdgeActsCovered`, `EntryCovered`, `JoinBoundsHold`, `JoinKeepsCovered`,
`HeaderCoversEveryIteration`, `CallReadMapAgrees`,
`CallContinuationCovered`, `LocalInvariantHolds` and
`UninhabitedBodyDerivesAll`. Of these statements only `StepStaysCovered`
is still registered as open. It is false as stated ([2415.md](LEAN-L8/2415.md)).

The skeleton's two instances of a
step staying covered are `HeaderCoversEveryIteration`, over the inductive
`HeaderArrival` of every iteration, and `CallContinuationCovered`, whose
postcondition premise is the induction hypothesis on the order in which a
component's calls return.

Every statement over a state takes that the state is well formed
(`State.WellFormed`) and that what is applied to it is formed in it
(`Act.formedIn`, `joinFormed`, `HeaderInfo.formedIn`, `CallInfo.formedIn`;
`CodeFormed` for a whole symbolic code), and each takes `StateLaws` where
it needs what the setting's parts give.

Their premises on the derivation, statement by statement:
- `StoresFold a`, that the arrival's stores hold each named constant as
  folded: `ContradictoryHasNoArrival`, `LocalInvariantHolds`,
  `ExitDerivedGivesReturn` and `ExitDerivedGivesInvariants`, and a header's
  edges in `HeaderArrival` and `SymRun`. The header's edges take `ReadSources` for
  both batches. At exits [#2189](S5-PREMISES/2189.md) proves `ExitSources`
  using the parameter versions saved at entry.
- `DerivesSound σ derives` (including the read premise above):
  `ContradictoryHasNoArrival`, `LocalInvariantHolds`,
  `HeaderCoversEveryIteration`, `StepStaysCovered`, `DescribedRunsCovered`
  and `JoinBoundsAtArrivals` (these four also that the header's obligations are
  derived, `headerRejection … = none` for the first and `HeadersAccepted` for
  the others). `ExitDerivedGivesReturn` and `ExitDerivedGivesInvariants` take
  `DerivesCountedSound`, and that each occurrence the exit owes is accepted
  (`ExitOccurrence.derived`) in the state `exitState` gives it.
- `JoinKeepsCovered` and `JoinBoundsHold`: none, the join asking only the
  theory step, which `StateLaws` makes sound. Both take that the input's
  state holds the fork's facts and carried forms, and that the forms it
  carries hold (`CarriedHold`), since a state form's bound reads the fact or
  carried form it comes from, and that the arrival's stores hold each named
  const at the value it folds to (`ConstantsInStore`), since a form's
  coefficients and the theory step are computed from that value;
  `JoinBoundsHold` also takes that the basis
  does not leave the input taken out, and concludes that the forms the join
  carries hold as well as its bounds.
- `UninhabitedBodyDerivesAll`, `Call6RejectsContradictoryRoute`,
  `WriteKeepsCovered`, `SourceFactsHold`, the nine statements the pieces
  take of one another and the seven clauses: none;
  `UninhabitedBodyDerivesAll`, `Call6RejectsContradictoryRoute`,
  `TransfersExtend`, `HeaderExtends` and `LocalInvariantExtends` hold for
  every `derives`.
- `EntryCovered`, `CallContinuationCovered`: the requirements in the entry
  frame and the postconditions in the return frame, as holding, and the
  type invariants REL-3 gives as requirements and postconditions, apart from
  them; `EntryCovered` also that the reads of the entry's clauses are
  available in the entry frame. The clauses' obligations are derived in other states, the caller's at the
  call and the callee's at its exits, and the hand-offs above name what
  gives each.

Three assumptions that these statements share are stronger since #1205:
- `WriteGives` asks that a written value exists. `ActTaken` asks it of a write
  to a place and of a write through a reference, so `WriteKeepsCovered`,
  `EdgeActsCovered` and every statement over `SymRun` assume it. A real write
  meets it: the machine's write row carries the value it stores (`Row.write`
  in `Step.lean`, whose `execRow` puts `some v`), and an operand that holds no
  value stops the row at its read, before the write. Only a consumption
  leaves none, and it is a write kind of its own. The match of a row with its
  acts gives it for [the row's writes](LEAN-L8/RowEvaluation.md).
  The [body return](LEAN-L8/BodyReturn.md) and [in-place call](LEAN-L8/InPlaceCall.md)
  accounts identify what gives it after a call.
- `ReadUse.available` asks, of a read that selects no referent, that a name
  whose type has no referent holds an owned value. It reaches the entry's
  premise (`EntryArrival`), `ReadsAvailable` at a local invariant,
  `ReadSources` and `CallReadSources`. A content of such a type is an owned
  value [TYPE-12], so it follows where the frame's contents have their types;
  `invariantRootsLive` (#2028) gives it of what the invariants read, and
  `returnsReadThere` (#2030) of a return's clauses. `CallReadSources` admits a
  direct count of a range parameter without it, where the argument holds the
  count ([#2412](S5-PREMISES/2412.md)).
- `ProvesHoldsOfCover` takes `LocalValuesSound` and `HeadersAgree`, for the
  questions that name a loop head's identities. `localValuesSound` gives the
  first from `StateLaws`, well-formed states at the running arrivals and the
  folded constants. `headAnswersAgree` gives the second from the identities'
  integers (`identityVal`) and the length of the described range, which
  #2088 owes.

`ExitDerivedGivesReturn` takes what a real exit gives: the exit's state
covers the arrival at the exit, the valuation keeps the activation's entry
(`EntryKept`: each parameter's entry version holds what the entry store
holds at its place), the frame of the return is that exit's
(`ExitReturnFrame`: the function's parameters at their entry values, the
result binder at the returned value), and `variantOf` numbers every route
of the contract. Its conclusion is the frame between the activation's entry
store and its store at the exit, and it concludes of the written
postconditions only, since an exit owes nothing for REL-3's type invariants
(`InvariantAtExit`); carrying it to the caller's stores before and after
the call, which differ only in the callee's own bindings, is the
assembly's. The exit's view, not the exit's state, is where the obligations
are derived: the exit's state names no result binder, and a parameter the
body set reads its new version there, while a postcondition reads it at
entry (the probe `ExitView`).

## Corrections before the proofs

Item 510 first checked each of the twelve open statements against the model
as item 496 wrote it. `proof/Fixtures/StateCounterexamples.lean` holds an
instance for each finding. Its `#guard`s check concrete premises and
conclusions. The comments explain where the arrival fixes the relevant
values. The probes do not establish all of `StateLaws` for their
[fixture setting](#state-formation-and-the-fixture-setting). The first 32
sections were built on the model as first written: 25 of them on run
48030078836 (commit b57f81248), and all 32 on run 48044784234 (commit
fdae461bc). An earlier
run, 48026243815 (commit 22fbbd115), failed at one guard of the section
`JoinedReferent`, which checked the state before a write against the
arrival after it; the section has an arrival of its own.

Eleven of the twelve statements did not hold as first written. No instance
shows a defect in a rule of `spec/next/`: each lies in what the model or a
statement left unsaid, or in a law the model took from another part. The
corrections below changed the model and its statements, and each section
now asserts what the corrected model gives: a section about a changed
definition asserts the corrected result, and a section about a premise a
statement now takes pairs a `#guard` that the premise fails on its instance
with a `#guard` that it holds on the nearest instance with the fault
removed. Nine sections assert a corrected result with names the model
already had: `IllTypedRead`, `BareFrame`, `JoinedReferent`, `UntakenValue`,
`RoutedElsewhere`, `LiteralBound`, `MeasurePlace`, `MeasureOfPart` and
`PartlyReadMeasure`. On commit c5e81aa2b, which has those assertions and
none of the corrections, the `proof` check failed at each of them (run
48120902918); every section passed on run 48125376478 (commit f20d581d0).

| Statement | Instances | What they showed of the first model |
| --- | --- | --- |
| `UninhabitedBodyDerivesAll` | `DanglingName`, `ContradictoryInputs`, `EmptyJoin` | A fact over a name that is no value had no truth value, so the state was contradictory until a step made a value of that name. Two contradictory inputs that named two values by one name joined to a state that was not. Every input of no inputs is contradictory, and the join of none is the fork, whatever it is. |
| `WriteKeepsCovered` | `AliasWrite`, `SharedPlace` | `ActTaken` read the written value's name as written and the transfer read it through `canon`. Nothing held apart the places of two roots. |
| `EntryCovered` | `Referent` | `EntryArrival` did not ask that a reference parameter's referent holds a value. |
| `SourceFactsHold` | `IllTypedRead`, `TakenVersion`, `BranchRow`, `ConstantRoot`, `DeclaredOver`, `BranchOnOther` | Nothing said that a content is a value of its type, that the names an act makes are new, that a comparison row's value is its comparison's truth, that the store holds a constant at its root's place, that a new binding's place is apart from the other roots', or that a branch's condition has the truth type. |
| `JoinKeepsCovered` | `MixedJoin`, `UntakenValue`, `UnreadForm` | Inputs could name two values by one name. A bound could name a value that only a branch not taken makes, which has no content. `StateLaws.theory_sound` let a theory step bound a form that no frame reads. |
| `JoinBoundsHold` | `ForeignBound` | The conclusion asked every fact whose source is a join to hold, a bound of another input's nested join among them, whatever its condition. |
| `HeaderCoversEveryIteration` | `Summary`, `Binder`, `OuterChoice` | The statement took the header's summaries and its next-header inputs as given: a summary need not name the path the root holds, an input need not be a step from the header, and a later arrival need not keep the inputs the joins before the loop took. |
| `CallContinuationCovered` | `ResultRange`, `RoutedElsewhere` | The result's entry of the return frame had any type and value. A routed postcondition entered as a disjunction, which has no truth value where the result holds another variant, and the conclusion did not name the valuation that gives the result its returned value. |
| `ExitDerivedGivesReturn` | `RouteNumber` | `variantOf` could give a route no variant number, and then nothing was owed for a postcondition the conclusion still asked. |
| `StepStaysCovered` | `Order` | A code's order could leave out a point that has a symbolic run. It also inherited each instance above through `SymRun`. |
| `LocalInvariantHolds` | none | No instance refuted it. |
| `Call6RejectsContradictoryRoute` | none | It held as written: `call6Rejection` is a `findSome?` whose witness is the conclusion. It is proved. |

Three instances concerned what several statements take:

- **`BareFrame`.** `Models` asked of a frame only that each root it has
  holds its version's content, so a frame with no root was one the state
  describes. A relation over a name has no value there, so `DerivationSound`
  for `stateDerivation` refused every derivation that derives a relation
  over a name, the stand-in among them, and the four statements that take
  that premise said nothing of a real derivation.
- **`CarriedLaw`.** `StateLaws.carried` asked that a carried clause holds of
  every value of every type. `Pair { lo: 5, hi: 3 }` is a value of `Pair`
  and does not meet `w.lo <= w.hi`, so the six statements that took
  `StateLaws` said nothing of a setting with such a type. INV-2's
  invariants are requirements and postconditions, which the caller and the
  exit owe.
- **`JoinedReferent`.** The read of a version along no path gave a content
  only where the version holds an owned value, so the read of a joined
  reference root had none, and no symbolic run read a reference after a
  join. A call through such a reference added its postcondition over the
  callee's parameter name, which is no value of the caller's state.

Three more instances each showed a bound that STATE-4 names and the first
join did not record, so `JoinBoundsHold` would have been proved of less than
the rule states:

- **`LiteralBound`.** The join put an input's value in a form by its name,
  so of a literal the theory step was given only its type's range. Two
  inputs write 7 and 3 to `x`: the model recorded `u64`'s greatest value as
  the joined value's bound, where STATE-4's supremum is 7.
- **`MeasurePlace`.** The join looked for the measures an input reads only
  under a binding whose value is an integer or a truth value, which has no
  measure (`RelSetting.IntsHaveNoParts`), so no measure was a bounded place.
- **`MeasureOfPart`.** The join looked only at the measures read of a
  root's whole value, so `rows[0].len`, the measure of a read of the root's
  version along a path, formed no place.

One showed the converse:

- **`PartlyReadMeasure`.** The fork reads `xs.len` as `len0` and holds
  `i + len0 <= 10`. One input writes `xs` and reads no `len`; the other
  writes `xs`, reads its `len` and writes `i`. The first join formed no
  place for the measure, kept `len0` in the fact's state form, and recorded
  `i + len0 <= 10` over the joined `i`, a bound the rule does not record
  ("A measure some inputs read" above).

Two decided the form of a correction:

- **`UnreadOperand`.** A step's transfer keeps what the step reads
  unchecked: a branch on a name that is no value adds a fact over it, and a
  row applied to such names adds a value that reads them. A statement that a
  transfer keeps a state well formed therefore takes that the step reads
  values of the state, beside the freshness of what it makes.
- **`InvariantAtExit`.** `owedAtExit` and `owedAtCall` (part L7) owe the
  written postconditions and requirements alone, while REL-3's type
  invariant row owes each carried invariant after them. A contract with no
  written postcondition and a result of the type `Pair` owes nothing at an
  exit, so nothing in the model derives `ordered` of the returned value.

### The fourteen corrections

None changes a rule of `spec/next/`: each says in the model what the rule
already says, or gives a statement a premise that another part owes or that
holds of every state and step the transfers make.

1. **What a state describes** (`State.lean` `ModelsUnder`, `StateCall.lean`
   `exitView`; `BareFrame`). A frame's roots are the names the state reads,
   each holding its version's content with the version's type, and every
   such name is one. The stores agree on ordinary roots and on the
   observations of formal referents specified in “Overlapping arguments”.
   Both `ModelsUnder` and `CoversUnder` keep the entry snapshot. An
   exit's view reads only the parameters and the result binder. No rule
   changes: STATE-1's valuation gives the frame its roots, and REL-3 reads a
   postcondition over the parameters and the result binder.
2. **A content is a value of its type** (`State.lean`, `StateCode.lean`).
   `typedHeld` checks the range of any content and the typing of an owned
   value. `CoversUnder`, `ModelsUnder`, `EntryArrival`, `StoreTyped` and
   `NewNodesTaken` use it. The two stores are checked at the corresponding
   versions and a described frame's roots at their own types.
   `IllTypedRead`, `EffectContent`, `IllTypedFrame`, `IllTypedReferent` and
   `IllTypedEntry` separate these checks. TYPE-12 and STATE-2 already
   require the ranges. `inputSup` retains the connected values' ranges
   under the revised STATE-4 (`UntakenValue`).
3. **What a step is given** (`StateCode.lean` `ActTaken`, `CallReturned`;
   `StateSources.lean` `Act.formedIn`; `AliasWrite`, `TakenVersion`,
   `SharedPlace`, `DeclaredOver`, `BranchOnOther`, `ConstantRoot`,
   `UnreadOperand`). `WriteGives` reads the written value through `canon`; a
   branch's condition has the truth type. Writes, bindings and call
   returns use `PlaceApart` on the paths specified in “Overlapping
   arguments” (parts L4 and L6). A constant's read finds the constant
   at its root's place and takes that very content for its base
   version (`ConstantRoot` below). `Act.formedIn` decides that the names an
   act makes are fresh. `State.fresh` excludes nodes, aliases, reserved
   transfer names and named constants. Each operand must identify a value,
   root or name of the state. A binding declares a new root.
   `SPath.canonical` resolves the subscript operands before recording
   a path or looking up its place. A write through a reference appends
   its resolved suffix to the path saved at formation.
   `SourceFactsHold` and `WriteKeepsCovered` take it. The revised
   comparison needs no additional separation rule at calls.
4. **Facts name values** (`State.lean`, `StateSources.lean`,
   `StateJoin.lean`, `StateCall.lean`; `DanglingName`, `JoinedReferent`).
   `State.WellFormed` decides that node names are distinct, each node reads
   only older nodes, each root names a version, and row operands and the
   `x` in `.ver (.value x)` name values (`nodeKinds`). That operand must
   have the version's type. A reusable read must have the type selected
   by its path from the version. No node has a named
   const's name. Each fact reads only values of the state, named consts
   and its own bound variables, each after the binder that binds it
   (`Stated.scoped`). A node with the name `valuesFor` gives a read must
   be that read. A clause that needs an unmapped value adds no fact.
   Reading a whole version gives its content. STATE-1 already states
   that facts are about values.
5. **A join's inputs** (`StateJoin.lean` `joinFormed`, `StateStatements.lean`;
   `MixedJoin`, `ContradictoryInputs`, `ForeignBound`, `EmptyJoin`). A join
   has an input. Each input retains the fork's nodes as a suffix and
   includes its facts, carried forms and join choices. Nodes, facts, joins,
   aliases and carried forms of one name agree across inputs. Two inputs
   give a root they share versions of one type; no input names the join;
   and no input has a node of a name the join gives what it makes.
   `JoinBoundsHold` concludes of the bounds this join records. No rule
   changes: STATE-4's join has two or more inputs that extend one fork.
6. **The laws** (`StateCode.lean` `StateLaws`; `CarriedLaw`, `UnreadForm`,
   `BranchRow`). `carried` is gone; the laws of "The laws" above are added.
   No rule changes: INV-2's invariants are owed at calls and exits, and the
   new laws state what TYPE-12, OP-17, CONST-2 and DER-1 say.
7. **The entry, the call and the exit** (`StateCode.lean` `EntryArrival`,
   `ReturnArgs`, `ResultEntry`, `InvariantsAtEntry`, `InvariantsAtReturn`,
   `SymRun`; `StateCall.lean` `callReadMap`, `CallInfo.formedIn`;
   `Referent`, `ResultRange`, `RoutedElsewhere`, `RouteNumber`,
   `InvariantAtExit`). A referent holds a value of the referent type, the
   store holds each named const, a call's parameters have their arguments'
   types and its result entry the call's result type and a value of it, a
   routed postcondition needs the result's variant to guard the entire
   clause (see `RoutedBound` below),
   `variantOf` numbers every route, and REL-3's type invariants are premises
   of their own at an entry and a return, which nothing in the model owes
   (the hand-offs). `ExitDerivedGivesReturn` concludes of the written
   postconditions only. No rule changes: REL-3, REL-4 and CALL-6 say each.
8. **The header** (`StateStatements.lean` `HeaderArrival`; `StateCode.lean`
   `UnwrittenKept`, `BinderHolds`, `NextBinder`, `TookKept`,
   `SummaryHolds`, `SummaryFrom`; `StateJoin.lean` `HeaderInfo.formedIn`;
   `Summary`, `Binder`, `OuterChoice`, `SameAddress`, `RangeChoice`,
   `ReboundRange`, `SlicePositions`, `SelfSlice`, `GuardedSlice`, `NestedSlices`, `SharedParents`,
   `TerminalIndex`, `CapturedPage`, `ExpiredHolder`, `InnerInvariant`).
   `HeaderArrival` records which edge supplies the binding. `SummaryInputs`
   witnesses ordinary indices and checks the incoming range operands.
   `SummaryFrom` preserves the chosen identity and those operands and
   checks the binding even when its use has ended.
   A next-header arrival holds the previous binder plus one, below the upper endpoint, with the
   endpoints unwritten, and keeps what each join the entering state names
   took. `HeaderInfo.formedIn` decides that the header reads the entering
   state's roots, versions and names, that its names are new to it, that each
   next-header input gives each root the entering type, and that the
   invariants read the same roots in each next-header input. No rule
   changes: STATE-5 says each. "The header's corrections before its parts
   (item 1685)" adds what it asks of the counted binder, a summarized root
   and a formal's parameters, and "How (e) is proved (item 1746)" the type
   it asks of the binder's root.
9. **The code** (`StateCode.lean` `SymCode.Ordered`, `orderedOn`,
   `SymCode.formedAt`, `CodeFormed`, `Order` and `PartialOrder`). An order
   starts from all entries and closes under each individual incoming edge.
   Each listed point occurs once, after all dependencies of its state.
   `StepStaysCovered` uses this order with lawful lookup and the formation
   of each transfer. Back edges need the completed state table to check
   their acts. They introduce no cyclic dependency in state construction.
10. **Bounds over joined values** (`StateJoin.lean`). `inputSup` substitutes
    literals as constants (`LiteralBound`). The join considers measures
    of whole values and parts (`MeasurePlace`, `MeasureOfPart`).
    `readPlain` and `barred` enforce the reading above for bindings and
    measures (`PartlyReadMeasure`, `JoinedUnheld`, `UnreadPart`).
    STATE-4 supplies the candidates. STATE-2 needs a content wherever
    their type facts enter.
11. **The range and the read** (`State.lean`). `ArmOverUntaken` and
    `UntakenOwn` require a range even for an untaken branch. `UnheldRoot`
    requires an actual content for a read. `checkCovers` and
    `modelsProblems` report missing contents separately from false facts
    in their lists of problems. `typeFacts_hold` proves the clauses in the
    frame of values. `TypeFactLaws` shows why the proof needs ordered
    integer bounds and distinct variant names. TYPE-12 and TYPE-6 give
    these properties.
12. **Only unconditional fork facts give state forms** (`StateJoin.lean`).
    `ConditionalFact` and `UntakenRange` exercise STATE-4's condition on a
    state form's source. `CombinedFact` checks which comparisons a
    combination gives (`Rel.asBounds`): a nested conjunction, a branch's
    false edge and a denied disjunction give theirs, and a disjunction and a
    denied conjunction give none. `UnreadForm` uses an arm comparison in one input to test
    `sup_holds` independently of the fork filter.
13. **Reads reach values** (`State.lean`, `StateSources.lean`,
    `StateCode.lean`, `StateStatements.lean`). OWN-17 and REF-2 supply the
    read premises for `valuesFor` (`UnheldRoot`), an edge
    (`ConsumedBinder`), invariant (`ConsumedInvariant`), header
    (`ConsumedHeader`, `ConsumedEndpoint`, `ConsumedNext`), return to a
    caller (`ConsumedReferent`) and exit (`ConsumedAtExit`). The point
    frame uses the root of the arrival's place (`ReferenceRoot`).
14. **What the derivation must prove** (`StateSources.lean`,
    `StateStatements.lean`). `UnreadName` separates `DerivesSound` from the
    stronger requirement on an arbitrary frame with missing reads.
    `ExitReturnFrame` checks the parameter and result types
    (`ExitEntryType`) and the contents of the result (`ExitResultContent`)
    and of the parameters (`ExitParameterContent`).
    These are premises about the frames used by REL-6 and CALL-6.

### Premises found after the first instances

Each premise below was added after a section showed the conclusion failing
without it, and each section pairs that failure with the premise holding on
the nearest good instance.

| Premise | Statement | Section |
| --- | --- | --- |
| `ReturnArgs`: each parameter's entry has its argument's type, which a variant atom reads | `CallContinuationCovered` | `ParamType` |
| `HeaderInfo.formedIn`: the invariants read the same roots in each next-header input | `HeaderCoversEveryIteration` | `InvariantRoots` |
| `State.WellFormed` (`readNamed`) and `State.fresh`: no node an act makes has the name `valuesFor` gives a read | `ValuesForCovered`, `TransfersExtend` | `TransferName` |
| `State.nodeKinds` requires an existing version for each current root | `ValueActsCovered`, `ValuesForCovered` | `MissingAllocation` |
| `State.nodeKinds` checks the operands stored in a row | `TransfersExtend` on a branch | `BranchOperands` |
| `State.nodeKinds` requires a value node for the operand of a `.value` version | `TransfersExtend` on a counted loop's edge and header | `WholeVersionOperand` |
| `Act.formedIn` checks each carried invariant and its rewrite over the new whole read | `TransfersExtend` on atomic entry | `AtomicInvariant` |
| `Act.formedIn`: a binding declares no root the state has | `SourceFactsHold` | `RootRedeclared` |
| `Act.formedIn` checks the current version node and path type with `State.capturePath` for plain, range and payload references | `TransfersExtend` | `EqualExtents` |
| `joinFormed`: two inputs give a shared root versions of one type | `JoinKeepsCovered` | `JoinType` |
| `joinFormed`: no input names the join | `StepStaysCovered` | `JoinNamesItself` |
| `joinFormed`: no input has a node of a name the join gives | `JoinKeepsCovered` | `JoinNameTaken` |
| `joinFormed`: no input has a fact or a carried form of a name the join gives | `JoinBoundsHold` | `UnclaimedBound` |
| `joinFormed`: each measure an input names is a `u64` | `JoinKeepsCovered`, `JoinBoundsHold` | `WideMeasure` |
| `joinFormed`: no input reads the whole of a version of a range formal's root, or measures such a read | `JoinKeepsCovered`, `JoinBoundsHold` | `WholeReadOfRange` |
| `joinFormed`: what an input has beyond the fork names no root's version at entry | `JoinKeepsCovered` | `EntryOfAnotherInput` |
| `joinFormed`: no node of the fork is an alias | `TransfersExtend`, `JoinBoundsHold` | `ForkAliasUnread`, `ForkAlias` |
| `ConstantsInStore` at the arrival | `JoinKeepsCovered`, `JoinBoundsHold` | `FoldedConst` |
| `StateLaws.theory_sound` and `sup_holds` ask only of frames with `ConstantsRead` | the laws themselves | `FoldedConst` |
| `CallInfo.formedIn`: the result is new and no node has a name the continuation gives | `CallContinuationCovered` | `ResultTaken` |
| `HeaderInfo.formedIn`: no node of the entering state has a name the header gives | `HeaderCoversEveryIteration` | `HeaderNameTaken` |
| `Into.formedIn` (`HeaderInfo.keptByNexts`): each next-header input has the entering state's nodes, and its version of each formal's referent the loop does not write; each part the header lists of a formal's referent, short of the whole, is at or below a place the row declares to write (`HeaderInfo.partsDeclared`); and the entering state has each formal's referent root | `SiteStepsTaken` over a loop's back edge | `HeaderInputs` (`Fixtures/HeaderInputsTesting.lean`) |
| `Into.formedIn` (`State.knownRooted`): each input of a join has each formal's referent root | `SiteStepsTaken` into a join | `JoinInputs` (`Fixtures/HeaderInputsTesting.lean`) |
| `SymStep.join` and `SymRun.join` admit only a valuation that covers the arrival in the input's state, as a header's do | `SiteStepsTaken` into a join | none: the versions of an input's state follow the store under such a valuation alone |
| `HeaderInfo.formedIn` requires the entering type at each root of each next-header input | `HeaderCoversEveryIteration` | `HeaderType` keeps the integer entry version and gives only the current version the pair type. Giving both versions that type failed the entry store check before the header in run 48962817370. |
| `State.WellFormed`, `State.fresh`, `StateLaws.const_names`: no node has a named const's name | `UninhabitedBodyDerivesAll` (`factsHold_of_extends`) | `ConstNamedNode` |
| `State.WellFormed` (`Stated.scoped`), `State.addRead`: no fact reads a bound variable before its binder | `UninhabitedBodyDerivesAll` (`factsHold_of_extends`) | `UnscopedBinder` |
| `Act.formedIn` and `State.nodeKinds` (`State.truthOperands`): each operand of a truth row has the truth type | `EdgeActsCovered` on a branch | `TruthOperand` |
| `Act.formedIn` (`State.bindingsApart`): a counted binder and its upper endpoint have no named const's name | `EdgeActsCovered` on a counted binder's edge, which reads both by `ValuesForCovered` | `BinderConstant` |

`ConstNamedNode` and `UnscopedBinder` came from the shared lemmas:
`factsHold_of_extends` did not go through without them, and each section shows a state and a larger one in
which a fact means different things.

Item 899 found four of the premises of `joinFormed` while tracing the
proof of `JoinKeepsCovered`; item 900 found three of them as well ("The
bounds and the forms of a join" below). No transfer makes a state that lacks
one, so each section builds its input by hand. The fourth is of the entry
store: an input whose own node is named `entry x` makes the join compare the
local `x` with it (`EntryOfAnotherInput`).
[Run 51041072231](https://github.com/Ming-Research/Whitefoot/actions/runs/51041072231)
on `bcd1b3b2c` built the four sections with the join formed. The join of
every case that `lake exe runs` decides meets all four.

Item 895 found the premises of `TruthOperand` and `BinderConstant` while proving the acts of an edge. A branch
states a truth row's combination of what its operands state, and an operand
no row made states that it holds the variant `True` (`State.statedBy`). At
an operand of an enumeration without that variant this has no truth value,
so the edge added a fact that holds in no frame. OP-17 gives the operands
their type. A counted binder's edge was formed for a binder named like a
constant, which `ValuesForCovered` leaves out. TYPE-6 separates the two.
[Run 51046862990](https://github.com/Ming-Research/Whitefoot/actions/runs/51046862990)
on `835460fa4`, which has both sections and neither correction, failed at
the two assertions of `TruthOperand` and the one of `BinderConstant`.
[Run 51046868601](https://github.com/Ming-Research/Whitefoot/actions/runs/51046868601)
on `8c4c344b3`, with the first correction, failed at the last alone, and
[run 51046873862](https://github.com/Ming-Research/Whitefoot/actions/runs/51046873862)
on `82c6c2bac`, with both, passed.

In `EqualExtents`, `j` stands for `ix` with value 1 on the array
`[3,7]`. [Run 49000842010](https://github.com/Ming-Research/Whitefoot/actions/runs/49000842010/job/150716986619)
on `31b979d0c` accepted a new value called `j` and failed the checks
of the reference, direct write and write through a reference. The acts
passed formation but their new nodes depended on `j`, absent from
the memo. The witness checks the second place and the resulting
`[3,1]` independently of `WellFormed`. The separate payload example
used an unavailable type in that run, so it gave no semantic evidence.

[Run 49001518483](https://github.com/Ming-Research/Whitefoot/actions/runs/49001518483/job/150719153665)
on `1b2f7a9d6` passed the alias checks after `ba1af47c0`. It failed just
four formation checks in `EqualExtents`. Plain, range and payload references
could each record a missing version. A plain reference with an extent
could also name a missing field, leaving the length without its operand.
The payload control uses the declared field `Branch.t`. In `8eb4ec289`,
`Act.formedIn` checks the path from the current version before recording
it, including the appended field on each alternative of a payload reference.

The transfer checks still resolve the version and its path type at
reads, writes, calls and headers (`MissingVersion`). `joinFormed` checks
each shared root's actual version and type. A missing version can agree
with an empty place, but a later allocation can break that agreement
without accessing the root. For this reason `State.WellFormed` also
checks every current root (`MissingAllocation`). A name without a root
still supplies no mapped value and adds no clause fact.

Writing the table below found two more, each added with this record:
`TransfersExtend` also concludes that a function's entry state is well
formed, which the composition needs at every entry and no other statement
gives, and `LocalInvariantHolds` takes `StateLaws`, which `TransfersExtend`
and `ValuesForCovered` take and piece 11 reads. The probes' entry states,
of values and of a reference parameter, are well formed
(`Fixtures/States.lean`).

### The value of a branch not taken

The join's supremum as first modeled gave the theory step, beside the
input's facts, the type range of every value the form names, and so recorded
over `n`, a value only another branch makes, a bound with no condition and
no truth value at an arrival that took that branch (`UntakenValue`). An
experiment took the extra ranges out of `inputSup` (commit 74f46b785, taken
back by 7b7494dd9): the join then records its other bounds, none over `n`,
and covers the arrival, and every other guard, the theorem table and the
runs of the `proof` check passed with nothing else changed (run
48038691544). Correction 2 first made that change.

Main's revision of STATE-4 (item 787) then made "the ranges of the types of
the connected values" part of each input's supremum, and records `F <= c`
only where `c` is below what the ranges of the types of `F`'s values give
`F`. The model follows the revised rule. `UntakenValue` is covered under it:
the bound over `n` is not below that greatest value, so none is recorded.
`UntakenRange` shows the case the revision leaves: where the fork also holds
`x <= 3` and one input sets `x` to at most 7, the form `x - n` has the
suprema 7 and 3 with `n`'s range, below the ranges' greatest value, so the
join records `x - n <= 7` with no condition, and at an arrival that took the
other branch of the earlier join `n` has no content and the bound has no
truth value. On the model as it stood on commit 5de014da6, `JoinBoundsHold`
and `JoinKeepsCovered` did not hold at that instance.

Three more instances were built on that commit (run 48135795218), each
asserting what the model then gave:

- **`ArmOverUntaken`.** The bound over `n` needs no state form. No fact of
  the fork with no condition names `n` and no root is written before the
  join, and one input branches on `x < n`: the comparison is an arm form
  over values the fork has, each input has the supremum 3 with `n`'s range,
  and the join records `x - n <= 3` with no condition. The new checker's
  join does the same: its arm forms are over the values the fork's facts
  name, a fact under a join's condition among them
  (`compiler/src/semantic/kernel/derive/join.rs`, `at_fork`).
- **`ConditionalFact`.** The model's join took a state form from every fact
  of the fork, whatever its condition. The fork holds `x < y` under an
  input of an earlier join; the join's first input sets `x` no higher and
  `y` no lower, so the form's margin is 0 and the join records `x < y` of
  the joined values with no condition, and carries it. At an arrival that
  took the earlier join's other input every value the bound names has a
  content and the bound is false, whatever a valuation gives a value with no
  content. The new checker's join takes no form from such a fact (`stated`
  gives none for `Fact::Guarded`), and STATE-4's bullet on state forms asks
  that the comparison is under no condition that depends on a join.
- **`UnheldRoot`.** `valuesFor` gives each read it makes its type's facts
  with no condition. A consumed root holds no value, so the state covers
  the arrival and, after `valuesFor` reads the root's name, the read's type
  fact has no truth value.

The choice for a value with no content at an arrival: the valuation gives
every value a value in its type's range. STATE-1 asks for a valuation of the
symbolic values consistent with the arrival's activation and the edges it
took, which leaves free a value whose definition gives it nothing there;
STATE-2's type row and DER-1's problem take each value's range with no
condition, and so does STATE-4's supremum, so a bound computed with a
value's range holds for every value in that range. Item 510's correction
for it is in two places of the model, neither of which changes a content an
arrival's own path computes:

- a value's definition gives it a content only where that content lies in
  the range of the value's type (`evalNode`), so every content a frame binds
  is in its range, whatever the valuation gives a value of its own on a
  branch not taken;
- a value with no content, of a type with a range or variants, is read in
  the frame of the state's values as the least value of its range, or as
  holding its first variant (`frameEntry`).

With `StateLaws.range_ordered` and `variants_distinct` every type fact of
every value in a well-formed state then holds in the frame,
which is what DER-1's unconditional ranges ask of the proof that part L9's
derivation meets `DerivesSound`. No join needs to change the valuation.
The cost is the separate read premise below. The other form weighed, in which every content
is a value of its type by the transfers' formation, needs the setting to
give each row's result type, a law for each row, measure and written part,
and a statement that the transfers keep every node typed, versions of
branches not taken and header versions among them; and a valuation chosen
at each join needs a conjunct of `CoversUnder` that every piece keeps. A
rule that keeps a value's range out of the supremum would reverse the
owner's answer on a join's reach and leave DER-1's and DER-3's ranges as
they are.

`UntakenRange` now gives no bound over `n`, by correction 12.
`ArmOverUntaken` still gives one, by correction 11. The frame default
alone cannot establish that a transfer actually read the value.

### What a type fact says of its value

Five more instances were built before corrections 11 to 14 (commit 47ee79e4d, run 48147530054), each
asserting what that model gave:

- **`UnreadName`.** The entry state of a function with no requirement has
  no fact, so it describes the frame with no root, under the valuation that
  gives no version a content. The stand-in derivation derives `i >= 0` there
  from the range of `i`'s type, and in that frame the relation has no truth
  value. So part L7's `DerivationSound` is false of the stand-in derivation,
  and of any derivation that derives a read's type range, whatever the
  valuation gives a value with no content.
- **`EffectContent`.** `CoversUnder` and `StoreTyped` asked a root's content
  to be a value of its type only where it is an owned value. After a write
  of a call's effect row that leaves a reference at a `u8` root, the state
  covers the arrival, and the read `valuesFor` makes of the root has type
  facts with no truth value: `ValuesForCovered` was false with every premise
  true.
- **`UntakenOwn`.** A value of its own that only a branch not taken makes
  has whatever the valuation gives it. An arm form over it gives the join a
  bound with no condition, which is false under a valuation that gives the
  value 300 at the type `u8`, and has no truth value under one that gives it
  a reference.
- **`JoinedUnheld`.** A join gave each joined integer binding a joined value
  with its type's facts with no condition. Where the input taken consumed
  the binding, the joined value has no content and those facts no truth
  value.
- **`UnreadPart`.** A join made a joined value for a measure that every
  remaining input names. Where an input reads the measure only on one input
  of a join of its own, an arrival that took the other has no such part, and
  the joined measure has no content.

Four things follow, which item 510 corrects with the two places above.

A content's range is asked of every content, not only of an owned value: the
test that keeps a value's content is false of a reference at a type with a
range or with variants, and the typing the premises give a root's content
(`CoversUnder`, `StoreTyped`, an entry's parameters) and a described frame's
roots (`ModelsUnder`) is of every content there.

Three more instances, built on the same model (commit 5bb9ccc57, run
48522634082), show where a described frame must be typed for a derivation
that takes a read's type range to be sound in it:

- **`IllTypedFrame`.** The entry state of `f(i: u8)` with no requirement
  describes the frame whose root `i` holds 300; the stand-in derivation
  derives `i <= 255`, which is false there.
- **`IllTypedReferent`.** A referent is no root of the frame, but what the
  frame's store holds at the place a root's reference names. The entry state
  of `f(x: &u8)` describes the frame whose stores hold 300 there, and the
  derived `x^ <= 255` is false in it.
- **`IllTypedEntry`.** `CoversUnder` typed the store at the point alone. At
  an exit of `f(x: u8)` whose entry store holds 300 at `x`, the exit's state
  covers the arrival, its view describes the frame of the return, the
  postcondition `x <= 255`, which reads `x` at entry, is derived in the
  view, and it is false in that frame: every premise of
  `ExitDerivedGivesReturn` held and its conclusion did not.

So `ModelsUnder` types the frame's roots and checks each store at its
own version's types. For a formal referent see “Overlapping arguments”
on typing actual selections independently of agreement with a version.
`CoversUnder`'s entry clause types the
activation's entry store in the same way: `EntryArrival` gives it at the
entry, where the two stores are one, and no step changes an activation's
entry store. The typing is part L3's fact about the stores, so it is in the
state's meaning and not in what part L4 owes of the reads. And
`ExitDerivedGivesReturn` takes what makes the exit's view describe the frame
of the return: each parameter's entry has the parameter's type, and the
result's entry has the returned value's type and a content of that type.

A type fact says that its value was read where the fact entered [STATE-2's
type row, "wherever the value is read"], so its truth is asked of the
value's own content: `FactsHold` asks, of each fact of the source `.type`
whose condition holds, that the value it names has a content of its own.
The least value of the range then stands only for a value whose type facts'
conditions do not hold at the arrival, which is what a join's bound over a
value of a branch not taken needs, and STATE-1 as the runs decide it is
`CoversUnder` itself. Each transfer that reads a value then needs the value
to exist: `valuesFor` takes that each read it makes has a content, and a
statement over a transfer that adds a clause takes that what the clause
reads holds values at the arrival.

A join reads a place's joined value, a binding's or a measure's, only where
every remaining input holds with no condition the type facts of its own
value of that place, which is where that input read it on every path. Then
the input's covering gives the joined value its content. Elsewhere the join
makes no joined value and the place's value at the fork gives no state
form, as for a measure that some input does not read. A premise that every
joined binding holds a value at the arrival was weighed and not taken: it is
false of a binding that every input consumed, and no premise gives a part
that the arrival does not have. The cost is recorded under "Readings the
model makes": an input that first read the place under a condition and
names that value again later holds its type facts only under the condition,
since a read that names an older value again adds no fact, so the join
makes no joined value there.

The statements over a derivation take a premise of part L8's own in place of
part L7's `DerivationSound`: what the derivation derives holds in each frame
the state describes in which what the obligation reads holds values. A
binding that was consumed stays a name in scope with a version that holds no
value (`Fixtures/SourceStates.lean`, a move's acts), so a state's meaning
cannot say that every name in scope is a root of the frame, and a state that
has not read a name says nothing of it; a derivation that reads the
obligation's names and takes their types' ranges is then sound only where
those names hold values. Asking the derivation only in a state that has read
the obligation's names was weighed and not taken: a read of a value whose
type has neither a range nor variants enters no fact, so the state still
does not say that it exists. Part L7's statements take `DerivationSound` of
any derivation, so they apply to a derivation whose states pair a state of
part L8 with the reads held.

### Which reads the map must preserve

`UnmappedReferent` and `CapturedName` test the hypotheses of
`ReadMapMeans` directly. The frames agree on the type and content of
every mapped name, have equal histories and stores, and start with no
bound variables. In the first instance the clause still dereferences
`p` after rewriting. A change of root alone makes the selection invalid.
In the second, the rewritten conclusion reads a range binder in place of
the mapped free name. Its list of free names is empty, so checking the
list after rewriting misses the capture.

`EntryValidity` tests where validity is needed at entry. A typed
referent alone does not make the parameter's reference valid in the
history of the entry frame. REL-4's range conclusion holds wherever the
selection is defined. Replacing the selection by the referent's value
loses that condition. The example uses equal stores with no named
constants present and an empty context of type invariants.

`heldAt_of_readsHeld` requires that a binding read by `valueReads` be
distinct from a named constant. A clause may also use a constant outside
the map. In `ShadowedConstant` a consumed binding named `N` is absent
from the point frame. L7 can then read the folded constant `N`, while
`valuesFor` reads the consumed binding. TYPE-6 excludes this shadowing
in a program. The `WellFormed` check on node names does not exclude it
in the states quantified over in the local invariant and header statements.

Two further distinctions affect the frame at an exit.
`RouteReads` compares the ordinary return frame with the frame extended
by the selected route's payload binders. Only the second both supplies
the reads of the routed obligation and matches the names of `onRoute`.
`ExitVersionType` keeps the same entry content and changes the signature
and the parameter's return entry together. `EntryKept` still compares
equal contents, but the array length used by the exit view cannot be
read at the record type. The entry version's type must agree with the
signature as well.

### Retained facts and return obligations

The `proof` job of [run 48970034222](https://github.com/Ming-Research/Whitefoot/actions/runs/48970034222/job/150618513124)
passed on `2b895bd3e`. The five sections below in
`proof/Fixtures/StateCounterexamples.lean` assert the failures of the
existing definitions and their controls. The revised guards check the converse on the corrected definitions.

**RetainedRead.** A call returning zero has no arguments, writes or
clauses. Its store stays put. Removing the reference root from the history
loses the fact `p^ == 3`. The fact about the selected value survives.
`State.formRef` itself adds a length fact that fails the same way.
For a one-element array, formation also admits the extent 2 and the new
fact fails immediately. In a separate comparison, changing the stored
first element of `TABLE` from 10 to 11 loses a fact with no dereference.
This comparison shows what must be preserved for constants. It does
not exhibit a legal write to one.

Proposed repair for pieces 1, 2, 3, 8 and 9. Check stable reads throughout
facts and carried forms. Eliminate live referent selections before
publication, including those nested in operands and bounds. The formation
fact should compare the captured length value with the supplied extent.
The formation step needs evidence of the actual length and the extent's
evaluation. REF-4 gives a range its own length, which can differ from the
base length. Require stable operands and stable facts from the row and
measure providers. Preserve observable constant lookups across updates
in both stores, including presence and projection through a place
(`RelMeaning.constRead`). Prove transport in `StateProof/Basics.lean` from
that agreement and agreement of the old value lookups, allowing the
history and unrelated storage to change.

**RoutedBound.** On `Jump`, the test for `Branch` is false but the
continuation fails on the missing upper bound `bt`. On `Branch(4,6)`,
the conclusion `i < 4` succeeds and `i < 3` fails. `holdsFrom` reads
the bounds before a range's guards. For piece 9, represent the
`ExitHolds` implication around the whole published clause, separately
from the join condition. Keep the test and its result dependency through
joins. Only a selected clause requires the argument for its body.

**UnchangedBits.** A call writes through a reference to a float in a
setting where that type has no equality. With the same bits on both
sides the source holds and the only reported problem is the published
postcondition. Changing one bit falsifies the source too. MSR-3 uses
`Owned.same` for the selected contents. For pieces 4 and 9, keep both
rewritten selections in a value fact and reuse that comparison, with
integer comparison for measures. Include both reads in the definedness
of the conclusion that uses them. Ordinary value equality stays as it is.

**EarlierBinder.** With `xs = [2]`, the second range ends at `xs[i]`.
Both the ordinary parameter and the selected payload give a true clause
for `0 ≤ i < 1` and a failing one for `0 ≤ i < 2`. In both frames the
flat obligation lacks the binding. Binding 0 succeeds and binding 1
fails. The L7 boundary is `Stated.owedReads` in `Relation.lean`,
`Obligation` and its producers in `Contract.lean`, and the point
conjunct of `OwedInstancesHold` in `RelStatements.lean`.

Proposed repair for the shared interface. Pair each owed read with its
preceding binders. Give the derivation the ordered prefix. Interpret
definedness under every tuple in it, extending the semantic frame from
left to right as in `holdsFrom`. Keep only free roots in the outer
frame. Erasing the prefix must recover the old read order, indices and
entry or exit allocation. Reprove `owed_point` in `RelSubstitution.lean`
and update the certificate and state consumers in the same work. Piece 10
uses the clause index to select one view for the body and its exit reads.

**ExitRootRoles.** The covered parameter `result` holds 3 and the
returned `out` holds `Branch(4,6)`. In the ordinary and routed views
both names read the latter. Both frame checks fail. Renaming the
parameter to `arg` restores both lookups and both checks. `exitView`
gives both roots the spelling `exit result` and `setRoot` replaces the
first. Allocate distinct internal names by role, avoiding both the input
and all names allocated so far, including in `onRoute`. Hide only the
allocated synthetic roots from placement in the view valuation.

### Range selections and entry reads that depend on the return

The `proof` job of [run 48972428257](https://github.com/Ming-Research/Whitefoot/actions/runs/48972428257/job/150626068200)
passed on `579a2b889` in 144 seconds. This is the job duration. The two
additional sections in `proof/Fixtures/StateCounterexamples.lean` check
the existing model and the semantic controls below. The interface changes
in this section are proposals.

**EqualExtents.** On the array `[3,7]`, the fixture supplies the machine
values for the selections `[0..1]` and `[1..2]` directly. Both lengths
are 1. Their reads at offset 0 give 3 and 7 respectively. Neither has an
element at offset 1. With the array changed to `[3,9]`, those same places
give 3 and 9, while the second selection at entry still gives 7. As a
separate check, giving the existing formation the base and extent 1 passes
`formedIn` and `WellFormed`. It produces `Held.ref`, reads length 2
and elements 3 and 7, and its length fact fails. The fixture has no way
to tell that act which interval to form.

REF-4 captures endpoints even for a call argument. The missing data are
visible in `RefTarget` in `StateSetting.lean`, `Act.form` in `StateSources.lean`
and the reference arm of `nodeContent` in `State.lean`. Keep the
plain target. Give a range target a selector with the old canonical
operand names, origin, formation version and path or parent selection.
Record the two endpoint values once for an interval. Keep the resolved
selector for page and segment forms. Carry conditions on alternatives.
Use the existing selection in `selStep` in `Places.lean` through the L4 realization
premise, with the L3 layout and element type. It gives the base and the
ordered places, including when selecting within a range. The reference
node reads the resulting `Held.range b es` from `SValuation.own` at its
fresh capture name. Require equality with this actual selection in
`ActTaken`. A supplied length must equal the count from `derefStep`
and, for an interval, the difference of the endpoints. A call argument
uses the same formation before substitution. L4 supplies capture
preservation for valid references and waiting frames. The L8 link
between witnesses is `ActOutput` followed by `FromAct`, even before
declaring a binding. The run table below follows this link through
calls, joins and iterations.

There are two different dependencies for pieces 1, 2, 4, 5 and 9.

| Read | Symbolic inputs | Evidence at an arrival |
| --- | --- | --- |
| Length | the reference value (`SVal.extent`), and for a formed run the fact that it is the difference of the captured endpoints | formation or argument selection, `derefStep .len` |
| Slicing a capture | canonical parent and endpoints | `rangeAt` checks REF-2 validity and equality with the stored capture or, for an unstored temporary, with `rangeBinding` at the same root and history before `selectionAt` slices the ordered places |
| Plain reference extent | `formationTarget`, then `measureRead` | `extentAt` uses the actual place. `referencePath`, `nodeKinds` and `readVer` align the protected read's type with the target. Outside protected paths `ActTaken` checks the typed `independentRead` |
| Index and suffix | capture, rewritten index in its own scope, complete suffix, version or independent read | valid source cursor, `derefStep (.index i)`, agreement at the selected path or the fresh observation below, element typing and `parts` |
| Later read | same capture, inputs at the new read | STATE-3 write cases, selected join or header version on known paths, independent observation elsewhere |
| Stored fact | same capture and the version at publication | agreement on both old nodes, including the selected contents and absent slots |

For a locally formed range, use the selected place's path relative to
the backing root to look up its content in that root's requested version.
For a range formal, STATE-6 gives the referent its own root. Give that
root a projected version in logical slot order. One representation uses
the existing version memo with a private `Parts` vector in an aggregate
for the entry version from `v.base`. The projection at a store collects
the optional owned contents of `es` in order. Keep that complete snapshot
at entry. The current comparison in coverage and frame description uses
the paths below. Never compare that vector to the value at `b`, make
it an ordinary frame binding or admit whole-range reads. Use the logical
offset in this version and the corresponding physical place for a store
effect. A subrange retains the mapping to the parent's offsets. Distinct
slots and resolved access paths come from L4 with the L3 cell laws.
Check separation on the affected places. Disjoint ranges may share a
base. Only semantic evaluation needs those slots. The state and the
derivation keep a symbolic index, including under a binder.

At the L7 boundary `ArgsBind` in `RelStatements.lean` currently requires
both sides to hold `.ref p`. Generalize the shared held reference to
either that case or the same `.range b es` with the same order. Keep the
argument name, type, store and validity conditions. In
`RelSubstitution.lean`, `CR` already relates equal held contents with
matching validity and equal through cursors. Generalize `nameRel_ref` and
the use of the reference witness in the call proof. Recheck the call
conjunct of `OwedInstancesHold`. Pieces 5 and 9 must also distinguish these
cases in `EntryArrival`, `ReturnArgs`, `CallReturned` and the maps.
Check a named range and an argument formed directly, including a wrong
selection of the same length. A length-only test cannot detect it.

**LaterIndex.** The route and both clauses pass the formation checks. The
selected field `bt` supplies either the upper bound of `i` before the
bound `entry(p)^[i]`, or the index directly in `entry(p)^[bt]`.
`owedAtExit` owes both reads at the exit that selects the clause, before
the clause's own instance, and `owedAtEntry` owes neither. The
parameter-only state describes the entry frame. Adding just the field to
that frame gives the problem `the name bt`, so the reads could not be
proved there. With entry array `[2]`, the prefix succeeds at 1 and fails at
2. The direct read succeeds at 0 and fails at 1. The corresponding selected
result substitutions give the same answers with exit array `[5,6]`, where
the current read at 1 gives 6. On `Jump` the tag test for `Branch` is
false. An exit admitting only `Jump` owes neither the routed clause nor its
reads.

REL-3 proves the domain of every read of a postcondition in the selected
exit's state, a read at the entry version included. The route's fields and
the facts a branch before the return established are there, while the read
still selects its slot in entry storage: MSR-3 and `Term.normAt` leave a
subscript with its own version in this model.
[Part L7's reading](LEAN-L7.md#readings-the-model-makes) says the same of a
direct subscript. Until item 1715 the draft proved such a read at the
function's entry, where the returned field has no value, and this record
left the choice between the two states open. No general lemma yet proves
such a domain from the facts of an exit, and no piece assumes one.

L7's `ScopedRead` retains the preceding binders and projects to the former
ordered `owedReads`. `ScopedRead.obligation` keeps an empty scope on
`.defined` and uses `.scopedDefined` for a nonempty scope. Both keep the
postcondition index. `Obligation.rootReads` includes the free roots of
each endpoint in its own scope and the subscript's own dependencies.
For the first example `bt` is free and `i` is bound. For the direct
example `bt` is free with no binders. `OwedInstancesHold` consumes a
derivation and a described frame. It cannot supply either missing input.
L8's `ExitDerivedGivesReturn` uses `owedAtExit` for the selected bodies
and every read of their selected postconditions, the entry reads included.
No statement here uses a postcondition to discharge its own domains.

The proposed corrected assertions failed in the old library in two
independent fixture builds. [Run 48978124638](https://github.com/Ming-Research/Whitefoot/actions/runs/48978124638/job/150644261561)
on `e7dc68495` failed at the four ordinary and selected scope or view
checks in `EarlierBinder`, four allocation checks in `ExitRootRoles`,
the earlier-bound dependency in `LaterIndex` and six argument and version
checks in `ArgumentKeys`. The direct subscript already recorded `bt`.
[Run 48978121446](https://github.com/Ming-Research/Whitefoot/actions/runs/48978121446/job/150644252306)
on `b0736690a` isolated the other fixture changes of `23724249e`.
It failed one assertion in `UnmappedReferent`, four in `CapturedName`,
six in `RetainedRead`, two in `RoutedBound`, one in `UnchangedBits` and
five in `OverlappingActuals`. These were false executable assertions.
The new scoped constructor, payload projection and new formation premises
need their own controls because the earlier library lacks those definitions.

### Overlapping arguments

The `proof` job in [run 48975307215](https://github.com/Ming-Research/Whitefoot/actions/runs/48975307215/job/150635310991)
passed on `89a19899d` in 149 seconds. It checks two different boundaries
of the existing model.

- In `proof/Fixtures/OwnershipCounterexamples.lean`, `overlappingRangeArgs`
  calls with `p = &xs[0..2]` and `q = &xs[1]` on `[3,7]`. The callee
  writes 9 through `q`. With no access through `p`, the L4 premises and
  realization throughout the run pass. Adding a read of `p^[1]` and
  the corresponding read row fails precisely `refArgsApart`. This
  exercises row interference. It does not test L6's contract comparison.
- In `proof/Fixtures/StateCounterexamples.lean`, `OverlappingActuals`
  tests both a plain reference to the array and an explicitly supplied
  range over its two slots in order. That revision substituted an own
  node for the plain capture because its `entryRoots` only formed a
  plain reference.
  The flat array stands for the full projection in this example alone.
  A requirement names `q^`. No path is known through `p`. Initial coverage
  and frame description, formation, target resolution and the store
  update succeed. Only `q^` takes a new version. The capture is unchanged.
  The two entry versions still give 7 at the second slot and the store
  now gives 9. The cursor checks observe the stores independently of
  the call's row. The existing apartness test fails. The sole coverage
  problem and sole frame problem concern the current store at `p^`.
  Thus the old write premise excludes this execution. Dropping just
  that premise would leave the conclusion false.
- The field control puts 9 at `hi` under one slot. It changes the whole
  element, leaves `lo` at 3 and overlaps the slot and `hi` alone among
  those three places. The path after the slot matters.

**Agreement.** `RootAgreement` in `CoversUnder` and `ModelsUnder` and
the decisions `checkCovers` and `modelsProblems` use `formalAgreement`
for formal referents. The revised `OverlappingActuals` uses `entryRoots`
for both kinds of reference. It checks a wrong entry snapshot separately
from a wrong protected current selection. The independent read controls
supply 7 before the write and 9 after it, reject the swapped assignments
and check the old fact in the final state. The formal version of `p^`
stays unchanged in this example.

Keep whole equality
for ordinary placed roots, including the parameter binding. Distinguish
its captured target from its contents. For a plain formal keep the place,
for a range the base, ordered places and captured length. Keep the
entry version equal to the entry store at the target or at every slot,
including absence, order and typing of present contents. This private
snapshot grants no new read. Retain the actual source validity check at
each use, including after structural changes under REF-2.

For a formal referent compare its **current** version pointwise.
Generate the observations from the signature once for the activation.

1. For EFF-1 use each read or write at its declared path and below it.
   Resolve argument positions from their values at the call. A whole
   range row covers element storage. Its captured length is separate.
   A measure denotes its supporting descriptor. Preserve field,
   payload, index, range, page and window distinctions.
2. For REL-3 collect the actual normalized selections, including reads
   inside indices, bounds, guards, conclusions, both MSR-3 legs and
   carried type invariants. Keep the version, binding scope and terminal
   operation. A traversal prefix contributes only the definedness and
   selection data needed to continue. Count a separate use of that
   prefix on its own. `Stated.readUses` supplies these occurrences.
   The former `Term.pathBelow` collapsed indices to `*` and dropped the
   measure. The former `Stated.namedReads` filtered prefixes across a
   clause.
3. For each current observation require equality of success or failure
   and of the selected content when present, at its declared type. At
   `p^[k].lo` this means the captured slot at `k` followed by `lo`,
   including the evidence to traverse that path. No equality is needed
   for its sibling or enclosing element. A whole selection needs the
   whole selected value. Entry-only reads use the snapshot. For a
   variable position maintain the indicated suffix at every candidate
   position allowed by its EFF-5 comparison, so a later binder or result
   can select it. Keep this pointwise invariant separate from which
   expressions may read the version. A semantic probe may traverse the
   actual finite storage. A symbolic clause keeps its bound index.
4. Keep L3 typing of present contents observed through valid selections,
   including independent reads. `StoreTyped` supplies this separately
   from version agreement. An unused target invalidated by a destructive
   write need not still exist. Do not infer validity from a capture or
   use an absent or defaulted value as a successful read.

**Separation evidence.** L6 supplies the EFF-1 declarations
(`rowPaths` for reads, `rowWrites` for writes) and the by-value
accesses of each argument, including position reads. `RowRegion`
keeps the selector and suffix. `CallInfo.actualWrite` substitutes
the caller's evaluated arguments and resolves aliases through
`canon`. A missing position prevents formation. `RowRegion.typedAt`
checks the path starting at the actual reference's referent type.
A whole selection continues at the prefix type. A measure must exist
and end the path. An interval, page, segment, window part or all
elements takes the suffix at the element type. `rowPlaces` checks
that the selected physical places agree with the version addresses.
L3 supplies the type and slot layout, the measure's supporting word
(`measurePath`) and the storage slots that a page, a segment, a window
part or all elements name (`rowSlots` with L6). These are slots, not
offsets: `next` of a window and most elements of a run of segments lie
past what a subscript can select. L3 applies the start of a circular
buffer there and lists it in `layoutSupport`. An interval takes its two
frozen arguments as offsets, which REF-4 bounds by `len`. Each entry of a
call's row makes a `Ver.region`, which names the root's version before the
call beside the one the entry before it made. `RangeSource.applyRegion`
finds the entry's places in the version before the call and takes only the
parts there from one input in version coordinates. The callee's return store
supplies this input. A part above which the version so far and the input differ
in shape is left as it is (`takeShared`), since another entry takes the value
around it whole. At a call that runs a body `CallInfo.actualWrite` reads `last`
as every filled slot and `next` as every free one (`RowRegion.reached`), and so
does `attributedWrite` in the declared row that covers the call's writes.

L6 owes the EFF-2 attribution of every write, including those made by
nested calls. `attributedWrite` checks containment of the resolved
write in a declared write of that formal. `EntryArrival` uses
`comparedApart` and `CallReturned` uses `callCompared` for the
concrete consequence of EFF-5. `comparisonParts` forms a separate
contract footprint, including entry reads. `keepPosition` and
`frozenIndex` retain the permitted positions in the entry frame.
The other positions use `every` for comparison. `ComparedPart.compatible`
compares a contract read only with another argument's effects.
For two row accesses of a single argument, `overlapAtEveryPosition`
uses the original declarations, before two different positions can
receive equal argument values. The length words that the lookup of an
element reads (`ComparedPart.descriptor`) are not compared, of one argument
or of two, since each entry is evaluated before any of them writes [EFF-5]
and a measure overlaps no slot [WIN-2]. The places the entries declare are
compared, those of a measure included, so a row that writes an element and a
length inside the same element is refused. With what a call writes,
`PlaceApart` compares such a word where it is not the length of an element's
or a segment's lookup ([1997.md](LEAN-L8/1997.md), [2070.md](LEAN-L8/2070.md)). Widening grants no new symbolic read.

L4's `underRow` checks resolution and `refArgsApart` compares different
arguments' row accesses. In `Realizes.lean`, `formedRefs` resolves
bindings in source order and `boundRefsHeld` checks the selected place
or the base and ordered slots against the last binding. At a call,
`argsMatch` checks `Held.selects` on the resolved actual in addition
to location membership. These are the L4 sources for the selection in
`rangeAt` and the equal held argument in `ArgsBind`. L6 must supply
the complete row, value accesses and separate contract comparison.
The physical consequences come from OWN-7 and REF-2 using L4 validity,
realized targets and captured symbols
and the L3 layout laws. Internal slot distinctness gives no separation
between arguments.

`PlaceApart` checks the actual write against other placed roots and
other formals' protected observations. At a call it passes over the length an
element is looked up by, and `lookupsKept` says that the element is found as it
was. `physicalObservation` maps the
logical slot to its captured place before descending to the field.
A traversal prefix forbids an ancestor replacement. The terminal
observation excludes any overlap. `get?_put_apart`,
`projectRange_put_apart` and `projectRange_preserved` give the
unchanged component, including an absent suffix. For the same
formal use `get?_put_self`, `setAt_reads` and `projectRange_put_self`
for the update and rebuild enclosing parts. At calls the frame on
disjoint places needs `ancestorsKept` as well. A leaf write preserves
the enclosing aggregate's tag, storage kind and part count, unless another
place the call writes covers that aggregate. Without
this property even exact agreement on every sibling would allow a
tag change. `OverlappingActuals` compares the same two field values
with and without that change. Only the chosen conditional target
changes. Aliasing alone leaves another formal's version untouched.

**Independent reads.** In `OverlappingActuals.pairedObservation`,
the expression comparing the entry and current reads of `p^[1]`
must compare 7 with 9 after the write through `q`. The current
replacement alone receives the new contents. Both the plain and
range guards failed on `d0f9b948c` in
[run 48988366528](https://github.com/Ming-Research/Whitefoot/actions/runs/48988366528/job/150676988489)
and on `82812b19d` in
[run 48988369415](https://github.com/Ming-Research/Whitefoot/actions/runs/48988369415/job/150677001245).
Both runs also reported the missing `Ver.slots` case in the monitor.
That error prevented the runs stage and supplies no evidence for
the guards. Both guards still failed on `d28940b1e` in
[run 48992492809](https://github.com/Ming-Research/Whitefoot/actions/runs/48992492809/job/150690025611)
and evaluated successfully on `6728109c7` in
[run 48992489040](https://github.com/Ming-Research/Whitefoot/actions/runs/48992489040/job/150690015204).
The latter run reported a separate missing derivation of `x^ <= 255`
in `IllTypedReferent`. Independent inputs have their DER-1 type ranges
even when a whole-referent type fact is unavailable. The fixture's
interval theory now receives those ranges.

Both jobs exposed the eager selection of `p^` by `keep` in
`ConsumedReferent`. Its contract contains no read. The original
selection remains as `eager`, which fails coverage on the missing
type-fact content. The corrected guard demands a covered continuation
without this selection. A syntax error in `forwardOK` in those jobs
gives no evidence for the nested call.

`ReadMap.requests` retains the normalized occurrences and their
ordered scopes. `mapSelections` treats the two legs separately.
`knownSelection` checks the version, covering row or occurrence
before `mapLeg` can take a projection. A read under a binder that its
term does not name is the same read as one outside the binder
(`ReadUse.forms`), so either occurrence covers the other's. An occurrence whose
position is widened observes every element below the length, so it covers a read
at any subscript there (`State.observes`): where a clause reads `v^[k]` for each
`k`, the read `v^[i]` is known. The checked rewrite rejects
use of a request for a sibling field. An unprotected observation has
a fresh private input, including for an indexed family under binders.
`ReadInput.content` checks validity at the source and uses the store
selected for that leg. `prepare_inputs` installs the batch with
`SValuation.supply` and preserves old coverage and point lookups.
`ValuesForCovered` then uses that same valuation. A derivation has
only the source facts about an independent input. It cannot infer
equality from a shared version or use a missing replacement.

The syntax-correct probes on `20d2829cb` in
[run 48994343931](https://github.com/Ming-Research/Whitefoot/actions/runs/48994343931/job/150695903034)
failed the derivation, unused-read and both forwarding assertions.
On `ff19bc0f9` in
[run 48994339717](https://github.com/Ming-Research/Whitefoot/actions/runs/48994339717/job/150695889425)
only the two forwarding assertions failed. In `forwardOK`, after
the write through `q`, both of the nested call's stores hold 9 at
the second slot. Reading the enclosing activation's snapshot would
give 7. `callReadMap` now uses `mapSelections` with the pre-call
version and independent inputs for the two unprotected legs.
[Run 48994346677](https://github.com/Ming-Research/Whitefoot/actions/runs/48994346677/job/150695912548)
on `fd6f2851e` also failed the substitution and resulting content
assertions for `setAt`. The declared position `i` names the caller's
`position` at that call.
[Run 48997349090](https://github.com/Ming-Research/Whitefoot/actions/runs/48997349090/job/150705612955)
on `6782a5972` failed six assertions before the corrections. They
cover both kinds of forwarded reference, substitution of the position,
the updated contents, the two inputs from the actual return frame and
the missing or aliased position. `setSlice` separately supplies 88 at the
first slot of the returned input for a write of the second alone.
The recomposed version must keep 3 there.

`EqualExtents` instantiates `ArgsBind`, `EntryArrival` and `ReturnArgs`
for the same ordered capture. The actual either names the temporary
created at formation or reads a binding containing it. The callee
observes length 1 and element 7 at offset zero. `OverlappingActuals`
instantiates `ActTaken` and `CallReturned` for a write of 9 to the
second element through the other argument. The contract-only controls
vary the position, the store and the dependence on the result.

### Additional witnesses for the transfer premises

The ten examples below are in `Fixtures/StateCounterexamples.lean`.
[Run 49007169947](https://github.com/Ming-Research/Whitefoot/actions/runs/49007169947/job/150737416311)
on `377aef1d4` reports 29 failed assertions before the corrections.
The earlier [run 49005514727](https://github.com/Ming-Research/Whitefoot/actions/runs/49005514727/job/150732053935)
shows the target-type assertions beyond the second log's excerpt.
Two malformed literals in the earlier run supplied no evidence.
[Run 49007173073](https://github.com/Ming-Research/Whitefoot/actions/runs/49007173073/job/150737429771)
on `bcc6257aa` left twelve failures in `IndexSupport`, `ReadIdentity`,
`PartialOrder`, `ForkEvidence` and `ClauseAccess`. The other guards
and the proof distinguishing equal-length captures then built.
[Run 49009642125](https://github.com/Ming-Research/Whitefoot/actions/runs/49009642125/job/150745421406)
on `a4dcaca69` still failed the descriptor check in `IndexSupport` and
the two `ClauseAccess` checks. It also failed the additional clause
formation controls in `ParamType` and `OverlappingActuals` described
below. [Run 49009639233](https://github.com/Ming-Research/Whitefoot/actions/runs/49009639233/job/150745411800)
on `93ee80a6e` reported no failing guards. Both runs failed to reduce
the concrete proofs of `ActTaken` and `CallReturned` in
`OverlappingActuals`. Those proof errors give no evidence of a
different executable result. With the same proofs and the read-name
escapes encoded by a single traversal of the characters, the
[proof check on `d4132a4f9`](https://github.com/Ming-Research/Whitefoot/actions/runs/49010449402/job/150748051055)
passed, including all ten examples and both overlapping-argument proofs.

| Witness | Earlier failure | Correction and source |
| --- | --- | --- |
| `MovingIndex` | Changing the target of the index reference changed the slot from 0 to 1. The old formal version gave 7 where the arrival holds 9. | `State.depKept` checks each normalized dependency of a frozen subscript, including current referent versions. "The values a point reads" says what it asks of such a referent. When the check fails, `mapLeg` needs an independent input from that arrival. A widened position already protects every candidate suffix. |
| `ElementAddress` | Forming an ordinary reference at logical offset 0 of a range starting at 1 gave the base's slot 0. | `RefTarget.projection` retains the parent. Use `RangeSource.address` to resolve the captured physical slot and the relative version path before the suffix. This also applies to a payload selection. |
| `CaptureStep` | A second witness could change an undeclared capture while retaining coverage and the length. The loop checked a different key from the one it published. | `ActsTaken` and `SymRun` carry the constraints below. `HeaderInfo.summaryName` names the same value in the header, the supplied valuation and `SummaryHolds`. |
| `IndexSupport` | Changing the length from 1 to 0 invalidates offset 0 despite leaving its former element alone. | `layoutPaths` supplies the measured word and L3's extra support. `layout_setAt` and `layout_put` give the lookup after a disjoint part or store write. The extra start-word control checks a failed lookup too. |
| `MissingVersion` | A root pointing to no node or a value could pass formation, yet the write made no version. | `versionType` requires a version and resolves the typed path. The call, header, ordinary and through cases check actual versions. `StoreTyped` checks the type of a present value even when the earlier place was empty. |
| `TargetType` | A mismatched target type passed with or without an extent. A known path could bypass validity. | `referencePath` and `referenceRange` check the target or element type using L3's `same_ty`. L4 gives validity at the use under its history, via `formalValid` or `referenceValid`. The controls remove the root from that history without changing the contents. |
| `ReadIdentity` | Reading `x.lo` as a version reused the value 3 of field `lo` of version `x` instead of 7. A transfer site `v` could occupy the read namespace. A header could generate one name twice. | Escape each component of `versionReadName` separately and distinguish field, payload and index steps. Use the canonical path in `readKey`, allocate away from aliases and check the complete transfer batch. Piece 3 uses injectivity by decoding each escape and separator, then structural equality of reads. |
| `PartialOrder` | A join with one listed arm and one cyclic dependency could run without a state. | `Into.incoming` includes each arm. Closure forces the join into the order, whose prefix condition then forces all dependencies to precede it. `LawfulBEq` relates lookup to propositional equality. |
| `ForkEvidence` | One arm omitted a fork fact or carried form although the common nodes agreed. | `joinFormed` checks each fork fact, carried relation with its identity, and choice on every input. Use structural induction on `Fact.same`, `Stated.same`, `Rel.same` and term equality to turn the tests into the two inclusions. The chosen input supplies truth. |
| `ClauseAccess` | A readable but inaccessible field passed entry and continuation formation. | `EntrySig.formed` and `CallInfo.clausesFormed` check the L7 clauses in their own contexts. The read-map table gives the witnesses for `MapSource`. |

Two more name allocations and the first read of a constant have
separate controls. [Run 49011969880](https://github.com/Ming-Research/Whitefoot/actions/runs/49011969880/job/150753159502)
on `d594f690a` failed six assertions in `ReadIdentity` and `ConstantRoot`.
[Run 49013076503](https://github.com/Ming-Research/Whitefoot/actions/runs/49013076503/job/150756758350)
on `cd1c56455` also failed the two guards for a retained node of type
`u8` and a spurious activation-entry version. The proof of the old
`ActTaken` with 7 for the stored 8 elaborated in that build.
[Run 49013079151](https://github.com/Ming-Research/Whitefoot/actions/runs/49013079151/job/150756766580)
on `ef72c3c48` passed all eight guards and both proofs below.

- A temporary named `v` gave its length the reserved name `v length`.
  `formRef` puts the role first for both helper values. Reading the
  lower endpoint a second time could give an alias the binder's name
  `read v lo0`. `madeByTransfer` reserves the alternate read prefix
  during the header's batch check too.
- For the constant `N` holding 8, a valuation giving the unused name
  `K N` the value 7 covered the state before the read. The fresh batch
  assigned 8 only in `own`, while the version read `base`. Under
  STATE-3, `constantFormed` checks the declaration's version, its type,
  and separation from aliases and activation-entry versions. A retained
  node from another arm must be that same base node. A root already
  present needs that node already present.
- For `ValueActsCovered`, use the typed content at the constant's place
  and the equality with `v.base` in `ActTaken`. L3 gives the declaration
  and folded value, L4 the placement. For `ActsTaken`, `supply_base`
  installs the owned content of a fresh version. If the first allocation
  came from a different arm, `prepareConstants` supplies it at the join
  as described in `JoinedConstant` below. `evalNode_supply` preserves
  both lookup functions on all old names. The positive and negative
  `ActTaken` proofs in `ConstantRoot` distinguish the assignments 8 and
  7 with the same store and type.

An ordinary layout query depends on the tag and part count and may
depend on descriptor contents. At every prefix, the absence of an
ancestor write preserves the path to that prefix. For a write strictly
below it, `setAt_shape` gives the same tag and part count. A write
outside it uses `get?_put_apart`. Each descriptor has its own physical
place and requires full separation. Apply `layout_stable` at the old
support paths to get the same support and result, including failure.
Iterate down the path, then apply the ordinary or projected update
lemma at the leaf. On a private projection the capture fixes the count
and slot order, and `projection_row_slots` fixes what a group names. After the
slot, use the ordinary layout again. `RowRegion.places` excludes support
words from the actual write. The comparison protects those words as
reads. This lets a write to an unrelated sibling proceed.

### Rebinding, placement and observations across transfers

[Run 49019068609](https://github.com/Ming-Research/Whitefoot/actions/runs/49019068609/job/150776092647)
on `eed320214` reported 22 failed assertions in
`Fixtures/StateCounterexamples.lean`. The comparison uses the run with
both malformed literals corrected. The syntax errors in run
49018371292 give no evidence about the model. The two operations
factored out for the comparison were the written-root test in
`UnwrittenKept` and the change of join choice in `SymRun.join`.
[Run 49020352426](https://github.com/Ming-Research/Whitefoot/actions/runs/49020352426/job/150780247555)
on `3bf62ffe0` passed all 22 assertions and their controls, including
the build of `evalAll_prepareConstants` and `coversUnder_prepareConstants`.
The 222 seconds cover the entire fast proof job.

| Witness | Failed assertions and controls on the earlier definitions | Source of the correction |
| --- | --- | --- |
| `ReboundSummary` (4) | The summary alone did not authorize rebinding. Recording the write as well duplicated the version name and left the ordinary overlay in place. The two arrivals require different slots. | `68359475b` uses `overlayRoots` for both allocation and publication. The summary supplies the unique version. Repeated summaries still fail the batch check. |
| `ReboundSummary` (4 more) | A subscript alias and a captured endpoint alias passed formation but left missing dependencies. The subscript also lost summary agreement and coverage. | `68359475b` uses `summaryTargets` in formation, publication, `SummaryHolds` and its executable decision. The expected physical slots are given independently by `atSlot`. |
| `PlacementDependency` (3) | Placing a root could give an old reference a content, activate an unrelated entry version or change the base of any of the four range operations. An unrelated root remains available. | `6f4cc3a14` checks `placementFresh` in declaration formation. |
| `JoinedConstant` (3) | Only one arm read 8. Taking the other arm with a missing or arbitrary assignment left the later read uncovered. The input that already had the node must keep its assignment. | `e92884d57` prepares fresh declared constant bases from the arrival before joining. It leaves the selected input's nodes alone. |
| `IndependentExtent` (2) | The selected object grew from length 1 to 2. The old measurement and the published equation disagreed with the actual extent. The wrong extent and the stale independent input each fail their own source check. | `69cd17f48` uses the same place and independent input for the source evidence and the stable measure. |
| `ParentValidity` (3) | Slicing succeeded without the temporary's history, with only the temporary's history after binding, and with the binding's slots reversed. Both correctly witnessed forms are usable. | `d95dfea41` checks the actual source of the parent capture before slicing. The binding must hold that capture in order. Item 1212 additionally checks the corresponding capture of a valid temporary root. |
| `SelectorSuffix` (3) | A window's last element had a field `hi` at physical path `[1,1]`, yet its write failed formation. A missing measure and a window selector applied to an integer passed. | `03d89bd6d` follows the typed selector before the suffix. Controls include a whole selection, a missing field and an evaluated argument as index. |

For a declaration (piece 2a), change the valuation's place function only
at the declared root as permitted by `ActTaken`. Induct over the old
memo. A plain or projected reference uses the place of a target root.
The value cases `slot` and `projection` and the version cases `slots`
and `region` use the place of their `RangeSource` root. In each case
`placementFresh` excludes the new root. The other cases use the same
earlier memo and unchanged valuation inputs. This gives `KeepsInputs`
even for nodes whose former content was absent. The declaration adds
only a version. No earlier entry version belongs to the new root.

For constants, separate the store provider from the valuation update.
L4 places named constants and supplies their stored contents. L3
supplies the type and folded interpretation. The join uses the arrival
after the selected edge's acts. Each key for a declared constant absent
from that input gets the owned value at its placed root. A key already
in the input retains its value from its first read or earlier join.
On a later transfer, `KeepsInputs` at a base version preserves the
assignment because `nodeContent` reads that assignment directly and
the version has a unique name. Constant preservation keeps the store
side equal. A loop returns to its entering state and keeps those
inputs. A constant allocated only inside the loop and absent from
that state is fresh again on the next such path.

### Atomic placement and the first case's transfer premises

[Run 49645668247](https://github.com/Ming-Research/Whitefoot/actions/runs/49645668247/job/152904332738)
on `472fbdbc1` failed five guards. With the placement clause from before
`aa1c7b7df`, `AtomicApart` admitted the place that breaks coverage.
`FirstCaseStates` failed the check for the two loop captures and three
checks of declared types. [Run 49645668353](https://github.com/Ming-Research/Whitefoot/actions/runs/49645668353/job/152904334576)
on `2d5dbb3fc` passed the same guards. `0d0c67b7a` required
[`StoreRootApart` in the placement premise](#the-atomic-statement-and-the-scope-end).
`2d5dbb3fc` supplied the [missing captures and call contexts](#faults-the-runs-caught).
The monitor checked all 24 points of the first case's symbolic code and
reported no problem over either schedule.

### State formation and the fixture setting

[Run 49677112053](https://github.com/Ming-Research/Whitefoot/actions/runs/49677112053/job/153016333984)
on `9c3e3784c` failed seven guards across four sections of
`Fixtures/StateCounterexamples.lean`. The corresponding controls passed.
[Run 49686462587](https://github.com/Ming-Research/Whitefoot/actions/runs/49686462587/job/153048920584)
on `d7d29faf5` passed the same seven guards and their controls. The
first four guards test implications. Separate checks show which premise
excludes each bad input and that the corresponding valid input still
gives the required result.

- `MissingAllocation` failed twice. A literal called `old` and a read
  called `v old` generated by `valuesFor` each gave an empty root a
  content of 7. The store stayed empty there. Removing the dangling
  root restores coverage, as does changing the literal's name.
  In `17eb1c739`, `nodeKinds` checks that every root already names a
  version. Three older controls change from well formed to ill formed.
  `ConstantRoot.dangling` still fails the constant transfer's own
  formation check. `MissingVersion.missing` still agrees with the empty
  store. `EqualExtents.missing` still passes `readsOlder` before the
  attempted reference formation and fails it afterwards.
- `BranchOperands` failed once. Both operands of the comparison were
  older nodes, yet expanding it at the branch made a fact that read a
  version. `17eb1c739` requires each stored row operand to name a value.
  Using one read of the version for both operands passes.
- `AtomicInvariant` failed once. An unbound `free` in the object's
  carried invariant survived substitution. In `db95acf20` the act
  fails formation even if a node happens to have that name. A closed
  invariant and a comparison of the binder's `lo` with the declared
  constant `N` both yield facts. The probe varies the setting's
  `carriedClause` directly. It makes no claim that a source declaration
  can introduce an unbound name.
- `PairParts` failed three times. `cxTyped` accepted an array in
  `Pair.lo`, the same pair inside an array and an array in `Branch.c`.
  `walkPath` selects part 0 of the pair at type `u64`. The part itself
  fails that type check. In `5566a123a`, the fixture checks each present
  pair and payload field as a word and checks array elements recursively.
  The word-valued controls pass. `projectionType` in `6da6f7743` maps
  the machine array (`wordStorage`, three descriptor words and a slot
  vector) to its flat projection (`arr u64`). `EqualExtents` checks the
  slot order and shows that exchanging the two types fails both checks.
  These are concrete checks of part typing.
  The general `StateLaws.parts` premise still belongs to L3.

### Whole reads at counted loops

`WholeVersionOperand` gives `i` the version `V = .ver (.value "B")` and
`upper` the base version `U`. All three nodes have type `u64`. The whole
read of `V` reuses `B`, so `binderEdge` records `B < v U`. Using `i` as
the lower endpoint of a counted header makes `headerValues` record
`B <= L j value`. Both facts must name values. If `B` is itself a base
version, `readsOlder` still holds and both transfers pass formation.
[Run 49692935301](https://github.com/Ming-Research/Whitefoot/actions/runs/49692935301/job/153070962620)
on `ae4a47708` failed both checks that the output stays well formed.
Changing only `B` to `.val .own` kept both facts and passed both checks.

In `72d43b2fe`, `nodeKinds` checks `isVal x` for every `.ver (.value x)`.
The malformed input fails `WellFormed` before either use. The control
still checks that both facts reuse `B` directly.
[Run 49695026558](https://github.com/Ming-Research/Whitefoot/actions/runs/49695026558/job/153078013773)
passed both implications and their controls. Neither clause of
`TransfersExtend` takes an arrival as a premise.

### Read maps of piece 4 (item 897)

Piece 4 found four counterexamples to `ReadMapMeans` as item 510 stated it.
In each, a clause that formation and the read map accept holds in the
source frame and not in its rewrite, or the reverse. Each is a section of
`Fixtures/StateCounterexamples.lean` whose guard failed on its own commit
and passed after the smallest fix, made as a commit of its own.

| Section | Fault | Fix | Failing guard | Passing after the fix |
| --- | --- | --- | --- | --- |
| `PairedShapes` | `P unchanged` of an integer and an aggregate: `Owned.same` is false, so `bnot` of it holds in the source, while the `paired` relation of the two values had no truth value | `evalRel`'s `paired` arm (L7, `RelMeaning.lean`) is false of two values of different kinds | [`f8c50f481`](https://github.com/Ming-Research/Whitefoot/actions/runs/50831257604/job/156878798828) | [`d7c054842`](https://github.com/Ming-Research/Whitefoot/actions/runs/50831252215/job/156878779276) |
| `RangeLength` | the rewrite reads a range's `len` as its captured length, of type `u64`, while the source's read has a type only where the referent's type has the measure `len`; a setting gave `pair` elements and no `len` | the law `element_len`: a type with elements has the measure `len` | [`9f02afa3e`](https://github.com/Ming-Research/Whitefoot/actions/runs/50836927335/job/156898598297) | [`0053ba82a`](https://github.com/Ming-Research/Whitefoot/actions/runs/50836926061/job/156898590294) |
| `RangeHeldElement` | a range element place holding a reference: the source's read through the range is defined with no value, while the projection holds nothing there | `ReadUse.selectionAgrees` requires each element place of a range to hold an owned value or nothing, and `ReadUse.available` a value of the element type (`ElementsHeld`, #2074) | [`3f4f153f3`](https://github.com/Ming-Research/Whitefoot/actions/runs/50836932305/job/156898615128) | [`a7aa01c1e`](https://github.com/Ming-Research/Whitefoot/actions/runs/50836936887/job/156898631238) |
| `BoundReferent` | a setting gave the integer type a referent, so formation accepted `i^` of a range clause's bound variable `i`, which the map rewrote as a value of the state while the source's bound variable has no referent | the law `int_no_referent` | [`c2756b5e2`](https://github.com/Ming-Research/Whitefoot/actions/runs/50836949638/job/156898676807) | [`381439e25`](https://github.com/Ming-Research/Whitefoot/actions/runs/50836942973/job/156898653938) |

The float case of O3875 (`P unchanged` of a float compared bitwise before
and by `eqValue` after) no longer reproduces: W510 already reads
`unchanged` as `paired` over `Owned.same`, and `UnchangedBits` keeps that
case. The two laws are owed by L3 with the other laws above. The element
condition is owed by whoever supplies `ReadsAvailable` for a frame: a
range's element place that holds anything holds an owned value.

What the corrections mean for the other pieces:

- `paired`: only a clause that compares values of different kinds changes
  its value.
- `element_len` and `int_no_referent`: two more laws for every piece that
  takes `StateLaws`. `ChapterInput.stateLaws` in `ChapterSettingLaws.lean` gives them.
- `ReadUse.available`: one more fact for a piece that takes `ReadsAvailable`,
  `ReadSources` or `CallReadSources`, and one more obligation for whoever
  supplies them.
- `ReadUse.selectionAgrees`: one more premise for `ReadMapMeans`, and one
  more conclusion for `ValuesForCovered` and `CallReadMapAgrees`.

`StateProof/ReadMap/Steps.lean` holds the lemmas that follow a read one step
at a time in the source's frame and in the rewrite's:

- equal observations of a referent and of the value standing for it give
  equal observations after a field, payload, subscript or measure step
  (`ObsRel`, `obs_field` to `obs_measure`);
- an element of a range reads as the same element of its private vector
  (`RangeRel`, `range_index`);
- two reads of one root's value stay alike under each step (`VRel`).

They and the four corrections passed the `proof` check together with item
902's proof ([run 51040747256](https://github.com/Ming-Research/Whitefoot/actions/runs/51040747256)
on `0a5562579`).

### The proof of `ReadMapMeans` (item 1688)

`readMapMeans` (`StateProof/ReadMap.lean`) proves the statement as it stands,
with no premise: it speaks of one clause and two frames, and no state is
extended. It joins five parts under `StateProof/ReadMap/`:

- `Source.lean`: each source `MapSource` admits has one form
  (`StatedShaped`): an entry former encloses a read, no referent selection
  begins at a bound variable, and `P unchanged` is of a read of a referent.
  Formation gives it, and a capture-avoiding substitution of reads keeps it
  (`shaped_subst`). The substituted clause is not formed again, so a type
  invariant longer than the size limit after its binder is replaced
  (`shaped_invariant`) is covered like any other.
- `Norm.lean`: a relation of the form has the value of its normal form, with
  `P unchanged` as the pair of its two versions (`evalRel_nf`).
- `Steps.lean`: the steps of a read, above.
- `Read.lean`: a term and its rewrite have one value and one type, and form
  reads all defined in both frames or in neither (`core`). One induction
  follows a read from its root and hands on, at each step, what the root's
  observation still lists. A range's referent is followed only by the
  subscript that selects its element, or is the read of its length.
- `Clause.lean`: the relations, and the walk over a range clause's binders
  (`walk_map`). A read use agrees only at the tuples its binders reach; the
  walk is at one of them (`Walk.reach`), since each binder's ends have the
  same values in the two frames.

It uses three laws of `StateLaws`: `int_no_referent` for the form,
`element_len` for the type of a range's length, and `projection_slots` for an
element of the private vector. No further counterexample was found.

### The values a point reads (item 1689)

`valuesForCovered` (`StateProof/ValuesFor.lean`) proves `ValuesForCovered`
with no premise. Eight instances on the way led to seven corrections, each of
a statement, a definition or a law of the model and none of a rule of the
specification. `UnobservedPosition` and `ForeignParameters` share one
correction. Each instance has a section in `Fixtures/StateCounterexamples.lean`.

| Section | What failed | The correction |
| --- | --- | --- |
| `ConstantMoved` | A kept position may be a named constant, whose value at entry `State.depKept` takes for its value at the point. Nothing said that the two stores hold the same constants, and the read gave 7 where the arrival holds 9. | `ReadSources` asks `ConstantsKept` between the two stores for each read. |
| `UnobservedPosition` | A kept position may read another referent, whose entry version agrees with the store only at what its own formal observes. That formal observed nothing, the referent moved from 0 to 1, and the read gave 7 for 9. | `State.depKept` asks that the formal of each referent the position reads observe that read. |
| `ForeignParameters` | That formal lists the read but freezes a name in it by a parameter the other formal does not have, so it compares another position. | `State.depKept` asks that both formals have one parameter list. |
| `ForeignReferent` | That formal lists the read but observes its referent at another type than the reference's, where the read observes nothing. | `State.depKept` asks that the two types be the same. |
| `SlotPastLength` | A position a formal does not freeze is compared at the offsets below the measure `len`, and no law said that a subscript selects no slot past it. | The law `StateLaws.slot_outside`. |
| `EntryRetyped` | An entry version `valuesFor` is given could have another type than its root's current version, at which the reference's path is resolved. | The statement asks that the two types be the same. Every caller passes versions that have it: `entryRoots` gives a root one version. |
| `UnobservedContent` | A formal's observation below a selection that fails is the same of every content and of none, so a version with no content, or with one outside its type's range, agreed with a store that holds a value. | `formalAgreement` asks of an observed referent that is no range that the version have a content exactly where the store does, and that both lie in their type's range. |
| `RowStorage` | A row's positions were resolved by the subscript's slot map, which `slot_outside` bounds by `len`. A write of a window's `next`, or of the second of two segments of two elements, named no slot, and one of all elements of that run named two of the four. The last was so before the law too. | The setting's `rowSlots` names storage slots, for all elements as for the other selectors, and `observePath` goes straight to them. |

`MovingIndex` is unchanged and passes: `State.depKept` refused its position by
the version of the referent, and still does.

The first two sections and `ForeignParameters` were first asserted as the
definitions then were, and passed
([run 51106495980](https://github.com/Ming-Research/Whitefoot/actions/runs/51106495980)
on `3b0211b93` for
`ConstantMoved`,
[run 51109536413](https://github.com/Ming-Research/Whitefoot/actions/runs/51109536413)
on `8de026333` for
`UnobservedPosition`,
[run 51111303958](https://github.com/Ming-Research/Whitefoot/actions/runs/51111303958)
on `1f9071379` for
`ForeignParameters`). With `UnobservedPosition` and `ForeignParameters`
asserting the corrected result and the definitions unchanged, the check
failed at the guards on those two alone
([run 51115567489](https://github.com/Ming-Research/Whitefoot/actions/runs/51115567489)
on `8a9e8d274`). With
the corrections of the first three the whole check passed
([run 51115547551](https://github.com/Ming-Research/Whitefoot/actions/runs/51115547551)
on `a8e4e53a0`).
`ConstantMoved` corrects a premise, which no `#guard` sees, so its evidence is
the proof `not_sourced` that the premise is false of the instance; with the
constant equal in the two stores, both sides read 3. `EntryRetyped`
(`entry_typed`) and `SlotPastLength` (`not_lawful`) are of the same kind.

Of the fixture's guards, `ForeignReferent`'s on the value fails alone with only the
comparison of the types left out
([run 51153185044](https://github.com/Ming-Research/Whitefoot/actions/runs/51153185044)
on `e2661d301`, a
commit made for that run), and three of `UnobservedContent` alone before its
correction
([run 51153197611](https://github.com/Ming-Research/Whitefoot/actions/runs/51153197611)
on `8c9044402`). With the
corrections of these seven sections the fixture builds, every guard passing
([run 51165715735](https://github.com/Ming-Research/Whitefoot/actions/runs/51165715735)
on `ddebaa20b`, whose check failed at one step of the proof in
`ValuesFor.lean`).

`RowStorage` was first asserted as the definitions then were, and passed
([run 51173627580](https://github.com/Ming-Research/Whitefoot/actions/runs/51173627580)
on `799f1d581`). With the corrected results asserted and the definitions
unchanged, the check failed at its three guards alone
([run 51175353574](https://github.com/Ming-Research/Whitefoot/actions/runs/51175353574)
on `ffbfbd8fb`). The correction moved one older section: `UncountedGroup` names
an element that is not there, which only a range's bound now shows as
nothing selected, so its formal is one of a range.

A stronger agreement asks more of whoever proves it. `ReadsKept` now says of
an observed referent that is no range that a store change keeps whether it has
a content and the types whose range it lies in, and `readsKept_put` proves it
of a put `PlaceApart` admits: an observation always has a part at or below the
referent's place (`observePath_ne`), so the put is strictly below it and
leaves its variant (`inRange_put`). It is asked only where something is
observed, since of a referent no clause reads `PlaceApart` says nothing. The
header's versions have it by `headerOverlay_inRange`.

The proof is in these files beside `Selections.lean`:

- `ReadKey.lean`: a read's version and path are given by its name
  (`versionReadName_inj`), which gives `ReadName` for `readKey`, and what a
  whole read finds (`whole_version`), which `Header/Binder.lean` reads too.
- `Frozen.lean`: where each step of one observation is a step of another or
  one position it widens, agreement along the second gives agreement along
  the first (`Frozen.refine`).
- `FrozenValue.lean`: a kept position has at the point the value it was
  fixed to at entry (`Frozen.value_kept`), by induction on its size through
  the referents it reads.
- `PointReads.lean`: the walk over a point's names and referents, `LegOk` of
  each leg, given what a formal's own whole selection holds (`OwnOk`).
- `ValuesFor.lean`: `own_ok` proves `OwnOk` from the two files above, and
  `covered_of` reads the statement's conclusions off the walk.

### The header's intermediate states (item 901)

`header` computes its state in three stages: `headerSummaries` (the
written roots' header versions, the summaries and their inputs), then
`headerValues` (the counted binder, read through `valuesFor` on the first
stage), then `valuesFor` and `addMapped` for the invariants on the second.
Piece 8 applies `ValuesForCovered`, which takes a well-formed state, to the
first two stages, and moves the entering facts into the second by
`holds_sub`, which takes that it extends the entering state. The header
clause of `TransfersExtend` gave `Extends` and `WellFormed` only for
`header`. The statement was not false, only too weak an interface, so no
counterexample comes with the change: the clause now also gives
`st.Extends (headerSummaries st h)`, `(headerSummaries st h).WellFormed`,
`(headerSummaries st h).Extends (headerValues σ derives st h)` and
`(headerValues σ derives st h).WellFormed`. Piece 3c passes through these
facts on its way to `header`'s, since its own `valuesFor` clause needs the
state it is applied to well formed. The owner's question
`transfers-extend-header-states` on item 901 chose this over proving the two
states well formed in piece 8 itself.

### Agreement across iterations (item 901)

`UnwrittenKept` compared each next-header arrival only with the one before,
by `headerOverlay`, which then took a part's presence from the later content
wherever either side's part held no value ("Changed places that name a part
of a window (item 1903)" replaced that overlay). The comparison does not compose:
`VacatedSlot` in `Fixtures/StateCounterexamples.lean` is a loop that writes
only `xs[i].hi`, whose first iteration leaves slot 1 vacant and whose second
refills it with a pair whose `lo` differs from the entering one. Each step
passes, and the header, whose version reads every unwritten place at its
entering content, covers the second arrival and not the third. A program
can vacate a slot only by writing the slot, which the header does not list,
so the premise was too weak rather than the header wrong.
[Run 50836123847](https://github.com/Ming-Research/Whitefoot/actions/runs/50836123847/job/156895776716)
on `ac44f8143` checked the instance's guards. The premise now also asks
that every content the earlier arrival's content agrees with by the overlay
agree so with the later one's, for an ordinary root and for a formal's
observation alike. The fixture proves that the corrected premise refuses the
third arrival and that an iteration that keeps both slots and writes only
their `hi` passes it for every earlier content
([run 50846520321](https://github.com/Ming-Research/Whitefoot/actions/runs/50846520321/job/156932149785)
on `61d91e4cd`; on the old definition the refusal does not build,
[run 50842114649](https://github.com/Ming-Research/Whitefoot/actions/runs/50842114649/job/156916739420)
on the trial commit `102e3723a`). The owner's question
`unwritten-kept-across-iterations` on item 901 chose this over comparing each
arrival with the arrival on entering the loop and over a condition that the
loop keep the shape above each written place. The composition under #551
still has to prove the new conjunct of each real iteration's writes.

The same premise let a written root's content change from or to no value at
all wherever the header lists the root as written, comparing nothing, since
`HeaderInfo.replacesBinding` held of every written root. `VacatedRoot` is a
loop that writes only `x.hi`, whose first iteration consumes `x` and whose
second gives it a pair whose `lo` differs from the entering one: each step
passes, and the header covers the second arrival and not the third.
[Run 50848725923](https://github.com/Ming-Research/Whitefoot/actions/runs/50848725923/job/156939790085)
on `e5fd4db66` proved both steps pass the premise and checked the guards. A
program empties a root only by writing the whole root, so `replacesBinding`
now holds only of a root the loop writes whole or summarizes, and the formal
branch takes the later content in the same case and otherwise asks the
captured content to hold a value at both arrivals or at neither, as the
answer to `root-emptied-across-iterations` on item 901 asks of formal
referents too. The fixture proves the
corrected premise refuses the first step and that a loop that writes the
whole root passes it
([run 50848727250](https://github.com/Ming-Research/Whitefoot/actions/runs/50848727250/job/156939792696)
on `2dfb3ee38`).

### The read through a reference in piece 1 (item 894)

`Act.readThrough`, the read of a place through a reference's current
target, came with 3eb3350f1 (Lean call arguments that read a rebound
reference's current target), after item 510 wrote the piece statements.
None of `ValueActsCovered`, `EdgeActsCovered` and `WriteKeepsCovered`
listed it, while `SourceFactsHold` leaves out only `.write` and
`.through`, so the composition could not have given `SourceFactsHold`
for that act from the pieces. The read makes a value as `.read` does and
changes no root or store, so `ValueActsCovered` lists it now and piece 1
proves it. `ActTaken`'s case supplies what its proof reads: the
reference is valid, the selected targets are one, `throughPlace` gives
the place, and the new value's content is what the store holds there.
The fault is a missing case, not a false statement, so it has no
counterexample section. Piece 1 also proves
`ValueActsCovered → EdgeActsCovered → SourceFactsHold` by cases on the
act (`sourceFactsHold_of_pieces`), so a constructor of `Act` that neither
statement lists fails the build of the change that adds it.

### A read that names an older value (item 894)

`ReusedReadNoContent` (`Fixtures/StateCounterexamples.lean`) refuted
`ValueActsCovered`. A read of a version along a path that an older value
already reads names that value again (`readVer`) and publishes its type's
facts over it, and `FactsHold` asks that a value a type fact names has a
content. Such a read makes no node, so `NewNodesTaken` asked nothing of it,
and `ActTaken`'s read case asked besides only that the root is valid and
that the read is a version read. A well-formed state may hold an older read
with no fact over it whose content is missing at the arrival: the read `r1`
of `a`'s version at `i`, with `i` at 5 and two elements in `a`. That arrival
is covered, the read of `a` at `i` names `r1` again, and no valuation that
keeps the old contents gives `r1` one. `ActTaken`'s read case now also asks
that the value the read names, `canon name` in the state after it, has a
content, as the machine's read was made there. With `i` at 1 the section's
control is covered after the read. The other acts that name an older value
need no such premise: a row's alias adds no fact, a read through a
reference states the content of the value it names, and a constant's read
gives its one version's content.

### The extent of a reference to a formal's part (item 894)

`FormalExtent` (`Fixtures/StateCounterexamples.lean`) refuted
`ValueActsCovered`. A formal's version agrees with the store only at the
positions its rows and relations observe, and `versionRead` decided whether
a path is among them by comparing a subscript with the entry version of the
position's name alone. Nothing in a well-formed state keeps that name apart from
the named constants, whose observation reads the constant instead. In the
section's state the row `p^[N]` observes position 8 of an array of two,
while the subscript `i` reads a version named as `N`'s entry version and
holds 1. The array at position 1 has grown from one element to two since
entry, which no observation sees, so the arrival is covered. Forming
`&p^[i]` measures the extent 2 in the store (`extentAt`), the length of the
new reference is measured of the version's read, 1, and the formation's
fact that the two are equal is false.

`ActTaken`'s formation case first took as a premise that the value whose
length is taken holds what the store holds at the place `extentAt` measured.
Item 1681 then met the same state at a call (`ConstantPosition` below), and
`versionRead` no longer grants the read, so item 1675 removed the premise and
piece 1 proves the equality from the arrival being covered. Where
`versionRead` holds, one of the formal's observations follows the path, and
the version and the store agree there: `version_read` for a root with no
projection, an ordinary one among them, and `slot_read` for a range formal's
root. Elsewhere the formation measures an input of its own, whose content
`independentRead` states. The section shows that the formation is covered
before and after the element grows, and that `independentRead` fails of an
input holding what the version does.

### The return read sources (item 902)

`CallReadSources` asked of each referent read of a selected return clause
`∃ r e ty, info.refs.lookup u.root = some r ∧ f.lookup u.root = some e ∧
σ.referent e.ty = some ty ∧ st.readsTarget r = true → SelectedSource …`.
Lean reads the implication inside the existential, so an `e` whose type
has no referent satisfies it for every call, and `CallContinuationCovered`
was given nothing of where a returned referent read takes its value.
Item 902 replaced it by `ReturnSelectionSource`, the form `ReadSources`
has at a point: for the reference the call passes for the read's
parameter, where the state reads that reference's target, the frame's
binding holds what the selected path gives in the store the read selects.
The section `OverlappingActuals`, "the return read sources say nothing of
a selection", of `Fixtures/StateCounterexamples.lean` proves the old
conjunct for every call (`oldSelection_holds`), shows a frame whose `arg`
holds the second slot while the one selected target of `&p` resolves to
the whole array, where the old conjunct holds and the corrected one fails
(`selection_bad`), and proves the corrected one on the frame the call
returns (`selection_returned`).

The correction strengthens a premise of `CallContinuationCovered` and of
`SymRun`'s continuation case. `ArrivalsDescribedIn` now has one more obligation at
every real call: SAFE-2's assembly (L14 by the skeleton) proves it, with the
resolution and validity of the selections that L4 supplies (see the
hand-offs above), and the composition of part L8 does not.
`selection_returned` is the evidence that a real call can give it.

O3876 asked whether a routed range postcondition whose upper bound reads
a payload field, at a result of another variant, left the continuation's
fact undefined while `ExitHolds` held vacuously. Item 510 had already
corrected it by guarding the whole clause by the route (`Fact.route`,
`Fact.Selected`), and `RoutedBound` is that instance: its range `0 <= i < bt`
reads `bt` from the `Branch` payload and the continuation covers a `Jump`.

### The reads of a call's return (item 1681)

`CallReadMapAgrees` did not hold as item 902 stated it. The namespace
`ReturnReads` of `Fixtures/StateCounterexamples.lean` has six instances in
which the state before the call is well formed and covers its arrival and
the call is formed and returns, and the conclusion fails.
[Run 51009175932](https://github.com/Ming-Research/Whitefoot/actions/runs/51009175932)
on `44c4ffb2e` passed with guards that record each failure.

| Section | What failed | The correction |
| --- | --- | --- |
| `JoinedReference` | A reference that two arms of a branch gave has no one path, so the map gives its referent no value and the continuation adds no fact of the clause. The statement asked agreement of the read all the same. | `ReturnClauseAgrees` asks agreement only of a clause the map rewrites. Since then `hasAlternatives` also takes a target chosen by a join's condition, so the map gives this referent the taken arm's value and the clause is a fact; `MixedPaths` keeps the case with no value. |
| `UnselectedRoute` | The map reads the referents of every return clause, with their types' facts, before a route is known. `CallReadSources` gave them a source only where the result selects the route. | `CallReadSources` speaks of every clause. |
| `ConstantAtEntry` | The return's frame reads the store before the call as its entry store and the state's frame the activation's. Nothing said that they hold the same constants. | `CallReturned` takes `ConstantsKept` between the two. |
| `RangeInvariantAtReturn` | The type invariant of what a written range parameter selects was bound to the range itself, over which the clause has no truth value, and the fact of a length did not hold. | `carriedPosts` puts the result, or the parameter's referent, in place of the binder. `InvariantsAtReturn` asks that clause of the return's frame, and the continuation adds it as it does a postcondition. |
| `MixedPaths` | A summary with a whole array and a range among its paths was observed as a whole value. | `hasAlternatives` asks that the paths are all whole values or all ranges, so such a reference has no value and the clause adds no fact. |
| `ConstantPosition` | A subscript named as a constant is matched a kept position of a row at its value at entry, while the observation there reads the constant. | `positionMatches` accepts no position a constant names, and the read is an input of its own. |

The first three corrections change a statement or a premise, which no
`#guard` sees, so their evidence is a proof: `clauses_agree` that the
statement's conclusion holds of the instance's clause (now in `MixedPaths`),
`not_sourced` and
`not_returned` that the premises are false of the instances. The guards of
the other three assert the corrected result. On `60a0f8bcb`, which has this
evidence and none of the corrections, the `proof` check failed at each of
the six sections
([run 51012273907](https://github.com/Ming-Research/Whitefoot/actions/runs/51012273907)):
at the three proofs, at the guard that the state after the call covers the
return of a range with an invariant, and at the guards that the mixed
reference has no value and that the constant's position matches nothing. All
passed on `ebae7d55c`
([run 51013899807](https://github.com/Ming-Research/Whitefoot/actions/runs/51013899807)).
A range of one element, which does not meet the invariant's bound of two, is
the control of `RangeInvariantAtReturn`.

The clause in the binder's place can be larger than the 4096 nodes a
relation as written may have, since `p^` has one node more than the binder.
REL-3 gives every type invariant whatever its size, so formation is judged
of the clause its type declares, as `Ensures.formedForMap` does for a routed
postcondition. `MapSource` therefore admits a third source, such a clause
with its binder replaced by a parameter, the result or a reference
parameter's referent, and `ReadMapMeans` covers it. `long` of
`RangeInvariantAtReturn` is an invariant of 4094 nodes and 4913 after the
replacement, whose fact the continuation adds.

A real return gives the stronger `CallReadSources`: `sources_returned` proves
it for the selected clause of `readOnly`, and `sourced` for a return of a
`Jump` whose clause of the route `Branch` reads the referent at the payload
field as its subscript. That field is absent in a `Jump`, so the subscript
selects nothing. `ReadUse.available` admits an absent position (its mark is
`support`), so the premise asks it of every clause and needs no weaker form
for a clause whose route is not selected.

The proof of piece 9b met three more instances, sections of the same
namespace. In the first two a target named less than the frame's range
needs, and in the third a well-formed state typed a capture and its referent
apart.

| Section | What failed | The correction |
| --- | --- | --- |
| `RangeElsewhere` | A range's elements had only to lie below its target's root, so a frame's range could select another row than the target's path names. | `targetAt` asks that the range's array is the one the path names. |
| `ConsumedRange` | An empty range has no element whose value shows that its array is gone, so the frame had a vector of no elements where the state's version has no content. | `targetAt` asks that the array of a root that is not a range formal holds a value. A range formal's version has a content whatever its array holds, and the entry's arrival says nothing of the array of an empty range. |
| `CaptureType` | A formal's capture could refer to another type than the version of its referent has, and a read below an element walked the wrong type. | `State.WellFormed` asks that the two types are one. |

On `977abbdcd`, which has the sections and not the corrections of
`targetAt`, the check failed at the guard on `targetAt` in each of the first
two sections
([run 51017457932](https://github.com/Ming-Research/Whitefoot/actions/runs/51017457932)),
and both passed on `c3d8ee8b8`
([run 51017458767](https://github.com/Ming-Research/Whitefoot/actions/runs/51017458767)).
With the condition on `State.WellFormed` alone taken out (`9b2c11b52`), the
check failed at the one guard of `CaptureType` that the mistyped state is
not well formed
([run 51043191599](https://github.com/Ming-Research/Whitefoot/actions/runs/51043191599)).
With it, every section passed on `e8f34279c`, with the proof of piece 9b
([run 51043191740](https://github.com/Ming-Research/Whitefoot/actions/runs/51043191740)).

Three definitions became stricter from reading them for the proof, with no
instance found. `pathNames` lets a contract's position grant the read of a
version only where the position is kept, since a widened one is observed at
the offsets below the length alone. `targetAt` gives a slot of a range
formal no place inside one of its elements, whose version lists the elements
of the capture alone. `formalAgreement` and `UnwrittenKept` compare the
observations of a formal region by region (`observedEach`), since two lists
of parts joined end to end can be equal where the regions' offsets differ.

`fragmentMonitorTotals` does not change: the fragment has no references,
constants or invariants.

### Two premises of the extension statement (item 896)

Two formation tests let through a transfer whose result is not well formed,
so `TransfersExtend` was false. Each has a section in
`Fixtures/StateCounterexamples.lean`.

- **A counted binder at a formal's referent root** (`BinderAtFormal`). The
  root `r^` stands for what the reference parameter `r` refers to. Its
  observations are protected (`known`), and no name of a well-formed state
  reads it. `Act.formedIn` keeps a declaration and an atomic statement off
  such a root by `placementFresh`, while `HeaderInfo.formedIn` asked nothing
  of the binder's root, and the header makes the binder's name read it.
  `HeaderInfo.formedIn` now asks that the binder's root is no known
  formal's. With the root `i` the section's control is formed and its header
  well formed.
- **A join whose fork has an alias of its own node** (`ForkAliasUnread`).
  `joinFormed` compared the inputs' aliases with one another and asked
  nothing of the fork's, although the join resolves each place's value at
  the fork through them. A fork whose alias takes its node `one` to a name
  no state has gives a bound over that name, a fact that reads no value of
  the join's state. `joinFormed` now asks that no node of the fork is an
  alias, which `State.WellFormed` asks of every state. The same fork without
  the alias is the control. The conjunct is weaker than asking that the fork
  is well formed, and it is all the join's clause needs of the fork.

[Run 51000936927](https://github.com/Ming-Research/Whitefoot/actions/runs/51000936927)
checked the header's instance first, and
[run 51041181905](https://github.com/Ming-Research/Whitefoot/actions/runs/51041181905) both. With the refusals asserted and the
definitions unchanged, exactly the two refusals failed
([run 51046846804](https://github.com/Ming-Research/Whitefoot/actions/runs/51046846804)). With the first correction only the
second failed ([run 51046843071](https://github.com/Ming-Research/Whitefoot/actions/runs/51046843071)), and with both the
proof check passed ([run 51046851658](https://github.com/Ming-Research/Whitefoot/actions/runs/51046851658)).

Neither is a defect of a rule of the specification. Reading the
definitions found no source that reaches either state: a binder's root and
a referent's root are written differently, and a fork is itself a state
the transfers made.

### An alias passed as a call's reference (item 1709)

A read of a whole version that holds a written value gives that value a
second name, an alias, so the reference a call passes may be one.
`callReadMap` gave `mapSelections` and `mapAlternatives` the name as passed,
while its other uses of the name, `singleTarget` among them, take the value
the name stands for (`State.canon`). An alias is no node. The section
`AliasedCallRange` of `Fixtures/StateCounterexamples.lean` passes `other`, an
alias of the range reference `chosen`, whose one target is guarded by an
input of a join, to a callee whose postcondition reads only the range's
length. The guard of the selection found no type for `other`, so the
continuation lost the postcondition, which the same call with `chosen`
keeps. Without the guard the map gave `arg^` the alias, which names no value
of the state.

`callReadMap` now takes `st.canon r` for each passed reference `r`, in the
state before the call, and both calls keep the postcondition. The change is
the architect's answer for the owner to item 1709's question `call-alias`.
No statement changed, and no rule of the specification is at fault. The
section first
asserted the loss ([run 51080254387](https://github.com/Ming-Research/Whitefoot/actions/runs/51080254387)).
With its last two guards asserting the corrected result and the definition
unchanged, exactly those two failed
([run 51087261435](https://github.com/Ming-Research/Whitefoot/actions/runs/51087261435)), and with
the correction the proof check passed
([run 51087265003](https://github.com/Ming-Research/Whitefoot/actions/runs/51087265003)).

Piece 9b (item 1681) reasons about the same fold. Its step `refStep` is
unchanged, and it now folds over the passed references with each name
replaced by the value it stands for (`callRefs`). What the return says of a
passed name it says of that value (`RefFacts.canon`), since both name the
same content and the same paths (`targetsOf_canon`).

### A write through a reference (item 1684)

`WriteKeepsCovered` was false of the model in six ways, each shown by an
instance of the section `WriteGaps` of `Fixtures/StateCounterexamples.lean`:
the premises held, and the state after the write did not cover the arrival
after it. In each the entry store and the act fix the versions' contents, so
no other valuation covers it.

| Instance | What it showed | Correction |
| --- | --- | --- |
| `Left` | A reference parameter had left the state while the state still read its referent. `ActTaken` finds the capture by the parameter's place, which nothing then fixes. | `Act.formedIn` asks of `.write` and `.through` that the parameters each known referent of a root reads are ordinary roots with their versions at entry (`State.formalsRooted`), as `HeaderInfo.formedIn` asks of a header. |
| `Word` | A field of a type with elements was the length word, so a write of the field changed every element's lookup. | `StateLaws.layout_apart`, owed by L3. The section `Layouts` checks its Boolean `layoutApart` on the ordinary values of the fixtures' setting. |
| `Length` | A range captured the length word as its element, and only a declared write of the length gave the write its authority. | `attributedWrite` leaves the rows that end at a measure out for a step of the function's own (`step`), which writes no measure. A call's row can still write one. |
| `Nested` | An element of a captured range lay within another, so a write of one changed both, and the version's slots only one. | `captureTyped` asks that no element overlaps another (`placesApart`), which gives the distinct elements it asked for before. L4 owes it. |
| `Absent` | A write through a range put a value that has no content at the arrival. The store's place lost its content, and the version lost all of its own. | A `.slots` version takes the written value as a place's content, absent where the value has none, as a `.write` version does. |
| `Vacant` | The version of a referent had fewer parts than the store's array, and a write of a whole element put it where the version has no part. | `RangeSource.address` gives a whole element a path only where the version has that part, as `walkPath` does for each other path. |

A seventh correction came with the model's maps (item 766), from the proof
and not from an instance. A map holds at an entry only an `Option` value
(`Sparse.pack`), so a version could refuse a content that the store's part
took. `placeAtPath` and `rangeAddress` therefore name no place directly at a
map's entry (`Owned.partAt`). The section `Entry` checks that predicate
against the map's own update. This part's paths have fields, payload fields
and integer subscripts and no step by a key, so no path of the fragment is
lost; a map's entries need a step of their own here.

With the definitions unchanged, the guards that showed the first, second and
fourth passed in
[run 51158857404](https://github.com/Ming-Research/Whitefoot/actions/runs/51158857404).
With the wanted results of `Absent` and `Vacant` asserted and the last two
corrections missing, exactly those two guards failed
([run 51168640413](https://github.com/Ming-Research/Whitefoot/actions/runs/51168640413));
with them the section passed. No instance shows a defect in a rule of the
specification, and `WriteKeepsCovered` is unchanged.

Item 1689 made a row name storage slots (`rowSlots`), so a declared write can
be of a slot no subscript selects. `layout_apart` does not speak of such a
slot. In the section `RowWord` it is the length word, and a step's write of it
loses the cover. The law `StateLaws.slots_apart`, owed by L3, excludes the
setting, and `Writes/Observations.lean` follows a row's slot by it (`PartAt`).

### The writes of a call (item 1680)

`CallWritesCovered` was false of the model in seven ways, each shown by an
instance of the section `CallWriteGaps` of
`Fixtures/StateCounterexamples.lean`: the call was formed, the premises of its
return held, and the state after its writes did not cover the arrival after
it. None of them shows a defect in a rule of the specification. EFF-5
evaluates each position once, at the call, and WIN-2 lets a measure overlap
no slot.

| Instance | What it showed | Correction |
| --- | --- | --- |
| `Left` | A reference parameter had left the state while the state still read its referent, as at a write (item 1684). | `CallInfo.argumentsFormed` asks `State.formalsRooted`. |
| `Within` | A row writes a window's last element and an element inside it, and the call shortens the inner array. Each entry found its places in the version the entry before it left, so the second found none, and only one order of the entries was covered. | Every entry finds its places in the root's version before the call. `Ver.region` names that version, and `rowPlaces` and `RangeSource.applyRegion` resolve in it. |
| `Length` | The comparison of a call's arguments refused a row that writes the length and an element or a window part through one argument, the row of `take_back` among them. | Between two row entries of one argument, `ComparedPart.compatible` leaves out the length words that the lookup of an element reads (`descriptor`). The places the entries declare are compared as before: `Within` has a row that writes an element and a length inside the same element, and it is refused. #1912 leaves the words out between two arguments too. |
| `Vacant` | The version had fewer parts than the store's array, and the row wrote a part the version does not have. | `rowPlaces` asks that the version and the store hold aggregates of one shape above each written place, and that the version has the part (`writesAlike`). |
| `Shown` | A call that grows a length shows an element no observation read before it, and the version and the store differed there. | `CallReturned` asks that each part observed after the call lies at or below a place written through the root, or was alike in the version and the store before the call (`shownAlike`). |
| `Revealed` | One call grew a length through one argument and wrote the slot this shows through another. The written place was apart from what the first argument's referent showed before the call, and not from what it showed after it. The slot was alike before the call, so `shownAlike` held. | `CallReturned` asks that each written place is apart from what the other roots read after the call too (`PlaceApart` at the arrival after it). |
| `AfterHeader`, `AfterCall` | A run admitted several valuations after a loop or a call, which differed in what no observation read. `CallReturned` is asked under each of them, so the two corrections above would leave no run through a loop. | `FromHeader` and `FromCall` give each version a header or a call makes what the store holds of its root (`HeaderInfo.rootValues`, `CallInputs`). `HeaderCoversEveryIteration`, `CallWritesCovered` and `CallContinuationCovered` conclude it, and `CallReadMapAgrees` concludes that its valuation keeps those inputs. |

With the definitions unchanged and the wanted results asserted, the guards of
six of these instances (all but `Revealed` and `AfterCall`) failed
([run 51204496595](https://github.com/Ming-Research/Whitefoot/actions/runs/51204496595)
on `8fe2b423a`). `AfterCall` came with the corrections, since `FromCall` did
not name the arrival after the return before them. The guard of `Revealed`
takes every premise but the new one, and the returned store is not covered.
With the corrections every guard of the section but that of `Revealed`, which
was written later, passed
([run 51205555559](https://github.com/Ming-Research/Whitefoot/actions/runs/51205555559)
on `a394d858b`, where three lemmas of other files still had to follow the new
definitions).

`Appended` is a control of `shownAlike`. It has the row of `place_back` in a
function that observes the next slot itself. The slot after the new element is
observed for the first time and is not written. It is vacant on both sides, so
the premises hold and the state is covered. A premise that each newly shown
part was written would refuse this call.

Item 1689 made `formalAgreement` ask that a referent the state observes lies
in its type's range. The section `WholeMeasure` has a setting that stores a
measure as the whole value. A call that writes only the measure then leaves
the referent outside the range, and no premise speaks of it. L3 stores a
measure in a word inside its value, which the law
`StateLaws.measure_inside` states.

The model stays stricter than EFF-5 in one case. It refuses a call that
writes `len` of a window through one argument and accesses an element of the
window through another.

**What an assembly owes.** Whoever proves `ArrivalsDescribedIn` of a
program's executions supplies the `SymRun`, and with it `writesAlike` and `shownAlike` at each call, under
every valuation the run admits, `PlaceApart` at the arrival after the
call, and `rowExecuted` and `rowAgrees` at each call of an operation table
row. That is the step that connects a concrete program to the model.
`EntriesAndReturns` states it of [calls that run a body](LEAN-L8/BodyReturn.md)
and [calls that run in place](LEAN-L8/InPlaceCall.md). Each has a
`.continuation` point. At such a point `RowTakesActs` gives only
[the evaluation of the arguments](LEAN-L8/RowEvaluation.md) (`CallsTake`).
`EntriesAndReturns` gives what follows from the call. The final composition takes the
`SymRun` as given. The arguments below are not proved.

For `writesAlike` and `shownAlike` the argument carries one invariant along the
run: the version of a formal's referent and the store have the same shape, and
differ only at or below a place written through another root. It is
`VersionsFollowStore` (`DescribeStatements.lean`): each piece concludes it of
the arrivals it gives, and the induction of `piecesDescribe` carries it. `lake
exe runs` decides it (`versionsFollow`) at every arrival it decides STATE-1
at, on both schedules of the first case and on the fragment's cases, and
reports the code that keeps an object's state after its atomic statement.

| Where the valuation comes from | Why the invariant holds after it |
| --- | --- |
| Entry | `formalAgreement` makes the version at entry equal to what the entry store holds at the capture. |
| An act | A write puts the same content at the same place on both sides. A write through another root changes only the store, apart from what the formal observes (`PlaceApart`). |
| A header | `FromHeader` gives the parts the loop changes what the store holds. The other parts are the entering version's. |
| A call | `CallInputs` gives the written parts what the store holds after the call. The other parts are those of the version before it. |
| A join | It passes on the version of the input taken. |
| Another source's step | `Untouched` keeps every place of the formal's capture. |

A part a call shows for the first time is then alike in the version and the
store, unless a write through another root changed it. The comparison of the
argument paths that EFF-5 asks has to exclude that. WIN-2 has one entry of
`last` cover successive removals, so at a call that runs a body the state reads
the part as every filled slot, and `next` as every free one
(`RowRegion.reached`, `StateCall.lean`). L6's `rowSlots` gives the slots of
`filled` and `free`, and for `last` and `next` the one slot, which a call of an
operation table row and a function's own write take.

`PlaceApart` after the call says more than before it only of a part that a
formal shows for the first time. The positions a formal observes are those of
the activation's entry, so a call shows such a part by writing, through that
formal, a length or a value with another tag.

- After a new length, the part lies in a slot that was past the old length and
  held no value. An argument's referent is a place that holds a value when the
  call is made (L4's validity of a reference), so no other argument leads to
  that slot or below it. Another argument can still name the whole window and
  write the slot as `next`. That entry's lookup reads the length the call
  writes. `callCompared` does not refuse the pair for that word. Where the part
  is a window part or a page, the other argument's row names the length too
  (`rowLengths`, `StateCallLengths.lean`), and `callCompared` then compares the
  two declared places and refuses the pair. Of an element or a segment the
  lookup takes only whether the length admits it (`lookupsKept`).
- After a new tag, the part lies below a value the row writes through the
  formal, and `callCompared` refuses another argument's write at or below it.

`rowExecuted` speaks of the two stores and the parameters alone, so it is a
statement about the machine: the row's supplied code leaves the windows and
returns the result that the row's cells give at the store before the call.
`Fixtures/CallPremises.lean` runs the supplied code of each storage row,
compares what it leaves with contents written by hand from the cells, and
asks the premise of that run.

`rowAgrees` follows from the invariant above and from what a row reads. The
row carries an element to another slot or to its result, and that element is
a part it reads. The function's own effect row names what its calls read, so
a formal observes the element, and a write through another root is apart from
what a formal observes (`PlaceApart`). By source of the valuation:

| Where the valuation comes from | Why the row gives the same on both sides after it |
| --- | --- |
| Entry | The versions and the store are equal at the capture. |
| An act | A write of the root puts one content on both sides, and one through another root misses the elements the row reads. |
| A header | The parts the loop changes are the store's, and the others are the entering version's. |
| A call | The written parts are the store's after the call, and where an earlier table row gave a window, that row's own two premises make it the store's. |
| A join | It passes on the version of the input taken. |
| Another source's step | `Untouched` keeps every place of the formal's capture. |

A part that no later read observes may still differ, so `rowAgrees` compares
a window at the parts observed after the call and the result whole. Where the
row gives nothing at the version's operands it asks nothing, since the
version then holds a value of its own, which is the store's (`CallInputs`).
The same fixtures check that the two premises hold of a call on such a
version and that `rowAgrees` refuses a version that differs in an element the
call brings into view or returns.

### The roots of the exit's view and the parameters' contents (item 903)

Proving piece 10 found two faults in shared definitions, `ExitViewRoot` and
`ExitParameterContent`. In both, every premise of `ExitDerivedGivesReturn`
held and the exit's view described no frame, so a sound derivation could
derive anything in it. The sections of `Fixtures/StateCounterexamples.lean`
take the postcondition `result <= 4` at a returned 5.

- **`ExitViewRoot`.** `exitView` and `State.onRoute` named their roots
  apart from the roots the state holds. A root that left scope is not among
  them, though a reference the state keeps can still select it. The view
  then gave the selected root's name to a root of its own, which has no
  place, and the reference lost its content. `State.nodeRoots` lists the
  roots whose places a state's nodes read, and both definitions now name
  each new root apart from those too.
- **`CallArgumentRoot`.** `callArgView` (`StateAcceptance.lean`), the view a
  call's requirements are derived in, named its arguments' roots in the same
  way and had the same fault: an argument 5 passed where a requirement asks
  `p <= 4`. No statement of part L8 reads this view, so the proofs did not
  show it. It now names each root apart from `State.nodeRoots` too.
- **`ExitParameterContent`.** `ExitReturnFrame` gave each parameter's entry
  the parameter's type and the entry store's content, and did not say that
  the content is a value of the type. `CoversUnder` types the entry store
  at an ordinary root, but at the referent of a range parameter only the
  selected elements, and no premise says that a parameter's own root is not
  such a referent. `ExitReturnFrame` now asks each parameter's content to
  be a value of the parameter's type, as it asks of the result's.

The correction of `ExitReturnFrame` strengthens a premise. The assembly of SAFE-2, which
builds the frame of the return, supplies it from part L3's typing of the
activation's entry store. The others change only names: where no node reads
a root the view would name, the three definitions give the states they gave
before.

### The bounds and the forms of a join (item 900)

Items 899 and 900 found seven faults in the model of a join: the six below,
and an input's own node named as an entry version (`EntryOfAnotherInput`,
"Premises found after the first instances" above). `StateCounterexamples.lean` has a section for each.

- **A form renamed inside an atom** (`SubscriptForm`). A state form puts the
  joined value `v` in place of `x0`. `Lin.rename` also put it inside an atom
  of the form, so `x0 + a[x0] <= 3` became `v + a[v] <= 3`, which reads
  another element than the fact did, while the margin counts only the atom
  `v`. With `x` moved from 1 to 0 and `a` holding 9 and 0 the carried form
  was false. `Lin.rename` now replaces an atom only where it is the value
  itself, as STATE-4 and DER-1 speak of the values a form has.
- **A const's place that holds another value than the const folds to**
  (`FoldedConst`). `N * y <= x` with `N` folding to 8 gives the form
  `8 * y - x <= 0`, and a frame reads `N` from the store. Both join
  statements now take `ConstantsInStore`, and the laws `theory_sound` and
  `sup_holds` speak only of frames with `ConstantsRead`: that premise, and
  that no root or bound variable has a const's name, which a frame of a
  well-formed state meets. The section shows both laws failing in the bare
  frame, and, with a theory step that folds no const, the join's own form
  still false.
- **A bound the statement did not speak of** (`UnclaimedBound`). A fact of
  an input the basis leaves out could have the name of a bound. The prefix
  `joinFormed` keeps for the join's nodes now covers facts and carried forms.
- **A measure of another type** (`WideMeasure`), **a whole read of a range
  formal's root** (`WholeReadOfRange`) and **an alias that is a node of the
  fork** (`ForkAlias`). Each let an input name a value whose type or content
  the joined value does not have. `joinFormed` refuses each. No transfer
  makes one: `measureRead` gives each measure the type `u64`, `readInto`
  reads such a root only at an element, and a well-formed state has no alias
  among its nodes.

The architect decided that these conditions belong to `joinFormed`, which
#899 shares, and not to `State.WellFormed`, so the pieces of
`TransfersExtend` have no new clause to keep. Item 896 found the alias as
well, and its instance (`ForkAliasUnread`) shows a join that is not well
formed; `ForkAlias` shows a bound that is false.

The first form of `SubscriptForm` and of `FoldedConst` asserted the fault,
and held on the model before the corrections ([run 51041330788](https://github.com/Ming-Research/Whitefoot/actions/runs/51041330788)
on `03301469e`).

`joinBoundsHold_of : TransfersExtend → JoinBoundsHold` reads a joined value
back to the value of its place in the input taken (`Bounds/Fold.lean`,
`Bounds/Join.lean`), so that every form over joined values is read in that
input's frame, where the supremum `theorySup` gives is a bound
(`Bounds/Forms.lean`).

Since item 1754 that proof is of `joinWhole`, `wholeBoundsHold_of`, and
`StateProof/JoinParts.lean` proves the last stage and both statements of the
whole join, `joinBoundsHold_of` and `joinKeepsCovered_of`. A bound under a
variant is true only where the value holds the variant, so `JoinBoundsHold`
takes that the fact's route is selected, as `JoinBoundsAtArrivals` does, and
`State.WellFormed` admits a route on a fact of the join's source.

`JoinBoundsAtArrivals` says what this gives of whole executions: at each
ready strand of an execution the symbolic code describes, every bound of a
join whose condition holds is true and every carried form is true. It is proved from
`StepStaysCovered`, as `DescribedRunsCovered` is, and takes the same
premises. Three of them are not supplied where it is used: `StepStaysCovered`,
which is false as stated ([2415.md](LEAN-L8/2415.md)); `DerivesSound`, which speaks of every frame the
state describes, one whose stores hold another value for a const among them,
so that a derivation that folds consts does not meet it (`FoldedConst`
derives `falsum` in a state that covers such an arrival); and the constants
conjunct of `EntryArrival` ("The constant premises").

The monitor decides carried forms too. `checkCarried` decides each carried
form of the state at each arrival and reports a false one as `the carried
form`, apart from the facts. `CarriedChecked` gives it a state whose facts
are all true and whose one carried form is false. `joinProbe` in `Runs.lean`
runs a loop with three joins in each iteration, on values on both sides of
its comparison, and fails if no join fact or no carried form was decided.

Over the fragment's cases the monitor decides 6 carried forms, all true
([run 51063915599](https://github.com/Ming-Research/Whitefoot/actions/runs/51063915599)
on the trial `efd256017`). On the trial `39efd8d29`, where a fact with a
condition gives a state form again, it reports `the carried form
J[2, 0, 4].0 carries 4 is not true` at the second join of `joinProbe` and at
later points
([run 51067267723](https://github.com/Ming-Research/Whitefoot/actions/runs/51067267723)).
The trial leaves out the bounds' proof and `StateCounterexamples.lean`, whose
guards stop its build. The unchanged model passed the whole `proof` check
([run 51067268844](https://github.com/Ming-Research/Whitefoot/actions/runs/51067268844)
on `4635239c0`).

### What another source's step must leave (item 1649)

**The fault.** `UntouchedKeepsCovered` did not hold as item 1211 stated it.
`coverPlaces` took a formal referent's captured places from the entry store
at the place the arrival gives the reference parameter. The cover takes them
from the content the state gives the capture (`formalAgreement`). The two are
one while the parameter's root is in the state. Once that root has left
scope the statement's premises place it nowhere, and the referent's root
stays. `OtherStrandWrites` (h) gives such an arrival no place for `p`: the
state is well formed and covers it, another strand's write to the referent
ends the cover, and `untouchedB` found nothing touched (run 51063563340 on
`666d49ae3` fails at that guard alone). A run of `SymRun` keeps the
parameter's place, so none is known to reach the instance. It is a fault of
the statement, and nothing proved rests on it.

**The fix.** `coverPlaces` takes the capture's content under the valuation,
as `formalAgreement` does. A premise that the two agree would instead have to
be kept along every run by each user of the statement.

**Two comparisons dropped.** `untouchedB` also compared the referents of the
reference values that clauses name and the validity of every value. Item 1211
had left open whether a clause reads the store through a value. It does not:
`State.WellFormed` asks that each fact and carried form is stable, a stable
term selects no referent, and `factsHold_of_agreement` and
`carriedHold_of_agreement` carry such clauses across any history and any
store that keeps the named constants. An assembly that proves
`ArrivalsDescribedIn` therefore owes neither comparison.

**Affected blocks.** Only the final composition and the assemblies that
prove `ArrivalsDescribedIn` read `Untouched`. The statements of the other pieces are
unchanged.

### The places a loop's header takes as changed (item 1771)

STATE-3 says which places a step changes: those it writes or, for a call of
an operation table row, those of them whose value the row's cells do not give
as before. STATE-5's header version keeps every place no iteration changes.
`StateSetting.rowChanges` gives a call's changed places and `callChanges`
substitutes them. `headerOf` lists them for the header, and `HeaderInfo.writes`
names each as a `ChangedPlace`: a path, or the word that stores a measure of the
window there. For a growth that is the capacity of the window in the cell, and
for a ring's two front rows the length, the head and every element.
The overlay takes the word from the header's own value, and a window whose
own value has more slots gets vacant ones behind its own, a number no read
observes. Every slot keeps the entering content's value.

`StateProof/Header/Windows.lean` proves the list against part L5's rows: the
window or cell each of the four rows stores is the one before it with the
listed places taken from the new one (`grow_changes`, `growPaged_changes`,
`placeFront_changes`, `takeFront_changes`). `Fixtures/HeaderChanges.lean` has
a header over a growing cell. Its version has the entering length and
elements whatever the header's own value is, and its capacity is the own
value's. With the whole cell listed instead, it has neither. An
iteration that changes an element fails the comparison of `UnwrittenKept`.

The list is coarser than STATE-3's sentence in one way. `insert_at`,
`remove_at` and `split_off` keep the elements below their index, and
`changedPlaces` lists every filled slot their rows write. A header's
subscripts stand for any offset, so no header can keep those elements. A call
in straight-line code keeps them, as the next section says.

### Changed places that name a part of a window (item 1903)

`place_back` writes the next vacant slot and the length. Two faults of the
model refused a call of it. `RowRegion.changed` had no place for a selection
of slots other than every filled one, so in a loop the header listed the whole
root. `writesRecorded` and the source's edges took the same selections for
entries whose place is unknown, so even a single call had no usable
continuation. The overlay had a third fault: where one of the two contents
lacked a part above a changed place, it took the whole value from the header's
own, although STATE-5 lets a header version differ only at the changed places.

Each selection now has a changed place. A header's subscripts stand for any
offset, so a selection of slots gives every element, and a measure's word is a
place of its own [WIN-2]. A reference to a run, or one formed below another
reference, resolves to the place it names (`ReferentPlace.changed`). Only an
entry that goes on below a measure has none, since a measure has no parts.
The overlay lists the parts of the entering content a changed place names
(`ChangedPlace.partsIn`) and takes each from the own value where that value has
the part above it. It takes nothing else, so a version with no entering
content has none, unless the loop changes the whole root.

Restricting the header's own values and leaving the overlay would also have
excluded the third fault. Every theorem over valuations would then carry the
restriction, and the definition would still differ from STATE-5.

`HeaderVersionReads` states this for every valuation, with the listed parts
tied to the changed places by a predicate of their own
(`ChangedPlace.Names`), and `ChangedPlaceCoversRow` that a changed place covers
every part its entry selects. `ChangedPlaceCoversTail` says the same of a write
below a known prefix, for every path between the two.
`StateProof/Header/Places.lean` proves all three.
`Fixtures/PartialWrites.lean` runs `tests/programs/heap_run.wf`, the contents
one side lacks, every storage row and loops that write through runs. On the
definitions before this change it fails in each of these parts
([run 51476609588](https://github.com/Ming-Research/Whitefoot/actions/runs/51476609588)).
Two instances changed with the overlay: the steps of `VacatedSlot` fail
`UnwrittenKept` already where each is compared with the content just before,
and the header of `StoredReference` covered its arrival under every valuation.
Since #2161 a reference is a content of reference types alone, and the state on
entering that loop does not cover the arrival either.

**The header version's definition in L9 (item 1939).** Both theorems speak of
paths of parts in the stored content, not of the reads a source program writes. A
window's subscript finds its slot through words of its descriptor, so a header
that changes only one of those words keeps every slot, but `w[i]` may then name
another slot or none. L9 defines the version over source reads, by the shapes of
the reads that keep their value
([LEAN-L9/1205.md](LEAN-L9/1205.md)). Its proof walks both contents and takes the
parts from the overlay itself: `ChangedPlace.Names` gives a part's position alone,
and two variants' fields may share one.

The walk needs three laws of L3 that say which words a lookup reads and where they
lie: `lookup_reads`, `slots_beside` and `part_slots`. The
section `Windows` of `Fixtures/HeaderFactsTesting.lean` evaluates `lookup_reads`
and `slots_beside` on ordinary values of a plain window, a ring and a paged window,
and shows a wrong `lookupReads` failing.

The overlay lengthened the slot sequence of each value a changed measure's place
names, whether or not the value stores that measure. Below an unknown tail such a
place names values of every type, so a struct's part at the position of a
window's slots could be lengthened too. `ChangedPlace.roomsFrom` now lists only
values that have elements and store the measure. A type may store a measure and
have no elements, as `KeySet` does [TYPE-12]. The section `NoElements` of the same
fixture changes one of the two words of such a type and derives the other.

### What a table row's call and an exchange give (item 1790)

STATE-3 gives a place a step writes the written value, or what the row's
Result value and Result facts cells give there, and a value of its own only
where neither gives one.

**A call of a table row.** `callValued` makes the row's writes as for any
call (`callWritten`), and then gives each window the call is passed what the
row gives there (`Ver.stored`). The call's result is what the row gives too
(`SVal.handed`, chosen by `callResult`). Both evaluate one function,
`StateSetting.rowStored`, at the operands as the state before the call has
them. L5's `WindowRow.eval` is that function, and it gives a window's head too:
after `place_front` and `take_front` the head is the one their Result value
cells state, not only within the range of their Result facts. Where it gives
nothing, the written places and the result keep values of their own. A call of a function
of the source has no `rowOp` and takes `callWritten` alone.

The model takes the row's own function rather than a list of kept places for
each function. A list would repeat the table, and it would still need a second
mechanism for a placed argument, a returned element and the elements that
`append` and `split_off` move to another window.

**An exchange.** `exprActs` gives `swap(first: &p, second: &q)` the acts of
OP-11 (`exchangeActs`): both places' offsets, a read of each place, and a
write of each value to the other place. The reads and writes are those of a
place in an expression and of a `set` target. A loop's header lists the two
places as it lists `set` targets (`writesIn`). The exchange is not a call in
the model, because a call's comparison of its arguments (`callCompared`)
refuses two writes that may reach one place, and OP-11 admits an exchange of
a place with itself.

An exchange's read of a place is not formed where the place is reached
through a reference whose root the code does not know and no whole entry of
the function's row covers it, since `Act.readThrough` reads only what the
version gives. Every other read of such a place has the same limit.

`Fixtures/CallValues.lean` compares the windows and the result after each
storage row with contents written by hand, for several values of what is
unknown. It also checks that a function of the source with the row of `grow`
leaves its window unknown, and that an exchange crosses the two values.
`Fixtures/CallPremises.lean` has the premises of the two forms, with an
exchange of two elements, and of one element with itself, in a function whose
row writes only the filled slots.

### The header's corrections before its parts (item 1685)

Before the header's proof was split into parts, each shared definition it
rests on was checked against instances. Eight faults were found, each in a
definition of the model and none in a rule of the specification. Each has a
section in `Fixtures/StateCounterexamples.lean` that asserts the corrected
result beside the nearest instance that is formed or covered.

- **A stored reference and a write below it** (`StoredReference`). A root of
  a struct type could hold a reference, `typedHeld` holding of a reference at
  a type with neither a range nor variants until #2161, and the loop may write
  one of its fields. A header version was an overlay of owned contents or no content
  at all, so no valuation gave it the reference. `nodeContent` now gives the
  entering content where that content or the header's own value is no owned
  one, unless the loop changes the whole root. This is the fault that item 901 had read from the definitions and not
  run. It needs no reference type with a field.
- **An overlaid sequence's tag** (`OverlaidTag`). Below an index into a type
  whose slots are its own parts, the overlay took the parts, and so their
  number, from the later content and the tag from the earlier one. A layout
  query may read both, so two contents with equal observations gave an
  overlay that agreed with neither. A place that ends at a subscript now takes
  the whole sequence from the later content, its tag included.
- **A join named and not recorded** (`UnrecordedChoice`). `TookKept` kept
  the inputs of the joins in `State.joins`, while a fact's condition may
  name a join the state does not record. It now ranges over
  `State.namesJoin`.
- **A counted loop's endpoints** (`EndpointTypes`). `HeaderInfo.formedIn`
  asked only that they are names in scope. It now asks that their roots have
  one integer type, and that the binder's next value has it in each
  next-header input.
- **A binder's root with a version left at entry** (`ReusedBinderRoot`). A
  root that left scope keeps its version at entry a node, with which the
  binder's new root was compared. `HeaderInfo.formedIn` now refuses a binder
  whose root is not in the entering state while that version is, as
  `State.placementFresh` does for a declaration.
- **The elements of two groups** (`UncountedGroup`). The observation of a
  group of elements does not give their number, so in one list of all of a
  formal's observations an element of one group could stand for one of the
  next, and equal lists did not give equal observations of the overlay. This
  item first had a group's first part carry the number. Item 1681 then
  compared each region's observations with their own (`observedEach`), which
  removes the fault without the number: a region has at most one group, whose
  marks stand at its own path, so its list divides one way (read, not run).
  The number is therefore gone again, and the section shows both comparisons.
- **A summary of a formal's referent** (`FormalSummary`). A range formal's
  referent is compared with its version as the sequence the capture selects,
  and a summary gives that version a reference. `HeaderInfo.formedIn` now
  asks that a summarized root is no formal's referent. The question was
  open whether the state could be formed at all: it can, where a sequence
  type has a referent, which no law of `StateLaws` excludes.
- **A formal's parameters** (`LeftParameter`, `EntryPosition`).
  `UnwrittenKept` and the header's overlay read a formal's capture, and the
  arguments its observations take positions from, at the parameters' places
  in the entry store, which only a parameter's root ties to the state. Once
  the root of `p` has left, an arrival may place `p` elsewhere, and the
  comparison of two iterations reads another reference's target. A
  next-header input without a parameter's version at entry, or with another
  type for it, observes the referent at other positions than the header.
  `HeaderInfo.formedIn` now asks that the entering state has each such
  parameter's root, no formal's referent, and that each next-header input has
  its version at entry exactly where the entering state does, at one type.
  Reading the definitions found no edge of a source that ends a parameter:
  its root is in scope at every position of the body (`rootsBefore`).
  "What another source's step must leave" corrects the same reading in
  `coverPlaces`.

[Run 51068823446](https://github.com/Ming-Research/Whitefoot/actions/runs/51068823446)
on `d81432b73` showed `StoredReference` and `OverlaidTag` against the earlier
definitions, and
[run 51071413164](https://github.com/Ming-Research/Whitefoot/actions/runs/51071413164)
on `6301ed616` `UnrecordedChoice` and `EndpointTypes`. With the guards of the first seven corrections and the
earlier definitions, the build failed in those sections
([run 51075287291](https://github.com/Ming-Research/Whitefoot/actions/runs/51075287291)
on `b81350c77`), and with the group's number alone missing it failed at that
guard alone
([run 51075288236](https://github.com/Ming-Research/Whitefoot/actions/runs/51075288236)
on `622cc8b07`). With the seven corrections it passed, the recorded totals of
the runs unchanged
([run 51075295137](https://github.com/Ming-Research/Whitefoot/actions/runs/51075295137)
on `bd55915a6`). The parameters' guards on the seven earlier corrections
alone failed at the three refusals and nowhere else
([run 51083179207](https://github.com/Ming-Research/Whitefoot/actions/runs/51083179207)
on `53c555734`), and with all eight, the five statements and their
composition the check passed, the recorded totals again unchanged
([run 51083184644](https://github.com/Ming-Research/Whitefoot/actions/runs/51083184644)
on `1e3f443b6`).

Those eight included the group's number, withdrawn since. The merge of main
that withdrew it also changed one witness of `EntryPosition`, `hidden`: a
capture must now refer to its referent's type, so the second formal claims a
root of the type its own capture refers to. Without the test that a
parameter's root is no formal's referent, that guard fails and no other in
the fixture
([run 51102001855](https://github.com/Ming-Research/Whitefoot/actions/runs/51102001855)
on `75af0339d`). The merged state passes, the recorded totals unchanged
([run 51099879002](https://github.com/Ming-Research/Whitefoot/actions/runs/51099879002)
on `3555234bc`).

## What item 510 merged and what it hands on

On 12-15 the owner narrowed item 510 to merging what the reviews accepted
and CI reproduced: the corrections above with their counterexample
sections, which stay as tests, the lemmas of `StateProof/Basics.lean`, the
five interface statements, the two proved statements and this record. Three
of the second review's corrections stay although the fifth review found a
gap left in each: `68359475b` (a summary that rebinds a reference),
`69cd17f48` (an extent measured independently) and `d95dfea41` (the
validity of a parent range). Each fixed a fault CI showed: on `eed320214`
([run 49019068609](https://github.com/Ming-Research/Whitefoot/actions/runs/49019068609/job/150776092647))
`ReboundSummary` failed 8 assertions, `IndependentExtent` 2 and
`ParentValidity` 3, and all of them passed on `3bf62ffe0`
([run 49020352426](https://github.com/Ming-Research/Whitefoot/actions/runs/49020352426/job/150780247555)).
Taking them out would bring those faults back with their failing guards.

### Three findings reproduced and corrected in item 1212

The fifth review of item 510 left three static counterexamples. All three
reproduced in `Fixtures/StateCounterexamples.lean`. The proof jobs below
built the actual L8 transfers. Each count includes all failing `#guard`
expressions in that build.

| Revision and proof job | Result | What the new guards isolate |
| --- | --- | --- |
| [`f4e3ff74e`](https://github.com/Ming-Research/Whitefoot/actions/runs/49723434670/job/153172234947) | 7 failures | `ConsecutiveVisits` (3), `ReusedExtent` (2) and `TemporaryCapture` (2) |
| [`10aa32839`](https://github.com/Ming-Research/Whitefoot/actions/runs/49724302063/job/153175061513) | 10 failures | `ReboundOffset` computes a new subscript in the body with just one entering shape |
| [`66e1da027`](https://github.com/Ming-Research/Whitefoot/actions/runs/49725250965/job/153178109000) | 14 failures | `ReplacedBacking` needs the new array even with the subscript fixed |
| [`74d79522c`](https://github.com/Ming-Research/Whitefoot/actions/runs/49726260525/job/153181416822) | 22 failures | Distinct roots, reserved and nested reads, a missing base and a permutation through a parent alias |
| [`ec0ac00b4`](https://github.com/Ming-Research/Whitefoot/actions/runs/49728913115/job/153190065262) | 1 failure | After the first corrections, `mappedEntry` still made a mistyped read of a formal's entry version |
| [`6ac8f85b2`](https://github.com/Ming-Research/Whitefoot/actions/runs/49730269421/job/153194470730) | Proof job passed | All three findings and their controls, including the entry read, actual call effects and both stores of the call |
| [`749209c38`](https://github.com/Ming-Research/Whitefoot/actions/runs/49737609409/job/153218382260) | 12 failures | Review cases `SameAddress` (4), `RangeChoice` (5) and `ExpiredHolder` (3) |
| [`94b3b4ca6`](https://github.com/Ming-Research/Whitefoot/actions/runs/49740215318/job/153226861138) | Proof job passed | The incoming edge distinguishes coincident roots, a range can switch roots, and a stale binding survives without granting access |
| [`dbba26c75`](https://github.com/Ming-Research/Whitefoot/actions/runs/49746552864/job/153247493642) | 10 failures | `ReboundRange` (3), `TerminalIndex` (2), `CapturedPage` (2) and `JoinedHolders` (3). `LocalAfterHeader` separately demonstrates why the unrestricted read premise fails. |
| [`0488cbca0`](https://github.com/Ming-Research/Whitefoot/actions/runs/49766080795/job/153312751652) | Proof job passed | The range and join guards pass. The local invariant example composes the revised statement with the arriving witness. |
| [`2297d2b96`](https://github.com/Ming-Research/Whitefoot/actions/runs/49782023114/job/153367418516) | 5 failures | With the parent path correction reverted, `SlicePositions` loses distinct endpoint pairs, including through another header, and accepts an unresolved parent. |
| [`387a0dbf0`](https://github.com/Ming-Research/Whitefoot/actions/runs/49782024905/job/153367424741) | Proof job passed | The same fixture with `f50f34bd9` distinguishes the paths and shares the pair at the same position. |
| [`6ff2b58c6`](https://github.com/Ming-Research/Whitefoot/actions/runs/49785334192/job/153378788971) | 7 failures | Reverting the read and node typing changes on the common array layout reproduced both false equations and five other `ReusedExtent` failures. |
| [`04fa73f31`](https://github.com/Ming-Research/Whitefoot/actions/runs/49785336419/job/153378798514) | Proof job passed | Both types accept the array contents and measure different lengths. Only a read at the selected type can be reused. |
| [`2ab3de09f`](https://github.com/Ming-Research/Whitefoot/actions/runs/49788875607/job/153391028378) | 3 failures | `SelfSlice` exhausts the entering paths on the first or third cut. The fourth cut also fails. `InnerInvariant` separately checks the premise for an outer choice. |
| [`b93794d8b`](https://github.com/Ming-Research/Whitefoot/actions/runs/49793066497/job/153405371032) | 7 failures | Retaining the cover inputs but removing the match in `withSummaries` also loses the covered position, the nonempty capture and its read and write. |
| [`075b07204`](https://github.com/Ming-Research/Whitefoot/actions/runs/49793063691/job/153405362989) | Proof job passed | The same inputs select the covered position across back edges. The nested invariant examples use the incoming witness. |
| [`94344a081`](https://github.com/Ming-Research/Whitefoot/actions/runs/49796467706/job/153417138811) | 7 failures | Removing the cover match also fails the strengthened check for four distinct live choices followed by a stable choice. |
| [`311ce5552`](https://github.com/Ming-Research/Whitefoot/actions/runs/49796470687/job/153417142699) | Proof job passed | Each of the four positions has exactly one choice. Further descent retains the fourth. |
| [`f6f9eb8bd`](https://github.com/Ming-Research/Whitefoot/actions/runs/49800953698/job/153432685620) | 2 failures | In `GuardedSlice`, the other arm's static position hides a cover on arm 0 and its cover competes with the live one on arm 1. |
| [`a60b96e4d`](https://github.com/Ming-Research/Whitefoot/actions/runs/49803996303/job/153443182848) | 4 failures | The joined parent adds failures for the number of enabled positions and the position selected on the back edge. |
| [`6f3d22063`](https://github.com/Ming-Research/Whitefoot/actions/runs/49803991259/job/153443164592) | Proof job passed | Both arms select their own cover, including when only the parent carries the condition. |
| [`f6a2a3e20`](https://github.com/Ming-Research/Whitefoot/actions/runs/49809267233/job/153461657133) | 3 failures | `SharedParents` finds 2, 4 and 8 copies of one path at three successive joins. Formation and the final pair of endpoint names already pass. |
| [`811786943`](https://github.com/Ming-Research/Whitefoot/actions/runs/49812899718/job/153474395812) | Proof job passed | Each join now has one table entry. The three path checks each find one sequence, of two, three and four range steps respectively. |
| [`cebe0f6b3`](https://github.com/Ming-Research/Whitefoot/actions/runs/49828186672/job/153528751151) | 4 failures | In `NestedSlices`, the deepest path fails agreement on the first back edge. All three paths fail to keep their own cover across two back edges. |
| [`b7d6ccea2`](https://github.com/Ming-Research/Whitefoot/actions/runs/49832816392/job/153545119506) | 6 guard failures before the build timed out (exit 124) | The same four guards failed. Two more check the number of enabled choices and rejection of inner inputs from another outer path with identical slots. |
| [`3ad867c94`](https://github.com/Ming-Research/Whitefoot/actions/runs/49832814842/job/153545112242) | Proof job passed | With the same fixture, all three paths keep their own cover across both back edges. Only the chosen position and its cover are enabled, and the substituted inputs fail agreement. |

**Ordinary references** (item 510 conditions 12, 49 and 64). With no
join, the same entering operands and the same placements, the old
summary selected `xs[0]` even after the body unconditionally rebound
`r` to `xs[1]`. Reading the first enabled path also disagreed with
updating every enabled path. In `38a4d9f8b`, `headerBases` first overlays
the written roots. `HeaderInfo.targets` uses the resulting version of each
ordinary backing root. Replacing `[3]` with `[3,7]` thus makes slot 1
available while the old version and its capture still describe `[3]`.

`indexPath` gives each ordinary index one opaque input at its position
in the path, keyed by loop, holder, root and steps down to that index
(endpoint zero in `StepR.atHeader`). Alternative order and the spelling
of an earlier index do not enter the key. `HeaderInfo.atArrival` supplies
the current ordinary or projected contents, fresh offsets and the actual
binding.

**Which target reaches the header.** Two read-only parameters can have
the same address (EFF-5) and distinct roots (STATE-6). In `SameAddress`
the incoming binding changes from `p^` to `q^` without moving. So
`withSummaries` reads `targetsOf` on the entering state or the actual back
edge, before the header's own inputs change, and takes the root of the one
selected target. A holder has one location for each root [REF-1], so
`choiceName` names the header, the holder and the root. The choice of that
root holds the reference the incoming state gives the holder. All other
choices are cleared, a choice of the preceding visit included.

**Two forms of a target at a header.** `HeaderLoc` is what a header says of
one root: a static shape, or a known prefix with every place at or below it
(`cover`). Where the shape alone gives the place, the target is the path with
the header's opaque subscripts. Everywhere else, for a cover, a run or a
place below an element of a run, the target's capture is `Capture.saved`: its
path is the known storage prefix, and the place or the run is that of the
reference the choice holds. A part of a saved reference is an
`element` capture below it, and a slice of a saved run an `interval` with it
as the parent. The state so has no names for the endpoints, page index or
parent of a rebound run. `ReboundRange`, `TerminalIndex`, `SelfSlice`,
`GuardedSlice`, `NestedSlices` and `SharedParents`, whose findings above were
about such names, now check the shapes and prefixes that the header settles
and that the saved run is the holder's.

`summaryAgreement` compares the published binding with the store. For a live
binding it checks that exactly one choice is enabled, that the choice holds
the holder's content, the types of the indices, and `targetAt`: a plain path
selects that same place, and a saved reference lies at or below the known
path, a run with its slots in order and named once. The choice comes from
the incoming state's own content and not from the store, so a rebinding
formed wrongly on the edge into the header is not compared with itself.
`RangeChoice` switches from `xs` to `ys`, reads 7 then 8 and writes 9 only to
the selected root.

**Why this agrees with REF-1.** REF-1 gives a rebound index, page index or
range endpoint one opaque identity for each loop, holder, root, endpoint and
sequence of step kinds: an unknown value, fixed within an iteration. The
saved reference is one input for each header, holder and root, also unknown
and fixed within an iteration, and it fixes the value of every such endpoint.
Two uses of the holder in one iteration share it, as they share the
endpoints. A binding rebound to a new reference no longer reads it, and an
alias formed before keeps it. Equal inputs say no more than equal endpoints
do: the state holds no fact about an endpoint of a rebound run, neither
before nor now, and the run's length stays a value of its own at the header.
What a program can ask of the endpoints themselves is OWN-7's comparison of
two places, which part L4 judges with its own identities (`StepR.atHeader`),
unchanged. No program is known that the two representations judge
differently.

**A page keeps its extent.** In `CapturedPage`, `place_back` fills the
second slot of a page. Selecting the page anew yields two elements.
The reference still covers just the first (REF-4, OP-10). The old
check rejected that capture and accepted the enlarged one. The
header's choice now holds the run the reference captured, and `targetAt`
checks its base and that its slots are in order and named once. The length
stays 1 and the projection contains only 3.

**Reading after a join.** In `JoinedHolders` both holders have live
choices. Counting these choices lost the condition that `targetsOf`
adds for each arm. `SVal.guarded` now carries the targets. `activeChoice`
requires exactly one `RefTarget.selected`, testing the same branch and
choice as the conditional write. The two arms read 3 and 7 respectively.
Clearing the taken arm's choice leaves no read even though the other
choice remains live.

**A local invariant after a header.** In `LocalAfterHeader`, clearing
the choice leaves the stored binding and the frame's read of 3 intact.
The coverage check still passes, but there is no selected target. The
first Lean example derives a contradiction from unrestricted
`ReadsAvailable` given coverage and such an empty selection at the read.
This is a premise check, separate from the ten failing guards.
`SymRun.invariant` and `LocalInvariantHolds` now use the same predicate
`out` from `ActsTaken`. With no acts it is the preceding constraint,
here `FromHeader`. The second example uses `LocalInvariantHolds` as a
premise and constructs `FromInput` with that same witness. The general
proof of the statement belongs to piece 11.

**An invariant inside another loop.** In `InnerInvariant`, the inner
loop has no writes or summaries. Its own `SummaryHolds` is true even
when the outer choice is erased. Coverage and the frame read of 3
still succeed. The first example derives a contradiction from the old
read premise given coverage and the missing selection. In `3655fe2d7`,
`SymRun.headerEnter`, `SymRun.headerNext` and
`HeaderCoversEveryIteration` use `FromHeader` on the same incoming
state and the edge's `out`. Its `KeepsInputs` retains the outer choice
and `SummaryFrom` gives the current selection. The other examples
exclude a lost input node and compose the header conclusion with the
same predecessor. `ReadsHeld` still applies to every covering valuation.

**Expired bindings.** In `ExpiredHolder` the body shortens the array
after capturing slot 1. When `refValid` is false, `SVal.summary` still
holds the stored reference and `summaryAgreement` requires an empty
selection. No current walk of the old path is needed. Even if the slot
still exists, `SVal.guarded` withholds the dereference and `Ver.cond`
keeps the old root. A fresh formation and binding restore access.
`RefTarget.selected` also controls projected paths, `throughPlace` and
call effects. `SNode.reads` includes the dependencies that
`choiceHolds_congr` and `activeChoice_congr` use in `nodeContent_congr`.

L4's `HeaderSummaryCovers` gives membership only for holders with
`invalid = none`. The captured-symbol premise supplies offsets as in
`headerVal`, `HeaderAgree` and `selStep_atHeader` in
`OwnProofs/Joins.lean`. Assembly still owes the connection between
static validity and the history at use, the incoming symbolic target and
its allowed description, and the physical selection for each live binding.
For a page this includes tracing the saved extent to formation and
showing that the intervening operations preserve its slots.
Use that evidence to establish `SummaryInputs` at every arrival.
`SummaryFrom` keeps the incoming choice and range operands when extending
that witness. The guards give concrete instances. The general translation
remains open.

**Extent** (conditions 12, 26 and 37). In `ReusedExtent` the same
contents give length 2 as an array and 1 under a second type that
reads the first element as its length word. With the common array layout
these words are at `[Layout.len]` and `[Layout.slots, 0]`.
Reusing the older read or the operand of a whole version let formation
publish `1 = 2`. In `ddf29753d`
`readVer` derives the type of the canonical path before either reuse,
`nodeKinds` checks old reads including reserved keys and whole versions,
and whole writes check their operands. `b585bb08f` also checks the
version's selected type before `mapLeg` makes a snapshot read. A mismatch
uses an independent observation. Compatible reads keep their identity.
The extent argument needs `same_ty` and `measures` at the selected type. The L3
setting must supply `same_ty_refl` when the transfer installs a fresh read.

**Temporary parent** (conditions 27, 49, 52 and 64). The trace could end
the capture of `xs[0]`, then bind the same root to `xs[1]`. Root validity
still allowed slicing the former capture. `ddf29753d` checks the base
and the ordered list against the canonical memo before slicing. In
`6ac8f85b2` the L8 adapter gets both from `lastBind` on the same history
and root as `refValidWith`. An absent binding or absent range base fails.
A stored parent still requires its own live binding and matching content.
The machine events are unchanged.

These guards decide concrete computations. The pieces below still owe
their general statements and the assembled setting must supply its laws.

### Several strands and the host's steps (item 1211)

**What failed.** Every edge of a `SymRun` was one activation's own
transfer, and each pinned the whole store: a write or a declaration by
`Store.put`, a value or edge act by `a' = a`, a call's return outside the
call's write places, an atomic statement's entry outside the object's
store root. Between two arrivals of one strand, other strands step. In
the first case the parent writes its own binding and the object's state
before the started context arrives at its block (item 1175's measurement
1, run 49478620127, `FIRST-CASE-PROOF.md`). So no run reached that
arrival unless the symbolic code gave the other strand's places roots of
its own and invented their writes. `Describes` also took its arrivals as a
free argument, so `fun _ => []` made it hold of every code, and
`Execution` chained strand steps (`stepBy`) only. An execution with one
production of a host outcome was no execution, and nothing was stated of
any machine after it (O4721).

**What the model says now.**

- `Execution` chains the steps of every source (`stepAt`): a strand's, the
  host's production of an outcome, and its termination.
- `SymRun` gains one step, `others`. A step of another source keeps the run
  at its point, with the same inputs and the same entry, places and
  joins taken. It must leave untouched what the point's state reads
  (`Untouched`, decided by `untouchedB`):
  - an ordinary root's whole place;
  - the places of a formal referent's capture, as the state gives it;
  - every named constant.

  Item 1649 took the capture from the state and dropped two comparisons
  ("What another source's step must leave (item 1649)" above).
- Every other step of `SymRun`, `ActTaken`, `ActsTaken`, `CallReturned`
  and every header premise are unchanged. A transfer stays the step of one
  activation alone, so the statements of pieces 1 to 11 do not change, and
  each piece reasons about other strands nowhere.
- A run may pass through arrivals that no machine holds: the activation's
  own acts applied to the store before them. It reaches the machine's
  arrival by `others`. That is how a wait ends, and how a call with other
  strands' steps interleaved ends.
- A code that gives another strand's place a root of its own cannot take
  in that strand's write. The write changes a place the state reads, which
  `others` refuses.
- `Describes` now quantifies the strands `readyArrivals` reads, with
  `CoveredRuns`'s parameters, and has no free list.
- `UntouchedKeepsCovered` (proved by item 1649, `StateProof/Untouched.lean`)
  states `others`'s case of `StepStaysCovered`: the valuation that covered
  the arrival before the step covers it after, and the carried forms still
  hold.
- `DescribedRunsCovered` (proved) gives `ArrivalsCoveredIn` from
  `ArrivalsDescribedIn`, `StepStaysCovered` and its premises, execution by
  execution, and so `CoveredRuns` from `Describes`. `FirstCaseFactsOfDescribed`
  (proved) gives the first case's `FirstCaseFacts` by that route. The
  kernel's walk still proves `FirstCaseFacts` on its own.

**The host's steps.** With the new `Execution`, the proofs over it were
redone through one lemma, `stepAt_strand_of`: where the host produces no
outcome, a step that leaves the execution running is a strand's. The
statements over it are `ArrivalReady`, `ReadySinceArrival`, the facts
closure, the second case's walk, the second case's prefixes and the
division variants. Their statements are unchanged and they stay proved.
In `ReadySinceArrival` a production leaves the strand it produces for
waiting at its host call (`produce_mode`), and a termination leaves no
strand ready (`terminate_ended`). `Fixtures/HostSteps.lean` holds an
execution in which a started context's waiting call is produced while the
root context runs, after which the root context is ready and steps, and
one the host terminates, after which no strand is ready and no source
steps.

Under the old `Execution` its two execution theorems fail to build (run
50795255977 on `c28eb2587`). The production writes only the places its
call names. For the strand it produces for, that is its own call's
return. For any other strand it is a step of `others`.

Checking the coverage of real frames after a host's production waits for a
program with a symbolic code that makes a waiting host call. The model has
none yet.

**What an assembly owes.** An assembly that proves `ArrivalsDescribedIn`
of a program's executions owes two things. The first is `OthersAndAtomic` (#2021, proved), which
also says it of a strand waiting at a guard, and the second is part of
`EntriesAndReturns` (see [Body return](LEAN-L8/BodyReturn.md)):

- the interference: that every other source's step leaves the state's read
  places untouched. Its sources are part L12's `StartedStrandIsolated`,
  `AtomicExclusive`, `ReferencesStayInContext` and `FrameWrites`;
- for a call that other strands interleave with, the callee's
  postconditions carried to the constructed return store, by the locality
  of what relations read.

The entry of an atomic statement's block adds the invariants of the object's
type as facts (`ActTaken`). `ObjectStatesKept` (#2011, open) gives them:
`Reader.ObjectStatesHold` says that the state of each object no strand holds
satisfies them, and the induction of `piecesDescribe` carries it from the
object's creation and from each edge that leaves a block on it, where
acceptance derived them (`typeInvariantRejections`). Of an object the
execution starts with, it carries it from the start. There the trusted base
gives it for the type chapter 7 gives the object (`StatesMeet`), and that the
state is a value of that type (`GuardedStatesTyped`, #2011), both read through
the reader's map between the two views' types (`Reader.ownType`). That this is
the type an atomic statement on the object reads takes the map to be right,
which `DescribePremises.types` and `.bindings` say
(`proof/Whitefoot/OwnTypes.lean`). `Fixtures/SafetyControls.lean` shows that
`TypesMatch` refuses a map that gives a type with an invariant and one without
the same type, and a map that gives an object's state none.

**Runs.**

- `Fixtures/StateCounterexamples.lean`, section `OtherStrandWrites`, has
  eight cases:
  - (a) another strand writes its own binding and adds its events: the
    state is untouched and still covers the arrival;
  - (b) a write to a root's place: touched, and `checkCovers` reports it;
  - (c) a write to a captured place: touched;
  - (d) the state also gives the other strand's binding a root of its
    own: touched, and that root's content is refused.

  With `coverPlaces` dropping ordinary roots, (b) and (d) fail to build
  (run 50796928841 on `52deeaa6c`). Four more cases, as item 1649 left them:
  - (e) a fact names a reference value, and another strand writes its
    target: untouched;
  - (f) a fact that reads through the value: its state is not well formed;
  - (g) only the history changes, and the value is no longer valid:
    untouched;
  - (h) the reference parameter's own root has left scope, and another
    strand writes the referent: touched.
- The state monitor of `lake exe runs` decides `others`'s condition at
  every step of both first-case schedules (`checkUntouched`). It decides it
  for every activation it holds a witness of that is on no frame of the
  stepping strand, ready or waiting at a guard or a join. The code that
  keeps the root context's state root after its atomic statement must fail
  it (`FirstCaseStates.noLeave`). The counts are printed with the monitor's
  report: in each schedule the condition is decided 15 times, 7 of them
  while the root context waits at its join, and holds each time (run
  50800850604). With the check made to pass always, the `noLeave` control
  reports no step and `lake exe runs` fails (the same run, on `02b7aca37`);
  with the check as merged it passes (run 50800855008).

**Members.** The machine gives each member of an overlap site an activation of
its own, run in order or overlapped. The language has no such layer: a member
is a statement of the activation that reached the site. So the entry of a member
that is a call launched outside any other member is read as that activation's
arrival at the statement, and its return as the point after the statement's
call, or as the release of the call's results where the statement has one
(`discardPhase`); the symbolic code has both already
(`PointReading`, `SPt.of`); the record of its arrivals is that activation's
(`recordKey`). The next such member goes on from what this one left. Its
entry runs the statement's own row (`SiteCode.member_row`). The steps that only
a site makes are `SiteStepsTaken`, proved in `DescribeProof/SiteReturns.lean`
(#2024). Of a loop whose back edge follows a site's last member, the proof
takes `HeaderPartsFollow` (#2128, open), which is of the symbolic code alone.
Any other member runs its own rows in its own activation, and how this part
reads it is #2117's.

Members run in order add one fact to what other sources leave alone: whose
activations a strand's frames read. A strand runs its own origin and that of
each member it began in order, no other strand runs one of them, and the
activation that reached a site waits below its members on the same stack
(`SiteFramesStand`, proved in `DescribeProof/SiteFrames.lean`, #2024).
`OthersAndAtomic` is one statement, for every execution in which no site's
permission is taken (#2021). Two statements, one of the executions that
reach no site and one of the others, were not kept: a machine keeps its
members, so the first says nothing of any machine after a site, and the second
would have proved it all again.

Each field of the pieces is read at the three points a site adds. "As the
statement" means that the point, the activation and the state read are those of
the plain statement, so the field asks what it asks of a program with no site.

| Field | The machine before the launch | A member's entry | A member's return |
| --- | --- | --- | --- |
| `RowsTake.calls`, `ExpressionsTake.calls` (`CallsTake`) | left out (`Control.evaluatesArguments`): the row ends in `.overlap` and evaluates no argument, so what the field asks of an executed call would be false | holds as the statement: the row is the statement's but for its resume point and the places of the results a statement releases, of which a member receives none (`SiteCode.member_row`) | says nothing: the point after a call is no point that makes one |
| `FormsTake.arrives` | as the statement: the strand arrived there by an ordinary step | the first member's is no arrival (`Reader.Launches`). A later one's last point is a member's return, which is left out: `SiteStepsTake.returns` says it | says nothing: the last point, the member's entry, makes a call |
| `FormsTake.ends` | says nothing: the row returns nothing, and the point makes a call | says nothing: the row calls | left out: its row returns, and ends no activation of the source |
| `FormsTake.stops` | says nothing: the row evaluates no operation, and a site that cannot begin stops for a reason `StuckOwners.lean` gives to the contexts | as the statement: the same operations are evaluated, in the activation that reached the site | says nothing: the row evaluates nothing |
| `ExpressionsTake.values`, `.places`, `.guards`; `WritesTake` | as the statement: they speak of a walk or a write from an arrival part of the way along the statement's edge, of the type its value's name gets (`TypedAfter`), and of the validity it leaves in the activation the statement belongs to (`ValidOn`), and not of the row | the same | they speak of the edge after the call, whose acts only leave scopes: of no expression and no write that has acts, and of a place's name as at the end of any statement, while the edge has it in use (`PlaceAt.InUse`) |
| `StepsTakeEdges.goes`, `.enters` | says nothing: the point makes a call | the same | says nothing: the strand goes on in another activation of the machine, and it waits at no guard |
| `ArrivalsReached` and `StepsTakeEdges.ends` | as `FormsTake.arrives` and `.ends`, whose parts they are | the same | left out, as those are |
| `EntersAndReturns.enters` | as the statement | says nothing: the activation has arrived before | the same |
| `EntersAndReturns.returns` | as the statement | says nothing: the first is no arrival, and a later one's last point makes no call | holds: the last point is the member's entry, and the arrival is the call's continuation, so the way passes no transfer (`Reader.StepWay.here`) |
| `InPlaceCallDescribed.returns` | concludes that the row that made the call evaluated its arguments, which is false of this row: the activation leaves by it for the member's entry, which is no arrival (`Reader.Launches`), so no arrival follows it at once | as the statement | says nothing: the point makes no call |
| `Reader.SlotsHold`, in each field that gives it | as the statement | the slots are those of the activation that reached the site, at the statement's point | says nothing but where the statement's edge leaves a slot for a later row, and an expression statement leaves none |
| `EntersAndReturns.ends` | says nothing: the row returns nothing | the same | says nothing: the point makes no call |
| `ReturnedReferencesValid` | says nothing: the row returns nothing | the same | left out: the return ends no function, and what a postcondition reads at the function's end can be without a value there |
| `Reader.StartedHold`, in each field that gives it | as the statement | as the statement: the starts and the points in their reach are those of the activation that reached the site, and a member starts no call whose result a binding takes (`siteMember`) | as at the point after the statement's call, which stands in the same statement |
| `ReadsThere.entry`, `.returns` | they name no frame, but activations and symbolic points | the same | the same |
| `ReadsThere.enters`, `.goesOn`, `.invariants`; `JoinsTake.enters`, `.goesOn` | as the statement: the way there passes what lies before it | the first is no arrival; between two members of a site lies no header and no invariant (`runLength`) | says nothing: the way ends at the continuation, which no transfer reaches |
| `JoinsTake.took` | as the statement | the first member's: no join is asked, since the activation stood at its statement already and that join's edge is on record. A later one's last point is a member's return, whose edge leads to this member's statement, so the join is asked of that statement (`joinPoint`, `member_record`) | no join is asked: the last point is the member's entry, a point of the same statement (`joinPoint`), or the release, which one edge alone goes to |
| `JoinsTake.apart` | names no machine | the same | the same |
| `SelectsReferences` | as the statement | the same: it speaks of a run that stands in the activation that reached the site | the same |
| `TypesReferents` | as the statement | the same: it speaks of the runs `SelectsReferences` speaks of | the same |
| `KeepsWays.enters` | as the statement: it speaks of the first arrival of an activation (`Reader.BeginsAt`) | the same: the activation that reached the site has begun before, so the member's entry adds no such arrival to it | the same |
| `KeepsWays.returns` | as the statement: it speaks of each call that ended by then (`Reader.CallEnded`) | the same, of the calls of the members before it too | holds of the member's call too: the point before it is the member's entry, and the point after it the call's continuation |
| `SiteStepsTake.launches` | says nothing: it speaks of the machine after | the first member's: the reading is the one before, the hidden slots hold what they did, and no call is started | says nothing |
| `SiteStepsTake.returns` | says nothing, but where another site ended just before | a later member's: reached from the point after the call before it | says nothing: the last point is an entry |

After the last member the arrival at the point the site goes on at has a
member's return as its last point: `FormsTake.arrives` leaves it out,
`SiteStepsTake.returns` says it, and the headers, invariants and joins on that
way are those of the last statement's edge, of which `ReadsThere` and
`JoinsTake` speak from the point after the call.

`Fixtures/OverlapStates.lean` checks each step of six programs run in order,
with statements that release their results and without, against the acts of the
symbolic code, and at every machine the row condition of `CallsTake` and
`SiteFrames`.

`siteRow` (`SourceSites.lean`) alone makes the control `.overlap`, over a
`SourceSite`, whose members are adjacent statements of one block or the
iterations of a counted loop ([LEAN-L12/2108.md](LEAN-L12/2108.md)); no row of
the construct table (`sourceRowWith`, `Rows.lean`) makes one. The symbolic code
has the states of a loop run in order. What it says of an iteration that runs as
a member, or of any member that is no call, is #2117's.

SAFE-2 does not speak of an execution that overlaps members, and nothing
covers an overlapped member's arrival: it may come before an earlier member has
written what the state records (`Fixtures/OverlapFacts.lean`). What it reads
matters only to the proof that no member is stuck, a separate work under #551. It has the bindings
of the activation that reached the site, but its strand is its own, and its
strand's record begins at the launch: it lacks that activation's store at entry
and the edges its joins took. A referent of a rebound parameter, or a state
that rests on an earlier join, is misread there. Their reads may also need a
finer comparison than a root's whole place: the paths a reference parameter's row
reads. That would change only `coverPlaces` and `UntouchedKeepsCovered`.

### The atomic statement and the scope end

Main added STATE-2's atomic row and two STATE-3 sentences: at each arrival
at an atomic statement its object's state is a root of its own, like a
reference parameter's referent at entry but known along no path, and a root
that leaves scope has no version from then on. The merged model has both
acts. `atomicEntry` gives the root a new `.ver .base` version of the
object's type, takes the root out of `known`, reads the whole version and
adds each invariant the type carries over that read as an `.atomic` fact.
`leave` takes the root out of `roots`, `known` and `names`.
`Act.formedIn` requires fresh version and read names, `placementFresh`
and a successful `atomicInvariant?` for each invariant. The helper checks
`carriedFormed` in the binder's type with constants resolved by the
setting. It uses `checkedValues` to map the binder to the whole read.
`atomicEntry` uses the same result with `addRead`. Scope end requires
that the root has a version. `ActTaken`'s
`.atomic` case is main's (the root placed where the object's state is, its
new version holding what the store holds there, the store unchanged under
every other root, the invariants holding) with the branch's
`ConstantsKept`, `NewNodesTaken` and `StoreTyped`. Its decidable
`AtomicPlacement` requires the new root's place, no formal's capture under
the object's store root (`ReferentsApart`), and either `StoreRootApart` or an
unchanged store there. The last case is of two names of one statement for one
object that settles once [SHARE-2] ([2123.md](S5-PREMISES/2123.md)).
`.leave` changes only which references the history counts as valid: it ends
those into the root's binding (`historyLeft`, [1999.md](LEAN-L8/1999.md)), or,
of the state an atomic statement opened, those into the object's state
([1911.md](LEAN-L8/1911.md#what-the-statements-say-of-a-live-reference-2009)).

`StoreRootApart` asks that no root of the state reads under the object's
store root: none is placed there, and no formal's capture selects a place
there. Other strands may write anything under that store root between two
arrivals, and the case keeps the store only under the other store roots.
Without separation, `AtomicApart` (`Fixtures/StateCounterexamples.lean`)
places the object's state where the ordinary root `c` holds 9. The new
store holds 7 there. The old version still gives 9 under every valuation.
Run 49643088680 on `0a6ba8af1` confirmed that the coverage check reports
the disagreement. The fixture also checks the placement premise used by
`ActTaken` itself. It must refuse this place and admit the control where
the object has its own store root, `c` still holds 9 and the new state
covers the arrival. The new version's input is supplied before the act,
with the old placements.

Parts L4 and L12 still owe the general placement argument. The atomic
row in `Rows.lean` binds a reference to `⟨.state o, []⟩`. In
`Arrivals.lean`, `placesAt` puts ordinary bindings at `.binding act r`,
a distinct kind of root [EXEC-2]. The previous statement's object root
leaves scope at its block's end. For a formal referent or a captured
range, the proof must also trace the reference to its origin. Access to
object state requires an enclosing atomic statement [EXEC-2]. SHARE-2
excludes nested atomic statements and calls that may wait in its guard
and block. An atomic statement itself may wait. This is the argument
needed to rule out a live reference into the state at the new entry.

The root is an ordinary root with a fresh base version, not a root kept
like a formal referent. An ordinary root is compared whole with the store at
every arrival (`ordinaryRootProblems`), and its base version's content is
the valuation's, which the monitor's witness reads from the store at the
arrival (`Arrive.owns`). No fact before the arrival names the new version,
which is what "known along no path" asks. A formal referent's descriptor
(`FormalReads`) needs a parameter binding, a capture and effect rows the
statement has none of, and its snapshot is compared with the activation's
entry store, which does not hold the object's state at the arrival. The
first case's walks and their six controls pass on this representation
(run 49634741363), and no STATE-6 control of the branch changed.

Both acts are listed by `EdgeActsCovered`, so piece 2a (item 895) proves
their coverage; piece 3 (item 896) proves through `TransfersExtend`'s act
clause that they extend the state and keep it well formed. With
`ValueActsCovered` and `WriteKeepsCovered`, every constructor of `Act` is
listed by one of the three statements.

### The constant premises

Main proves that no step changes what a named constant's root holds
(`reaches_keeps_constants`, `OwnProofs/ConstantsKept.lean`), and from it
that every reached store holds each declared constant with a value of its
type's shape (`constantsHeld_reached`). Every arrival's store and entry
store are stores of one execution from `Machine.start`, so
`reaches_keeps_constants` gives `ConstantsKept` between any two of them and
the first conjunct of `ConstantsInStore`, entry and current stores agreeing
at each constant. It does not give the second conjunct, that a constant the
setting folds to an integer holds that integer: that needs the setting's
folded value to be the one `Machine.start` binds (CONST-2), which no part
states yet. `constantsHeld_reached` gives only the shape (`fitsTy`), not
the folded value. The fragment's runs need neither: it has no named
constants (`fragment_constants_kept`).

Both join statements take `ConstantsInStore` of the arrival. The composition
carries it along `SymRun`: an act keeps the arrival's stores or has
`ConstantsKept`, a call's return and another strand's steps have it, and a
join changes only which input was taken. At an activation's entry it is a
premise of `EntryArrival`, which rests on the open second conjunct above.

`ReadSources` asks `ConstantsKept` between the entry store and the current one
for each read, because a kept position reads a constant's value at entry for
its value at the point. Whoever supplies the sources supplies it: at an
activation's entry the two stores are equal (`EntryArrival`), and at a local
invariant, a counted binder and a loop's header `ReadsAvailable` carries it,
which the composition gives from `reaches_keeps_constants` as above.

The entry reads that depend on the return are owed at the exit, as
"Range selections and entry reads that depend on the return" records.

### A type invariant at the entry (item 898)

`stateAtEntry` requested the reads of each requirement-kind type invariant
with its binder replaced by the parameter, a reference parameter's by its
referent (`p^`), and then added the clause with the binder mapped to the
value `valuesFor` gave that parameter or referent. `InvariantsAtEntry`
asked the clause of a frame whose one root, the binder, held what the
referent's root holds. Two things follow.

- **A false fact.** For a range parameter whose requested reads are all
  lengths, `mapLeg` gives the capture itself as the referent's value, so
  the fact read the length of the passed range, while the premise read the
  whole array at the referent's root. The section `RangeInvariant` of
  `proof/Fixtures/StateCounterexamples.lean` gives `[u64]` the invariant
  `2 <= w.len` and passes one element of a two-element array: the premise
  holds and the fact is false at the witness that matches every root (run
  50836256133, commit e4c35de4b).
- **No route through the pieces' statements.** Even where the values agree,
  `ReadMapMeans` needs `ReadUse.Agrees` at the binder's use, which has no
  selection and asks the mapped value to be exactly the binder's, while
  `ValuesForCovered` gives of a referent's mapped value only that it agrees
  with the store along each requested read (`selectionAgrees`).

The entry state now adds each such invariant as a requirement is added: the
clause with its binder replaced by the parameter's term, under the map
`valuesFor` returns, whose reads are the ones requested. `InvariantsAtEntry`
asks that clause of the entry frame, as REL-3 makes it a requirement; it
reads a range parameter's referent through the passed range. In
`RangeInvariant` the arrival passing one element no longer meets the
premise, and the one passing both is covered (run 50836246383, commit
6ecc7ea59, where the fixtures and `lake exe runs` passed with their
recorded totals unchanged). No part of the model provided `InvariantsAtEntry`
then, so no proof changed. Block 3's `TransfersExtend` (the entry state well formed)
and block 11's `UninhabitedBodyDerivesAll` read `stateAtEntry` and now read
this form. `callContinuation` and `InvariantsAtReturn` read a postcondition
invariant the same way ("The reads of a call's return (item 1681)").

`ReadMapMeans` asks the clause it rewrites to have a formed source
(`MapSource`). `EntrySig.formed` checks each invariant in its binder's frame
(`carriedFormed`), and the third source of `MapSource` is such a clause with
its binder replaced (item 1681). The substituted clause itself can pass
REL-5's limit of 4,096 nodes, since `p^` has one node more than the binder,
and REL-3 gives the invariant all the same. Until item 1681 the entry state
added only a substituted clause formed as a requirement, and lost such an
invariant. The section `LongInvariant` of
`proof/Fixtures/StateCounterexamples.lean` has one of 4,094 nodes and 4,913
after the replacement, whose fact the entry state now adds.
On `63c1eacc0`, which has the section and still the formation test, the check
failed at its guard on that fact alone
([run 51080990446](https://github.com/Ming-Research/Whitefoot/actions/runs/51080990446)),
and it passed on `6140228a9`
([run 51072237103](https://github.com/Ming-Research/Whitefoot/actions/runs/51072237103)).

The names the entry state maps are those its clauses read, the invariants'
included, and the root of each read it requests, the names
`ValuesForCovered` asks to contain those roots; before, an invariant's
constants were requested and not named.

### The reads of the entry's clauses (item 898)

`EntryArrival` named no premise for the reads of the clauses the entry adds,
while a local invariant takes `ReadsAvailable` and a return `CallReadSources`,
and `ValuesForCovered` asks `ReadSources` of the entry too. One part of it
does not follow from the other premises, the length of a passed range. A
clause that reads an element of a range parameter makes the state name the
range's length, a `u64`, with its type's facts (`mapSelections`). Where the range has more elements than the type counts, the
length lies outside its type's range, so it has no value (`evalNode`) and its
type facts hold under no valuation. `EntryCovered` was false there. The
section `LongRange` of `proof/Fixtures/StateCounterexamples.lean` shows it in
a setting whose word type counts to 1, with two elements passed: each other
premise holds, every root agrees and the length's type fact names a value with
no content. One element passed is covered.

`EntryArrival` now asks that each read of the entry's clauses (`entryUses`) be
available in the entry frame (`ReadUse.available`), the same premise the two
other places take. No storage of a machine holds so many elements, so no
arrival of a program is lost. `available` accepts a subscript with no value
under a binder, which REL-4 lets a range clause's conclusion have, so a clause
such as `p^[q^[k]]` over all `k` of a longer range keeps its arrivals too.
A bound on the length alone, inside `captureTyped`, would have changed
`RootAgreement`, which every piece reads.

## The table of conjuncts

Each row traces a statement's conjuncts to its premises, the laws of
`StateLaws`, the lemmas of `StateProof/Basics.lean` and the statements
allowed by "The pieces of the proofs". "prem" marks a premise. The block
is the piece's number. The rows cover the nodes and facts of a join's
other inputs too. The read map and frame tables below distinguish what
the premises supply from the failures of the earlier interfaces in
"Which reads the map must preserve".

For the statements that conclude that a state covers an arrival, the
columns are the conjuncts of `CoversUnder` and the new state's
`State.WellFormed`, which the composition needs. In the entry column a covering premise
supplies both the content and its typing. `content_sub` preserves the
content, `tyOf_of_mem` the type. The entry store and old places stay fixed.
In the old facts column `holds_sub` transports truth with the stores
and history fixed. Rows marked "stable transport" use
`factsHold_of_agreement` with old-node contents, active conditions
and `ConstantsKept` in each store. It applies `holds_stable` across
changes of history and transports the route test before the body. `content_sub` transports each
active type fact's content under the same valuation. A changed valuation
also needs agreement on the old nodes. For new type facts
`typeFacts_hold` supplies truth in the frame of values. The source of
the actual content is given separately in the same cell.

The valuation is shared by coverage, captured values and carried
relations. In pieces 1 and 2 the `ActTaken` witness includes any fresh
inputs. Use that witness unchanged for value production and branches.
For a declaration set the fresh place, and for an effect provide the
written value at the fresh version. Old-node evaluation is unchanged
by these assignments. The fresh node in either case is a version,
so the values of the performed act stay fixed too. These are the two
conjuncts of `ActOutput`. The same argument gives `KeepsInputs` for
fresh batches at locals, calls and headers. Across an extension use
`content_sub` to pass from evaluation in the old state to evaluation
in the new state under the chosen output valuation.

For formal referents the following cells refine the current
store columns here and in the frame table. Every row keeps the original
capture and complete entry snapshot by fixed entry storage, old lookup
agreement and freshness. A local range follows its backing root, including
when that root is itself a formal referent.

| Statement | Source for current agreement | Source at a use |
| --- | --- | --- |
| `EntryCovered` | `EntryArrival` gives actual arguments and identical stores. Project each ordered slot once and restrict the snapshot to the signature's observations. | L3 element types, L4 placement and validity, L6 substituted paths. |
| `WriteKeepsCovered`, `EdgeActsCovered` | `ActTaken` gives actual target, `WriteGives`, successful update and path separation. Use the same-root update and disjoint observation lemmas for a write, fresh placement for a declaration. Apply the layout argument above at each selecting prefix. | `StoreTyped` on actual paths, capture preservation and the earlier version for old facts. |
| `CallContinuationCovered` | `CallReturned` frames physical observations outside substituted writes. Realize effect cases from the returned store within them. | Resolve each argument occurrence at the pre-call or returned version, with independent observations where needed (`callReadMapAgrees_of`). |
| `JoinKeepsCovered`, `HeaderCoversEveryIteration` | `joinFormed` keeps shared formal descriptors fixed. Use the chosen input's agreement without unioning known paths. Apply `UnwrittenKept` outside header writes. `atArrival` projects the iteration's store through the original formal capture and `headerBases` overlays written paths. | `withSummaries` uses the input binding to distinguish formal roots even when they overlap. `SummaryInputs` witnesses ordinary indices. The choice takes the holder's reference, a run with its slots included, from that input. `SummaryFrom` keeps the choice, with no active path for an expired capture. Use input typing and REF-2 validity at use. |
| `ValuesForCovered`, `coversUnder_models` | Preserve the same comparison by old-node agreement. Copy it to the point frame. | Use the projection lemma on known occurrences, checking frozen dependencies with `State.depKept`, and the source observation on independent ones. |

| Statement (block) | Places and choices are the arrival's | Chooses among each join's remaining inputs | Current agreement by root kind | Each content meets `typedHeld` | Entry content and `typedHeld` at each entry version | The facts the state had | The facts the transfer adds | `WellFormed` of the new state |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `WriteKeepsCovered` (2b) | prem `CoversUnder`; prem `ActTaken` (`sameBut`) | prem `CoversUnder`; a write adds no join (`addNode_joins`, `setRoot_joins`) | the written root: prem `Act.formedIn` (typed version), `ActTaken` (`placeUnder`, `WriteGives`, the store's `put`, and for a through write `referenceValid` and the unique `RefTarget.selected` target checked by `throughPlace` and used by `Ver.cond`); `version_written` gives the version's content and `Rewrite.agreement` its agreement with the store. For other roots `ActTaken` (`PlaceApart`), prem `Act.formedIn` (`State.formalsRooted`) and `readsKept_put`, and `content_sub` under `ActsExtend` | prem `ActTaken` (`StoreTyped`) | prem `CoversUnder`, `ActTaken` (`sameBut`); `content_sub`; prem `Act.formedIn` (the new version is no entry version) | prem `CoversUnder`; stable transport under `ActsExtend` with constants preserved by the write | none (`addNode_facts`, `setRoot_facts`) | none: `actsExtend` and `storeChange` are proved |
| `EdgeActsCovered` (2a) | prem `CoversUnder`; prem `ActTaken` gives the new root's place and preserves other places and choices, for a binding and for an atomic statement's entry. Apply the `placementFresh` argument above to both, and for an atomic entry `AtomicPlacement`, which keeps every old capture off the object's store root, and every old root's place too unless the store there is unchanged. A scope end and the other cases have `a' = a` | prem `CoversUnder`; `addNode_joins`, `setRoot_joins`, `addFact_joins`; a scope end keeps `joins` | a binding: prem `ActTaken` (the store's `put` of the bound value's content, `FreshPlacement`); an atomic entry: prem `ActTaken` (the store at the root's place holds the new version's content and is unchanged under every other store root, and `AtomicPlacement` puts every old root and capture under such another store root, or says that the object's is unchanged too); a scope end: the root leaves `roots` and the others keep their versions; the others: `a' = a`; `content_sub` under `TransfersExtend` | a binding and an atomic entry: prem `ActTaken` (`StoreTyped`); the others: prem `CoversUnder`, `addFact_tyOf` | prem `CoversUnder`; `content_sub`; prem `Act.formedIn` | prem `CoversUnder`; stable transport with constant agreement (`ConstantsKept` in `ActTaken`) for a binding and an atomic entry, otherwise `holds_sub`, under `TransfersExtend` | a branch: `nodeKinds` gives value operands for the expanded row, prem `ActTaken` (the condition holds its truth and has the truth type), laws `row_cmp`, `row_truth`, `row_query`, `truth_variants`; an arm: prem `ActTaken` (its facts hold), `holds_sub`; a counted binder's edge uses `ActTaken` (`HeldAt` for the binder and upper bound), `ValuesForCovered` for the type facts and `ActTaken` for the comparison; an atomic entry: `Act.formedIn` supplies `atomicInvariant?` for each clause, prem `ActTaken` (the invariants it adds hold; `NewNodesTaken` for its read's content), `typeFacts_hold` for that read's type facts; a scope end: none | `TransfersExtend` |
| `ValueActsCovered` (1) | prem `CoversUnder`; prem `ActTaken` (`a' = a`) | prem `CoversUnder`; `addNode_joins`, `addFact_joins` | `nodeKinds` puts every existing root version among the old nodes (`MissingAllocation`), prem `CoversUnder` (`a' = a`; `addValue_roots`, `addFact_roots`. For a constant use `constantFormed` and the placed `base` in `ActTaken` as in `ConstantRoot`); `content_sub` under `TransfersExtend` | prem `CoversUnder`; `addValue_rootVer`, `addFact_tyOf`, `tyOf_of_mem`. For a constant use the typed declaration content in `ActTaken` | prem `CoversUnder`; `content_sub`; prem `Act.formedIn` | prem `CoversUnder`; `holds_sub` under `TransfersExtend` | a value's type uses prem `ActTaken` (`NewNodesTaken` supplies its content), `inTypeRange_of_typed`, `typeFacts_hold` and law `parts`; a row's: `NewNodesTaken` (its value defined), law `row_facts`; a measure's: law `measures`; a constant's: prem `ActTaken` (the stored content agrees with the folded integer), law `const_bounds`; formation and payload reads use `CoversUnder`, the resolved target type, validity and `NewNodesTaken`; a read through a reference uses prem `ActTaken` (`referenceValid`, the one selected target, `throughPlace` and the stored content) and `NewNodesTaken` for a new `refRead` value, and where it reuses an older one, that value's type facts. For extents combine `extentAt` with `referencePath`, `readVer`, `nodeKinds` and law `same_ty` before applying `measures`, or use `independentRead` (`ReusedExtent`, `IndependentExtent`, `FormalExtent`); a formal's version read gives the store's content by `version_read` or `slot_read`. For a subrange `rangeAt` uses `validReferenceSource`, REF-2 validity and `sameHeld` on the stored capture or the last temporary range binding (`ParentValidity`, `TemporaryCapture`) | `TransfersExtend` |
| `SourceFactsHold` (1, from the pieces' statements) | `ValueActsCovered` or `EdgeActsCovered`, by the act's case (`sourceFactsHold_of_pieces`) | as before | as before | as before | as before | as before | as before | `TransfersExtend` |
| `EntryCovered` (5) | the valuation the piece builds: the arrival's places and choices, the parameter values and projected referent snapshots (prem `EntryArrival`) | the entry state names no join (`addNode_joins`, `addFact_joins`; `ValuesForCovered` for its reads) | prem `EntryArrival` (placed parameters, exact captures and available selected contents) | prem `EntryArrival` (typed parameters and present referent projections) | prem `EntryArrival` (`a.entry = a.store`) | none: the entry state is the first | requirements: prem `EntryArrival` (they hold in `entryFrame` and `EntrySig.formed` supplies formation), `ReadMapMeans`, `ValuesForCovered`; REL-3's invariants: the same as the requirements, over the clause with its binder replaced (prem `InvariantsAtEntry` in `entryFrame`); type facts use `ValuesForCovered` with `HeldAt` from `EntryArrival` for parameters and actual selections; constants: prem `EntryArrival` (`ConstantsInStore`) | not concluded; `TransfersExtend` gives it to the composition |
| `LocalInvariantHolds` (11) | prem `CoversUnder` | prem `CoversUnder`; `addFact_joins` | prem `CoversUnder`; `content_sub` under `TransfersExtend` | prem `CoversUnder`; `addFact_tyOf` | prem `CoversUnder`; `content_sub` | prem `CoversUnder`; `holds_sub` under `TransfersExtend` | Use prem `out v` and `CoversUnder` to specialize `ReadsAvailable` to `v` for `ReadSources`. Use `DerivesSound`, `ReadsHeld`, `coversUnder_models` and `ReadMapMeans` for the invariant. The read's type facts use `ValuesForCovered` with `HeldAt` from `heldAt_of_readsHeld` for names distinct from constants | `TransfersExtend` |
| `JoinKeepsCovered` (6) | prem: the input's covering valuation, `a.took j = some i` | the input's covering; law `theory_sound` (the basis leaves out no input whose facts hold, so `i` remains); prem `ConstantsInStore` (the theory step folds consts); prem `joinFormed` (no input names `j`; joins of one name in two inputs are one) | kept versions: the input's covering, `content_sub` under `TransfersExtend` (the join extends the input for the valuations that took it); joined versions: the input's covering, read through the version input `i` passes, prem `joinFormed` (one node to a name) | the input's covering; prem `joinFormed` (versions of one type) | the input's covering; `content_sub`; prem `joinFormed` (no other input brings a name of an entry version) | the input's covering, `holds_sub` under `TransfersExtend`; another input's facts hold under its own input's literal, which the valuation does not meet | bounds use `JoinBoundsHold` and law `theory_sound`. Joined values use `typeFacts_hold` and the chosen input's `CoversUnder` and `readPlain` for a content, for a binding and for a measure; prem `joinFormed` (measures have the type `u64`, a range formal's version has no whole read, no input has a name the join gives a bound) | `TransfersExtend` |
| `HeaderCoversEveryIteration` (8) | prem `HeaderArrival` (`CoversUnder` of the entering state or next input, `UnwrittenKept`, `TookKept`, `KeepsInputs`) | the entering state's covering at the base arrival, prem `TookKept`; the header adds no join | `atArrival` supplies `overlayRoots` from the current store. `UnwrittenKept` preserves the other observations. Use the input state in `HeaderArrival` and prem `SummaryInputs`. `withSummaries` keeps every actual binding. For a live one use the selected incoming target, `headerBases` and `targetAt`: a plain shape gives the place by its path, and a saved reference is the holder's own content, at or below the known path. `TookKept` preserves earlier join inputs (`GuardedSlice`) and `KeepsInputs` preserves the contents of the entering state’s outer choice nodes (`NestedSlices`). For an expired one use the stored capture and empty selection. Preserve all `choiceNames` by freshness and `content_sub` to obtain `SummaryFrom`. The binder uses prem `BinderHolds` and `NextBinder` | prem `HeaderArrival` (`CoversUnder` of the input); prem `HeaderInfo.formedIn` (each next-header input gives each root its entering type) | prem `UnwrittenKept`; the base covering; `content_sub` | the base arrival's covering of the entering state, whose values keep their contents by `KeepsInputs` at each iteration and whose choices persist by `TookKept`; stable transport under `TransfersExtend` with old-node agreement and constants preserved from the base | the binder uses the valuation from `BinderHolds` and `NextBinder`. For invariants use prem `out v`, `HeaderArrival`’s input coverage, `KeepsInputs` and `SummaryFrom` to construct `FromHeader` before specializing `ReadsAvailable` at the covered header values (`InnerInvariant`). Apply prem `headerRejection … = none`, `DerivesSound`, `coversUnder_models` and `ReadMapMeans`. Endpoint and invariant type facts use `ValuesForCovered` with `HeaderArrival`'s `ReadsHeld`, `heldAt_of_readsHeld` and `HeaderInfo.formedIn` (same roots) | `TransfersExtend`, whose header clause also gives `headerSummaries` and `headerValues` well formed, each extending the one before, for `ValuesForCovered` at the endpoints and the invariants |
| `CallContinuationCovered` (9) | prem `CallReturned` (`sameBut`), `CoversUnder` | prem `CoversUnder`; the continuation adds no join (`addNode_joins`, `addFact_joins`) | written paths use the return store and STATE-3 update cases with `RowRegion.typedAt` from `CallInfo.argumentsFormed`, the unique `RefTarget.selected` in `CallReturned`, `rowPlaces` and `applyRegion`. Other observations use `CallReturned` on disjoint places and `content_sub` under `TransfersExtend`; the result (the conclusion's last conjunct): the piece's valuation gives it `result.held`, prem `CallInfo.formedIn` (the result is new) | prem `CallReturned` (`StoreTyped`); `StateLaws.measure_inside` | prem `CallReturned` (`sameBut`), `CoversUnder`; `content_sub` | prem `CoversUnder`; stable transport under `TransfersExtend` with old-node agreement and constants preserved across the call | written postconditions: prem `CallInfo.clausesFormed`, `PostconditionsAtReturn`, `ReturnArgs`, `ResultEntry`, `ReadMapMeans` (the return frame against the frame of the continuation's values), the whole-clause guard `Fact.Selected` and comparison of the two selections in `RoutedBound` and `UnchangedBits`; REL-3's invariants, read as postconditions over the result or referent (`carriedPosts`): prem `InvariantsAtReturn`, `ReadMapMeans`; both read the map through `CallReadMapAgrees`; the result's type uses the valuation assigning `ResultEntry`'s content and `inTypeRange_of_typed`. Each occurrence uses the inputs in the read-map table below | `TransfersExtend` |
| `ValuesForCovered` (4) | prem `CoversUnder` | prem `CoversUnder`; `addNode_joins`, `addFact_joins` | prem `CoversUnder`, `nodeKinds` for every old root version, `content_sub`; the map (the conclusion's second conjunct): `State.WellFormed` (`readNamed` and the type checks in `nodeKinds`), `same_ty` for both `readVer` reuse cases, `content_sub` and projected lookup for known paths. `ReadSources` gives `SelectedSource` for mapped targets. Use `ReadMap.batch` for independent reads and ordinary or range alternatives. A formal's own whole selection reads its version at positions kept since entry (`Frozen.value_kept`), which needs `ConstantsKept` from `ReadSources` and law `slot_outside`. Use the singleton in `SelectedSource` for `activeChoice` on the full targets, including the arm conditions from `targetsOf`. Transport the guard across memo extension by `choiceHolds_congr` and `activeChoice_congr` | prem `CoversUnder`; `addFact_tyOf`, `alias_tyOf` | prem `CoversUnder`; `content_sub` | prem `CoversUnder`; `holds_sub` | the reads' types use prem `HeldAt` for contents, `CoversUnder` for `typedHeld` at the actual path, law `parts` and `typeFacts_hold` | none |

The statements with other conclusions:

| Statement (block) | Conjunct | What gives it |
| --- | --- | --- |
| `UninhabitedBodyDerivesAll` (11) | the acts, a header, a call's continuation, a local invariant keep a contradictory state contradictory | `TransfersExtend` (each extends the state and keeps it well formed; prem `actsFormed`, `HeaderInfo.formedIn`, `CallInfo.formedIn`, `State.WellFormed`), `contradictory_of_extends` |
| | a join of contradictory inputs is contradictory | `TransfersExtend` (the join extends each input for the valuations that took it, every input being contradictory or none left out), `factsHold_of_extends`, `choosesIn_of_extends`, prem `joinFormed` (an input exists), prem: each input well formed and contradictory |
| `JoinBoundsHold` (7) | each bound the join records and each form it carries holds | a transition, interval or arm form: law `sup_holds` (with `ConstantsRead` from prem `ConstantsInStore` and `WellFormed`) over the input's facts with no condition (prem `CoversUnder`, `CarriedHold` for a carried source), `typeFacts_hold` over all connected values, including an untaken input's, `holds_sub` under `TransfersExtend` into the join's frame; a state form: its source (prem `fork.facts ⊆ st.facts`, `fork.carried ⊆ st.carried`, `CarriedHold`) and the bounds of its places' moves. Only unconditional facts and carried forms supply state forms |
| | each form the join carries holds | prem `CarriedHold` and `fork.carried ⊆ st.carried` for a form every input carries; a new carried form: its source and the bounds of its places' moves, as above |
| `ExitDerivedGivesReturn` (10) | each written postcondition holds in the return frame | prem: each owed obligation accepted in `exitState`; prem `DerivesCountedSound`, `CoversUnder`, `EntryKept`, `ExitReturnFrame` and reads in the corresponding frame, a direct count of a range parameter from its argument, with the prefix of `EarlierBinder` for a later bound. A route needs `variantOf`, `mayHold`, distinct roots (`ExitRootRoles`), selected typed fields and the simultaneous substitution `RelSubst.holds_subst` for `Ensures.atResult` |
| `StepStaysCovered` (composition; false as stated, [2415.md](LEAN-L8/2415.md)) | the point has a state | `SymCode.Ordered` puts every reached point in the order by induction on the run using `incoming`. Induct on prefixes for the total construction of states there. All dependencies are earlier. Use distinctness and `LawfulBEq` to preserve earlier lookups, `SymCode.formedAt` for each transfer and `TransfersExtend` for well-formedness, including the other arms and next-header inputs. |
| | one witness satisfies `inputs`, `CoversUnder` and `CarriedHold` | Use the induction below, starting from `EntryCovered`, unconstrained entry inputs and no carried forms. |
| `ContradictoryHasNoArrival` (proved) | no covered arrival | `covers_models` from prem `Covers`, prem `DerivesSound` applied to `Obligation.falsum`, which reads nothing |
| `Call6RejectsContradictoryRoute` (proved) | the requirements are not contradictory, and the route's state is | `List.exists_of_findSome?_eq_some` over `call6Rejection` |
| `TransfersExtend` (3) | the entry state is well formed | `EntrySig.formed` separates parameter and referent roots and checks range kinds against reference and element types. `entryRoots` installs both versions, adding the reference value before the parameter version that names it. Use `const_names`, `addNode_keeps`, `addValue_keeps`, `addFact_keeps`, `foldl_preserves` |
| | an act extends its state and keeps it well formed | prem `Act.formedIn`, `State.WellFormed`. `setRoot` uses an installed version. For declarations and whole writes, `readsVal` checks the canonical value that `declare` or `canonWrite` supplies. `nodeKinds` gives `binderEdge` a typed value for each reused whole read. `Act.formedIn` checks a whole write against the root type. Use `pathTy` for fresh reads and `same_ty_refl` for identical types. `applyRow` stores canonical value names, and `nodeKinds` gives a branch these operands for old rows. `atomicInvariant?` checks each invariant before `addRead`. Use laws `row_facts_names`, `measure_facts_names`, `const_names`; `addNode_keeps`, `addValue_keeps`, `addFact_keeps`, `foldl_addFact_keeps`, the `setRoot_`, `addNode_`, `addValue_`, `alias_` lemmas; `extendsWhere_refl`, `extends_trans` |
| | `valuesFor`, a header, a call's continuation, a local invariant: the same | prem `State.WellFormed`, `HeaderInfo.formedIn`, `CallInfo.formedIn`; the same lemmas; `State.addRead`'s test of each clause. Preserve `nodeKinds` on old nodes and install each new version before assigning its root. For counted endpoints, `valuesFor` uses the same [whole-read argument](#whole-reads-at-counted-loops) as the edge. `mapLeg` checks the selected type before allocating a private snapshot read. `HeaderInfo.formedIn` requires a location for each summarized holder, reserves a disjoint batch of the subscripts, choices, summary values and versions, and checks the instantiated paths. `headerBases` installs the opaque subscripts before the choice inputs, summary values and versions. `SNode.reads` tracks each guard's choices and source. `SNode.namesJoin` tracks its conditions. `headerValues` adds the binder value before its version |
| | a join is well formed and extends each input the basis keeps | prem `joinFormed`, each input well formed. `nodeKinds` follows from agreement of shared nodes and the version selected or installed for each common root |
| `ReadMapMeans` (4) | a clause holds in a frame of names exactly where its form over values holds in the frame of values | Prem `MapSource` from the map table: a formed clause, a formed postcondition under its route's binders, or a formed type invariant with its binder replaced by the value that carries it. `checkedValues` and `renameApart` preserve free occurrences. Apply `ReadMapAgrees` under each binder prefix, compare both versions of a paired selection with `Owned.same` or the two measures, and use each conclusion's own definedness |

For the final composition strengthen the induction at a header to retain
the input state, its `HeaderArrival` and both `KeepsInputs` and
`SummaryFrom` from that input to the header output. Use these cases
of `SymRun` and its edge lists.

| Case | Construction of the compatible witness and carried truth |
| --- | --- |
| `ActsTaken` | The empty list passes the witness through. For a head act apply its premise to the compatible covering witness, obtaining a fresh batch. Use `coversUnder_supply` and `evalAll_supply`, then `WriteKeepsCovered` or `SourceFactsHold`. The resulting `ActOutput` supplies `FromAct`. The carried list is unchanged. Use `carriedHold_of_agreement` with old-node inclusion, freshness and constant preservation from `ActTaken`, then induct on the tail. |
| Join | Apply the edge case to arm `i`. Use `evalAll_prepareConstants` for the earlier memo and carried forms and `coversUnder_prepareConstants` for the input. Retake the fresh join choice with `coversUnder_retook`. This constructs exactly `SValuation.atJoin` in the output predicate. For guarded reads, `SNode.namesJoin` excludes the fresh join from every target condition, so `holds_retook` and `activeChoice_congr` give the guarded case of `nodeContent_retook`. Use `foldMemo_retook` and `carriedHold_of_agreement` to preserve the forms. The inclusions follow from `joinFormed` as in `ForkEvidence`. Apply `JoinKeepsCovered` at that very valuation for both conclusions. |
| Header entry | The entering edge supplies coverage and carried truth for `HeaderArrival.base`. Instantiate `SummaryInputs` with the entering state as both the descriptor source and the arriving state. Apply `HeaderCoversEveryIteration` with `HeadersAccepted`, the edge constraint `out`, the witness of `out v` and `SymRun.headerEnter`’s `ReadsAvailable` restricted by `FromHeader` to obtain coverage, old-node agreement, `SummaryFrom` and carried truth. This gives `FromHeader`. |
| Header back edge | Retain the previous input and its header output from the stronger induction. The new edge gives the next input's compatible witness. Apply the back-edge premise to that witness and the previous output. Instantiate `SummaryInputs` with the original entering descriptors and this edge's input state and store. Use `incomingTargets`, the incoming state's targets selected by both the taken join inputs and the outer choices, for the root whose choice is enabled. Read the active target, its subscripts and the holder's own content before replacing any earlier header inputs. Compose the two `KeepsInputs` equalities pointwise for `HeaderArrival.next`. Piece 8 transports the entering forms with `carriedHold_of_agreement` using `UnwrittenKept` for constants through each iteration. Use the same header conclusion as at entry with `SymRun.headerNext`’s `ReadsAvailable` and `FromHeader entering input h a out`, where `input` is the back edge’s state. |
| Call | After the argument acts, specialize `CallReturned` and `ReturnArgs` to their output. Apply `CallContinuationCovered` using the actual return contract and invariants. Its old inputs and result give `FromCall`. Use `carriedHold_of_agreement` with `sameBut` and the unchanged carried list, then handle the remaining acts. |
| Local invariant | The edge acts supply `out v` and `CoversUnder` for one valuation `v`. Apply `LocalInvariantHolds` with that predicate and witness and `SymRun.invariant`'s `ReadsAvailable … out`. Use `v` and the resulting `KeepsInputs` to build `FromInput` as in `LocalAfterHeader`. The stores and carried list are unchanged, so use `carriedHold_of_agreement` again. |

### Read maps used for clause facts

The map uses the following sources for each actual selection.
Preserve source validity at the root used by `stepDeref` and the
observable constants at the requested version. Use L3's path type
and `parts`, L4's resolution and the lookup lemma for the whole path.
Keep a symbolic index under its binders. When resolution fails,
preserve failure in the selected term. A mandatory rewrite lacking a
mapping cannot justify a goal.

| Consumer | Source of selection and version | What gives agreement |
| --- | --- | --- |
| Entry requirements and carried invariants | `EntryArrival` at equal stores and the parameter capture, in the entry frame; an invariant is its clause with the binder replaced by the parameter or its referent | Restrict the entry snapshot to the normalized occurrence, with actual validity and held inputs for `ValuesForCovered`. |
| Local after its acts, header endpoints, base, next and publication | The corresponding point frame, `ReadsHeld` and `heldAt_of_readsHeld` with name separation | Apply `ValuesForCovered` at that point. Use the protected suffix or realize an independent read there. Keep base facts tied to their original inputs. |
| Continuation, including a forwarded reference | Unique `ReturnArgs` and `ResultEntry`, actual selection in the return history, pre-call store for entry and returned store for current | Piece 9 uses the projection and fresh-input lemmas directly with `CoversUnder`, `CallReturned` and `StoreTyped`. Check the enclosing formal's paths separately. A nested contract grants it no additional path. |
| Exit and selected payloads | `EntryKept`, typed `ExitReturnFrame` and the selected field extension | Use the activation snapshot for entry and the arrival for current, including independent index dependencies. Use the applicable comparison separately for each leg of `unchanged`. |
| Declaration route and derivation goals | Signature, explicit route when present, normalized occurrences and older dependencies | Form symbolic inputs with no extra facts. In a described frame instantiate them from the requested store. Prove agreement for the reached occurrences only. |
| Invariants at an atomic statement's entry | `atomicInvariant?` maps the binder to the whole read of the new base version. Other free names must resolve as constants. | `ActTaken` puts at the root's place the new version's content, and `NewNodesTaken` gives the read its content, the whole of that version's. |

All source frames and frames of values start with empty bound environments.
`ReadMapAgrees` quantifies over `s.readUses`. Each scope lists earlier
binders in order. Compare endpoints in the environment already established,
extend it by the same integer on each side, and apply the next agreement in
that environment. Compare nested indices by induction before using
`sameObservation`. The length of a range comes from its capture. For an
element, `projectRange_at` and `StateLaws.projection_slots` relate the
requested logical offset to the captured place. An absent offset remains
absent even when the base has an additional element. A direct selection
consumes the reference name for that occurrence. A separate ordinary use
still needs `m.name`. `UnmappedReferent` and `CapturedName` test these
conditions and the order of renaming.

| Clause | Name, type and placement | Selected store and validity | Freshness and constants |
| --- | --- | --- | --- |
| Entry requirements, and the entry invariants over their substituted clauses | `EntrySig.formed` checks `statedFailure` in the parameter context for `MapSource`, and `carriedFormed` of each invariant's clause under its binder, the third source of `MapSource`. `EntryArrival` and `entryFrame` give the corresponding typed binding and place. Project the typed entry capture in order. | Equal stores and validity at that root in `EntryArrival` supply the source even for a vacuous requirement (`EntryValidity`). | Start with the empty state. Use `TransfersExtend` on the named reads and `prepare_inputs` for the batch. The two frames use the same stores. |
| Local and header clauses | `ReadsAvailable` supplies the direct `MapSource` case. `pointEntry_spec` and the input covering give the binding type and place. `bindingsApart` and `heldAt_of_readsHeld` exclude the folded-constant collision. | Apply `ReadsAvailable` to the covering witness with `out v` from the preceding acts at a local invariant or `FromHeader` at a header. Its incoming witness has `out v` and covers the edge input. `KeepsInputs` retains outer choices and `SummaryFrom` supplies the current header’s operands. `ReadSources` supplies `SelectedSource`, `ReadUse.available` and `ConstantsKept` between the entry store and the current one. For multiple targets `mapAlternatives` uses `ReadInput.content` for the chosen ordinary value or ordered projection. The derivation batches have their own `ReadsHeld`. No entry map is inferred from a current read. | `TransfersExtend` supplies distinct fresh inputs. Use `prepare_inputs` and `pointFrame_supply` before `ValuesForCovered`. Old header facts use `UnwrittenKept` for constants across iterations. |
| Return clauses: the written postconditions and the type invariants | `clausesFormed` checks `Ensures.formedForMap` in `returnCtx`, with `routeFailure` and `routedCtx` for payloads. `carriedPosts` puts the result or the written referent in place of an invariant's binder. Its `MapSource` is the clause as its type declares it, which `carriedFormed` checks under a binder of that value's type. Use the original clause and single result as the `MapSource` witness for `Ensures.atResult`. `CallInfo.formedIn` and `ReturnArgs` match the whole formal list to typed pre-call values or captures. `ResultEntry` gives the separate result. | For a subrange argument, `rangeAt` checks the live parent's base and ordered elements before `ArgsBind` and `ReturnArgs` transport the capture. `CallReadSources` uses the actual return root and history, and speaks of every clause, since the map reads each clause's referents before a route is known. `SelectedSource` checks the path. `mapAlternatives` takes separate observations of the pre-call and returned stores for ordinary or range targets under the same choice as `rowPlaces`, where the targets are all whole values or all ranges. On a different tag, use the false route antecedent before considering any bound. | Allocate after the writes and result. `sameBut` keeps the observable constants across this call. The callee's entry store is the caller's current store before the call. |
| Exit obligations | `EntryKept` gives root membership and the entry version's signature type. `ExitReturnFrame` gives actual bindings, each with a value of its type, and the typed return. | `exitReads` uses the same clause index as `exitState`. `payloadFrame` extends the ordinary return frame only for the actual variant. | `unused` reserves each new root and version, including earlier allocations within the same view. A new root is also apart from `nodeRoots`, the roots the nodes read. Preserve old placements and both stores. |
| Atomic statement invariants | `carriedClause` of the object's type, its binder mapped to the read `versionReadName ver []` of the new version, whose type is the root's | The arrival's store at the place `ActTaken` gives the root; the root is an ordinary root, so no capture or validity is read | `Act.formedIn` requires fresh names and `atomicInvariant?` for every clause. `carriedFormed` checks the binder context, `checkedValues` checks occurrences, scope and stability, and `addRead` checks value and constant names. |

### Frames used by the derivation

These columns expand the `DerivesSound` cells above. Current root contents and place equality for a formal referent
mean agreement at its protected observations. The binding carries the
exact capture. The entry columns keep the complete snapshot. In a point row each
cell marked P is the indicated part of `coversUnder_models` applied to
the covering in that row. The batch states only change which root the
binder names (`withBinder`), so their covers follow from the input covers.
Each input has its own frame and its own valuation.

| Statement and frame | Join choices | No bound variable | Frame roots match a version's name, content and type | Each name with content occurs | Frame roots typed | Current store matches | Current store typed | Entry store matches | Entry store typed | Active facts true | Active type facts have contents | Obligation reads |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `ContradictoryHasNoArrival` at the point from `Covers` | P `choosesIn` | P `pointFrame` | P `pointEntry_spec` | P root placement and `pointEntry` | P current root typing | P place equality and root content | P root typing | P entry clause | P entry typing | P `FactsHold` truth | P `FactsHold` content | `Obligation.falsum` reads nothing |
| `LocalInvariantHolds` before adding the clause, from `out v` and `CoversUnder` | P `choosesIn` | P `pointFrame` | P `pointEntry_spec` | P root placement and `pointEntry` | P current root typing | P place equality and root content | P root typing | P entry clause | P entry typing | P `FactsHold` truth | P `FactsHold` content | prem `ReadsHeld` for `readsFor` |
| `HeaderCoversEveryIteration` in `baseBatchState` from `HeaderArrival.base` | P `choosesIn` | P `pointFrame` | P `pointEntry_spec` | P root placement and `pointEntry` | P current root typing | P place equality and root content | P root typing | P entry clause | P entry typing | P `FactsHold` truth | P `FactsHold` content | prem `HeaderArrival.base`, `ReadsHeld` for the base batch |
| `HeaderCoversEveryIteration` in each `nextBatchState` from `HeaderArrival.next` | P `choosesIn` | P `pointFrame` | P `pointEntry_spec` | P root placement and `pointEntry` | P current root typing | P place equality and root content | P root typing | P entry clause | P entry typing | P `FactsHold` truth | P `FactsHold` content | prem `HeaderArrival.next`, `ReadsHeld` for that next batch |

For `ExitDerivedGivesReturn`, `exitView` adds names for parameters and
the result. These names have no separate places in the stores. The old
roots retain their places, so the two stores, including their typing, come
from the arrival. The following distinctions matter when applying the
derivation to that view.

| Frame | Join choices | No bound variable | Frame roots match versions | Each name with content occurs | Frame roots typed | Current store matches | Current store typed | Entry store matches | Entry store typed | Active facts true | Active type facts have contents | Obligation reads |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `returnFrame` | `CoversUnder`, `addNode_joins` | `returnFrame` | `EntryKept` gives contents. `ExitReturnFrame` gives signature types and the result version. `ExitVersionType` distinguishes the parameter version's type | `ExitReturnFrame` gives all parameters and result | `ExitReturnFrame` for parameters and result | `CoversUnder` root contents | `CoversUnder` root typing | `CoversUnder` entry contents | `CoversUnder` entry typing | `CoversUnder`, `holds_sub` | `CoversUnder`, `content_sub` | prem `frameReads` for each obligation |
| Selected route | `CoversUnder`, `addNode_joins` | `returnFrame` extended by payload entries | `ExitReturnFrame` for result, `EntryKept` for parameters, `onRoute` reads fields | `ExitReturnFrame` supplies the bare frame. `RouteReads` distinguishes its extension | `ExitReturnFrame` for parameters and result, `payloadFrame` for fields | `CoversUnder` root contents | `CoversUnder` root typing | `CoversUnder` entry contents | `CoversUnder` entry typing | `CoversUnder`, `holds_sub`, prem on `variantOf` | `CoversUnder`, `content_sub` for old facts | `RouteReads` tests the premise on the two frames |

Neither act main added, an atomic statement's entry or a scope end, asks
the derivation anything, so neither has a frame here.

## The pieces of the proofs

The owner split the part's proofs into this item's block and twelve pieces,
each an item with its own file under `proof/Whitefoot/StateProof/`, and a
composition. The twelfth was added with item 1211's statements, the owner's
answer to its question `split`. The blocks are numbered as the items' backgrounds cite them:

| Block | Item | File | Proves | May take as premises |
| --- | --- | --- | --- | --- |
| 1 | 894 | `Values.lean` | `ValueActsCovered`, and `SourceFactsHold` from it and `EdgeActsCovered` | `TransfersExtend`, `EdgeActsCovered` |
| 2a | 895 | `Edges.lean` | `StoreChangeKeepsCovered`, `EdgeActsCovered` (`edgeActsCovered_of`) | `TransfersExtend`, `ValuesForCovered` |
| 2b | 1684 | `Writes.lean`, over `Writes/` | `WriteKeepsCovered`, proved outright (`writeKeepsCovered`), over `writeThrough_contents`, the `writeThrough` fold over any per-target update, and `Wrote.covers`, which both of a step's writes go through | none |
| 3 | 896 | `Extend/`, `Extend.lean` | `ValuesForExtends`, `LocalInvariantExtends`, `EntryWellFormed`, and `TransfersExtend` from its seven clauses (`transfersExtend_of`) | none |
| 3b | 1709 | `Extend/Acts.lean`, `Extend/Call.lean` | `ActsExtend`, `CallExtends`: each act and a call's continuation, over the reads and writes of piece 3 | `ValuesForExtends`, proved |
| 3c | 1710 | `Extend/Header.lean` | `HeaderExtends`, proved outright (`headerExtends`): the header and its intermediate states `headerSummaries` and `headerValues`, which piece 8 reads | `ValuesForExtends`, proved |
| 3d | 1711 | `Extend/Join.lean`, over `Extend/JoinForms.lean` | `JoinExtends`, over piece 7's lemmas of the join and its renaming | none |
| 4a | 1688 | `ReadMap.lean`, `ReadMap/` | `ReadMapMeans`, proved | none |
| 4b | 1689 | `ValuesFor.lean`, over `PointReads.lean`, `FrozenValue.lean`, `Frozen.lean` and `ReadKey.lean` | `ValuesForCovered`, over item 1681's lemmas on the shared read map in `Selections.lean` | none |
| 5 | 898 | `Entry.lean` | `EntryCovered` | `ReadMapMeans`, `ValuesForCovered`, `TransfersExtend` (the freshness of the inputs `valuesFor` allocates, which `prepare_inputs` needs) |
| 6 | 899 | `Join.lean`, and `JoinParts.lean` | `JoinKeepsCovered` | `JoinBoundsHold`, `TransfersExtend` |
| 7 | 900 | `Bounds.lean`, over `Bounds/`, and `JoinParts.lean` | `JoinBoundsHold` (`joinBoundsHold_of`); `JoinBoundsAtArrivals`, proved outright in `Described.lean` | `TransfersExtend` |
| 8 | 901 | `Header.lean` | `HeaderCoversEveryIteration`, composed in `Header.lean` from the parts "Piece 8 split (item 901)" gives | `HeaderExtends`, `ReadMapMeans`, `ValuesForCovered`; each part names its own |
| 9 | 902 | `Call.lean` | `CallContinuationCovered` (`callContinuationCovered_of`) | `ReadMapMeans`, `CallWritesCovered`, `CallReadMapAgrees` |
| 9a | 1680 | `CallWrites.lean`, over `CallWrites/` | `CallWritesCovered`, proved outright (`callWritesCovered`): the state after a call's writes, with a table row's values in it (`callValued`), covers the returned arrival, over piece 2b's `writeThrough_contents` | none |
| 9b | 1681 | `CallReads.lean` (`callReadMapAgrees_of`) | `CallReadMapAgrees`: the state of the continuation's reads covers the returned arrival, and each clause it adds reads in the frame of its values what it reads in the frame of the return | `TransfersExtend`, `TableReads` (proved by `tableReads` in `Extend/Call.lean`) |
| 10 | 903 | `Exit.lean`, over `ExitView.lean` | `ExitDerivedGivesReturn`, proved outright (`exitDerivedGivesReturn`) | none: it uses `RelSubst.holds_subst` of part L7's `RelSubstitution.lean` directly |
| 11 | 904 | `Invariant.lean` | `LocalInvariantHolds`, `UninhabitedBodyDerivesAll` | `ReadMapMeans`, `ValuesForCovered`, `TransfersExtend` |
| 12 | 1649 | `Untouched.lean` | `UntouchedKeepsCovered` | none: it relates two arrivals at one point under one state, so it involves no transfer |
| source facts | 2328 | `Compose.lean` | `SourceFactsHold` (`sourceFactsHold`) | the statements of pieces 1 and 2a, applied to their proofs |
| components | 893 | `Components.lean` | the ten implications above applied to proofs of their premises: `ValueActsCovered`, `EdgeActsCovered`, `EntryCovered`, `JoinBoundsHold`, `JoinKeepsCovered`, `HeaderCoversEveryIteration`, `CallReadMapAgrees`, `CallContinuationCovered`, `LocalInvariantHolds`, `UninhabitedBodyDerivesAll` | none |
| composition | a separate work under #551 | none yet | `StepStaysCovered`, still registered but false as stated (below), and the final composition of the state theorem | every statement above, `UntouchedKeepsCovered` among them |

`StepStaysCovered` is false over arbitrary symbolic codes. The
counterexample, which no source reading gives, and what the composition
can use instead are in [2415.md](LEAN-L8/2415.md).

Piece 2 is proved in two parts, the architect's answer for the owner to
item 895's question `split2`. Piece 2a proves the frame of a store change
and the acts of an edge, whose declaration and atomic entry use it. The
frame, `StoreChangeKeepsCovered`, says that a change of the store keeps an
arrival covered where every root reads what it read (`ReadsKept`), with a
set of roots left out: a write leaves the written root out and proves the
agreement of that root's new version itself. `readsKept_put` gives
`ReadsKept` of one put from `ActTaken`'s `PlaceApart`, and takes besides
that the entry store holds, at the places of the parameters the other
formals' observations read, what those parameters' versions at entry have
(`InputsHeld`). `inputsHeld_of_roots` gives this while each such parameter
is a root of the state. `ActTaken` finds a formal's capture and arguments
by the parameters' places, and a place of a name that is no root of the
state is unconstrained, so the formation of a write asks that they are
still roots (`State.formalsRooted`). `StoreChangeKeepsCovered` and
`WriteKeepsCovered` are proved. `EdgeActsCovered` is proved from the
statements it takes (`edgeActsCovered_of`), and `provedEdgeActsCovered`
in `Components.lean` applies it to their proofs.

Piece 2b is in three files. `Writes/Observations.lean` is about two trees
alone: where two contents agree at an observation and a part above which
both agree gets one new value, they agree at the observation after it
(`observe_set`, and `observe_range_set` for the elements of a range).
`Writes/Contents.lean` finds the written place's path in the root's version
(`version_written`, `slots_written`) and proves the root's agreement after
the write (`Rewrite.agreement`). `Writes.lean` puts the acts together.

Piece 9a is a fold over the entries of the call's row, and then one
comparison of the store before the call with the store after it. The stores
between two entries need not be typed, so it does not fold the lemmas of one
write over them.

- `CallWrites/Observed.lean`: two contents alike at each part one observes
  are observed alike (`observe_alike`, and `observe_alike_range` for the
  elements of a range).
- `CallWrites/Mixed.lean`: a value with the parts at some paths taken from
  another (`Mixed`), and that taking one more part always succeeds where the
  two values have one shape above it.
- `CallWrites/Places.lean`: what the frame of a return gives of a path of a
  root's version and of its place in the store, and that the version and the
  store after the call are alike where they were alike before it
  (`alike_after`).
- `CallWrites/Fold.lean`: after the row, each root's version is what it was,
  or the version before the call with the written parts taken from the store
  after it (`fold_reached`), by `writeThrough_contents` at each entry.
- `CallWrites/Roots.lean`: the reads a root no place is written through keeps
  (`reads_kept`), and STATE-1's agreement of a root after the call.
- `CallWrites/Stored.lean`: what a table row gives at the versions' operands
  is what it gives at the store's where the root is observed, so a version
  with a window put in keeps what the root's observations read.
- `CallWrites.lean`: the valuation, which gives each version the call makes
  what the store after the call holds of its root, a table row's windows one
  after another over it (`storing_step`), and `callWritesCovered`.

Piece 3 is proved in four parts, the answer to item 896's question
`split-extend`. Piece 3 gives the lemmas the other three share, each taking
a well-formed state (`WF`, the conditions of `State.WellFormed` one by one):

- `Extend/Base.lean`: what each condition keeps when a state grows, and
  that adding a node, a fact, an alias, a carried form or a root's version,
  and leaving a root, keep the state well formed. `Quiet` says that a step
  adds and leaves the roots, names, known formals and carried forms as they
  were.
- `Extend/Reads.lean`: the reads of a version, a root and a measure
  (`readVer_wf`, `readInto_wf`, `measureRead_wf`), and that the paths of a
  stored reference read nodes of the state (`targetsOf_ok`).
- `Extend/Writes.lean`: `write_wf`, and `writeThrough_wf` for a write
  through a reference and a call's effect region alike.
- `Extend/ValuesFor.lean`: `mapLeg`, `guardRead`, `mapSelections` and
  `mapAlternatives` for any map built so far and both values of
  `activation`, so that a call's continuation and a next header take them;
  and what names read with no request add, as a counted loop's header reads
  its endpoints (`valuesFor_empty`).
- `Extend/Entry.lean`: the entry state from its roots, which piece 5 proves
  well formed (`entryRoots_wellFormed`).

Piece 3b adds two files over them:

- `Extend/Acts.lean`: `actsExtend`, one lemma for each act, over lemmas for
  adding a typed relation, forming a reference or a range, placing a value
  and adding a branch's facts.
- `Extend/Call.lean`: `callExtends`, over the call's writes
  (`callWritten_inv`) and the reads of its referents (`callReadMap_inv`).

Piece 3d proves the join in two files:

- `Extend/JoinForms.lean`: each atom of a candidate form is a term a fact of
  the state may hold (`joinForms_ok`), so the bounds and carried forms a join
  records keep the state well formed (`joinBounds_wf`).
- `Extend/Join.lean`: what the join takes from its inputs is well formed and
  extends each of them (`base_wf`, `base_extends`), and so are the joined
  versions and values added to it (`versions_wf`, `places_ok`).

Piece 3c adds `Extend/Header.lean`: `headerExtends`, over one invariant for
the versions and summaries a header adds (`Made`), then its counted binder
(`headerValues_wf`) and its invariants (`header_wf`).

`transfersExtend_of` takes the seven clauses and nothing else, and
`transfersExtend` gives it their proofs, so `TransfersExtend` is proved with
no premise. The pieces that take it as a premise keep that form until the
composition applies it.

Piece 4 is proved in two parts, the architect's answer for the owner to
item 897's question `split-piece-4`. Item 897 supplied four corrections of
shared definitions and the lemmas in `ReadMap/Steps.lean` that 4a builds on
("Read maps of piece 4" above). Neither part needs the other's statement.

Piece 9 is proved in three parts, the owner's answer to item 902's
question `split9`: 9a and 9b prove the writes and the reads of a call's
continuation, and piece 9 proves `CallContinuationCovered` from their
statements and `ReadMapMeans`, the facts the continuation adds holding by
`coversUnder_callContinuation`. Piece 9b's proof takes piece 3's statement
as its premise, and `Kernel.provedCallReadMapAgrees` in `Components.lean`
applies it to the proof. `CallWritesCovered` is proved with no premise.

`join` is a composition of named stages (`StateJoin.lean`): `joinBase` takes
what the inputs share and the rest under each input's literal, `joinVersions`
makes the joined versions, `joinPlaces` the joined values of the places whose
inputs differ, and `joinBounds` the bounds and carried forms.
`StateProof/JoinStages.lean` says what each stage changes of the nodes,
roots, names, names of older values, facts, joins, known referents and
carried forms, and gives what `joinFormed` checks as propositions. A piece
that reads a join takes these lemmas instead of unfolding `join`. The stages
are the former body: `join` equalled it by `rfl` in
[run 51054437879](https://github.com/Ming-Research/Whitefoot/actions/runs/51054437879)
on `7bde0a4a7`.

Piece 6's implication is `joinKeepsCovered_of : JoinBoundsHold →
TransfersExtend → JoinKeepsCovered`, over the same valuation. The basis
keeps the input taken, every fact it reads being true there (`basis_kept`,
the one use of `theory_sound`, whose frame `ConstantsInStore` gives). A root of the join has the content and type
of the version that input passes, so it agrees with the stores as it did.
A fact is that input's own, or another input's under a false literal, or
of a joined value. The join makes a joined value only where that input
has a value of the place whose type's facts it holds with no condition,
which gives the joined value its content (`read_placed`, `measure_placed`,
`lengthPlace_facts`).
The premises `joinFormed` gained are used for the entry store's comparison,
the measures' range and the reads of a range formal's version.

Piece 10 needs no premise. No name is read through a map at an exit: the
exit's view binds its names itself, so `ReadMapMeans` does not enter. Its
last step reads a routed postcondition with each field binder replaced by
the payload field it binds. L7's `InstanceIsSubstitution` states that step
for the names of a call's instance. `RelSubstitution.lean` now proves one
simulation for both, `RelSubst.sim_of` over the assumptions `ReadSim`, and
`RelSubst.walk_of` for a range clause's binders. L7's lemmas are its
instances with their names and types unchanged. `RelSubst.holds_subst` is
the exit's: a clause that holds where its names are bound holds with each
name replaced by a term that reads the same content.

A piece reads what item 510 proved (`StateProof/Basics.lean`, the two
theorems) directly, as it does the lemmas of `Growing.lean` and
`Selections.lean` ("The value a referent read takes" below), and another
piece's statement only as the premise of an
implication: it proves "if that statement holds, this one does", and the
`StateProof/Components.lean` applies the implications to the proofs of
their premises.

Piece 11's implications are `uninhabitedBodyDerivesAll_of : TransfersExtend
→ UninhabitedBodyDerivesAll` and `localInvariantHolds_of : TransfersExtend →
ValuesForCovered → ReadMapMeans → LocalInvariantHolds`. The join case of the
first reads `join`'s own first recorded join, over the inputs the basis keeps
(`JoinStages.join_head`).
`TransfersExtend` gives the extension for each of those inputs and, where the
basis finds every input contradictory, for every input. It does not say which
input a valuation takes, so the proof reads that from the recorded join. The
second reads `coversUnder_addMapped` of `Basics.lean` directly. It supplies
the reads' fresh inputs to the covering valuation, so it carries `ReadsAvailable`'s read sources to that
valuation and proves that each use a relation makes reads one of the names
it reads.

Two items came before the pieces. Item 1212 corrected the three findings
in the shared definitions. Item 1211 has given `Describes` and `SymRun`
their form over several strands and the host's steps ("Several strands and
the host's steps"), and the twelfth piece, item 1649, has proved
`UntouchedKeepsCovered` over it.

**The value a referent read takes.** `mapSelections` and `mapAlternatives`
give a referent read its value for `valuesFor` (piece 4b) and for
`callReadMap` (piece 9b). `Selections.lean` proves once what that value
holds, for either `activation`, any later well-formed state and any two
stores, and names no call:

- `mapLeg_grow`, `mapSelections_grow` and `mapAlternatives_grow` say what
  each adds to a state (`Grow`) and to a map (`MapGrow`), and the
  `_inputs` lemmas which independent inputs.
- `mapSelections_value` takes, for each leg some use asks for, a `LegOk`:
  the leg's source in the store the use reads (`LegSource`), whose version
  agrees with that store at the reads the state keeps (`VersionOf`), and
  that the name the leg gives is free or names the same read (`NameFree`,
  `ReadName`). It concludes that each new fact is a type fact, that the
  mapped names hold the content the reference selects (`LegHolds`) and that
  a range's length is its number of elements (`LengthHolds`).
- `mapAlternatives_value` concludes the same of a reference of several
  paths, from one path taken. Where the state shows every path in its root's
  version (`State.alternativeReads`), the value is the read of the path
  taken, as `let c = r^;` has it, and is no input. Otherwise it is an
  independent input, whose content the lemma takes.
- `targets_grow` and `sourceAt_of_targetAt` carry a reference's targets and
  the place one names to a later state.
- `reqs` is the reads of a referent the clauses ask for in one store, with
  what their availability gives of it (`available_selection`).

Piece 4b shows `LegOk` for `valuesFor`: the versions at entry of the
activation, the kept positions of `knownSelection` and the names `readKey`
gives ("The values a point reads" above). For a formal's own whole selection, which its version may hold in
part, the parameter `P` of these lemmas is what the caller shows of the
content; piece 9b takes the observations the version agrees on.

**A fault in a shared statement or definition.** A piece that finds a
statement or a definition of part L8 wrong commits the counterexample to
`Fixtures/StateCounterexamples.lean` as a section of its own, makes the
smallest fix as a commit of its own, adds the fault and the fix to
"Corrections before the proofs", and reports it to the owner in a question.
A fault that is a defect of a rule of the specification is an ordinary
amendment on main.

`ReadyArrivals.lean` states STATE-1's coverage machine by machine, for any
code. A strand is `Ready` at a machine when the execution has not ended and
the strand has not completed, owes no release or end of life, and is in the
mode that executes its running frame's row; `readyOf` lists those strands
and lists exactly them where the strands' ids are distinct (`readyOf_iff`).
`readyArrivals` reads each ready strand of each machine of an execution as
an arrival at its frame's point, and `CoveredRuns` says that the state
derived for that point covers each, a point with no state covering none.
It and `arrivalsOf` read an execution's machines from its start through
`fromStart`, `Execution` listing them newest first, take each activation's
entry store and the edges its joins took from one pass over the machines,
`arrivalRecords`, keyed by strand and activation, and place each root by
`placesAt`: a reference parameter's referent where that reference pointed
at the activation's entry, and what an atomic statement's binding refers to
where the binding pointed as the block was entered. `ReadyArrivalsProof.lean` proves three closed statements,
listed with part L8: `ArrivalReady`, each arrival is a ready strand of its
machine; `ReadySinceArrival`, each ready strand arrived at its frame at
some step and its record has not changed since, a repeated arrival
counting; and `ArrivalsCovered`, where an execution's ready strands are covered
(`ArrivalsCoveredIn`) every arrival `arrivalsOf` reads of it is. The statements import no proof file, so a
statement that reads them needs none of part L12's proofs.

`arrivalRecords` keeps comparable data. The list `ArrivalState` maps each
strand and activation to an `ArrivalRecord` with its entry store, latest
point and a list of the predecessor indices taken at joins. These records,
the activations' witnesses and the machine form a key in
[`FactsClosure.lean`](../../../proof/Whitefoot/FactsClosure.lean). The key
keeps each strand's step count to recognize arrivals and reduces the trace
to its external history. This requires the history reading to depend only
on those events.

The closure checks every ready strand at each normalized machine and each
outgoing strand step, using the same checks as the first case's fixture
along one execution (`FactsStep.lean`). The comparison and normalization
are parameters. Machines that compare alike must normalize to the same
machine, normalization must commute with replacing the trace, and it must
leave reachable machines unchanged. Under those premises and the check
that steps are independent of the environment, `FactsClosureCovered`
proves `CoveredRuns` for every environment with every order open. A list of
keys that lacks one a step reaches, as where the search for its tree runs
out of fuel, makes `closedFacts` false and supplies no proof of coverage.
The first case and its guarded division variant instantiate the theorem
with `Machine.fixUp` and `Machine.sameKeyB`. The first case obtains
coverage of every arrival from `covered_arrivals`. The variant uses the
same checked keys for coverage and for the absence of redirected reads
at its division. See
[the proof and the distinct key count](../places-and-progress/FIRST-CASE-PROOF.md#the-facts-closure-as-built).

### Piece 8 split (item 901)

Item 901 merged the header clause's intermediate states ("The header's
intermediate states"), the two corrections of `UnwrittenKept` ("Agreement
across iterations"), and lemmas of the header's overlay in
`StateProof/Header.lean`: an overlay of a content on itself gives it back
(`headerOverlay_self`) and a pattern that names the whole root gives the
later content (`headerOverlay_of_nil_mem`). `HeaderCoversEveryIteration`
was left open there and is now `provedHeaderCoversEveryIteration`. The rest
of the piece is an interface item (item 1685) and five items after it, the
answer to the question `split-header-piece` on item 901. Each proves "if the named statements hold, this one does", as the pieces
above do, or its statement outright where it needs no open one.

The interface item corrected the definitions ("The header's corrections
before its parts (item 1685)"), stated the five parts in
`StateStatements.lean`, and proved in `StateProof/Header.lean`

    headerCoversEveryIteration_of : HeaderExtends → HeaderIterationsKept →
      HeaderSummariesAgree → HeaderBinderCovered → HeaderInvariantsCovered →
      HeaderCoversEveryIteration

`HeaderExtends` is piece 3c's. The composition does not take
`HeaderOverlayObserved`, `ReadMapMeans` or `ValuesForCovered`: the parts that
use them do. It carries across the parts what each would otherwise prove
again: the entering state's facts, joins and carried forms at each arrival,
from the arrival on entering the loop (`headerArrival_first`); that the header
adds no join and no carried form (`headerSummaries_joins`, `header_carried`);
and that a valuation which keeps the header's versions and summaries
(`KeepsHeaderValues`) keeps `SummaryFrom` (`summaryFrom_of_values`). The sizes
below are estimates except where the table says measured.

Part (c) is proved as `headerSummariesAgree_of : HeaderExtends →
HeaderSummariesAgree` (item 1744), and `headerSummariesAgree` gives it the
proof of `HeaderExtends`, so its row in `theorems.txt` is `proved`.

| Part | Statement and file | Premises | Route and lemmas | Lines |
| --- | --- | --- | --- | --- |
| (a) | `HeaderOverlayObserved`, `StateProof/Header/Observed.lean` | none but `StateLaws` | Proved (`headerOverlayObserved`) in two halves, "The overlay's observations (item 1742)": the overlay is a `Mix` of the two contents (`overlayPlace_mix`), and every `Mix` is observed as they are (`observe_mix`) | 1,229, measured |
| (b) | `HeaderIterationsKept`, `StateProof/Header/Iterations.lean` | `HeaderExtends`, (a) | Proved from its premises by `headerIterationsKept_of` ("Part (b) as built" below) | 1,143, measured |
| (c) | `HeaderSummariesAgree`, `StateProof/Header/Summaries.lean` | `HeaderExtends` | The valuation is `HeaderInfo.atArrival` of `SummaryInputs`, whose supplied names `HeaderInfo.formedIn` keeps new: `evalAll_supply`, `supply_own`. Each summarized root's version holds the summary's value, the stored reference, by `summaryAgreement`. The facts added are type facts: `typeFacts_hold`. The summaries and their inputs are nodes by the folds of `headerBases` and `headerSummaries` | 600 to 900 |
| (d) | `HeaderBinderCovered`, `StateProof/Header/Binder.lean` | none: proved outright (`headerBinderCovered`) | `BinderHolds` gives the binder's content and `NextBinder` its bounds; `DerivesSound` gives `lo <= hi` from the entering state (`headerCounts`). The endpoints' integer type is `HeaderInfo.formedIn`'s. The part relies on two of its clauses on the binder's root: that it is no known formal's (item 896), without which the binder's name would read a formal's referent, and that no version at entry of it is left. `evalAll_supply` gives `KeepsHeaderValues` | 1,034, measured |
| (e) | `HeaderInvariantsCovered`, `StateProof/Header/Invariants.lean` | none: proved outright (`headerInvariantsCovered`) from the proofs of `HeaderExtends`, `ValuesForCovered` on `headerValues` and `ReadMapMeans` | `headerRejection … = none` gives each batch derived in `baseBatchState` or `nextBatchState`; `DerivesSound` and `coversUnder_models` make it true in the arrival's point frame; `ReadMapMeans` moves it to the header's values. `ReadsAvailable` is applied at the given `FromHeader`. `header` applies `valuesFor` once and adds the clauses. "How (e) is proved" below | 953, measured |

**The overlay's observations (item 1742).** Item 1685 planned (a) as one
induction over the observation's path and the written pattern. Two facts
stand against that route, and neither against the statement:

- The pattern and the observation can reach one part at different types.
  Nothing in `StateLaws` keeps the fields of two variants in different parts,
  so a loop may write a field of variant `A` where a region reads one of
  variant `B`. `Mix` therefore names no type: each part of the overlay is one
  content's or the other's, or mixes both contents' values. Its own tag and
  number of parts are those of one of the two contents, and the other need
  not have parts at all, since a part taken from the later content is empty
  where that content has none there.
- The mark of an element does not say where the element before it ends.
  Layout words may stand on both sides of the boundary. `observe_divides`
  takes each element's list off the front with any rest behind it, by which
  the boundary is known. It leaves out a group, whose list does not give its
  number of elements (`UncountedGroup`). A region has a group at most once,
  and never below several elements (`regions_divide`), so nothing follows it
  and both lists end together.

Two contents whose groups are observed alike may still select an element at
different positions, so an element of a mix is compared at the position of
the content whose tag it has (`index_mix`). Part (b) takes the
statement and, for an overlay's number of parts, `overlayPlace_mix` with
`Mix.header`. `Mix.at` (the parts along any path mix too), `Mix.at_same`
(where both contents have one part, so does the overlay) and `Mix.self` serve
a proof that needs more of an overlay.

**Part (b) as built (item 1743).** `headerIterationsKept_of` has the type
`HeaderExtends → HeaderOverlayObserved → HeaderIterationsKept`. The statement
needed no correction. The `proof` check accepted the proof, before it took
`versionName` and `versionStep` from `Summaries.lean`, in
[run 51121582765](https://github.com/Ming-Research/Whitefoot/actions/runs/51121582765/job/157868346258)
on `474cd4aba`. `headerIterationsKept` gives it the proofs of both premises, so
the statement's row in `theorems.txt` is `proved`.

- What `UnwrittenKept` says of one root composes across iterations, so it
  holds between the arrival on entering the loop and every later one
  (`fromFirst`), for written and unwritten roots alike. Owned contents compose
  by the conjunct over every earlier content. A change of presence needs
  `HeaderInfo.replacesBinding`, whose `[]` pattern makes the overlay the later
  content.
- The folds of `headerBases` and `headerSummaries` give each root that no
  summary gives either its entering version or the header's version of it
  (`root_cases`). About 400 lines give this and what is read of
  `HeaderInfo.formedIn`.
- (a) is used once, for a formal's written version at the first arrival; the
  composed relation carries it to the others. A written range also needs its
  overlay to keep the number of parts (`headerOverlay_count`).
- `frozenIndex_eq` does not give a formal's positions. It asks for equal
  contents of every parameter, and a parameter with no version at entry in the
  states can still have a content in the arrival's own arguments.
  `frozenIndex_typed` asks for equal contents only where the version at entry
  has a type.

**How (d) is proved (item 1745).** The statement held as item 1685 stated
it. Three steps the route above does not show:

- An iteration keeps the content of an endpoint's root. `NextBinder` says the
  loop does not write it, and `UnwrittenKept` then allows a change only to a
  root the loop summarizes. The endpoint is not one: on entering the loop its
  root holds an integer, and `summaryAgreement` holds only of a reference
  (`not_summarized`).
- The type of the binder's next value is not a consequence of its bounds:
  `StateLaws` does not say that every integer in a type's range is a value of
  the type. It comes from the next-header input, which covers the arrival and
  holds a version of the endpoints' type at the root of the next value, by
  `HeaderInfo.formedIn`.
- The endpoints are read with no request of a referent, so each read adds at
  most the whole value of its root's version, and the valuation that covered
  the arrival before the reads covers it after them (`valuesFor_reads`). The
  proof therefore takes no `ValuesForCovered`, whose general case is over
  requested reads and entry versions. From piece 3c it takes the lemmas under
  `HeaderExtends` (`headerSummaries_made`, `headerValues_wf`,
  `valuesFor_empty`), which give the names the header adds as well.

**How (e) is proved (item 1746).** `headerInvariantsCovered` has the type
`HeaderInvariantsCovered` itself. It uses the proofs of `HeaderExtends`,
`ValuesForCovered` and `ReadMapMeans`. The route is the table's. Four things
it does not show:

- `HeldAt` and `valueReads` asked more than the reads need. Where a name's
  root held a reference of one path, both asked that its target hold a value
  now, even for a clause that reads the target only at entry. The incoming
  edge's `ReadsHeld` need not give that, since that edge's version of the
  reference may name no one target. Both now ask only about each name's own
  root. The referents a clause reads are among its own reads
  (`Stated.rootReads`), which `readsFor` holds, and `ValuesForCovered` takes
  them from `ReadSources`. `EntryReferent` has a consumed target and a clause
  that reads it at entry alone. Its guards on `heldAt` and `frameReads`
  failed with the old definitions
  ([run 51212351946](https://github.com/Ming-Research/Whitefoot/actions/runs/51212351946))
  and pass with the new ones
  ([run 51212348444](https://github.com/Ming-Research/Whitefoot/actions/runs/51212348444)).
  A clause that reads the target now is still refused there.
- The statement failed for a counted binder at a root the entering state
  already has with another type. The header gives that root a version of the
  endpoints' type, so another name that reads it changes type, and an
  invariant derived with the old type need not hold with the new one
  (`BinderRootType`, whose setting is not shown to meet `StateLaws`).
  `HeaderInfo.formedIn` now asks that a version the entering state gives the
  binder's root has the endpoints' type. Without that condition the header
  was formed and its fact failed
  ([run 51217521027](https://github.com/Ming-Research/Whitefoot/actions/runs/51217521027));
  with it the header is refused
  ([run 51217515741](https://github.com/Ming-Research/Whitefoot/actions/runs/51217515741)).
- The batch's frame and the header's give the binder one content at two
  places: the batch reads the lower endpoint or the next value, the header
  the binder's own root. No clause tells them apart, because the content is
  an integer and selects no referent (`Meets`). `reroot` moves the batch's
  frame to the header's places before `DerivesSound` is applied, which
  `Models` allows, since it does not read them.
- A name whose root the entering state does not have is a constant in both
  frames: the base batch read it at the arrival on entering the loop
  (`headerArrival_constant`).

## What the checks cover

In [run 48980342995](https://github.com/Ming-Research/Whitefoot/actions/runs/48980342995/job/150651482111)
on `5484fae9c`, the coverage guard in `States.Bump` failed. The call now
supplies the written reference parameter and its type. This activates the
carried `Pair` invariant through `invariantPositions`. The former return
`(7, 2, 0)` meets the written postcondition `lo >= 5` but violates
`lo <= hi`. The fixture keeps that arrival and requires the invariant
to be its sole failed fact. In the positive case `hi` stays 8 while
`lo` changes from 1 to 7. The two negative controls still change the
unwritten field to 9 and keep the pre-call version respectively.

In `States.Unnamed` the requirement reads `p^.lo`. The former probe
checked a list of paths and obtained `h = 9` for `p^.hi` from the
entry version. The revised probe checks the complete normalized
requirement in `FormalReads` and the same result 9 from an independent
input. It checks the input against the store and the history at that
read. Supplying 1 instead of 9 or dropping the validity of `p` fails
the input check. The false bound `hi <= 3` now uses `h` itself.
This keeps the failure about the value 9 when the private name of
the selection used for `lo` changes. The rule for taking this value
separately is STATE-6.

### The probes

`proof/Fixtures/States.lean` builds states by the library's rules over a
setting of its own and checks with `#guard` that a witness valuation covers
the arrival, contents and facts together, and that a wrong state is not
covered: F2, F3 and F4, the exchange, #216, STATE-6's unnamed path, SKELETON.md's
S2 (both arrivals, and the state keeping `s.count ↦ c1` on e), J1 (a join's
input check and a state form whose margin is 0), a call whose effect row
writes a path, an exit's view (`exitView`: the result and a parameter the
body set read as a postcondition reads them, the view describing the frame
of the return and deriving the postcondition, while the exit's state and a
view reading the parameter's current version do neither), and a routed
postcondition's state at an exit (`exitState`: the returned value on its
route, each binder at its payload field, and a state reading the binders
from swapped fields not describing the frame). Its guards also check that
the probes' states and steps meet the formation premises, and decide each of
`TransfersExtend`, `ReadMapMeans`, `ValuesForCovered`, `ValueActsCovered`
and `EdgeActsCovered` at one instance where it
holds and at one where a dropped hypothesis makes its conclusion fail.
F3 checks `heldAt` and `frameReads` at both the base and next batch.
The exchange checks the same two decisions on bindings. `Bump` checks
the reference's selection and both stores at the call. `ExitView` and
`OnRoute` check the return reads, the latter with its payload binders.

`proof/Fixtures/JoinPartBounds.lean` holds the probes of the bounds of parts:
a payload's bound under its variant, over the inputs that may hold it, and the
state that records it with no variant, which does not cover an arrival at
another variant; the order of two fields; a delivered container's length below
a parameter; and which part stands for a value two fields pass.
`proof/Fixtures/JoinRunLengths.lean` holds those of the length of a joined run
reference: two joins whose inputs' runs are each at least `n` long, over which
the sum of the two lengths is derived, an input that states nothing of its run,
over which it is not, and a length no input names, which is no place.

In `Interfaces`, the checked rewrite of the exchange's length comparison
succeeds once. That same body holds for the mapped array of length 3 and
fails when only that array is shortened to length 2. The two examples prove
`ReadMapAgrees` and its negation respectively. Omitting a mapping is a
separate check of rewrite failure. The read and branch examples also
establish `ActOutput` for their coverage witnesses.

[Run 49657154611](https://github.com/Ming-Research/Whitefoot/actions/runs/49657154611/job/152945577752)
on `9756ef43a` showed that the earlier probes accepted both a transfer
dropping J1's carried relation and a request with an unmapped name.
`extendsB` now checks carried inclusion on ordinary transfers, including a
local invariant after J1. A join input uses `ExtendsWhere` with the selected
input's condition. For the ordinary names in the exchange,
`valuesForHolds` requires each requested mapping, the source and target
frame entries, their types and the actual node contents.

### Clause formation controls

`ParamType` supplies a frame with the wrong parameter type. Its original
`True` variant is also absent from the declared `Insn` type. Keep the
argument check by itself (`argumentsFormed`) and the original semantic
comparison. Full formation fails for that variant and succeeds for
`Branch`. Likewise the original `OverlappingActuals.forwarded` observes
both stores through a read-only formal. Keep the two raw observations,
but reject full formation because the entry spelling needs a written
reference. Check formation on the current read alone and on both reads
in a call that writes 9 over 9. In the latter, the enclosing activation's
entry still holds 7. Check separate inputs and actual publication.

### The counterexamples

`Fixtures/StateCounterexamples.lean` holds the instances described in
"Corrections before the proofs" and "Three findings reproduced and corrected
in item 1212". Run 48532061884 on `40626b2ba` built the
return type, invariant, header and referent instances. On `e9525aa9c`,
run 48532055056 failed the converted guards for `ConditionalFact`,
`ArmOverUntaken`, `UntakenOwn`, `UntakenRange`, `EffectContent`, `JoinedUnheld`,
`UnreadPart`, `IllTypedFrame`, `IllTypedReferent` and `IllTypedEntry`.
Run 48962819752 on `34e7dcd2d` also failed the guards for
`ConsumedBinder`, `ExitResultContent`, `ConsumedNext`, `ReferenceRoot` and
`ShadowedConstant` on the earlier model.
Run 48963639384 on `29b9043c4` built `UnmappedReferent`, `CapturedName`
and `EntryValidity` on the earlier model. Run 48964681451 on `48d467b73`
built these examples and all the corrected guards together.

`LaterIndex` checks the full lists from `owedAtExit` and `owedReads`, and
that `owedAtEntry` is empty. In both lists the dereference of the entry
parameter precedes the indexed read, each exactly once, and `owedAtExit`
then owes the routed clause. All three obligations come from postcondition 0.
In the second range's upper bound both reads have the first binder in
scope. The direct subscript has no binder.

`EqualExtents` also forms two adjacent ranges with a shared endpoint read
from a parameter holding 1. Writing 0 to the parameter changes its version.
The checked rewrites still give both lengths as 1 and the first elements as
3 and 7, at the original physical slots. At the call boundary, for a named
argument and a temporary alike, the examples derive the required selection
from `ArgsBind` and `ReturnArgs` and refute each premise for a different
slot and for reversed slots. Removing only the caller's validity also
refutes `ArgsBind`. `ReturnArgs` compares the captured contents and types.

### The symbolic code of a source

`srcCode` gives a source, read from its derivation tree (`readSource`), a
`SymCode` whose points are the rows' points (`SourcePt`), with the points
the walk passes without a step, and whose edges are those `sourceRowWith`
takes, production by production, each edge's acts in the order the row
makes its steps:
- `let` of a value, of a declared call's result, of an object `shared_new`
  creates or `shared_share` shares (a value of its own), and of a starting
  call, whose arguments the start evaluates and whose result its join point
  (phase 5) binds as a value of its own;
- `let` of a result list: once the call has returned (phase 1), a root of its
  own holds what it returned while each result is read as a field and bound.
  `CallInfo` has one result, so the setting gives a function of several
  results a struct type with the results as its fields, the shape
  `packResults` gives the machine's value, and its postconditions read them
  as those fields;
- a propagation, tested at the point that has the operand's value: edge 0
  knows a success, reads its payload in the same way and binds it; edge 1
  knows a failure and goes where the return it makes goes (`leavesVia`), and
  is missing where that return ends the activation at once [ERR-3];
- `set` of a binding, of a part of one, and of a place reached through any
  reference, whether or not the code knows the root it refers to;
- an object's creation or share as the value of a `set` or a `return`, which
  phase 1 stores or returns, and of a delivery, written to its receiver;
- an expression statement, a call it starts going on with the statement
  after it, a conditional, an ordinary loop, `break`, `continue` and an
  invariant statement;
- a return of one value or of a list, where its activation goes on: to the
  join of the calls it started as whole statements (phase 9), then to phase 4
  with the consumption of each value the return releases;
- a counted loop: the preheader enters the header (phase 2) with the
  captures and the binder declared; the header's two edges carry the
  binder's facts (`Act.binder`); the update (phase 3), a next-header input,
  writes the binder the `+` row's result, so `Counted.next` is the binder's
  own root;
- an atomic statement: the edge into its block reads the handle, gives the
  state a root of its own (`Act.atomic`), forms the binding's reference to
  it and adds the guard's fact; a `set` through the binding writes through
  the reference; the block's end (phase 7) ends the state's scope;
- a statement that leaves an atomic block before its end: the edge that
  evaluates its value and ends the block's bindings, the statement's
  completion (phase 12), which ends the state's scope, and the leaving
  statement's own edge from there (phase 13) [SHARE-2, STOR-3]. A return, and
  the return a failed propagation makes, then joins the calls the activation
  started (phase 14), where the function starts a call as a whole statement,
  and goes on as at phase 9;
- a `match` whose every arm is a variant, an integer literal, a const of an
  integer type whose value `RowParams.constant` gives, or `else`: one edge for
  each arm, with the arm's fact (`Act.arm`), a const's the same as its
  value's literal. An arm's payload
  binders read their payloads from the scrutinee's own place, so that a
  binder is one value with a later read of its payload by that place; a
  scrutinee that is an operation's or a call's result is held in a root of
  its own until they are read. A `move` consumes its binding after the reads.
  The binders of an arm with no statement leave the state on the arm's edge.

A place's steps are a field, an enum's payload field, each a step of the
path, or a subscript, whose offset is read first.

A borrow of a run of elements, `&v[lo..hi]`, evaluates its base, then `lo`,
then `hi`, and forms the reference with its length `hi - lo`
(`Act.formRange`) [REF-4]. A part of another run, `&part^[lo..hi]`, names
that run as its parent. `Act.formRange` states the root and the path the
storage lies at. Where the parent was bound by a delivery, where its
reference is bound again or where it lies below a subscript, the code does
not know them, and `Act.slice` takes them from the parent's reference value,
one target for each of its paths. The parent of a slice may also be a
reference to one place that has a range, such as an array: in
`let slot = &part^[i];`, `&slot^[lo..hi]` is a run of the element `slot`
refers to. Where the base lies further below what the reference names, as in
`&slot^.cells[lo..hi]` and `&part^[i][lo..hi]`, or below a reference a loop
binds again, a reference of its own to that base is formed first
(`Act.refPart`, `runActs`), and it is the slice's parent. A separate captured
form for a run inside a selected element would add a case to each definition
and proof that reads a capture, and would leave the run below a rebound
reference without a form. An arrival lists
each run its edge forms with the
state that forms it (`Arrive.formed`), and its elements are computed from the
base and the endpoints there (`Wit.withRuns`), so that the comparison with
what the machine stored sees a wrong range. The run's length is no value of
the witness's: the state reads it off the reference (`extent`).

### Lengths, elements of a run, unbound handles and parameters bound again (item 1843)

**Measures.** `RowParams.measure` says how a place that ends in a measure is
read [MSR-1, OP-15]: a constant of its type, the number of elements of a run,
or a word below the place. The row reads only that word, or the reference to
the run, and never the whole value. `Act.measureAt` reads a constant or a
word along a place, `Act.measureThrough` one along what a reference value
names, and `Act.lengthOf` the length of the run it names. Where a function's
row names only the measure, as `reads(h.cells.len)` does, no read of the whole
value is the version's, so both ask whether the measure is
(`State.measureKnown`) and take it of a private value that no name of the
program has. Below a reference this is asked at each place the reference may
name; an element of a run still needs the run's own place known. A formation
publishes that the run's length is `hi - lo`, so a state derives the length
from its facts of the endpoints. Two reads of one measure in one version are
one value.

**An element of a run.** `&part^[i]` refers to one place, selected through
the run `part` captured. `Capture.element parent below` keeps the parent's
reference value and the path below it, whose first step is the offset. The
target still states the root and path of the run's array, so a write through
the reference reaches the array's version at the captured slot
(`Capture.source`, `Capture.below`), as a write through the run does. The
parent may also be a reference to one place that a header saved, and the path
then begins with any step. Below a run it begins with the offset. A header
that such a reference reaches keeps it as the holder's saved reference. Where
`part` is a parameter, the element is a place of the root `part^`, whose
version holds the run's own elements, and a read through the reference is a
read of that version at the offset (`State.refReadAt`).

**A range step outside a borrow.** In `v[lo..hi][i]` the step forms a run of
its own, a reference value no name of the source stands for, and the
subscript selects one of its elements [OP-4, REF-4]. A read, a write, a
borrow and a length go through that run. A loop header counts a write of such
an element as a write of the array at an element.

**A handle no binding takes.** A whole statement `shared_new(...)` or
`shared_share(...)` keeps its handle in a hidden slot and releases it at
phase 15, the statement's end [STOR-3]. A result list that makes a handle
evaluates its expressions one at a time from phase 20, in written order, each
into a slot of its own, and phase 17 returns them.

**A parameter bound again.** The root `a^` of a reference parameter stands
for the place the caller passed [REF-1, STATE-6]. `placesAt` reads that place
from the activation's entry store, so `set a = b;` leaves it where it was. An
atomic statement's binding has no value at entry, and an assignment in the
block can point it elsewhere, so the record of the arrivals keeps where it
pointed as the block was entered ([1911](LEAN-L8/1911.md)).

`Fixtures/MissingStepsTesting.lean` and `Fixtures/UnboundHandlesTesting.lean`
run programs over each of these and compare them with their states. They
also give each comparison a wrong input that it must report: a state without
the fact of a run's formation, a run formed with a wrong endpoint, an element
reference without its run, a part of an element taken of another element or
of no array, a parameter's referent placed by the current
store, and a handle that is not released.

### Calls, references and scope ends

A call of a declared function, a function of the source or one the rows
carry out as an operation, such as `std::process::exit_status`, is a call
[CALL-6]: its arguments' acts, then its continuation, its result a value of
its own unless an operation table row gives it. The exchange,
`swap(first: &p, second: &q)`, is no call: it reads both places and writes
each with the other's value [OP-11]. A loop's header lists both, and a third
place of the same root keeps its value. `Act.row` is used only for the
operation table's rows. An atomic statement whose guard calls a declared
function has no edge, though the rows carry it out. Nor has a call in a result
list, or a call of a supplied or host function that the rows make through its
instance (`RowParams.target`), though the rows carry these out too.

A return, and a propagation's failure, that ends its activation at once has
an edge of its own to an end of the symbolic code (`ExitPoint`,
`SymEdge.exitPoints`): the point after the acts that evaluate what is
returned, with the name of that value. A call the row makes in place, as in
`return std::process::exit_status(code: 0_u8);`, has its continuation before
it. No machine arrives at an end. `CodeFormed` speaks of the acts on the way
to it, and an end's obligations are derived in its state. A return that
releases values, joins contexts or leaves an atomic block passes the phases
that do so, and its end comes after them.

`incompleteFlow` names each point a run may reach from which the code lacks a
state or an edge its row takes, a returning row's end among them, so it also
finds what no run of a test
program reaches. `Fixtures/StatementStepsTesting.lean` runs both checks over
these statements, and `Fixtures/LeavingAtomic.lean` over those that leave an
atomic block.

A place reached through a reference is written, read or referred to again by
the reference's value (`Act.through`, `Act.readThrough`, `Act.refPart`),
whether or not the code knows the root it refers to. A value `if` or `match`
has the edges of its statement form, and a delivery binds the initializer's
name on its edge to the point after the initializer [GIVE-1]. A destructuring
reads each field it names and binds it.

**References a loop binds again.** The source alone gives a header its
holders, the reference variables that a path to its next header rebinds, and
the changes on those paths (`OpenHeader`). What each holder may refer to
comes from the states (`FnCode.settle`): each round computes the function's
states under the summaries so far, reads the locations of each holder in
the entering input and in each next-header input (`State.locations`), and
joins them root by root as REF-1 says (`joinLoc`). All headers of a function
grow in the same round, so a rebinding in an inner loop reaches the outer
header, and the rounds end when none changes a header. `FnCode.settle` states
the bound on their number and why it suffices. A function with no holder is
built once, without states.

A separate analysis of locations over the source would write the rules for
joins, aliases and parts a second time, and the two could disagree. Part L4's
analysis reads another description of the program, and nothing yet shows that
the two descriptions agree. The places below a known prefix cannot be listed,
since a recursive type has no greatest depth, so the header keeps the prefix.
What a write changes below it is found in the entering value, which is finite.

The rounds derive nothing from a state's facts, so they may keep a join input
that the final states leave out as contradictory. The settled summary then
describes at least what each input that is not contradictory brings in the
final states. `summaryGaps` checks that inclusion for every program the
fixtures compare and every case of the fragment, and that no function is
among `SrcCode.unsettled`, those whose rounds reach the bound.

A holder that some input gives no known place, or a place below a root that is not live
at the loop, gets no summary, and a use of it before the loop's next
rebinding is then not formed.

A write or a call through a reference whose place the source does not give is
listed at the header with the places the reference has where that statement
stands (`HeaderLoc.changed`), and not with those the header gives the holder,
which the iteration may have rebound before the write and bound back after it.
Below a run the change is of the elements at any subscript and keeps the
fields below them apart. Below a cover it keeps the three parts STATE-5
compares: the known prefix, an unknown tail that may be any path, and the
steps the write or the reference adds after the tail (`ChangedPlace.above`
and `ChangedPlace.path`). A holder's own description at a header ends at its
tail [REF-1], so steps are added only by references formed from it and by the
written place.

The overlay reads such a place in the entering value. It walks from the
prefix to every value below it (`valuesBelow`), by the fields and payload
fields `partSteps` lists for each type and by every slot, and takes the
written part below each. The walk is over the value and not over the type, so
it has no depth limit. `StateLaws` asks that `partSteps` lists every field and
payload field, since an omitted one would hide a changed part.
`ChangedPlaceCoversTail` states that no path the tail may stand for is missed.

A payload step in a changed place names a part only where the value holds the
step's variant, for a known place and below a tail alike: a write through one
variant leaves what is read through another variant unchanged. The value holds
the written variant when the write is made, and a change of the variant is a
write of the whole enum, a changed place of its own. STATE-3 states this
reading, and OWN-7 still has the payloads of two variants overlap, for
validity and for permission.

`Arrive.passes` gives the header an edge passes, the state that enters its
loop and the state the edge brings there, each a point with its acts.
`Wit.after` computes the values of the header's summaries, choices and
subscripts from the state the edge brings by `HeaderInfo.withSummaries`, the
definition the proofs use, before the header's own values change. STATE-1's
check takes a holder's reference from the store. Each comparison of a run
therefore also decides `Arrive.summariesHold` at every header passed: the
reference the edge's own state gives is the stored one, at a place the header
describes.

`Fixtures/ReboundReferences.lean` and the groups `formedAgain` and
`reboundInLoop` of `Fixtures/PartEdgesTesting.lean` compare runs of such
programs with their states. They also alter a settled header and ask that it
is reported: a root dropped, a prefix too long, a write left out, a write's
places taken from the header, the previous iteration's reference given to the
choice, and another place formed on the edge into the header.

**A step that is not formed.** `State.placesKnown` asks that every path of a
reference value ends in a place, and the acts that read, write or form through
the value ask it, as does a call of its reference arguments. `unformedSteps`
lists the points whose transfer is not formed. `Reader.Accepts` and
`secondCaseChecks` ask that there is none, since nothing proves that such a
point's state holds at an arrival. The theorems over accepted programs
therefore say nothing of a program with a step these definitions cannot
express, though the draft may accept it. In the kept cases the condition
refuses only programs whose reference names a binding that has left scope.

**A bound of an array's elements.** The read `counts[1_u64]` of an array that
`array_filled` made of 2 derives no bound: the second case's setting publishes
no element fact of `array_filled`, and its interval theory reads relations
only. This holds with no reference and no loop, so it is no defect of the
summaries.

A `move` out of a field, a payload field or an element cannot read and
consume the part alone: the root would hold a value with a part missing at
the next arrival, and `StoreTyped` asks for a value of its version's type. In
an in-place update, `set s.f = g(old: move s.f);`, the owner stays, nothing is
released, and the call's result fills the part [OP-12]. Elsewhere a move out
of a field ends the whole owner, whose other parts are released [WIN-3,
OWN-17], on an edge to the statement's second row.

After an edge's other acts, each root that leaves scope on it leaves the
state (`Act.leave`), by STATE-3's line "A root that leaves scope [REF-2] has
no version in the state from then on": each binding in scope at the edge's
source and not at its target (`leavingRoots`), and an atomic statement's
state on the edge that ends its block, which SHARE-2 says leaves scope there.
A return leaves nothing: the exit's state keeps the parameters. Without the
scope end, a state after an atomic statement would keep the object's state
with the content the statement wrote, which another strand may since have
written (`Fixtures/FirstCaseStates.lean`, the first control).

Each arrival (`Arrive`) records the join input and the returned result.
`Arrive.writes` records each write of the edge's call by the reference value
the callee writes through. Each version the write makes takes what the store
holds of its whole root after the call (`CallInputs`), and the arrival finds
those roots among the reference value's paths (`writtenRoots`) in the state
just after the call (`Arrive.called`). The state of the point the edge
reaches need not have the reference, as where a loop ends in the call and the
edge passes the loop's header (`callAtLoopEndProblems` in `Runs.lean`). A write through a reference to a
run is recorded as any other. A call whose row writes a selection of its
place has no such record, and `unformedCalls` lists it.
`Arrive.owns` pairs each other value the edge makes, including each
version with no cases, with its root. These include an object's handle, a
starting call's result, an atomic statement's state, a header's versions
and a counted binder. `Arrive.withHeader` records the length of the edge's
list in `headerStart` as it appends the header's entries. The monitor sets
the prefix before checking `reads` and the suffix before checking
`afterHeader`. With no header it sets the whole list before `reads`.
A root that stands for what a reference refers to is named
`x^` after the binding `x` that holds the reference, so `referentBinding`
gives `arrivalsOf` the `referent` that `placesAt` reads, a parameter's in the
entry store.

### The requirements of a call `spawn` starts (item 1837)

REL-3 owes a callee's requirements at each call, in the caller's state before
the call's transfer, and WAIT-3 has the starting strand evaluate a started
call's arguments. So the start owes them. A binding statement's join only
brings the result and the postconditions [CALL-6], and a whole-statement
start never brings any.

Run 51312686021 on `4144b5de1` printed what the checks of
`StateAcceptance.lean` found in ten programs, and showed two faults:
- The code did not record the call at its start, so `missingCalls` named every
  start, the first concurrent case's among them.
- `callRejections` derived a bound start's requirements at the join. In this
  program nothing is known of `a`; `gate` ensures `out <= x` and `out >= 5`, and
  `need` requires `v >= 5`:

      let p = spawn gate(x: a);
      let q = spawn need(v: a);
      let s = p;
      let t = q;

  The start of `need` cannot derive its requirement. The check found no
  rejection, because the join of `gate` comes before the join of `need`.
  Recording the start alone would have accepted it.

The edge of a start now carries the call it starts, with the acts that
evaluate its arguments (`SymEdge.start`), and `SrcCode.starts` lists them. A
start changes nothing the caller knows, so it is no form of `Into`, and the
transfers and the statements over them stay as they were.
`SrcCode.owedCalls` lists every call that owes requirements, the ordinary
calls' continuations and the starts. `callRejections` and `missingCalls` both
read it, so a call that counts as recorded is also checked.
`Fixtures/StartedCalls.lean` holds the program above, starts of both forms
whose requirement holds and does not, and the first concurrent case with its
two divisions.

### The runs of the fragment over L2's rows

`SourceStates.lean` instantiates `srcCode` for each case's source: typing by
`FnInfo`'s binding types and `exprTy`, the declared functions the source's
functions and `exit_status`, and the relations by `fnRelations`. Its setting extends L7's `fragmentSetting`
(`FragmentRelations.lean`) to a `StateSetting`.
`Runs.lean` runs every run and accept case of `proof/fragment-cases.txt` on
the rows, whatever relations it writes, and decides STATE-1 at every arrival.
The valuation is a witness the run gives: each parameter's value at its
activation's entry for its entry version, each call's returned value and
each header version's content in the current iteration for the values of
their own, the content of each other version with no cases an edge it took
made (`base`, which the first case's object state needs), and the input
each join last took. A root that stands for what a reference refers to is
placed where the reference pointed, a parameter's at the activation's entry
and an atomic statement's as its block was entered (`placesAt`), and the monitor reads the
state under any state setting, the fragment's or the first case's. STATE-1 says some valuation
exists, so a failure may lie in the witness and not in the state. An
arrival whose activation's roots hold the same contents as the last arrival
decided at that point, under the same witness, is decided by that decision.
An arrival over a pair of points the symbolic code has no edge for fails the
case, so a construct the rows execute and the symbolic code does not give
(listed above) would show as a failure. The stage
prints how many cases the monitor ran beside the run and accept cases run,
and fails where they differ.

It also decides, at every point of each case's symbolic code, the premises
`StepStaysCovered` takes: the code's order (`SymCode.orderedOn` over the
code's points), the formation of each point's transfer in the states before
it (`SymCode.formedAt` checks acts on the next-header edges,
`SymCode.temporariesKept` checks that no edge binds or divides a reference its acts
could have ended, and `Into.formedIn` checks each act in the state the acts before it leave,
`joinFormed` at each join, `HeaderInfo.formedIn` at each header and
`CallInfo.formedIn` at each continuation), and `State.WellFormed` of each
point's state. `firstCaseProblems` checks those premises once on the
symbolic code shared by both schedules of the first concurrent case,
including `Act.formedIn` of `.atomic` and `.leave`. It reports the number
of points checked and uses the same state table for both walks.
The edge retains the predecessor and acts for each local
invariant, and for the batch at each header input. The monitor decides
`heldAt` for the names and `frameReads` for `readsFor` in the incoming
point frame, after installing a call result and before replacing the
previous iteration's header values. Invariants following a header read
the new values. Each edge's two groups and each entry have separate
cache keys, with the same witness and root comparison as STATE-1. The
postcondition monitor checks its root reads in its return frame. A failure
is reported as an uncovered arrival or a failed postcondition.

Run 48964681451 on `48d467b73` passed with no uncovered arrival or
failed premise. The timing probe in run 48964678968 on `a3e9a61db`
printed the counts and timing as its only two problems. The monitor
ran all 91 run and accept cases and decided STATE-1 at 10,000,493
arrivals. It reused an earlier decision at the same point for 9,999,992
of them. Order and formation checks covered 929 points in 17 ms.

The merged monitor, main's generic one with this item's read and premise
checks, decides the counts below over the same cases (run 49634741363 on
`196cf3b19`), and `fragmentMonitorTotals` recorded them. They group the
comparisons by the transfer that made each version.

| Transfer | Contents compared |
| --- | --- |
| entry | 247 |
| binding | 498 |
| write | 62 |
| write through a reference | 0 |
| join | 3 |
| header | 232 |
| call | 136 |

The facts it evaluated, by STATE-2's row:

| Row | Facts evaluated |
| --- | --- |
| a value's type | 3,507 |
| a read of a measure | 0 |
| an application of an operation table row | 44 |
| a branch's condition | 326 |
| a selection's arm | 0 |
| a function's entry | 147 |
| a reference's formation | 0 |
| a read of a constant | 0 |
| a join | 0 |
| a loop header | 149 |
| a call | 93 |
| a local invariant | 0 |

Run 48129845291 on `9ceeafd22` counted 3,509 type facts before the
join required an unconditional read on every remaining input. The old
join read each joined integer binding and added both bounds of its
type. Run 48964676620 on `eed46542b` identified
`gram4-pos-nested-ordinary-label-break` as the only case comparing
joined roots, with 481 type facts across its arrivals.
Run 48965513535 on `94ad688d0` compared the same arrivals with and
without the old binding read. At point `[3]` the first remaining input
had no read of `total_skips@[1]` and the second had an unconditional
one. Restoring the read of the joined binding raised the type fact
count there from 32 to 34. The counts at `[4]` and `[5]` stayed at
37 and 40 respectively. This accounts for both missing facts.

The first model's monitor evaluated one join fact on these cases, and main's
model after the revision of STATE-4 (item 787) evaluates none: a probe on
main's commit 7d2b357c2, without item 510's changes (commit 70d0f9334, run
48125369013), named no case whose arrivals evaluate a join fact. The change
is the revision's; which of its sentences removes that fact was not
measured.

`Runs.lean` requires the monitor's numbers for each of the fragment's cases
(arrivals, repeats, contents and facts by kind) to be those
`proof/monitor-totals.txt` records. The first record, summed over the cases,
was read off the monitor before it was made generic (run 49612885503, then
run 49614389568 passing with it) and was required after it (run
49614395299). `Runs.lean` also requires that the arrivals the monitor decides
equal the arrivals the machine reports in the same run. It then runs the monitor
over the first case's two schedules and over wrong codes of its states, and
compares it with the independent walk of `FirstCaseStates.lean`.
The `missingBinder` control removes only the `index` entry in `Arrive.owns`
on the edge from the preheader. The header still defines the binder and
the update edge still supplies it. Both walks must report a mismatch at
the root `index@[1, 0]` on arrival at `main` position `[1]`, phase 2.

Item 510's merge changed one total. The merged monitor evaluated 3,507
facts of a value's type where main's list recorded 3,509, and run
49634741363 failed on that difference alone; every other total, the
contents by transfer among them, equals main's list. The two facts are
those the paragraph on run 48129845291 above accounts for: the corrected
join reads a joined binding only where every remaining input reads it
unconditionally, so at point `[3]` of
`gram4-pos-nested-ordinary-label-break` it makes no read of
`total_skips@[1]` and adds no type facts for it. Run 48965513535 showed
this on the branch's own monitor; on the merged monitor the difference has
the same row and size, and it was not measured again. The binding and
header counts this note gave before the merge, 505 and 234 from the
branch's monitor, were already 498 and 232 in main's list, so that
difference is main's monitor's and not this item's.

Item 1205 replaced the interval theory these runs used with part L9's
derivation and theory step, and three totals changed. Run 51489070518
compared the facts of every state with main's, and with the branch under the
interval theory's derivation alone and its theory step alone. Two cases
account for the whole change.

- `inv1-pos-ordinary-break-free-inner-return` evaluates 4 more facts of a
  value's type and 2 more of a loop header. The new derivation proves the
  header's `x == 0`, which the interval theory did not, so the invariant and
  the facts of the value it reads enter. The change is absent with the
  interval theory's derivation.
- `inv1-pos-guarded-variable-step` evaluates 1 fact of a join, the bound
  `cursor <= limit` over the arms that left the loop. It goes with the theory
  step, which bounds a difference of two values where the interval theory
  gave only what their ranges give.

The cases, the arrivals and the contents did not change.

Why each zero is zero:
- **Write through a reference, a reference's formation.** The fragment has
  no references.
- **A selection's arm.** The fragment has no `match`.
- **A read of a constant.** The fragment has no named consts.
- **A read of a measure.** No case of the fragment reads a measure.
- **A join**, zero until item 1205: the revised join recorded no bound that
  these runs read, as above.
- **A local invariant.** Of the six run and accept cases with an invariant
  statement, five hold it in a function or at a statement no run reaches.
  The sixth, `op2-pos-runtime-division-aliases`, states
  `product <= saved_count` over a quotient and a product, which the
  one derivation does not derive: the setting states the result facts of `+`
  and `-` alone (`exactRowFacts`), none of `/` or `*`. So no fact enters.

Of these, the probes of `States.lean` exercise a reference's formation, a
write through a reference (S2 and the call whose effect row writes a path)
and a join's bound (J1). The counterexamples include measures, a constant and a
counted binder's edge. The fragment has no counted loop or reference
argument. Those store and frame checks use the fixtures. The first case's
states (`FirstCaseStates.lean`) exercise a counted binder's edges, an atomic
statement's state and a write through its binding, an object's creation and
share, a starting call and its join, a declared call's result, and a root's
scope end; its guards first held in the `proof` check of fast workflow run
49542656621 (commit `182b1eb99`). There the kernel also evaluates a state of
the started context's code (`decide +kernel`): its elaboration and kernel
check took 366 ms (a probe on commit `7d9cc50ca`, fast workflow run
49545409170, removed by the commit after it).

### Faults the runs caught

Run 49643088014 on `156b54312` checked the first concurrent case's 24
points and reported two unformed transfers in `main`. Neither failure
depends on a schedule.

- At the header at `[1]`, `HeaderInfo.formedIn` requires each entering
  root to have a version of the same type on the next input. The header
  had both endpoint captures, but the edge into the body ended their
  scope and `leavingRoots` dropped them before the update. The
  `for_stmt` row keeps the captures until the loop exits. `rootsBefore`
  in `Rows.lean` includes each enclosing counted loop's hidden captures
  in the machine and symbolic scopes, including at join sites. They
  remain hidden from source lookup. `FirstCaseStates.lean` checks both
  roots at body entry, the join and the update, and their absence at
  the return.
- At the continuation at `[2]`, `CallInfo.argumentsFormed` compares
  the typed parameter list with the declaration. The context of
  `std::process::exit_status` was empty even though appendix B declares
  `code: u8`. Both the first case and the fragment now give its argument
  and result types. The first case also reads the types of its own
  declarations from the source. The fixture checks both representations
  of the host declaration and the source declaration of `wait_until_set`.

Run 48964676620 removed the places from the witness and arrival passed
to `checkReads` and the roots from the frame passed to the postcondition
read check. All three checks reported the missing inputs (`heldAt`,
`frameReads` at a point and `frameReads` at a return). These changes
were confined to the probe.

With `State.write` keeping the old version at the written place, the runs
fail on the content conjunct: 59 problems in run 47990387193 (commit
271578bfb, reverted by the commit after it), each "the root … does not hold
the content of its version …". Among them is `fn9-pos-affine-parameter-bound`
("account at [3], phase 0: the root left does not hold the content of its
version entry left"), where `set left = left - used; return left;` writes a
place no later fact reads. The same fault also fails nine `#guard`s of
`States.lean`.

The premises' decision found a fault of the stand-in code, not of a
premise: on run 48123602872, three points of `gram4-pos-nested-ordinary-label-break`
and `type6-pos-nested-break-run` had a header whose writes named a root the
loop's body declares, which is no root of the entering state, so
`HeaderInfo.formedIn` failed. `srcHeaderOf` resolved the roots a loop's
body sets in the scope at each set; it now lists only the roots in scope at
the header [STATE-5] (commit f20d581d0).

### What the checks leave open

- that the bound a join records is the one the specification names: the
  runs check that each recorded bound holds, not that it is the supremum
  DER-1's theory step gives.

### Time

The owner's raise of the runs stage to 45 s rests on the old fragment's
monitor: the check before a merge (run 47974867054) took 35.0 s in the
stage, and a probe on the fast workflow (run 47976156519) ran the cases with
the monitor in 24,488 ms and the rest of the stage in 429 ms, 24.9 s
together; the same cases took 17,414 ms without it. That runner was about
1.4 times faster than the check's.

On L2's rows, the stage took 24.1 s on the fast workflow in the fault's run
(run 47990387193), whose model differs from the branch's in one line of the
write rule. The probe of run 47990391070 ran every case twice in one
process: 23,608 ms with the state monitor and 16,750 ms without it. The long
case `inv1-pos-break-free-inner-continue-outer`, 10 million steps, accounts
for nearly all of the difference, 22,862 ms against 16,630 ms; the next,
`inv1-pos-grouping-node-count`, took 282 ms against 113 ms, and no other case
took more than 9 ms either way. On the long case the monitor costs about
0.62 µs an arrival, against about 0.70 µs on the old fragment.

Run 48964678968 timed two executions of each case in one process.
Skipping the calls to `checkReads` took 26,093 ms in total. Running
them took 27,566 ms, an increase of 1,473 ms in this pair. Both runs
checked postcondition reads and had the same endings. These times cover
`watchRun` and the conversion of its outcome. They exclude the separate
order and formation checks, builds and other stages. The fast workflow's
whole `proof` job took 125 s on run 48964681451.

After the range, footprint and forwarding changes, the
[proof check on `3f8dc3841`](https://github.com/Ming-Research/Whitefoot/actions/runs/48999646052/job/150713046937)
passed in 197 s, including the six assertions from `6782a5972` and
the concrete argument and write proofs in `EqualExtents` and
`OverlappingActuals`. This is the duration of the job. The build
stage and its cache classification are measured separately at merge.

The [paired probe on `ad914cead`](https://github.com/Ming-Research/Whitefoot/actions/runs/48999643030/job/150713035677)
repeated the same comparison on `3f8dc3841`. It measured 30,595 ms
without `checkReads` and 32,312 ms with it, a difference of 1,717 ms in
this pair. The 91 cases had the same endings. The arrival, reuse,
content and fact counts matched those above. Order and formation took
24 ms over 929 points. The probe reported the timing and counts as
its only two problems to expose them in the fast workflow. It is
outside the branch.

After the transfer corrections the same
[paired probe on `674794df5`](https://github.com/Ming-Research/Whitefoot/actions/runs/49010452310/job/150748058879)
measured `d4132a4f9` over 10,000,493 arrivals. The totals were
26,729 ms without `checkReads` and 28,560 ms with it, a difference
of 1,831 ms in this pair. Order and formation took 13 ms over 929
points. The endings agreed on all 91 cases and the counters above
were unchanged. Only the two measurement reports triggered the
probe's failure. The ordinary proof job on `d4132a4f9` passed in
216 s.

## Density

Measured on 2026-12-07 over the model as item 496 wrote it, before item
510's corrections, counted as LEAN-L1.md counts: a Lean line is neither
blank nor only comment, doc comments included in the comments.

| Quantity | Value |
| --- | --- |
| Lean lines of part L8 (the seven library files) | 1,508 |
| counted lines of the seven rules | 54, of which 6 are `Rejection: none.` |
| Lean lines per counted line | 27.9 (31.4 per line that states behavior) |
| Lean lines per rule | 215 |
| statements of part L8 | 13, one proved, 122 lines in `StateStatements.lean` |
| fixture and tool lines beside the library (`States.lean`, `SourceStates.lean`, the interval theory since removed, and what `Runs.lean` gained over main's) | 1,065 |

Chapter 11's state is denser per counted line than chapter 10 (17.3)
because its lines state transfers over a representation the model defines
first: the values and versions, their cases, the conditions and the
valuation, which no other chapter reads.
