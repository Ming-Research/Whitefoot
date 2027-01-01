# Part L6 of the Lean model: calls, effects and the host call layer

Item 494 (L6) models chapter 9 of `spec/next/kernel-spec.md`, the rules
FN-1, FN-11, FN-7, FN-10, WAIT-1, EFF-1, EFF-2, EFF-3, EFF-5, ERR-1, ERR-2,
ERR-3, HOST-2 and HOST-3, and appendix B's host modules, PRE-2, in the
library `Whitefoot` (`proof/Whitefoot/`). This note records what the part
reads of parts not built yet, the premises it leaves to them, how it is to be
joined with the parts built beside it, and the readings it made of the text.
It is a design record of the work; it is deleted with `spec/next/` at the
switch (C13).

## What L6 reads of other parts

Chapter 9 judges a function's resolved body, the types of its values and
whether two places overlap. Parts L2, L3 and L4 own them, and all three have
merged. L2 gives the construct table's rows and runs them on the machine
(`Rows.lean`); it gives no view of a body by chapter 9's node kinds, and no
map between such a view's nodes and chapter 7's (L4's `Program`, by function
index and `nodeOf`), so L6 states that view itself. For a written program,
chapter 9's interface (`Prog`, `Boundary`, `BodyView`) is read from part
L13's record view (a function's `DeclView.header` and `stmts`), with part
L3's typing over the same view, not off L2's derivation tree a second time,
so the tree is projected once and no written fact is held in two places
(decision lean-parts-read-one-record-view). [The call reader](S5-PREMISES/2175.md)
uses chapter 6 typing at each instance. It looks up the missing `musttail`
marker by the original call span. The call site it gives chapter 9 says whether
the call starts, and the record keeps the marker's site ([2081.md](S5-PREMISES/2081.md)).
Chapter 7 supplies node numbering and the reference facts at each use.
Chapter 9 reads its own structural edges and effects. The call graph needs
an extra edge from launch to resumption. #2171 proves agreement of the views.
The older fixture pass (`Fixtures/CallFragment.lean`) uses the previous
parser under question `chapter9-reading`, option 1.
L2's rows take the outcome of a `propagate` operand as a parameter of part
L6's: it is L6's reading `forwardOutcome`, given the prelude's `Result` tags
until #762 reads the program through the record view, where parts L3 and L13
resolve the enum (`Fixtures/Provisional.lean`). The forwarding construct's
one dispatch on it, `propagateCont` (`Forward.lean`), is what both L2's
forwarding row and chapter 9's realization of the forwarding node run, and
the reasons a step is not defined that chapter 9 excludes (`whyResults`,
`whyNormalExit`, `whyNoArm`, `whyForwarded`) are defined once beside the
machine's other reasons (`Interpreter.lean`), so L2's rows name the same
reasons. L6 reads L3 through a
small interface, takes L4's definitions where they are the thing it reads,
and states the rest in `Interfaces.lean`:

| Interface | Owning part | What it is |
| --- | --- | --- |
| `BodyView`, `NodeView` | L2 (GRAM-13), L3, L4 | a body's structural graph by the Control cells, its nodes in DIAG-4's order, each node's kind and the facts the owning parts give of it, and each node's contribution by the Declared effect cells; chapter 9's view of a resolved body, beside chapter 7's (L4's `Body`, `Node`), both of which #762 reads from one program through part L13's record view |
| `TypeSys` | L3 | an integer type's range, an enum's variants, the success-or-failure enum's two types, and the type a step selects from a place of a type (`step`), which `l3Step` gives over L3's types from their cells and #762's instance over a program's own declarations |
| `OverlapAt` | L4 (OWN-7), L3, L8, L9 | what OWN-7's one judgment, L4's `judge`, reads at a point: the type cells (L3's `TypeCells`), the state's answers there, the resolved place (L4's `RPlace`) each compared path names, and the bindings of the function's atomic statements, which #762's reading gives (L4's `Body.atomicBinders`) |
| `RStep`, `CodePath`, `CallArg` | L3, L4 (REF-1) | a place as the written path reads it, with L4's roots (`SRoot`) and window parts (`WinPart`), and a resolved call argument |
| `ContractReads` (`RelLink.lean`) | L7 (work 495) | the places a contract clause reads through reference parameters, with what EFF-5 reads of each position; part L7's clauses are its instance `RelClause` |

No L6 file outside `Interfaces.lean` judges whether two places overlap:
EFF-5's own sentence on declared paths of one parameter
(`overlapEverywhere`) only selects which pairs are compared.

## Premises other parts owe

Each statement about executions takes these as hypotheses, each defined once
in `Realize.lean` or `CallStatements.lean`; part L14, which composes the
three safety theorems, proves them from the parts that own them, and lists
the one the trusted base owes among the trusted base's conditions.

| Premise | Owning part and rule | What it says |
| --- | --- | --- |
| `RealizesCalls` | L2 and L4 (beside L4's `RealizesProgram`) | the code's row at each node of chapter 9 does what the rule says, and at each step of a running frame the places its call names are the node's paths' places (`DestinationsRealized`): a call's results go to bindings of the calling activation or, at an update, to the target's place; each reference argument selects its path's places and is bound to its parameter's entry target as well (`entryName`); and a host call writes its substituted row's write places. A return, the forwarding construct and a match take their row as an evaluation of the operand handed to their dispatch (`Evaluates`, any first access), and a return, the forwarded failure's included, may first leave the scopes with their releases queued and return at the body's return sink (`ReturnsWith`). A match's selection finds no arm only for an owned value none selects (`NoArmFor`), and the guard of an atomic statement a row begins has a test that may be undefined only for a reason chapter 9's judgments do not exclude (`TestEnds`). The integer a call passes by value is the value of the position that names it (`ValueArgsRealized`) |
| `ControlCellsStructural` | L2, GRAM-13, FN-11 | the code's entry is a function's body entry, each function's entry point is at its body's entry, every point a row goes on at (`Control.continuations`, one case for each control) is at a successor of its node, the return sink among a return's and the forwarding construct's, or where a member of the function ends (`Realization.memberEnd`), each overlapped run's member entry is at a node of the same function that the body's entry reaches (`reachableVertices`) or at such an end [WAIT-2, PAR-1, PAR-2], and every body's vertices are numbered below its count (`BodyView.numbered`), so FN-11's search (`reachableVertices`) closes within `vertices` rounds |
| `MembersRealized` | L2, WAIT-2, GRAM-13 | an overlapped run's members stay at their run's points and end where the layout says. A member's end is at no node and its row returns nothing; a point members execute at is a node's, its rows go on only at such points or at a member's end, and none leaves the activation; a run's members start at one of the two; and no activation of a function starts at either or reaches either from its other points, so none returns there without its results |
| `SuppliedCodeConfined` | the trusted base that supplies appendix A's definitions [PRE-1, FN-1] | the code of a function the build supplies and no host module declares stays among its own points, at no node: it calls, starts, makes a host call, ends the execution and transfers nowhere, runs no overlapped run, and returns one value per declared result; and the guard of an atomic statement it begins has a test that may be undefined only for a reason chapter 9's judgments do not exclude (`TestEnds`) |
| `ValuesWellTyped` | L3, TYPE rules | the value the realization's evaluation at a match or a forwarding (`Realization.operand`) hands its dispatch is of its operand's type, as chapter 7's cells judge it (`fitsTy`), or the evaluation stops before for a reason chapter 9 does not exclude. The earlier form spoke of every reading of the row as an evaluation and a dispatch, and was false wherever a run reaches such a node (`Fixtures/DispatchValues.lean`) |
| `TypeValuesExact` | L3, TYPE rules, PRE-1 | an integer type's values are its range, an enum's its variants |
| `ReturnsLeaveNoReleaseWork` | L4, STOR-3, LIV-1, FN-10, DIAG-2 | no return or self-tail transfer leaves a value whose release does work (`whyTailRelease` among them) |
| `DestinationsExist` | L4, REF-1 | every destination a step writes exists and admits the write |
| `ChildrenJoinedBeforeLeave` | L12, WAIT-3 | an activation joins the contexts it started before it leaves |
| `ResolvedOverlapSoundAt` | L4, OWN-7 (L4's `OverlapSound`, read through chapter 9's nodes) | a `disjoint` verdict of L4's `judgeLoc` over the state's own answers is true at a running frame of one machine: what the two paths select is apart, the bases of ranges and the numbers of selected map entries included (`Sel.Apart`), for paths that meet L4's conditions there (`Realization.standsAt`); `viewsOverlapSound` proves it from `LawfulCells`, the answers' truth and well-formed held references (#814) |
| `RowCoverHyp` | L4, the effect-cover lemma (read through chapter 9's nodes) | every access of the row a running frame executes, at a place its activation was passed, lies under a place that each cut of a path its body exhibits reaches in the store before the access, a write under a written path; an entry of the declared row is such a cut (#2097); `viewsCoverWrites` and `viewsCoverReads` prove the two halves where the two views agree ([LEAN-L4/2065.md](LEAN-L4/2065.md)) |
| `WrittenBackCoveredAt` | proved here (`writtenBackCovered`), from `RealizesCalls`, `writtenPathsResolve` (#762) and `CoverTargetsStoredAt` (L4, #814) | every place a call's control writes after its row, a result's destination or one a host writes through an argument, where the calling activation was passed it, lies under a place each cut of a written path the body exhibits names at the calling step ([S5-PREMISES/2097.md](S5-PREMISES/2097.md)) |
| `ConstArgsUnwritten` | L3, CONST-2 | no call passes a named constant to a reference parameter its callee's row writes (`constArgsUnwritten`); `constArgs_of_const2` gives it from CONST-2's judgment of a const program that lists `constWritesOf` of the calls, which #762's reading fills |
| `PathsResolveByStep` | #762's reading; REF-1, EFF-1, FN-6 | place resolution takes a path step by step: the points read one table of cells, a path keeps its root, holds no referent step and is cut short as it is written, a cover of a function resolves alike at each of its nodes, and the path a call compares for it goes on from the argument's location with steps of the same shapes. A step from a range may name the range's own base type (`SameFrom`) |
| `CoverPositionsKeptAt` | #762's valuation and L4's; EFF-1, STATE-6 | at a running frame, each position of a cover of its function has the value it had where the activation began: the caller's for the position the call put for it, the starter's for an overlapped member, the entry node's in the entry's first activation |
| `ArgumentsStillSelectAt` | `ArgumentsStillSelect` ([S5-PREMISES/2064.md](S5-PREMISES/2064.md)); EFF-5, REF-1, WAIT-3 | the path of each reference argument, those of the call that starts the execution included, still selects what was passed, while the activation or one it began has a frame. In an execution that overlapped members it speaks of the parameters the callee's row names (`ParamKept`; [S5-PREMISES/2095.md](S5-PREMISES/2095.md)) |
| `EntryCallMade` | the trusted base that starts the entry with its invocation inputs [PROG-3] | the start is an ordinary call: EFF-5 accepts it of the paths of its caller, those paths select what the entry was passed, and it writes no named constant (`EntryCall.Made`). `entry_apart` proves from it, and from the paths still selecting (`EntryCallKeptAt`, in `ArgumentsStillSelectAt`), what the call of any other activation gives (`CoversApart`) |
| `ParametersMissOpenedStatesAt` | #1225, from #762's reading and L4 (`ParameterStateApart`); SHARE-2, WAIT-1 | at a running frame, what a reference parameter of its function refers to has other roots than the state one of the function's atomic statements opens (`besideOpened`) |
| `OpenedStatesApartAt` | #1225, from #762's reading and L4 (`StatesBeside`); SHARE-1, SHARE-2 | at a running frame, two states of different declared types that the function's atomic statements open have different roots, since an object keeps the type it was created with (`statesApart`; [S5-PREMISES/2125.md](S5-PREMISES/2125.md)) |
| `ArgsUnchangedBetween` | L4, L8 | the two calls of a deduplication receive equal argument values |
| `ResultsKeptBetween` | L4, L8 | wherever a frame reaches the deduplicated node, the same activation earlier completed the first call, and no access since writes a place overlapping its destinations |
| `ResultUntouched` | L2 (GRAM-13, ERR-3), L4 (OWN-1, OWN-7, REF-3, STOR-3), L12 (WAIT-2, WAIT-3, PAR-1) | between the exit's write and the return sink's consumption, no step of this path accesses any place overlapping the reached temporary or begins or ends its binding's activation [EXEC-2, EXEC-3] |
| `CallTakesNothing` | L3, L4 | the step of the call that is deduplicated only reads, and no argument's release does work, so the copy in its place leaves nothing unconsumed or unreleased |
| `RowsFollowRenaming` | #762's reading of a body into rows; EXEC-5 | the row of a renamed activation is the row, renamed (`Renaming.lean`): a row uses the identities of activations and objects only as names |
| `LicensedCreatesNone` | L3, L4; EFF-3, EXEC-2 | no row at a point of a function the callee may run ends in a creation |
| `LicensedSharesNone` | L3, L4; EFF-3, SHARE-3 | no such row reads or claims a one-word cell's word, closes a handle or begins an atomic statement |
| `LicensedReadsNone` | L2, L3; EFF-3, EXEC-7 | the callee is no host function, and no such row makes a host call or is given an input |
| `LicensedStartsNone` | L2, L3; EFF-3, WAIT-3 | no such row starts a context; an overlap site is admitted |

Both premises use L4's places (`OverlapAt.places`) under the realization's
valuation. Applying L4's results takes the agreement of the two views of a
program (`ViewsAgree`; [LEAN-L4/1877.md](LEAN-L4/1877.md)). For
`ResolvedOverlapSoundAt`, L4's frame invariant supplies `heldWellFormed` and L3
supplies `LawfulCells` through `RealizesProgram`. Its paths stand within
bounds and shapes in the current store (`boundsHold`, `shapedAlong`), as L4's
`OverlapSound` asks: a row may name an element the body reads only under a
test of the index, so no reading of a program gives this of every compared
pair. `RowCoverHyp` starts from the access of a node each machine access
matches (`matchedNodeAccess`), since L4's `EffectCover` gives an entry of
chapter 7's row, which ends before a position that `exhibited` keeps.
A path's places are read at each step, so a range whose endpoints change in
a loop names each iteration's places.

Rows compose (`CallRowComposes`, proved) from the two covers alone. Each
speaks of every cut of a path the body exhibits, and the entry of the declared
row that states the path is one of these cuts [EFF-2], so nothing about how paths
resolve is asked again. The number of a map's selected entries lies under none of
the entries, and a cut that selects them reaches it for a read
(`Sel.accessed`). What a host writes through a call's arguments is under the
caller's row by the same theorem as an update's target; `HostCallWithinRow` says
that the host's own step writes no other place. A waiting guard is no step of a
running frame, and `GuardReadsDeclared` puts its reads under the declared row.

## Two places of different roots

OWN-7 says that places of different roots do not overlap, with each reference
parameter's referent and each state the function opens a root of its own, and
L4's `rootsApart`, which reads no body, separates a reference
parameter's referent from the function's own bindings only. EFF-5 counts
"different roots" as a ground, and STATE-6 makes each referent a root of its
own known only along the paths its function's row names. L6 adds the
question `Query.apart` to L4's judgment: where two roots differ and
`rootsApart` does not separate them, `judge` asks the state whether the two
places are apart, the way it asks whether two positions are. A node of a
function answers it by the function's row and contract (`rowApart`): two
places at different reference parameters are apart when each lies under a
path every caller compared across the two arguments, an entry of the row or
a read of the function's own contract (`selfFootprint`; its postconditions
count, since a call through a function parameter compares the formal's row
and contract, which name every place an actual's contract reads, as part L3's
`refines` judges [FN-4]), and
at least one is
under a `writes` entry; a place under a `writes` entry is apart from a named
constant, since no call passes a constant to a written parameter (CONST-2).
A referent is apart from a state an atomic statement of the function opens,
with no entry, since no parameter names such a state [SHARE-2, WAIT-1]. The
answer is given only for a reference parameter of the function beside the
binding of one of its own statements, neither path with a referent step
(`besideOpened`), the pairs L4's `apartGround` accepts: a parameter may name a
state its caller opened. The premise speaks of the same pairs
(`ParametersMissOpenedStatesAt`, which part L4's `ParameterStateApart` proves of a
step of a realized run, from the run alone: it takes no fact of
`MachineFacts`). Chapter 9's judgments read this answer through `OverlapAt.withRow`; L4's validity
relations and L12's permission judgment take their answers as a parameter,
with no boundary in reach. `ViewsAgree` asks that chapter 7's answers at a
node be `(r.states fn i).withRow` of its function, which #762 gives when it
reads a node's answers. The answer is true by
`RowApartSound`, an induction over activations whose base is the entry's call
(`EntryCallMade`): the start is one more call, judged as the others are. It is
true of every parameter where no parallel group's permission was taken in the
execution, and of those the function's row names otherwise
([S5-PREMISES/2095.md](S5-PREMISES/2095.md)).

A callee may move what a step of its cover reads: `two(v: &Slots<u8, 4>)` with
the row `writes(v.len), writes(v.next)` calls `place_back` twice, and at the
second call `v.next` is another slot than at the call of `two`. So the
induction compares nothing across stores. It reads every place in the store of
one machine `m` and applies each call's judgment to that store:

- the paths the caller passed still select there what was passed, under the
  caller's values at the call and with its references as they were
  (`ArgumentsStillSelectAt`, `Store.recall`), as long as the activation, or
  one it began, has a frame (`InUse`), for the parameters the callee's row
  names where members overlapped (`ParamKept`);
- a cover of the callee goes on from its parameter as the compared path goes
  on from the argument (`PathsResolveByStep`), with the same positions
  (`CoverPositionsKeptAt`).

Part L4's judgment holds in a later store than the one its answers were given
in (`RowComparison.Facts`), so the callee's covers are apart in the store of
`m` (`CoversApart`), a window part that moved since included. An overlapped
run's member has its starter's covers and reference arguments.
`Fixtures/ArgumentPaths.lean` follows a call that passes one element of a
window and the window, whose callee appends twice, and
`Fixtures/ArgumentsApplied.lean` proves the premises of such a call.

`ArgumentsStillSelect` is the statement that gives the first of the two from
the program, and `argumentsStillSelect` proves it. It takes no judgment of chapter 7: its rows end before a window
part, so it refuses that call, which chapter 9 accepts.

An overlapped run's member ends by a return of nothing, whether the run is
overlapped or executed in order [WAIT-2]. `RealizesCalls` judges only the
rows at the body's nodes and admits a return only at a return node, at the
return sink and in the forwarding construct's failure continuation, so a
member's end is at no node: the realization names those points
(`Realization.memberEnd`) and those a member executes at
(`Realization.inMember`), and `MembersRealized` says how the code moves among
them. A mark in the body's view would be something chapter 9's judgments must
be shown to ignore, and a return of nothing admitted at every node would let
a function return without its results. Seven statements take
`MembersRealized` beside `ControlCellsStructural`: `CallStepsProgress`,
`CompletesByReturn`, `RowApartSound`,
`ArgumentsStillSelect`, `WaitingOnlyUnderWaiting`,
`ForwardedFailureReturned` and `PureLicenceSound`. `Fixtures/MemberEnds.lean` proves the premises of two
programs whose members complete: one member that ends where it starts, and
two members that write bindings first. No member there makes a call. It also proves what they refuse: a member's end the
layout does not mark, one placed at a node, a return of nothing at a
function's own node, a member that starts at its body's normal exit, a member that
returns a value, and a function whose row goes on at a member's end. The
construct table's rows meet these premises once #1225 proves it; the reading
that names the points is #762's.

Every premise of `PureLicenceSound` on the callee's code states a condition
EFF-3 sets on a licensed call. `LicensedReadsNone` and `LicensedStartsNone`
state its last two: executing the call reads no input of the execution
[EXEC-7] and executes no starting call [WAIT-3]. With them a licensed call
makes no host call and calls with equal arguments return equal results, which
earlier forms of the statement took as premises the draft did not give.
`LicensedSharesNone` is given by rules of the draft: EFF-3's boundary that
reaches no one-word cell excludes the word's reads and claims, and a
licensed call is not a waiting call, so by WAIT-1 nothing it may run waits,
while a close of a handle is a call of `shared_close`, a waiting function of
appendix A, and an atomic statement is a waiting step [SHARE-2].

The four premises of the code are stated over the rows at the points of the
functions the callee may run (`CalleePoint`): a row is what a step at its
point does (`execRow`), so a row that ends in no creation, no host call and no
start and makes no shared access gives no step taken there one.

## Joining the parts built beside L6

- **L7 (work 495).** The owner decided that whichever of L6 and L7 merges
  later makes the instances match the interface, touching only the interface
  layer. L7 merged first, so `RelLink.lean` holds both directions:
  - `RelClause`, a requirement or a postcondition of L7's relation language
    with its block's definitions substituted, is an instance of
    `ContractReads`. Its reads are the clause's whole reads (a read's
    prefixes are formed reads but name no place beyond it), each position
    spelled in the callee's names, depending on a clause-bound variable or
    a result binder, in a requirement or not, and formed from literals and
    the names fixed at the call or not. A call substitutes the callee's
    parameter names in a kept position as it does in its row
    (`FootStep.rename`, in `RelLink.lean`, applied by `footprint`). The length
    of a range-reference parameter becomes a value of its argument and no read
    of the argument's path (`Boundary.capturedLength`): two references to one
    page may have captured two lengths [REF-4].
    In a read of an invariant a parameter's type carries, only that
    parameter's referent is replaced (`typePositionAtCall`): every other name
    is the declaring type's.
  - `Boundary.toPlaceCtx` gives L7's `PlaceCtx` the parameters with their
    types, the reference parameters whose row writes the referent, the
    result binders and whether the build supplies the definition.
  L6 needs no derivation of its own: whether two positions are proved apart
  is asked of the state by OWN-7's judgment. The invariants a parameter's
  type carries are part L11's. `TypeSys.invariantReads` gives L6 what they
  read through a parameter [EFF-5], and `carriedReads` is its meaning over
  L7's setting ([LEAN-L4/1891.md](LEAN-L4/1891.md)).
- **L12, concurrency and overlap permission (item 500).** The owner decided
  that whichever of L6 and item 500 merges later aligns the machine. L12
  merged first, and this part aligned at the places `LEAN-L12.md` lists:
  - A host call's outcome and writes are keyed by the origin of the
    activation that makes it and that origin's count of host calls
    (`Counts.hostCalls`), as L12 keys every input, and the order of host
    effects names origins, a production's included (`inTurn` reads
    `Machine.originOf`).
  - L12's `Control.hostNow` is L6's `Control.host` with `waits` false: one
    step, one host effect and one event, `EvKind.hostNow`, which names the
    function, its arguments, the call's count, the outcome, the values
    written and the accesses of the step (HOST-1's order reads them). A
    member may make one; a waiting host call or an end of the execution by
    a call is stuck in a member strand (`whyMemberHost`), and L12's
    `Control.waits` counts both. That reason is not chapter 9's: WAIT-1
    admits a waiting call anywhere in a waiting function's body, and the
    rules of overlap permission exclude it from every overlapped strand
    [PAR-1, PAR-2], so it is not among the reasons `CallStepsProgress`
    excludes (`l6Reasons`), and that statement takes no premise for it. L12's
    `MembersNeverWait` proves that no member of a permitted execution comes to
    such a control, and L14 composes it beside `CallStepsProgress`
    (`noMemberWaits`).
  - `Control.start` keeps L12's binding destination; the last return of a
    context a binding statement started hands its results to that binding
    under FN-1's count (`whyResults`), and a self-tail transfer's releases
    are admitted as a release's are.
  - Events carry their origin. The histories' check (`wellFormedFrom`)
    knows a call by its origin and count, and `Event.hostRename`, which
    `PureLicenceSound` compares histories by, leaves out a
    `hostNow` event's accesses, whose places name activations. The host's
    termination event names the root context
    as its strand and its origin, whatever activation that context runs.
  - L12's `MemberReordering` also keeps the host's writes and termination,
    and its fixtures' explorer tries the host's steps too.
- **L2.** L2 merged first, and L6 aligned with its rows: L2's forwarding
  row is `propagateCont` over its parameter `RowParams.outcome`, L6's
  `forwardOutcome`; its rows name the stuck reasons `Interpreter.lean`
  defines; and `NodeRealized` takes the forms L2's rows have. A return, the
  forwarding construct and a match evaluate their operand by any form
  `withExpr` has, or consume a call's result at the call's second phase
  (`Evaluates`), and a return that owes releases writes its value, leaves
  the scopes with the releases queued and returns at a phase-4 point the
  layout places at the return sink (`ReturnsWith`). A return of a held
  value returns the value it is and is not defined for a reference
  (`whyReturnRef`), since a return carries values [REF-3]; `ReturnsHeld`
  admits that row, whose reason chapter 9 does not judge.
  `Fixtures/RowsRealized.lean` proves that L2's own rows for a small source
  meet `NodeRealized`. Two of L2's rows still do not, and this part does not
  change them: an expression statement's call of a callee with a result has
  no destination, where the construct table releases the result (draft line
  497), so its callee's return is stuck with `whyResults`; and a return of
  several values packs them into one value, where `Control.ret` takes one
  value per declared result. Each needs the result destinations and the
  releases a body's reading gives, and both are recorded for #762.
- **L4.** L4 merged first, and L6 took its definitions where they are what
  L6 reads: the roots of places (`SRoot`, L6's former `formal` root being
  `refParam`), a window's named parts (`WinPart`) and OWN-7's judgment
  itself (`judge`), which EFF-5 asks through `OverlapAt`, so the library has
  one overlap judgment; the fixture's stand-in judgment is gone, and the
  probes resolve their paths into L4's places. L6's names that L4 also
  defines for another thing were renamed: chapter 9's view of a body and its
  nodes is `BodyView` and `NodeView` beside L4's `Body` and `Node`, a call's
  argument `CallArg` beside L4's `Arg`, and an access of a path `PathAccess`
  beside L4's `SAccess`. `RealizesCalls` and L4's `RealizesProgram` are
  stated over two views of a body (L4's `Program`
  of event nodes numbered from the entry, L6's `Prog` of chapter 9's node
  kinds by function name), which `ViewsAgree` relates and #762 reads;
  `ResolvedOverlapSoundAt`
  and `RowCoverHyp` are L4's `OverlapSound` and `EffectCover` read through
  L6's view for the same reason. The machine's return and call now carry
  result lists: a return carries one value per declared result, a value and
  never a reference as L4's correction made it [REF-3] (`Control.ret` of
  owned values), which L4's `RealizesProgram` and `retFits` compare with the
  results a body declares, in order, and `Control.pendingDest` gives a
  call's destinations. L4 also keeps each reference parameter's entry target
  (`entryName`), through which `rootSel` selects a path rooted at the
  parameter; L6's `RefArgsRealized` asks that a call bind each reference
  argument to its parameter's entry target as well, so the callee's
  parameter selects what the argument selected. L2's rows bind no entry
  target, which the observation to #762 records. A self-tail transfer's
  releases carry the walk L4 gave every release, the new activation records
  its reference bindings and the replaced one its bindings leaving scope.
  L4's correction also gave `RealizesProgram` five premises beside
  `programArgsApart`: `callsTyped`, `tailArgsFromParams`, `rowsCover`,
  `writesFromRows` and `refArgsApart`. Like `programArgsApart`, each is L4's
  own reading of rules of calls over chapter 7's view. `viewsRealize`
  derives each but `writesFromRows`, a clause of the agreement, from
  judgments of the same program where the two views agree:
  `tailArgsFromParams` from FN-10 (`fn10Check`), `rowsCover` from EFF-1 and
  EFF-2 (`eff1Check`, `eff2Check`), each path or cover anchor in L4
  being the path read by L6 [REF-1] (see "Block F's cover" in
  `LEAN-L4.md`), `refArgsApart` from EFF-5 (`eff5Check`), and `callsTyped` from judgments of several parts: one
  argument per parameter from GRAM-8 (part L2's `namesFailures`, which
  refuses a call that does not name its callee's parameters in declared
  order, so a missing or extra argument needs no item of its own), the
  arguments' modes and types, destination and binding types, and the types
  along slot paths (including implicit range and last-slot steps) from L3's
  typing [TYPE-5, TYPE-8], an update's target from that typing
  with OP-12 (part L5's `judgeOp12`), and a return's value and a self
  transfer from FN-1 and FN-10 (`returnCheck`, `fn10Check`). L4's files said
  part L6 discharges them; `LEAN-L4.md` and the doc comments in
  `Realizes.lean` and `OwnStatements.lean` now say this. With
  the host's steps in `Reaches`, L4's `reaches_invariant` takes a step of
  any source, and `framesAgree_of_obligations` gives the host's steps to
  an obligation of block F, `HostStepsAgree`, and those of the second
  invariant L4 merged later to `HostStepsShare`, which this work proves
  (`hostStepsAgree`, `hostStepsShare`, both now in
  `OwnProofs/HostSteps.lean`) from the shape of the strands of every
  machine a realized run reaches (`reached_strands`,
  `OwnProofs/Strands.lean`), extended to the host's steps: every strand
  ran rows or waited at a join, so the host produced nothing, and its
  termination keeps the strands and the trace's recording. Since #1876 a
  realized run does call the host, and the two are proved with the host
  producing an outcome. L4's #1221 merged that shape after this work
  had the host's steps; the merge carried it over them, and over the
  machine's result lists: a return's strand lemma (`ret_strands`) gives a
  finished strand the first value returned, and `controlMatches` admits a
  return with as many values as its node's return event, one or none
  (`controlMatches_ret_length`), so `retFits` reads it. L4's `substRow` over its
  bodies merged first, so L6's substituted row of a boundary is
  `Boundary.substRow`. L4's counterexample `retNone` had a callee return no
  value to a call with one destination; on this machine that return is not
  defined (`whyResults`), so its guard now checks that stop.
- **L8.** L8 merged first, and its `SPath` is a symbolic path of the state,
  a list of steps from a root of the state. L6's path, a place as a
  function's code names it with L4's root, is `CodePath`.

## The machine's changes

- The host's own steps: `StepSource` is a strand, the host's production of a
  strand's outcome, or the host's termination, and `stepAt`, `Reaches`,
  `Final`, `Fair` and `pick` range over all three. The host produces the
  outcome of an outstanding waiting call, with what it writes through the
  call's arguments, when the order of host effects names that call's strand
  (`produceStep`), and terminates the execution where the inputs say
  (`Inputs.termination`, `terminateStep`), also where no call is
  outstanding; no strand's host effect takes the place of the termination
  or a later one (`inTurn`).
- Part L1's determinism argument (`Determinism.lean`, merged before this
  part) takes a source for its label: its steps are `stepAt`'s, its local
  statements range over sources, and the events it compares of a label are
  a strand's own (`sourceEvents`), the host's events being compared through
  the external history. A strand's events (`strandEvents`) are those whose
  source is the strand. Each event records whether a step of the host made
  it (`Event.byHost`), so an outcome the host produced for a strand, and the
  writes that production makes through the call's arguments, are the
  host's, and a step of the host adds no event of a strand's own.
  `MeetsExhaustion` reads the machine's own test of exhaustion
  (`Machine.exhausted`) while the execution has not ended, which a step of
  the host's also reads; for a machine whose strands have distinct
  identities (`ReachableWellFormed`) it holds exactly where the earlier form,
  some strand's stop for exhaustion, did.
- One host event type: a call (with the function and its argument values),
  a produced outcome (with the values it writes through the arguments, not
  their places, which name activations by their count), a resume, a call
  that does not wait (all three at once), a context end and a host
  termination. The external history is the list of these, and appendix B's
  histories are predicates over it.
- The rows that call: `RealizesCalls` admits a call, a start, a host call or
  an end of the execution by a host call only at a call node of the function
  it names, a start only where the call site starts a strand, and an end
  only where the host function waits; a return only at a return node, in
  the forwarding construct's failure continuation or at the return sink, and
  a self-tail transfer only at a tail node. A
  match row and every other row end in none of these (`ownedByNoKind`). With
  `ControlCellsStructural`, `MembersRealized` and `SuppliedCodeConfined`,
  every frame an execution reaches is at a node its body's entry reaches, at a
  member's end or at a point of a supplied definition (`Laid.chained`), so a program's call nodes bound every host call a
  call can make.
- A strand at a waiting host call whose outcome is not produced is in the
  legal wait `Stop.waits .host`; a host call that does not wait completes in
  its own step.
- A return carries a list of results, and a call a list of destinations.
- A guaranteed self-tail transfer (`Control.tail`) replaces the running
  frame, owes the remaining releases and then the end of the replaced
  activation (`Pending.drop`), and keeps the frame count.

## Statements over an ended execution

The host's termination ends an execution once a count of host effects has
taken effect, whatever the strands hold [HOST-2]. Each statement that
concludes something of an ended or final machine was read against it and
against the host's production of an outcome:

- L1's `EndedTakesNoStep` (`Statements.lean`): both host steps take
  `Machine.hostMay`, which asks that the execution has not ended, so it
  stays true; `endedTakesNoStep` is proved over `stepAt`.
- L1's `InputsDetermineContexts`: the termination's count and status are
  inputs, and it takes the place in the order of host effects after that
  count, which no strand's host effect, the root's return and an end by a
  host call among them, takes or passes (`terminatesBy` in `inTurn`); two
  final executions under the same inputs whose orders cover them end by it
  alike, a context it cuts short has a prefix of its steps in the other, as
  the statement allows, and a production gives only what the inputs key by
  the call's origin and count. It stays true as stated.
- L6's `EndKeepsProducedEffects`: a production never ends the execution,
  and the termination keeps the trace, adds its event and writes no place,
  so both conclusions hold of it.
- L6's `ForwardedFailureReturned` speaks of every finite prefix after
  the exit. Termination can leave releases pending and the failure saved.
  Only a return step that actually runs owes delivery to the caller.
- L6's `PureLicenceSound`: the termination stays at its count of host
  effects, which a licensed call, making none, does not change, and the end
  status is compared, so a terminated execution is matched as one that ends
  otherwise is.
- L12's `PermissionKeepsInOrder`: (a) stays true. An execution that
  overlaps nothing pushes every member's frame at the site, so
  `MembersReturned` holds of a terminated one only where the termination
  falls before the site or after every member returned, and a serial
  execution of the permitted choice joins before it terminates. (b) was
  false where the termination falls after every member completed and before
  the starter's join (`terminatedLocal`), and is corrected below; inside a
  member `MembersComplete` excludes it.
- L12's `NonCompletingIteration`: false where the termination's count holds
  a later member's host effect taken while an earlier member, which the
  termination cuts short, has not taken its own (`terminatedHosts`). The
  same instance makes `HostEffectsFollowSharedState` false, which no ended
  or final form names, and the two instances make the pieces
  `SerialMatchesInOrder` (b) and `TakenReordersToSerial` false.
  - Corrected: the three statements take `¬ HostTerminated m`, and so do the
    pieces (`TakenFaithful.notTerminated`, and `SerialMatchesInOrder` (b)
    of its serial execution), so they say what
    they said before the machine had the termination;
    `Fixtures/ConcurrencyCounterexamples.lean` shows both instances, and
    `LEAN-L12-PROOF.md` lists them. L12's `TerminatedFollowsInOrder` says
    what overlap permission promises of an execution the host terminates
    ([2091.md](LEAN-L12/2091.md)). What the
    execution observed before the termination is no prefix of what an
    execution in order observes (`terminatedHosts`), so the statement first
    sets aside the host effects of members after one that has not completed;
    `Fixtures/HostTermination.lean` checks both instances against it.
- L4's `ReleasedExactlyOnce` requires each handle to have ended, or to be in
  the state or value of an object with a handle left, only when the root returns a
  status holding no handle. Its end clause (`HandlesEndedOrKept`) and `Report.releasedOnce` both exclude traces with a
  `hostTermination` event. In `Fixtures/OwnershipCounterexamples.lean`,
  `terminatedAfterShare` shows why. The host ends the execution just after
  creation with one handle given and none ended. `ReleaseTrace.of_reaches`
  preserves the handle balance and the order of consumption and free even
  across this step.
- L4's `Realized.CountHandles` also covers the final machine. Host
  termination supplies an external status without giving any handles.
  `HandlesCountedIn.terminate` proves this step preserves the live objects'
  counts. See [block H](LEAN-L4.md#block-hs-parts) for the comparison with
  an entry returning the same handle.
- L14's first case, merged after the machine had the host's steps on this
  branch: `FirstCaseEnds`, `FirstCaseProgress` and the second clause of
  `GuardedDivisionSafe` concluded status 0 at every final machine, or at
  the end of every fair execution, for every environment, and an environment
  may terminate the execution at its first step with status 7. Corrected,
  as the owner chose: they take `m.endedByHost = false` (`FirstCaseProgress`
  at every machine of the execution), so each says the execution ends with
  status 0 or the host terminates it. `Env.unordered`, which other parts'
  statements read, is unchanged. The walk follows every source under the
  empty environment, and `reaches_empty` and `path_empty` (`WalkSafe.lean`)
  show that another environment adds at most the termination as the last
  step. The other statements of the first case conclude nothing the
  termination changes and keep their form. The limit is recorded in the
  three statements' doc comments and in
  [FIRST-CASE.md](../places-and-progress/FIRST-CASE.md#the-propositions).
- L14's first case of automatic overlap, merged in the same way: the case
  makes no host effect before its end, so an environment may terminate it
  at any step. `OverlapCaseEnds` and `OverlapCaseMembersReturn` were false of
  such an execution, and both forms of `OverlapCaseKeepsInOrder` too: the
  host may terminate one that has taken the site after the later call wrote
  `right` and before the earlier call wrote `left`, a store no in-order
  execution holds. Corrected, as the architect chose for the owner on
  2026-12-15: the four take `m.endedByHost = false` of the machine they are
  given, and the other three keep their text; `OverlapCaseHostHistory` covers the terminations. The
  walks still run under environments that name no termination;
  `notTerminates_of_end` and `reaches_lift` (`WalkTests.lean`) carry a walk's
  executions to every environment an end the host did not make shows does
  not terminate before it. The limit is recorded in the four statements' doc
  comments and in
  [OVERLAP-CASE.md](../places-and-progress/OVERLAP-CASE.md#the-hosts-termination-494).
- L14's variant of that case whose first member never returns (#1229), and
  part L12's per-machine premises on the case (#1259), merged in the same
  way. `OverlapStallRunsOn` said that every prefix runs on, and a terminated
  one has ended; `OverlapCaseInOrderFinals` and `OverlapCaseTakenFinals`
  said that a final machine's members are done, and the host may terminate
  an execution while a member runs; `OverlapCaseTakenFaithful` gave part
  L12's pieces their premises, one of which is an execution the host did not
  terminate. Corrected, as the architect chose for the owner on 2026-12-15:
  `OverlapStallRunsOn` takes `m.endedByHost = false`, the other three and
  the theorems of `OverlapCaseTrees.lean` that use them take
  `¬ HostTerminated m`, and the case's five other premise statements keep
  their text and speak of terminated executions too. A machine an execution
  reaches is a walked one or the host's termination of one, which keeps the
  walked machine's state but its end and adds its event to the trace
  (`TerminatedFrom`, `PremiseWalk.lean`). Part L12's check that a word's
  handles stay within a member no longer reads the host's status as a
  holder, as the handle count already did not. Guards run the
  counterexamples: `Fixtures/OverlapStall.lean` a prefix of the variant the
  host ended while a taken member runs, `Fixtures/PremiseForms.lean` an
  execution that declines the site ended while a member's frame is on the
  root's stack, and the overlap case's guard of a taken member not completed
  serves `OverlapCaseTakenFinals`. The limit is recorded in the
  statements' doc comments and in
  [OVERLAP-CASE.md](../places-and-progress/OVERLAP-CASE.md#the-hosts-termination-of-the-premises-494).

## Readings of the text

- **The derived context record of a forwarded failure (ERR-3).** The
  checked program attaches it to the failure edge and writes it at no site.
  The model's forwarding returns the failure unchanged and does not carry the
  record, since the record is in no host execution event and so in no
  observable behavior. `PropagateForwards` says the dispatch hands a
  success's payload to the success continuation and the failure, unchanged,
  to the failure continuation.
- **Returning the failure (ERR-3, FN-1).** `ForwardedFailureReturned` in
  `CallStatements.lean` is proved in `CallProof/Forwarding.lean`. At the
  step executing the row, `Passes` fixes the operand in that step's store. The strand may have
  reached the same point earlier with work still queued. `ReturnsWith`
  allows immediate return or a write followed by a scope exit. In the
  latter case the strand takes the queued releases and the steps they
  generate, including the end of life of an object whose last handle
  ends and the release of its state [EXEC-2, EXEC-6]. The sink consumes
  the saved value. The statement covers the rows this relation realizes.
  In particular, `Rows.lean`'s `returnWith` for a function with a
  whole-statement start goes through a join before `returnRest` and
  lies outside that relation.

  `ResultUntouched` is owed along the chosen path, including intervening
  host and cleanup steps. L2 gives the layout, L4 constrains the paths
  that can reach the binding, and L12 constrains the other strands.
  Their composition still owes isolation of the temporary. L4's
  `EffectCover` covers external row writes, `WaitingDestApart` concerns
  a waiting caller's destination, and `ReleaseFixedPerEdge` describes
  the initial releases. None rules out every intervening access.
  `Fixtures/CallsTesting.lean` runs two schedules from the same exit.
  One returns the original error, the other writes the temporary from
  another strand and returns the replacement. Even an equal write fails
  the premise.
- **`exit_now`.** HOST-2's context end by a waiting host call is a call event
  followed by the context end event in one step (`Control.endExecution`),
  as SKELETON's S3 lists them.
- **EFF-3's licence.** The licensed callee is a function with a definition: a
  host function's call reads its outcome, an input. Deduplicating a call
  removes its steps, its activation and, where the callee reaches an overlap
  site, a count of sites and the origins of the site's members; since the
  deduplicated node runs in every activation, in a loop or in each call of its
  function, it may remove several runs of each. No host call is removed, so
  every count of host calls and of the inputs stays. What changes is the names
  of the members and contexts the same origin starts later.
  `PureLicenceSound` therefore gives the deduplicated code the same inputs and
  compares the same history and end, both under one renaming of strands
  (`Inputs.rename`, `SameObserved` in `Renaming.lean`), and chooses anew only
  the exhaustion, keyed by a strand's count of steps, and the overlap choice,
  keyed by an origin's count of sites.
  The renaming needs two premises. The rows use identities only as names
  (`RowsFollowRenaming`): a row that returned its activation's number would
  show the activations left out. And the callee's row covers its accesses
  (`RowCoverHyp`), without which an empty row would not say that the callee
  reads nothing of its caller. An overlap site in the callee gives one result
  under either choice by `SafeRuns`, `CellsAccumulate` and `CellsLawfulIn`.
  The copy that replaces the call consumes no argument, so the call's own step
  only reads (`CallTakesNothing`); a compiler that deduplicates a call taking
  an argument releases the argument as well.
  `Fixtures/Dedup.lean` runs four programs on both codes: a loop, for which it
  proves the premises of the calls and of the callee's code; a callee with an
  overlap site before a site and a started context of the caller, where the
  renaming moves two strands; a callee that reads a clock, which
  `LicensedReadsNone` refuses and whose deduplication changes the status; and
  the row that returns its activation's number. Its `ResultsKeptBetween`
  example checks, by the kernel's evaluation, every machine of the root
  context's run, which holds every machine an execution reaches when only the
  root context steps.
- **The places a call names at a step.** A strand's step reads a cell's copy
  in place of the cell (`Place.redirectBy`), and part L4's places read the
  store as the code names it. `Fixtures/CallPlaces.lean` proves
  `DestinationsRealized` of a host call in a loop over `buf[lo..hi]` and of
  an update through a reference parameter by reading the row's execution
  back, for a strand that reaches no copy; it shows that no strand of those
  runs has one from the root context's run, which holds every machine an
  execution reaches. No statement of parts L1 or L12 yet says that code
  that starts no overlapped run gives no strand a copy.
- **EFF-1's order of conditions.** The rule judges each entry in written
  order: a read entry stands after no write entry, then its root, its steps,
  the names of its positions (`Entry.misnamed`), its place in the order of its
  category (`Entry.after`), a written measure that is no window's `len`
  (`Entry.writesOtherMeasure`) and a repeated path. The entries another entry
  covers come after every entry has passed those, and a missing length
  (`missingLength`) after that. A read entry after a write entry, and an entry
  out of its category's order, are rejected at the complete row.
- **EFF-1's steps by type.** Each field named below an effect path's root is
  a deferred use EFF-1 judges by its owner's type, and a path continues only
  through the steps its root's type supplies, so a row naming `values.cap` of
  an `Array` or `values.head` of a `Slots` is rejected by EFF-1 at the entry,
  as the manifest's three cases say. The model's judgment checks it right
  after the root, with the first step not supplied (`Eff1Why.stepNotSupplied`),
  reading each step's type by `TypeSys.step`. A source generic supplies no window
  part; PRE-1's window parameter is the compiler's, and the rows over it are
  the operation table's window rows, judged at each call at the operand's
  type (OP-10), which `eff1Check` does not judge.

## Appendix B

The owner chose to model the host call layer alone (decision
`the-host-layer-is-modeled-once`). Of PRE-2's 576 counted lines, its
sentence on host modules themselves is marked on `HostPermits`; its
declaration text, its outcomes and histories, its type property cells and
its `Rejection: none.` are listed outside in `proof/Whitefoot/coverage.txt`,
444 distinct lines, each with its ground. `Fixtures/Calls.lean` writes three
of the appendix's histories as examples over the machine's histories: a
clock that never goes back, a cancellation after a produced outcome, and
`exit_now`.
