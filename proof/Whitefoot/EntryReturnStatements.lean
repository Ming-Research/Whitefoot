module

public import Whitefoot.DescribeStatements.ClauseReads
public import Whitefoot.DescribeStatements.Headers
public import Whitefoot.DescribeStatements.Objects
public import Whitefoot.OwnProofs.StrandLocal
public import Whitefoot.RowActsStatements.Evaluation
public import Whitefoot.WriteBackStatements

/-!
# The parts of `EntriesAndReturns` (part L8)

An activation begins at its function's entry, and goes on after each call it
makes. `EntersAndReturns` says that both are runs of the symbolic code. Four
parts give it, each a statement of its own; `DescribeProof/Entries.lean`
proves that they do, and
`research/investigations/spec-redesign/LEAN-L8/1912.md` says how each is to be
proved.

- `EntriesDescribed` (#1992): the first arrival of an activation meets what
  its function's entry asks (`EntryArrival`). It takes that the row that enters
  a function passes it live references to typed places (`RowsPassArguments`,
  proved in `DescribeProof/PassedRows.lean`), and that the places a callee's effects select from its arguments are
  apart where one is written (`EntryArgumentsApart`, #2165).
  `SuppliedEntriesMeet` (#2176) says of the first arrival in a definition the
  build supplies what the trusted base asks of it (`EntryMeets`).
- `ReturnsKeepStore` (`DescribeProof/Returns/Statements.lean`, #2179): what a
  call that ran a body did to the store (`StoreKept`).
- `ReturnsGiveGuarantees`: what its callee guarantees, and the way on
  from the return (`GoesOn`); and the same of a started call that is joined.
  It takes that the references a postcondition reads through are valid when
  the callee returns (`ReturnedReferencesValid`, proved), that what the clauses of
  a library or host function read is there (`SuppliedReturnsReadThere`, #2176),
  and that the state a close hands back satisfies its type's invariants
  (`ClosedStatesHold`, #2176, with the handback facts from #2452). It is in two halves, which
  `returnsGiveGuarantees` puts together: `CalleesGuarantee`
  (proved in `DescribeProof/CalleeEnds/Guarantees.lean`, #2189) and
  `ReturnsGoOn` (#2187), which takes the first. Of a join both take that it is
  in the reach of its start (`JoinsReachTheirStarts`, #2187).
- `InPlaceCallsDescribed` (#2192) combines the statements for operations
  completed in the row (`RowCallsDescribed`, proved in
  `DescribeProof/InPlaceDescribed.lean`, #2384) and host calls
  (`HostCallsDescribed`, open, #2385). What the call made in place leaves its caller is
  proved (`DescribeProof/InPlaceReturns.lean`, #1995).

The last three owe that a call's writes are apart from what every other root
reads (`PlaceApart`), and that each element a root looks up is found as it was
(`lookupsKept`). `CallWritesApart` says both once, for a call of each
kind, and that the place an in-place update writes its result to is apart from
what other roots read; they take it.

The parts meet at the row that made the call (`CallRow`), the arrival its
arguments are evaluated at (`ArgumentsAt`), the machine in which the call
ended (`CallEnds`) and the arrival after the call. The second part gives one,
and the third speaks of any that is `BodyKept`. The third also takes the
fourth: a callee can return what a call it makes in place gives, and that this
row is at an end of its code is `InPlaceCallDescribed.ends`.
-/

@[expose] public section


namespace Kernel

/-! ## The call and what came of it -/

/-- The arrival `a1` at which the arguments of a call are evaluated, on the
way from the point of the frame `g` that makes it to the continuation
`start`, `args` being the valuations there. The run at that point has the
arguments of the calls the activation started before (`StartedHold`). -/
structure ArgumentsAt (R : Reader) (src : SourceProgram) (made : Machine SourcePt) (earlier : List (Machine SourcePt))
    (s : StrandId) (g : Frame SourcePt) (start : SPt) (before : List (Act (R.setting src)))
    (info : CallInfo (R.setting src)) (after : List (Act (R.setting src))) (st : State (R.setting src))
    (inputs : SValuation → Prop) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop) : Prop where
  into : SymCode.into (R.symbolic src) start = .continuation (SPt.of g.point) before info after
  state : R.stateAt src (SPt.of g.point) = some st
  walked : R.Walked src s g.readAct (made :: earlier) (SPt.of g.point) (R.reading src made earlier s g) inputs
  taken : ActsTaken (R.setting src) st before (R.reading src made earlier s g) a1 inputs args
  entry : a1.entry = (R.reading src made earlier s g).entry
  place : a1.place = (R.reading src made earlier s g).place
  took : a1.took = (R.reading src made earlier s g).took
  started : R.StartedHold src (made :: earlier) s g inputs

theorem ArgumentsAt.traced {R : Reader} {src : SourceProgram} {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt} {start : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (h : ArgumentsAt R src made earlier s g start before info after st inputs a1 args) :
    R.Traced src s g.readAct (made :: earlier) (SPt.of g.point) (R.reading src made earlier s g) inputs :=
  h.walked.traced

/-- What a call did to the caller's store: `a1` is the arrival its arguments
are evaluated at, and `a2` the one after it, with the callee's parameters
`params` and its result.

`call` is `CallReturned` but for what its clauses' reads hold
(`ReadUse.available`), which `ClauseReadsAvailable` gives from the
postconditions. So it owes that every place outside the call's row is as it
was; that each reference the row writes through has one target, at which the
version and the store have one shape (`writesAlike`, in `rowPlaces`), the
write lies under a declared one and apart from what every other root reads,
before the call and after it (`PlaceApart`); that each element looked up is
found as it was before the call (`lookupsKept`); that the call brings into view
no part on which the version and the store differed (`shownAlike`); and where the
state finds each reference the return's clauses read through
(`ReturnSelectionSource`). `atEnd` is the machine in which the call ended
(`CallEnds`) in the execution `ms`, newest machine included: where a clause reads through a parameter
(`CallInfo.readsThrough`) the two stores hold the same, and each place
the call writes holds after it what that machine holds there. The return has
the history of the machine it goes on from (`Control.goesOnFrom`). The
contract history `view` is used only for the clause batch and its sources.
`BodyKept` fixes it from the execution and the returning activation. -/
structure StoreKept (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) (s : StrandId)
    (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt) (store : Store)
    (events : List RowEvent) (c : Control SourcePt) (st : State (R.setting src))
    (info : CallInfo (R.setting src)) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
    (a2 : ArrivalAt (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting))
    (result : RootEntry (R.setting src).toRelSetting) (atEnd : Machine SourcePt)
    (view : (R.setting src).History) : Prop where
  same : a1.sameBut a2
  given : ∀ v, args v → CoversUnder (R.setting src) st a1 v → ReturnArgs (R.setting src) st info v params
  call : ∀ v, args v → CoversUnder (R.setting src) st a1 v →
    (∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses,
      info.capturedCount u = false →
      u.available (R.setting src) (returnFrame (R.setting src) params result a1.store a2.store view)) →
    CallReturned (R.setting src) st info v a1 { a2 with history := view } params result
  ended : CallEnds R src ms s made earlier g store events params atEnd c
  history : a2.history = R.history src (c.goesOnFrom made atEnd).trace
  reads : ∀ e ∈ params, info.readsThrough e.name → ∀ p ∈ heldPlaces e.held, a2.store.get? p = atEnd.store.get? p
  written : ∀ v, args v → CoversUnder (R.setting src) st a1 v →
    ∀ w ∈ callPlaces (R.setting src) st info v a1.store, a2.store.get? w.2 = atEnd.store.get? w.2
  tabled : ∀ op, (R.setting src).rowOp info.callee = some op → view = a2.history

/-- What a call guarantees the caller: the result is one of the callee's result
type, and the postconditions and the type invariants hold in the frame of the
return. -/
structure ResultGiven (R : Reader) (src : SourceProgram) (info : CallInfo (R.setting src))
    (a1 a2 : ArrivalAt (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting))
    (result : RootEntry (R.setting src).toRelSetting) : Prop where
  typed : ResultEntry (R.setting src) info result
  posts : PostconditionsAtReturn (R.setting src) info
    (returnFrame (R.setting src) params result a1.store a2.store a2.history)
  invariants : InvariantsAtReturn (R.setting src) info
    (returnFrame (R.setting src) params result a1.store a2.store a2.history)

/-- How the caller goes on from the arrival `a2` after a call that gave
`result`: the acts after the call take its result, each write giving its place
what the act says (`WriteGives`), and the transfers after them reach the
caller's arrival in the newest machine by the way of one step
(`Reader.StepWay`), agreeing with its moment (`Moment`, `Reader.ValidIn`). The
acts after the call pass no join, so they keep what the joins took. The last
arrival there has the entry store and the places `a2` has, what the state reads
of it is untouched, the versions follow the store, and the hidden slots hold
what the run names (`Reader.SlotsHold`): the call's result among them, where a
later row of the statement takes it. -/
def WayOn (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (start : SPt) (st : State (R.setting src)) (info : CallInfo (R.setting src))
    (after : List (Act (R.setting src))) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
    (a2 : ArrivalAt (R.setting src)) (result : RootEntry (R.setting src).toRelSetting) : Prop :=
  ∃ b out last to_,
    ActsTaken (R.setting src) (callContinuation (R.setting src) st info) after a2 b
      (FromCall st info a1 a2 result.held args) out ∧
    b.took = a2.took ∧
    (∃ t ends, R.Moment src m prior s f t ends ∧
      R.StepWay src (R.ValidIn src f.readAct t ends) start b out (SPt.of f.point) last to_) ∧
    last.entry = a2.entry ∧ last.place = a2.place ∧
    (∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ v, to_ v →
      CoversUnder (R.setting src) state last v →
        Untouched (R.setting src) state v last (R.reading src m prior s f)) ∧
    VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) to_ ∧
    R.SlotsHold src f (R.reading src m prior s f) to_

/-- What a call guarantees the caller (`ResultGiven`), and how the caller goes
on from the arrival `a2` after it (`WayOn`). -/
structure GoesOn (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (start : SPt) (st : State (R.setting src)) (info : CallInfo (R.setting src))
    (after : List (Act (R.setting src))) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
    (a2 : ArrivalAt (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting))
    (result : RootEntry (R.setting src).toRelSetting) (view : (R.setting src).History) : Prop
    extends ResultGiven R src info a1 { a2 with history := view } params result where
  goes : WayOn R src m prior s f start st info after a1 args a2 result

/-- `StoreKept` for a call that ran a body, `h` being its callee's frame at
the end: the result is what the callee returned, under the name and the type
the callee declares (`StoreKept` holds of a result of any name that no clause
reads), and at every root the caller's strand can read (`KeptRoot`) the caller's store, with the destinations the call
left empty emptied (`Control.vacated`), is the store when the callee's last row
has run. So the caller reads the same in the two, a value in a hidden slot
among it. The return writes the destinations after that. -/
structure BodyKept (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) (s : StrandId)
    (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt) (store : Store)
    (events : List RowEvent) (c : Control SourcePt) (st : State (R.setting src))
    (info : CallInfo (R.setting src)) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
    (a2 : ArrivalAt (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting))
    (result : RootEntry (R.setting src).toRelSetting) (atEnd : Machine SourcePt) (h : Frame SourcePt)
    (rs : List Owned) : Prop
    extends StoreKept R src ms s made earlier g store events c st info a1 args a2 params result atEnd
      (ClauseReads.bodyHistory R src ms made earlier g h atEnd) where
  counts : ReturnCounts (R.setting src) info (returnFrame (R.setting src) params result a1.store a2.store a2.history)
  ends : CalleeEnds R src ms.tail s g.act earlier h rs atEnd
  returned : result.held = .owned (packResults rs)
  named : result.name = info.contract.result ∧ result.ty = info.resultTy
  kept : ∀ under, atEnd.strand? s = some under →
    StrandLocal.SameOn (KeptRoot s under.holding h.act) atEnd.store (a2.store.emptied (c.vacated store))

/-- `StoreKept` for a started call that a row joined by its destination
`dest`: `t` is the strand it ran in, whose only frame `h` returned `rs`
(`FrameReturns`), and the result is what it returned, under the name and the
type the callee declares. `StoreKept` alone leaves open which value `result`
is, since no row of a table gives it, and what a clause does not read of its
name and type. -/
structure JoinKept (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) (s : StrandId)
    (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt) (store : Store)
    (events : List RowEvent) (dest : Place) (next : SourcePt) (st : State (R.setting src))
    (info : CallInfo (R.setting src)) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
    (a2 : ArrivalAt (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting))
    (result : RootEntry (R.setting src).toRelSetting) (atEnd : Machine SourcePt) (t : StrandId)
    (under : Strand SourcePt) (n : Machine SourcePt) (later : List (Machine SourcePt)) (h : Frame SourcePt)
    (rs : List Owned) : Prop
    extends StoreKept R src ms s made earlier g store events (.joinOne dest next) st info a1 args a2 params result
      atEnd a2.history where
  child : t ∈ g.children
  ends : FrameReturns R src ms.tail t under n later h rs atEnd
  /-- The strand finished before the join did, so a machine follows its last row. -/
  followed : later.length + 1 < ms.tail.length
  alone : under.frames = [h]
  into : under.resultTo = some dest
  atEntry : ParametersAtEntry h.act params
  returned : result.held = .owned (packResults rs)
  named : result.name = info.contract.result ∧ result.ty = info.resultTy

/-! ## What each part takes -/

/-- A part takes what `EntriesAndReturns` takes, and that each reference read
through selects one target (`ReferencesSelect`, #2161). -/
def OfEntries (S : ∀ (_ : Reader) (_ : SourceProgram) (_ : Env) (_ : EntryStart) (_ : Machine SourcePt)
    (_ : List (Machine SourcePt)), Prop) : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs →
    EveryDescribed KeepsWays → ReferencesSelect → ClauseReadsAvailable → EveryDescribed S

/-- What `OfEntries` takes but `ClauseReadsAvailable`, for a statement that
itself gives what the clauses of a return read, or is taken by one that does. -/
def BeforeReads (S : ∀ (_ : Reader) (_ : SourceProgram) (_ : Env) (_ : EntryStart) (_ : Machine SourcePt)
    (_ : List (Machine SourcePt)), Prop) : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs →
    EveryDescribed KeepsWays → ReferencesSelect → EveryDescribed S

/-! ## What a call writes is apart from what other roots read (#2178) -/

/-- A store after a call, as far as what the call's row writes is concerned:
`a1` is the arrival its arguments are evaluated at. Every place apart from
those the row writes is as it was, the values around those keep their shape
where no written place covers them, and those hold what they hold in the
machine in which the call ended. -/
structure ReplayedWrites {σ : StateSetting} (written : List (String × Place))
    (a1 a2 : ArrivalAt σ) (finish : Store) : Prop where
  same : a1.sameBut a2
  outside : ∀ p, (∀ w ∈ written, ¬ w.2.overlaps p) → a2.store.get? p = a1.store.get? p
  around : ∀ w ∈ written, ancestorsKept written a1.store a2.store w = true
  taken : ∀ w ∈ written, a2.store.get? w.2 = finish.get? w.2

/-- A physical caller additionally has an end at which it can resume. -/
structure TakenAfter (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) (s : StrandId)
    (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt) (store : Store)
    (events : List RowEvent) (c : Control SourcePt) (written : List (String × Place))
    (a1 a2 : ArrivalAt (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting))
    (atEnd : Machine SourcePt) : Prop
    extends ReplayedWrites written a1 a2 atEnd.store where
  ended : CallEnds R src ms s made earlier g store events params atEnd c

/-- The place an act writes is one the function's own row declares it writes,
and is apart from what every other root of the state reads, as the act asks to
be taken (`ActTaken`). An act that writes no place of a root asks nothing. -/
def WriteBackApart {σ : StateSetting} (st : State σ) (v : SValuation) (a : ArrivalAt σ) : Act σ → Prop
  | .write root place _ _ => ∀ p, placeUnder σ st v root place = some p →
      attributedWrite st a root p true = true ∧ PlaceApart st a root p
  | .through ref place _ _ => ∀ t p,
      (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
      throughPlace σ st v a.store ref t place = some p →
      attributedWrite st a t.root p true = true ∧ PlaceApart st a t.root p
  | _ => True

/-- At a single call and valuation, combine what holds at the arguments'
arrival and what holds after the call. A write through a reference parameter
lies under a write of the caller's row. A local write needs no row entry
[EFF-2]. Both are apart from what other roots read. A window part or page
has its length compared too (`rowLengths`). For an element looked up by
length, `lookupsKept` asks that the lookup still gives the same answer.
This covers calls of bodies, joins, calls made in place and host calls.
A host call can end on the very step that reaches this arrival, so
`TakenAfter` includes the newest machine when checking `CallEnds.host`.
The acts after the call include writing back a result (`WriteBackApart`). -/
def CallWriteApartWith (combine : Prop → Prop → Prop) (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events c, CallRow R src prior s f.readAct made earlier g strand store events c →
    ∀ start before info after st inputs a1 args,
      ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    combine
      (∀ w ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
        attributedWrite (st.applyAll before) a1 w.1 w.2 = true ∧
          PlaceApart (st.applyAll before) a1 w.1 w.2 (atCall := true))
      (∀ a2 params atEnd,
        TakenAfter R src (m :: prior) s made earlier g store events c
          (callPlaces (R.setting src) (st.applyAll before) info v a1.store) a1 a2 params atEnd →
        (∀ w ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
          PlaceApart (st.applyAll before) a2 w.1 w.2 (atCall := true)) ∧
        lookupsKept (st.applyAll before) a1 a2 (callPlaces (R.setting src) (st.applyAll before) info v a1.store) = true ∧
        ∀ held first act rest, after = first ++ act :: rest → ∀ b out,
          ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) first a2 b
            (FromCall (st.applyAll before) info a1 a2 held args) out →
          ∀ u, out u →
            CoversUnder (R.setting src) ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first) b u →
            WriteBackApart ((callContinuation (R.setting src) (st.applyAll before) info).applyAll first) u b act)

/-- Both conclusions for the same arguments, before and after the call. -/
def CallWriteApart := CallWriteApartWith And

/-- The first conclusion requires no return or store after the call. -/
def CallWriteApartBefore := CallWriteApartWith (fun p _ => p)

/-- What remains to show given the effects of the call in `TakenAfter`. -/
def CallWriteApartAfter := CallWriteApartWith (fun _ q => q)

/-- The caller's frame agrees with chapter 7, and the paths of its node
reach the places written through its parameters. -/
def CallWritesApartBefore : Prop := FramesAgree → ParametersReachStorage → OfEntries CallWriteApartBefore

/-- The comparison at a running frame before its call. A path through
another parameter may name an index that has no place in the current store,
so the comparison of selected places alone cannot supply this bound. -/
def WindowComparisonsAtCalls : Prop :=
  ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed),
    DescribePremises w permits src env start received → RaceFreeRuns (R.started src start received) env →
      ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
        DescribedSoFar (R := R) src env start received m prior →
          letI := R.bodyTypes src
          RowWindowsApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m

def CallWritesApartAfter : Prop :=
  FramesAgree → ParametersReachStorage → WindowComparisonsAtCalls → OfEntries CallWriteApartAfter

def CallWritesApart : Prop := OfEntries CallWriteApart

/-- A part that speaks of the store after a call takes `CallWritesApart` as
well. -/
def OfCalls (S : ∀ (_ : Reader) (_ : SourceProgram) (_ : Env) (_ : EntryStart)
    (_ : Machine SourcePt) (_ : List (Machine SourcePt)), Prop) : Prop := CallWritesApart → OfEntries S

/-- Where a call's arguments are evaluated, steps of types lead to each place a
reference it writes through holds from one of the root its target names
(`rootPlaces`), and a parameter's referent the call writes to holds values of
its type. `WritesLed` says this of a row's own write through a reference. -/
def CallLed (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → ∀ start before info after st inputs a1 args,
    ArgumentsAt R src m prior s f start before info after st inputs a1 args →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ y region r, (y, region) ∈ (R.setting src).rowWrites info.callee → info.refs.lookup y = some r →
      LiveReference st (R.reading src m prior s f) inputs before a1 args v r →
    ∀ t, ((st.applyAll before).targetsOf (st.applyAll before).nodes.length r).filter
        (RefTarget.selected v (evalAll (R.setting src) v (st.applyAll before))) = [t] →
    ∀ h rty, contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon r) = some h →
      ((st.applyAll before).tyOf ((st.applyAll before).canon r)).bind (R.setting src).referent = some rty →
      (∀ x ∈ h.typedPlaces rty, ∃ u ∈ rootPlaces (st.applyAll before) a1 t.root, ∃ q, x.1 = u.1.below q ∧
        TypeLeads (R.setting src) (tagsAt a1.store u.1) u.2 q x.2) ∧
      ∀ d c ty, (st.applyAll before).formal? t.root = some d → a1.capture d = some c →
        ((st.applyAll before).rootVer t.root).bind (st.applyAll before).tyOf = some ty →
        ReferentThere (R.setting src) a1.store ty c

/-- `CallLed` at each call of an execution whose machines so far are described. The
way to a reference's target is kept as `ReferencesSelect` keeps it (#2161). #2441
proves it. -/
def CallPlacesLed : Prop :=
  StepStaysCovered → AcceptedCodeFormed → EveryDescribed KeepsWays → ReferencesSelect → EveryDescribed CallLed

/-! ## Entries (#1992) -/

/-- The first arrival of an activation of a function of the source, as the
machine reads it, meets what its function's entry asks, and the transfers from there reach its point by the
way of one step (`Reader.StepWay`), agreeing with its moment (`Moment`,
`Reader.ValidIn`). There the versions follow the store and the hidden slots
hold what the run names. The program's first activation has it from the trusted
base; another from the state of its caller, which covers the call or the start
and derived the requirements there. That the arguments are apart where the
callee's row writes one of them (`comparedApart`) is `EntryArgumentsApart`. -/
def EntryDescribed (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → R.InSource src f.point → Reader.Arrives (m :: prior) s f → R.lastPoint src prior s f = none →
    ∃ start sig, SymCode.into (R.symbolic src) start = .entry sig ∧
      EntryArrival (R.setting src) sig (R.reading src m prior s f) ∧
      ∃ last to_, (∃ t ends, R.Moment src m prior s f t ends ∧
          R.StepWay src (R.ValidIn src f.readAct t ends) start (R.reading src m prior s f) (fun _ => True)
            (SPt.of f.point) last to_) ∧
        Settles (R.symbolic src) (R.derives src) (SPt.of f.point) to_ last (R.reading src m prior s f) ∧
        VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) to_ ∧
        R.SlotsHold src f (R.reading src m prior s f) to_

namespace DescribeProof.EntryRows

/-- The control `c` enters the function at `entry` with the arguments `args`:
a call, a start or a self-tail transfer. -/
def Entering (c : Control SourcePt) (entry : SourcePt) (args : List (String × Held)) : Prop :=
  (∃ dests resume, c = .call entry args dests resume) ∨
  (∃ dest next walk, c = .start entry args dest next walk) ∨ ∃ rel, c = .tail entry args rel

theorem Entering.passes {c : Control SourcePt} {entry : SourcePt} {args : List (String × Held)}
    (h : Entering c entry args) : c.passed = some args := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem entering_iff_passed (c : Control SourcePt) (args : List (String × Held)) :
    (∃ entry, Entering c entry args) ↔ c.passed = some args := by
  constructor
  · rintro ⟨_, h⟩
    exact h.passes
  · cases c <;> simp [Control.passed, Entering]

theorem Entering.unique {c : Control SourcePt} {p q : SourcePt} {args : List (String × Held)}
    (hp : Entering c p args) (hq : Entering c q args) : p = q := by
  rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hq with ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, eq⟩ <;> cases eq <;> rfl

end DescribeProof.EntryRows

/-- Match both the symbolic callee and the point the row entered. An
unused declaration for a source function does not specify its mode. -/
def Reader.SignatureOf (R : Reader) (src : SourceProgram) (pt : SourcePt) (fn : String)
    (sig : EntrySig (R.setting src)) : Prop :=
  (∃ g ∈ (R.source src).fns, pt = entryOf g ∧ g.name = fn ∧ (R.stateParams src).entry g = some sig) ∨
    ∃ ty written, (R.layout src).entry fn = some pt ∧ (R.layout src).supplied pt = some fn ∧
      R.declaration src fn = some (sig, ty, written)

/-- `sig` is the signature of the function whose first point is `pt`. -/
def Reader.EntersWith (R : Reader) (src : SourceProgram) (pt : SourcePt) (sig : EntrySig (R.setting src)) : Prop :=
  (∃ g ∈ (R.source src).fns, pt = entryOf g ∧ (R.stateParams src).entry g = some sig) ∨
    ∃ fn ty written, (R.layout src).entry fn = some pt ∧ (R.layout src).supplied pt = some fn ∧
      R.declaration src fn = some (sig, ty, written)

theorem Reader.SignatureOf.entersWith {R : Reader} {src : SourceProgram} {pt : SourcePt} {fn : String}
    {sig : EntrySig (R.setting src)} (h : R.SignatureOf src pt fn sig) : R.EntersWith src pt sig := by
  rcases h with ⟨g, mem, point, _, lookup⟩ | ⟨ty, written, layout⟩
  · exact .inl ⟨g, mem, point, lookup⟩
  · exact .inr ⟨fn, ty, written, layout⟩

/-- Apply declaration agreement to the target of this expression, using
the offset of its callee token. -/
theorem Reader.signatureOf_instance {R : Reader} {src : SourceProgram} {caller name : String}
    {call : Tree} {t : CallTarget} {pt : SourcePt} (agree : DeclarationsAgree R src)
    (found : instanceAt (R.params src) caller call = some t)
    (kind : t.kind = .supplied pt) (named : t.name = name) :
    ∃ sig ty written, R.declaration src name = some (sig, ty, written) ∧ R.SignatureOf src pt name sig := by
  subst name
  obtain ⟨tok, _, target⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨sig, ty, written, _, decl, _, agrees⟩ := agree caller tok.start t target
  obtain ⟨entry, marker, _⟩ := agrees.entered pt kind
  exact ⟨sig, ty, written, decl, .inr ⟨ty, written, entry, marker, decl⟩⟩

/-- What a row that enters a function, by a call or a start, passes it: `before`
are the acts that evaluate the call's arguments, taken from the row's arrival
to `a1`, and `store` is the row's own store.

- `names`: each name it binds is a parameter's, or keeps what a reference
  parameter was given (`entryName`) [FN-1, REF-1].
- `references`: each reference passed is live where the arguments are
  evaluated (`LiveReference`), holds in the row's store what a capture of its
  referent's type gives [REF-4], in the mode the callee's entry observes it in,
  and holds there what it held where the arguments were evaluated: the row
  writes nothing below it after.

What the row was accepted by, chapter 7's judgment of its call, says this of
the places the call names; `rowsPassArguments` proves it of the step. -/
structure ArgumentsPassed (R : Reader) (src : SourceProgram) (st : State (R.setting src))
    (before : List (Act (R.setting src))) (info : CallInfo (R.setting src)) (a : ArrivalAt (R.setting src))
    (inputs : SValuation → Prop) (store : Store) (entry : SourcePt) (args : List (String × Held))
    (a1 : ArrivalAt (R.setting src)) (values : SValuation → Prop) : Prop where
  names : ∀ b ∈ args, ∃ x ∈ info.contract.params, b.1 = x ∨ b.1 = entryName x
  references : ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ x r h ty rty, info.refs.lookup x = some r →
      contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon r) = some h →
      (st.applyAll before).tyOf ((st.applyAll before).canon r) = some ty → (R.setting src).referent ty = some rty →
      LiveReference st a inputs before a1 values v r ∧
      (∀ sig, R.SignatureOf src entry info.callee sig →
        ∃ q, captureTyped (R.setting src) rty (sig.ranges.lookup x) store q h = true) ∧
      ∀ q ∈ heldPlaces h, a1.store.get? q = store.get? q

/-- Each row that enters a function passes it what `ArgumentsPassed` says. -/
def RowPassesArguments (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  R.Described src env start (m :: prior) → ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ st before info inputs, R.stateAt src (SPt.of f.point) = some st →
      (SPt.of f.point, before, info) ∈ (R.symbolic src).owedCalls →
      R.Traced src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs →
    ∀ store events c entry args,
      execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c →
      DescribeProof.EntryRows.Entering c entry args →
    ∀ a1 values, ArgumentsGiven R src m s f st before info (R.reading src m prior s f) inputs store events c a1 values →
      ArgumentsPassed R src st before info (R.reading src m prior s f) inputs store entry args a1 values

def RowsPassArguments : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs →
    EveryDescribed RowPassesArguments

/-- Where a caller's row entered a function, the places the function's row and
contract select from the arguments are apart where one is written
(`comparedApart`), in the store the activation begins in. The program's first
activation is left out: it has this from the trusted base.

The signature comes from the source or the library declaration (`Reader.EntersWith`).
`entryArgumentsApart` (`DescribeProof/EntryArguments.lean`) proves it in that store,
for source functions from what chapter 9 says there of the function's own row and contract
(`DescribePremises.apart`, `ranges` and `own`). Of a range whose end is past the
window's length, where chapter 9's path does not stand, `ranges` speaks of the
elements the window has. A supplied function instead uses the comparison at
the caller (`compared`), the actual declaration and operand reading
(`suppliedRead`) and the transfer of the observations to the installed arguments. -/
def EntryComparedApart (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  prior ≠ [] → ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → R.lastPoint src prior s f = none →
    ∀ sig, R.EntersWith src f.point sig →
      comparedApart (R.setting src) sig (R.reading src m prior s f).entry
        (entryFrame (R.setting src) sig (R.reading src m prior s f)).roots = true

def EntryArgumentsApart : Prop := RowsPassArguments → BeforeReads EntryComparedApart

def EntriesDescribed : Prop := RowsPassArguments → EntryArgumentsApart → OfEntries EntryDescribed

/-- What the trusted base asks at the entry of a definition the build supplies
is given by the caller, a function of the source (`SuppliedEntered`): its state
covers the call or the start and derived the requirements there, the
parameters hold what the row passed (`RowsPassArguments`), and the arguments are
apart where the callee's row writes one of them (`EntryArgumentsApart`). The
declaration the caller read is the one the trusted base speaks of
(`DescribePremises.declarations`). A definition calls no other
(`SuppliedConfined`), so each frame in one was entered so. With
`SuppliedMeets` it gives that no strand is stuck in one
(`operationsExcluded`). -/
def SuppliedEntriesMeet : Prop :=
  RowsPassArguments → EntryArgumentsApart → BeforeReads fun R src env start m _ => SuppliedEntered (R := R) src env start m

/-- The supplied entry used for the last row must have the arguments
of this start. A source function needs no such comparison. -/
def DescribeProof.JoinStore.JoinedEntries (R : Reader) (src : SourceProgram) (env : Env) (entryStart : EntryStart)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ made earlier s (g : Frame SourcePt) t under n later k rs atEnd, (made :: earlier) <:+ prior →
    t ∈ g.children → FrameReturns R src prior t under n later k rs atEnd → under.frames = [k] →
    ∀ n0 later0 g0 args0 acts0 info0,
      R.StartRow src (made :: earlier) s g.readAct n0 later0 g0 args0 acts0 info0 →
      (∃ n', (n' :: n0 :: later0) <:+ (made :: earlier) ∧ n0.strand? t = none ∧ (n'.strand? t).isSome = true) →
      (R.setting src).rowOp info0.callee ≠ none →
      ∃ m₀ s₀ st₀ f₀ sig ty written,
        SuppliedRuns (R := R) src env entryStart m₀ s₀ st₀ f₀ n t under k info0.callee sig ty written ∧
        ∀ x v, (x, v) ∈ args0 → ∃ p,
          (arrivalRead (R.setting src) (R.history src) referentBinding none s₀ f₀ m₀).place x = some p ∧
            m₀.store.get? p = some v

/-- #2274. At a join of a library operation the entry of the child
is the one that received the start's actual arguments. This uses the
description before the join, without the guarantees of the return. -/
def JoinedEntriesMeet : Prop :=
  RowsPassArguments → EntryArgumentsApart → BeforeReads fun R src env start _ prior =>
    DescribeProof.JoinStore.JoinedEntries R src env start prior

/-! ## The store after a call that ran a body (#2179) -/

/-- A call that ran a body and returned leaves the caller an arrival that is
`BodyKept`. Its store is the caller's with only the places of the call's row
taken from the machine, so it is no machine's own; `BodyKept.kept` says at
which roots the two hold the same. -/
def ReturnKeepsStore (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events entry given dests resume,
      CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume) →
    ∀ start before info after st inputs a1 args,
      ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
      ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
        (.call entry given dests resume) a1 args →
      ∃ a2 params result atEnd h rs,
        BodyKept R src (m :: prior) s made earlier g store events (.call entry given dests resume) (st.applyAll before) info
          a1 args a2 params result atEnd h rs

/-! ## The references a function's postconditions read (#2030) -/

/-- An obligation an exit of the function with the entry signature `sig` owes:
a written postcondition's, or a type invariant's at a call of the function. A
contract holds the names and clauses of a function and not its types, so the
call is told by its callee too. -/
def Reader.OwedAtEnd (R : Reader) (src : SourceProgram) (sig : EntrySig (R.setting src)) (o : Obligation) : Prop :=
  (∃ ex variantOf, o ∈ owedAtExit sig.contract ex false variantOf) ∨
    ∃ q p before info after, SymCode.into (R.symbolic src) q = .continuation p before info after ∧
      info.callee = sig.fn ∧ info.contract = sig.contract ∧ o ∈ invariantsOwedAtExit info

/-- A continuation of this function needs the referent, as witnessed
by a specific non-count read in its translated return clauses. -/
def Reader.TargetAtEnd (R : Reader) (src : SourceProgram) (sig : EntrySig (R.setting src)) (x : String) : Prop :=
  ∃ q pt before info after, SymCode.into (R.symbolic src) q = .continuation pt before info after ∧
    info.callee = sig.fn ∧ info.contract = sig.contract ∧ info.readsThrough x

/-- Where a function returned, each reference parameter that an obligation of
its ends reads through for storage is valid in the machine after its last row's events
(`FrameReturns`), at the binding that keeps what the function was given
(`entryName`), and a place it refers to holds a value in the store the read
selects. A name that the postcondition's route binds is a field of the result
and no parameter; formation admits no such binder [REL-5], and `RouteFits`
gives it. The postconditions are derived at the end from reads that reach a
value (`exitReads`), so this may not rest on their holding: it takes neither
`ClauseReadsAvailable` nor a statement that does. The return of a member of an
overlap site is left out: it ends no function, and a reference read at the
function's end can be without a value there and given one later. -/
def ReturnedReferenceValid (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (_ : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s under n later h rs atEnd, FrameReturns R src prior s under n later h rs atEnd → h.point.returnsMember = false →
    ∀ start sig, SymCode.into (R.symbolic src) start = .entry sig → start.fn = h.point.fn →
    ∀ o, R.OwedAtEnd src sig o → ∀ t ∈ o.rootReads, ∀ x atEntry, t.throughParameter? = some (x, atEntry) →
    x ∈ sig.params.map (·.1) →
    (∀ i rt, exitRoute sig.contract o = some (i, rt) → ∀ b ∈ rt.binds, b.bound ≠ x) →
    R.TargetAtEnd src sig x →
    ∀ p held, (R.reading src n later s h).place x = some p → (R.reading src n later s h).entry.get? p = some held →
      (∀ w, held ≠ .owned w) →
      (R.setting src).refValid (R.history src atEnd.trace) (.binding h.act (entryName x)) = true ∧
        ∀ q formed, held = .ref q formed →
          ((if atEntry then (R.reading src n later s h).entry else atEnd.store).get? q).isSome = true

def ReturnedReferencesValid : Prop := BeforeReads ReturnedReferenceValid

/-! ## The returns of library and host functions (#2176) -/

/-- Where a library function returned, each reference parameter that a clause
of a call's return reads through is valid, in the two histories the reads are
made in. The trusted base reads the postconditions at the parameter's own
binding, before the last row (`SuppliedMeets`); the caller reads them at the
binding that keeps what was passed (`ParametersAtEntry`), after it. A
parameter no clause reads through is left out: what the function writes
through another may end it, since EFF-5 compares only what the row and the
contract name. -/
def SuppliedReferencesValid (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s under n later h rs atEnd, FrameReturns R src prior s under n later h rs atEnd →
    ∀ fn sig ty written, (R.layout src).supplied h.point = some fn → R.declaration src fn = some (sig, ty, written) →
    ∀ q p before info after, SymCode.into (R.symbolic src) q = .continuation p before info after → info.callee = fn →
    ∀ x xty, (x, xty, true) ∈ sig.params → info.readsThrough x →
      (R.setting src).refValid (R.history src n.trace) (.binding h.act x) = true ∧
        (R.setting src).refValid (R.history src atEnd.trace) (.binding h.act (entryName x)) = true

/-- What the clauses of the return of a library or a host function read is
there, and the references they read through are valid at a library function's
own bindings (`SuppliedReferencesValid`). No run of the caller's symbolic code goes through such a callee, so this
does not follow as `ReturnsReadThere` does. A library function's parameters
stay bound while it runs, and EFF-5 holds what the other arguments write apart
from them; the machine binds none of a host function, whose postconditions read
through none (`DeclarationAgrees.host`). -/
def SuppliedReturnsReadThere : Prop :=
  RowsPassArguments → EntryArgumentsApart → SuppliedEntriesMeet →
    BeforeReads fun R src _ _ m prior =>
      ReturnReadsOf R src (fun callee => (R.declaration src callee).isSome = true) m prior ∧
        SuppliedReferencesValid R src prior

/-- Where a close of a shared object returned, called in the caller's strand
or started and joined later (`FrameReturns`), the state its result hands back
satisfies the invariants its type carries, as the caller's contract has them
(`Prelude.closedInvariants`). No definition promises them. The value is the
one the object's state held while no strand held it
(`DescribePremises.closes`), and such a state satisfies the invariants of the
type the object was made with (`ObjectStatesKept`). `DescribePremises.closeTypes` identifies that type
with the type of the result's payload at the same handback. -/
def ClosedStateHolds (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (_ : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s under n later h rs atEnd, FrameReturns R src prior s under n later h rs atEnd →
    ∀ fn sig ty written, (R.layout src).supplied h.point = some fn → R.Closes src fn →
      R.declaration src fn = some (sig, ty, written) →
      ∀ e ∈ Prelude.closedInvariants (R.setting src) ty,
        ExitHolds (R.setting src).toRelSetting
          (returnFrame (R.setting src) []
            { name := sig.contract.result, root := .binding h.act sig.contract.result, held := .owned (packResults rs),
              ty }
            n.store atEnd.store (R.history src atEnd.trace))
          sig.contract.result (e.atResult sig.contract.result)

def ClosedStatesHold : Prop := ObjectStatesKept → SuppliedEntriesMeet → OfEntries ClosedStateHolds

/-! ## What a returned call guarantees -/

/-- After a call that ran a body the activation goes on from one of the call's
continuations, whatever arrival after the call is `BodyKept`. The callee's run
reached its end (`Reader.EndsAt`), whose state derived the postconditions, and
what the clauses read there is what the callee's last machine holds
(`EndReads`). A library function has no run and no end of the symbolic code:
the trusted base gives its result the type and the written postconditions of
its declaration (`SuppliedMeets`, `ResultMeets`), entered as it was
(`SuppliedEntered`), and `ClosedStatesHold` gives the rest of the caller's
contract. For a function of the source, that each read reaches a value (`exitReads`) follows from
`ReturnedReferencesValid` and from what the obligation names and what its route
binds (`FormsProof.exitReads_of`, of `ExitNamed` and `RouteFits`). `CalleesGuarantee`
takes neither of those two, nor the source of each referent (`ExitSources`): its
proof gives them at the covered exit. -/
def BodyGuarantees (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events entry given dests resume,
      CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume) →
      PassesCall (R.symbolic src) (SPt.of g.point) →
      ∃ start before info after,
        SymCode.into (R.symbolic src) start = .continuation (SPt.of g.point) before info after ∧
        ∀ st inputs a1 args, ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
          VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
            (R.reading src made earlier s g) inputs →
          R.SlotsHold src g (R.reading src made earlier s g) inputs →
          ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
            (.call entry given dests resume) a1 args →
        ∀ a2 params result atEnd h rs,
          BodyKept R src (m :: prior) s made earlier g store events (.call entry given dests resume) (st.applyAll before) info
            a1 args a2 params result atEnd h rs →
          GoesOn R src m prior s f start (st.applyAll before) info after a1 args a2 params result
            (ClauseReads.bodyHistory R src (m :: prior) made earlier g h atEnd)

/-- What a joined call guarantees, of a function of the source or of the
library. The row that joins a started call [WAIT-3]
evaluates none of its arguments, which the start did, so this gives the
arrival at which their names are read and what the callee did to the store as
well. The names hold what the started function was given where the join is in
the reach of its start (`ArgumentsAt.started`): a start whose result a binding
takes is joined before control leaves its block [WAIT-3], which the proof
gives. -/
def JoinGuarantees (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events dest next,
      CallRow R src prior s f.readAct made earlier g strand store events (.joinOne dest next) →
      PassesCall (R.symbolic src) (SPt.of g.point) →
      (R.symbolic src).opens (PointReading.statement g.point) = [] ∧
        ∃ start before info after st inputs a1 args,
          ArgumentsAt R src made earlier s g start before info after st inputs a1 args ∧
          ∃ a2 params result atEnd t under n later h rs,
            JoinKept R src (m :: prior) s made earlier g store events dest next (st.applyAll before) info a1 args
              a2 params result atEnd t under n later h rs ∧
            GoesOn R src m prior s f start (st.applyAll before) info after a1 args a2 params result a2.history

/-- What a returned call guarantees: one that ran a body in the caller's
strand, and one a started context ran, at its join. -/
structure ReturnGivesGuarantees (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  body : BodyGuarantees R src m prior
  joined : JoinGuarantees R src m prior

/-! ## Calls made in place, and calls of the host (#2192) -/

/-- What a call of the host is. The activation goes on from one of the call's
continuations, by an arrival after the call that is `StoreKept`: what the host
wrote is apart from what another root reads, and lies where the call's row says.
The outcome meets the postconditions, and each value written is of the type of
the place it goes to, each selected element of a range included
(`hostGives_of_base`). A call that ends the execution goes on
nowhere, so nothing is said of it here. -/
def HostCallDescribed (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events fn args waits dest writes next,
      CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next) →
      PassesCall (R.symbolic src) (SPt.of g.point) →
      ∃ start before info after,
        SymCode.into (R.symbolic src) start = .continuation (SPt.of g.point) before info after ∧
        ∀ st inputs a1 values, ArgumentsAt R src made earlier s g start before info after st inputs a1 values →
          VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
            (R.reading src made earlier s g) inputs →
          R.SlotsHold src g (R.reading src made earlier s g) inputs →
          ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
            (.host fn args waits dest writes next) a1 values →
          ∃ a2 params result atEnd,
            StoreKept R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
              (st.applyAll before) info a1 values a2 params result atEnd a2.history ∧
            GoesOn R src m prior s f start (st.applyAll before) info after a1 values a2 params result a2.history

/-- What a call is that a row makes in place, of an operation's table row for
one, and enters no body for.

- `returns`: the activation goes on from one of the call's continuations, by
  an arrival after the call that is `StoreKept`: what the call wrote is apart
  from what another root reads (`PlaceApart`), as after a call that ran a
  body, and the step ran the row's function (`rowExecuted`) at operands that
  agree with the symbolic ones (`rowAgrees`). That row evaluated the call's
  arguments: the row that begins an overlap site is never the last one the
  activation left by, since the site's first member executes its statement's
  row next.
- `ends`: a row that returns what the call gave it is at an end that names
  it and reads there what the machine holds after the row (`EndReads`). -/
structure InPlaceCallDescribed (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  returns : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events c,
      CallRow R src prior s f.readAct made earlier g strand store events c →
      (∀ entry given dests resume, c ≠ .call entry given dests resume) → (∀ dest next, c ≠ .joinOne dest next) →
      (∀ fn args waits dest writes next, c ≠ .host fn args waits dest writes next) →
      PassesCall (R.symbolic src) (SPt.of g.point) →
      c.evaluatesArguments = true ∧ ∃ start before info after,
        SymCode.into (R.symbolic src) start = .continuation (SPt.of g.point) before info after ∧
        ∀ st inputs a1 args, ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
          VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
            (R.reading src made earlier s g) inputs →
          R.SlotsHold src g (R.reading src made earlier s g) inputs →
          ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events c a1 args →
          ∃ a2 params result atEnd,
            StoreKept R src (m :: prior) s made earlier g store events c (st.applyAll before) info a1 args a2 params result
              atEnd a2.history ∧
            GoesOn R src m prior s f start (st.applyAll before) info after a1 args a2 params result a2.history
  ends : R.Described src env start (m :: prior) → ∀ s f st, Ready m s f → m.strand? s = some st →
    PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ store events rs,
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) →
      R.EndsAt src m prior s f rs (m.afterRow s store events)

/-- Both of a machine: what a call is that a row makes in place, and what a call
of the host is. -/
def BodilessCallDescribed (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  InPlaceCallDescribed R src env start m prior ∧ HostCallDescribed R src env start m prior

/-! ## What a table row reads of the windows it is passed (#2240) -/

/-- Each window an operation table row reads through a reference it is passed
holds, in the version the state has of its root before the call, what the
store `s` holds at the place the reference names. -/
def WindowsHeld (σ : StateSetting) (st : State σ) (info : CallInfo σ) (v : SValuation) (s : Store) : Prop :=
  ∀ op, σ.rowOp info.callee = some op → ∀ t ∈ (tableCall st info op).targets, ∀ p q,
    t.place v (evalAll σ v st) = some (p, q) →
      (contentValue (evalAll σ v st) t.before).bind (·.at? q) = ownedAt s p

/-- Where a call that ran a body has returned, `WindowsHeld` holds of the
arrival its arguments were evaluated at, at each valuation there. A version
can lag behind the store under another writable reference parameter
(`versionsFollow`), and a call that ran a body gives a row's windows a second
time from the operands the versions have (`callValued`). So an operand read
where the version lags could give a window the store does not hold. It speaks
of the one call and of nothing after it. -/
def CallHoldsWindows (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events entry given dests resume,
      CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume) →
    ∀ start before info after st inputs a1 args,
      ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      WindowsHeld (R.setting src) (st.applyAll before) info v a1.store

/-- #2240 gives it of one call (`windows_before`), from the agreement of the
versions before the call and the parts of each referent the row reads. -/
def CallsHoldWindows : Prop := OfCalls CallHoldsWindows

/-! ## Where an update writes its call's result back (#2187) -/

/-- Where a call that ran a body has returned to an in-place update, the act
after the call that writes the result writes it at the place `q` the row saved
when it located the target (`WritesBackAt`), at each valuation that covers the
arrival after the call, and the result has the type of that place
(`Act.WritesTyped`). The row saves a place and the state names a path, so
without it nothing says that a path read again after the call leads to the
place the machine wrote. A call whose result goes elsewhere has another act
there, or none, and this asks nothing of it. -/
def CallWritesBack (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events entry given q resume,
      CallRow R src prior s f.readAct made earlier g strand store events (.call entry given [q] resume) →
    ∀ start before info act rest st inputs a1 args,
      ArgumentsAt R src made earlier s g start before info (act :: rest) st inputs a1 args →
      ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
        (.call entry given [q] resume) a1 args →
    ∀ a2 params result atEnd h rs,
      BodyKept R src (m :: prior) s made earlier g store events (.call entry given [q] resume) (st.applyAll before) info
        a1 args a2 params result atEnd h rs →
      ResultGiven R src info a1
        { a2 with history := ClauseReads.bodyHistory R src (m :: prior) made earlier g h atEnd } params result →
      act.WritesTyped (callContinuation (R.setting src) (st.applyAll before) info) ∧
        ∀ v, FromCall (st.applyAll before) info a1 a2 result.held args v →
          CoversUnder (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) a2 v →
            WritesBackAt (callContinuation (R.setting src) (st.applyAll before) info) a2 v q act

/-- #2441. What the row located before the call and what the callee's row lets it
write give it of one call, with chapter 7's typing of the storage a reference
leads to. It speaks of the store at the return and of nothing after it. -/
def CallsWriteBack : Prop := OfCalls CallWritesBack

/-- The same of a call of the host in an in-place update. The row locates the
target before the call and the control carries it, and the host's result is
written there after the host wrote through the call's arguments. `CallWritesBack`
speaks of a call that ran a body only. -/
def HostCallWritesBack (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events fn passed waits q writes next,
      CallRow R src prior s f.readAct made earlier g strand store events (.host fn passed waits q writes next) →
    ∀ start before info act rest st inputs a1 args,
      ArgumentsAt R src made earlier s g start before info (act :: rest) st inputs a1 args →
      ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
        (.host fn passed waits q writes next) a1 args →
    ∀ a2 params result atEnd,
      StoreKept R src (m :: prior) s made earlier g store events (.host fn passed waits q writes next)
        (st.applyAll before) info a1 args a2 params result atEnd →
      ResultGiven R src info a1 a2 params result →
      act.WritesTyped (callContinuation (R.setting src) (st.applyAll before) info) ∧
        ∀ v, FromCall (st.applyAll before) info a1 a2 result.held args v →
          CoversUnder (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) a2 v →
            WritesBackAt (callContinuation (R.setting src) (st.applyAll before) info) a2 v q act

/-- #2441. It speaks of the store after the host wrote through the arguments, and
of nothing after it. -/
def HostCallsWriteBack : Prop := OfCalls HostCallWritesBack

/-! ## The calls that enter no body (#2192) -/

/-- The calls a row makes in place. The row goes on after the call: it locates
the place the result is written to and writes it, tests the result or takes it
apart. So the proof reads the walks and the writes in the middle of the row
(`ExpressionsTake`, `WritesTake`), which `RowTakesActs` does not give, with
what they take, as each group of the statements' forms does
(`GroupReachesEdges`). -/
def RowCallsDescribed : Prop :=
  ReferentsTyped → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
    ExpressionsTakeActs → OfCalls InPlaceCallDescribed

/-- The calls of the host, which are read by its declaration
(`SuppliedReturnsReadThere`). An in-place update writes the result where the
row located the target (`HostCallsWriteBack`). `CallLed` relates each written reference to its
root and type at the calling machine. -/
def HostCallsDescribed : Prop :=
  SuppliedReturnsReadThere → HostCallsWriteBack → EveryDescribed CallLed → FramesAgree →
    ParametersReachStorage → OfCalls HostCallDescribed

/-- The calls that enter no body: those a row makes in place, and those of the
host. `inPlaceCallsDescribed_of` puts the two together. -/
def InPlaceCallsDescribed : Prop :=
  RowCallsDescribed → HostCallsDescribed →
  SuppliedReturnsReadThere → HostCallsWriteBack → EveryDescribed CallLed → FramesAgree →
    ParametersReachStorage → ReferentsTyped → ReferentsLedAlike →
    EveryDescribed KeepsRootKeys → EveryDescribed WritesTake → ExpressionsTakeActs → OfCalls BodilessCallDescribed

/-! ## The two halves of what a callee guarantees -/

/-- A returned call guarantees what `ReturnGivesGuarantees` says. A callee's
row can return what a call it makes in place gives, and then
`InPlaceCallDescribed.ends` says that it is at an end. This and the two halves
take what `InPlaceCallsDescribed` concludes, not the statement, whose premises
they do not have. A call can be the last act of
a loop's body, and then the versions over the back edge take
`HeaderPartsFollow` (#2128). The versions after a library call that is an
operation table row take what its windows held before it
(`CallsHoldWindows`), and an in-place update writes its result where the row
located the target (`CallsWriteBack`). -/
def ReturnsGiveGuarantees : Prop :=
  ReturnedReferencesValid → SuppliedReturnsReadThere → ClosedStatesHold → OfCalls BodilessCallDescribed →
    HeaderPartsFollow → CallsHoldWindows → CallsWriteBack → OfCalls ReturnGivesGuarantees

/-- A row that joins a started call by its destination is in the reach of the
start (`Reader.InReach`). The start is a row the activation executed before: it
made the strand `t` that the join waits for, and the symbolic code gives the
start and the join one callee and the same names of the arguments. So the names
stand at the join for what the started function was given
(`Reader.StartedHold`). -/
def JoinReachesStart (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events dest next,
      CallRow R src prior s f.readAct made earlier g strand store events (.joinOne dest next) →
    ∀ start before info after,
      SymCode.into (R.symbolic src) start = .continuation (SPt.of g.point) before info after →
    ∀ t under n later h rs atEnd, t ∈ g.children → FrameReturns R src prior t under n later h rs atEnd →
      under.frames = [h] → under.resultTo = some dest →
      ∃ n0 later0 g0 args acts info0,
        R.StartRow src (made :: earlier) s g.readAct n0 later0 g0 args acts info0 ∧
        (∃ n', (n' :: n0 :: later0) <:+ (made :: earlier) ∧ n0.strand? t = none ∧ (n'.strand? t).isSome = true) ∧
        Reader.InReach (made :: earlier) s g.readAct later0 (SPt.of g0.point) ∧
        info0.callee = info.callee ∧ info0.values = info.values ∧ info0.refs = info.refs

/-- #2187. A start whose result a binding takes is joined before control leaves
its block [WAIT-3]. -/
def JoinsReachTheirStarts : Prop := OfEntries JoinReachesStart

/-- What the callee of a call that ran a body guarantees, whatever arrival after
the call is `BodyKept`. -/
def BodyGives (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
  ∀ made earlier g strand store events entry given dests resume,
    CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume) →
  ∀ start before info after st inputs a1 args,
    ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
    ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry given dests resume) a1 args →
  ∀ a2 params result atEnd h rs,
    BodyKept R src (m :: prior) s made earlier g store events (.call entry given dests resume) (st.applyAll before) info
      a1 args a2 params result atEnd h rs →
    ResultGiven R src info a1
      { a2 with history := ClauseReads.bodyHistory R src (m :: prior) made earlier g h atEnd } params result

/-- What a started call guarantees at its join, whatever arrival after it is
`JoinKept`. -/
def JoinGives (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
  ∀ made earlier g strand store events dest next,
    CallRow R src prior s f.readAct made earlier g strand store events (.joinOne dest next) →
  ∀ start before info after st inputs a1 args,
    ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
  ∀ a2 params result atEnd t under n later h rs,
    JoinKept R src (m :: prior) s made earlier g store events dest next (st.applyAll before) info a1 args a2 params result
      atEnd t under n later h rs →
    ResultGiven R src info a1 a2 params result

/-- What the callee of a returned call guarantees (`ResultGiven`). -/
structure CalleeGuarantees (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  body : BodyGives R src m prior
  joined : JoinGives R src m prior

/-- #2189. The proof identifies the declaration of the frame that returned.
For source functions it establishes `ExitNamed`, `RouteFits` and `ExitSources`
at the exit. For a supplied definition the trusted guarantee applies from
the actual entry through the final row. `SuppliedReferencesValid` gives
validity at the two bindings read through, independently of the postconditions.
`ClosedStateHolds` gives the extra clauses of a close. -/
def CalleesGuarantee : Prop :=
  JoinsReachTheirStarts → ReturnedReferencesValid → SuppliedReturnsReadThere →
    (BeforeReads fun R src env start m _ => SuppliedEntered (R := R) src env start m) → OfEntries ClosedStateHolds →
    OfCalls BodilessCallDescribed → OfCalls CalleeGuarantees

/-- The caller goes on after a call that ran a body from one of the call's
continuations, whatever arrival after the call is `BodyKept`. -/
def BodyGoesOn (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
  ∀ made earlier g strand store events entry given dests resume,
    CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume) →
    PassesCall (R.symbolic src) (SPt.of g.point) →
    ∃ start before info after,
      SymCode.into (R.symbolic src) start = .continuation (SPt.of g.point) before info after ∧
      ∀ st inputs a1 args, ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
        VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
          (R.reading src made earlier s g) inputs →
        R.SlotsHold src g (R.reading src made earlier s g) inputs →
        ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
          (.call entry given dests resume) a1 args →
      ∀ a2 params result atEnd h rs,
        BodyKept R src (m :: prior) s made earlier g store events (.call entry given dests resume) (st.applyAll before) info
          a1 args a2 params result atEnd h rs →
        WayOn R src m prior s f start (st.applyAll before) info after a1 args a2 result

/-- The caller goes on after the join of a started call from an arrival this
gives, with the one at which the names of its arguments are read. -/
def JoinGoesOn (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
  ∀ made earlier g strand store events dest next,
    CallRow R src prior s f.readAct made earlier g strand store events (.joinOne dest next) →
    PassesCall (R.symbolic src) (SPt.of g.point) →
    (R.symbolic src).opens (PointReading.statement g.point) = [] ∧
      ∃ start before info after st inputs a1 args,
        ArgumentsAt R src made earlier s g start before info after st inputs a1 args ∧
        ∃ a2 params result atEnd t under n later h rs,
          JoinKept R src (m :: prior) s made earlier g store events dest next (st.applyAll before) info a1 args
            a2 params result atEnd t under n later h rs ∧
          WayOn R src m prior s f start (st.applyAll before) info after a1 args a2 result

/-- How the caller goes on after a returned call (`WayOn`). -/
structure ReturnGoesOn (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  body : BodyGoesOn R src m prior
  joined : JoinGoesOn R src m prior

/-- #2187. It takes the first half: the state after the call covers the arrival
there because the callee's guarantees hold (`CallContinuationCovered`), and the
acts after the call are taken where it does. A library call can also
implement an operation table row. Its entry witness supplies the operands
for checking the result and the writes at that row, and `CallsHoldWindows`
what the row read of the windows it was passed. `CallsWriteBack` says where an
in-place update writes its result. -/
def ReturnsGoOn : Prop :=
  CalleesGuarantee → JoinsReachTheirStarts → ReturnedReferencesValid → SuppliedReturnsReadThere →
    (BeforeReads fun R src env start m _ => SuppliedEntered (R := R) src env start m) → OfEntries ClosedStateHolds →
    (BeforeReads fun R src env start _ prior => DescribeProof.JoinStore.JoinedEntries R src env start prior) →
    OfCalls BodilessCallDescribed → HeaderPartsFollow → CallsHoldWindows → CallsWriteBack → OfCalls ReturnGoesOn

end Kernel
