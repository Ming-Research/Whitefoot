import Whitefoot.DescribeStatements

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
  #2162), and that the places a callee's effects select from its arguments are
  apart where one is written (`EntryArgumentsApart`, #2165).
  `SuppliedEntriesMeet` (#2176) says of the first arrival in a definition the
  build supplies what the trusted base asks of it (`EntryMeets`).
- `ReturnsKeepStore` (#2179): what a call that ran a body did to the store
  (`StoreKept`).
- `ReturnsGiveGuarantees` (#2180): what its callee guarantees, and the way on
  from the return (`GoesOn`); and the same of a started call that is joined.
  It takes that the references a postcondition reads through are valid when
  the callee returns (`ReturnedReferencesValid`, #2030), that what the clauses of
  a library or host function read is there (`SuppliedReturnsReadThere`, #2176),
  and that the state a close hands back satisfies its type's invariants
  (`ClosedStatesHold`, #2176).
- `InPlaceCallsDescribed` (#2192): all of it for a call that a row makes in
  place, which enters no body, and for a call of the host (`HostCallDescribed`).

The last three owe that a call's writes are apart from what every other root
reads (`PlaceApart`), and that each element a root looks up is found as it was
(`lookupsKept`). `CallWritesApart` (#2178) says both once, for a call of each
kind, and they take it.

The parts meet at the row that made the call (`CallRow`), the arrival its
arguments are evaluated at (`ArgumentsAt`), the machine in which the call
ended (`CallEnds`) and the arrival after the call: the second and the fourth
part give one, and the third speaks of any that is `StoreKept`, so neither
proof needs the other's.
-/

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
  traced : R.Traced src s g.readAct (made :: earlier) (SPt.of g.point) (R.reading src made earlier s g) inputs
  taken : ActsTaken (R.setting src) st before (R.reading src made earlier s g) a1 inputs args
  entry : a1.entry = (R.reading src made earlier s g).entry
  place : a1.place = (R.reading src made earlier s g).place
  took : a1.took = (R.reading src made earlier s g).took
  started : R.StartedHold src (made :: earlier) s g inputs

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
(`CallEnds`): the clauses read its store through the parameters, and each place
the call writes holds after it what that machine holds there. The return has
the history of the machine it goes on from (`Control.goesOnFrom`), which is
`atEnd` but at the join of a started call. -/
structure StoreKept (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId)
    (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt) (store : Store)
    (events : List RowEvent) (c : Control SourcePt) (st : State (R.setting src))
    (info : CallInfo (R.setting src)) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
    (a2 : ArrivalAt (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting))
    (result : RootEntry (R.setting src).toRelSetting) (atEnd : Machine SourcePt) : Prop where
  same : a1.sameBut a2
  given : ∀ v, args v → CoversUnder (R.setting src) st a1 v → ReturnArgs (R.setting src) st info v params
  call : ∀ v, args v → CoversUnder (R.setting src) st a1 v →
    (∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses,
      u.available (R.setting src) (returnFrame (R.setting src) params result a1.store a2.store a2.history)) →
    CallReturned (R.setting src) st info v a1 a2 params result
  ended : CallEnds R src prior s made earlier g store events params atEnd c
  history : a2.history = R.history src (c.goesOnFrom made atEnd).trace
  reads : ∀ e ∈ params, ∀ p ∈ heldPlaces e.held, a2.store.get? p = atEnd.store.get? p
  written : ∀ v, args v → CoversUnder (R.setting src) st a1 v →
    ∀ w ∈ callPlaces (R.setting src) st info v a1.store, a2.store.get? w.2 = atEnd.store.get? w.2

/-- What a call guarantees the caller, and how the caller goes on from the
arrival `a2` after it: the result is one of the callee's result type, the
postconditions and the invariants hold in the frame of the return, the acts
after the call take its result, each write giving its place what the act says
(`WriteGives`), and the transfers after them reach the caller's arrival in the
newest machine by the way of one step (`Reader.StepWay`), agreeing with its
moment (`Moment`, `Reader.ValidIn`). The acts after the call pass no join, so
they keep what the joins took. The last arrival there has the entry store and
the places `a2` has, what the state reads of it is untouched, the versions
follow the store, and the hidden slots hold what the run names
(`Reader.SlotsHold`): the call's result among them, where a later row of the
statement takes it. -/
structure GoesOn (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (start : SPt) (st : State (R.setting src)) (info : CallInfo (R.setting src))
    (after : List (Act (R.setting src))) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
    (a2 : ArrivalAt (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting))
    (result : RootEntry (R.setting src).toRelSetting) : Prop where
  typed : ResultEntry (R.setting src) info result
  posts : PostconditionsAtReturn (R.setting src) info
    (returnFrame (R.setting src) params result a1.store a2.store a2.history)
  invariants : InvariantsAtReturn (R.setting src) info
    (returnFrame (R.setting src) params result a1.store a2.store a2.history)
  goes : ∃ b out last to_,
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

/-- `StoreKept` for a call that ran a body, `h` being its callee's frame at
the end: the result is what the callee returned, and what the caller's state
reads after the call is what the store holds when the callee's last row has
run, the results' destinations being written by the return after it. -/
structure BodyKept (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId)
    (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt) (store : Store)
    (events : List RowEvent) (c : Control SourcePt) (st : State (R.setting src))
    (info : CallInfo (R.setting src)) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
    (a2 : ArrivalAt (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting))
    (result : RootEntry (R.setting src).toRelSetting) (atEnd : Machine SourcePt) (h : Frame SourcePt)
    (rs : List Owned) : Prop
    extends StoreKept R src prior s made earlier g store events c st info a1 args a2 params result atEnd where
  ends : CalleeEnds R src prior s g.act earlier h rs atEnd
  returned : result.held = .owned (packResults rs)
  settled : ∀ v, FromCall st info a1 a2 result.held args v →
    CoversUnder (R.setting src) (callContinuation (R.setting src) st info) a2 v →
      Untouched (R.setting src) (callContinuation (R.setting src) st info) v a2 { a2 with store := atEnd.store }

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
structure TakenAfter (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId)
    (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt) (store : Store)
    (events : List RowEvent) (c : Control SourcePt) (written : List (String × Place))
    (a1 a2 : ArrivalAt (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting))
    (atEnd : Machine SourcePt) : Prop where
  same : a1.sameBut a2
  ended : CallEnds R src prior s made earlier g store events params atEnd c
  outside : ∀ p, (∀ w ∈ written, ¬ w.2.overlaps p) → a2.store.get? p = a1.store.get? p
  around : ∀ w ∈ written, ancestorsKept written a1.store a2.store w = true
  taken : ∀ w ∈ written, a2.store.get? w.2 = atEnd.store.get? w.2

/-- Each place a call's row writes (`callPlaces`) lies under a place the
caller's own row declares it writes, and is apart from what every other root
of the caller reads, in the store before the call and in the one after it, and
each element another root looks up is found after the call where it was before
it (`lookupsKept`), since a length the call writes takes no element from view
or into it that EFF-5 was shown lies below it. It is EFF-5's judgment of the
caller's own arguments and of this call. `PlaceApart` compares the length a
window part or a page of another root lies by, and so does EFF-5, since an
accepted row names that length, and the measures a row writes are lengths alone
(`rowLengths`). It is one statement for a call that ran a body, a started call
at its join and a call made in place. -/
def CallWriteApart (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events c, CallRow R src prior s f.readAct made earlier g strand store events c →
    ∀ start before info after st inputs a1 args,
      ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    (∀ w ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      attributedWrite (st.applyAll before) a1 w.1 w.2 = true ∧
        PlaceApart (st.applyAll before) a1 w.1 w.2 (atCall := true)) ∧
    ∀ a2 params atEnd,
      TakenAfter R src prior s made earlier g store events c
        (callPlaces (R.setting src) (st.applyAll before) info v a1.store) a1 a2 params atEnd →
      (∀ w ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
        PlaceApart (st.applyAll before) a2 w.1 w.2 (atCall := true)) ∧
      lookupsKept (st.applyAll before) a1 a2 (callPlaces (R.setting src) (st.applyAll before) info v a1.store) = true

def CallWritesApart : Prop := OfEntries CallWriteApart

/-- A part that speaks of the store after a call takes `CallWritesApart` as
well. -/
def OfCalls (S : ∀ (_ : Reader) (_ : SourceProgram) (_ : Env) (_ : EntryStart)
    (_ : Machine SourcePt) (_ : List (Machine SourcePt)), Prop) : Prop := CallWritesApart → OfEntries S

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

/-- `sig` is the entry signature of the function named `fn` that a row enters:
a function of the source, or a library function, whose signature its
declaration gives. -/
def Reader.SignatureOf (R : Reader) (src : SourceProgram) (fn : String) (sig : EntrySig (R.setting src)) : Prop :=
  (∃ g ∈ (R.source src).fns, g.name = fn ∧ (R.stateParams src).entry g = some sig) ∨
    ∃ ty written, R.declaration src fn = some (sig, ty, written)

/-- `sig` is the signature of the function whose first point is `pt`. -/
def Reader.EntersWith (R : Reader) (src : SourceProgram) (pt : SourcePt) (sig : EntrySig (R.setting src)) : Prop :=
  (∃ g ∈ (R.source src).fns, pt = entryOf g ∧ (R.stateParams src).entry g = some sig) ∨
    ∃ fn ty written, (R.layout src).entry fn = some pt ∧ (R.layout src).supplied pt = some fn ∧
      R.declaration src fn = some (sig, ty, written)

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
the places the call names; #2162 proves it of the step. -/
structure ArgumentsPassed (R : Reader) (src : SourceProgram) (st : State (R.setting src))
    (before : List (Act (R.setting src))) (info : CallInfo (R.setting src)) (a : ArrivalAt (R.setting src))
    (inputs : SValuation → Prop) (store : Store) (args : List (String × Held)) (a1 : ArrivalAt (R.setting src))
    (values : SValuation → Prop) : Prop where
  names : ∀ b ∈ args, ∃ x ∈ info.contract.params, b.1 = x ∨ b.1 = entryName x
  references : ∀ v, values v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ x r h ty rty, info.refs.lookup x = some r →
      contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon r) = some h →
      (st.applyAll before).tyOf ((st.applyAll before).canon r) = some ty → (R.setting src).referent ty = some rty →
      LiveReference st a inputs before a1 values v r ∧
      (∀ sig, R.SignatureOf src info.callee sig →
        ∃ q, captureTyped (R.setting src) rty (sig.ranges.lookup x) store q h = true) ∧
      ∀ q ∈ heldPlaces h, a1.store.get? q = store.get? q

/-- Each row that enters a function passes it what `ArgumentsPassed` says. -/
def RowPassesArguments (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  R.Described src env start (m :: prior) → ∀ s f strand, Ready m s f → m.strand? s = some strand →
    ∀ st before info inputs, R.stateAt src (SPt.of f.point) = some st →
      (SPt.of f.point, before, info) ∈ (R.symbolic src).owedCalls →
      R.Traced src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs →
    ∀ store events c args,
      execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c →
      c.passed = some args →
    ∀ a1 values, ArgumentsGiven R src st before info (R.reading src m prior s f) inputs store events c a1 values →
      ArgumentsPassed R src st before info (R.reading src m prior s f) inputs store args a1 values

def RowsPassArguments : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs →
    EveryDescribed RowPassesArguments

/-- Where a caller's row entered a function, the places the function's row and
contract select from the arguments are apart where one is written
(`comparedApart`), in the store the activation begins in. The program's first
activation is left out: it has this from the trusted base.

EFF-5's judgment of the call says it of chapter 9's places
(`DescribePremises.compared`), over the same boundary (`CallReading`).
The callee is a function of the source or of the library (`Reader.EntersWith`).
`comparedApart_of_apart` takes it to the places the states compare, where an
effect chapter 9 compares chooses each of them (`chosen`). That is left to #2165,
with a range whose end is past the window's length: chapter 9's path does not
stand there, and the states still select the elements the window has. -/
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

/-! ## The store after a call that ran a body (#2179) -/

/-- A call that ran a body and returned leaves the caller an arrival that is
`BodyKept`. Its store is the caller's with only the places of the call's row
taken from the machine, so it is no machine's own; `BodyKept.settled` says
that the caller reads nothing that tells the two apart. -/
def ReturnKeepsStore (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events entry given dests resume,
      CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume) →
    ∀ start before info after st inputs a1 args,
      ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
      ArgumentsGiven R src st before info (R.reading src made earlier s g) inputs store events
        (.call entry given dests resume) a1 args →
      ∃ a2 params result atEnd h rs,
        BodyKept R src prior s made earlier g store events (.call entry given dests resume) (st.applyAll before) info
          a1 args a2 params result atEnd h rs

def ReturnsKeepStore : Prop := OfCalls ReturnKeepsStore

/-! ## The references a function's postconditions read (#2030) -/

/-- An obligation an exit of the function with the entry signature `sig` owes:
a written postcondition's, or a type invariant's at a call of the function. -/
def Reader.OwedAtEnd (R : Reader) (src : SourceProgram) (sig : EntrySig (R.setting src)) (o : Obligation) : Prop :=
  (∃ ex variantOf, o ∈ owedAtExit sig.contract ex false variantOf) ∨
    ∃ q p before info after, SymCode.into (R.symbolic src) q = .continuation p before info after ∧
      info.contract = sig.contract ∧ o ∈ invariantsOwedAtExit info

/-- The reference parameter whose referent a read of a root selects, and
whether it selects it at the function's entry. -/
def Term.throughParameter? : Term → Option (String × Bool)
  | .deref (.name x) => some (x, false)
  | .deref (.entry (.name x)) => some (x, true)
  | _ => none

/-- Where a function returned, each reference parameter that an obligation of
its ends reads through is valid in the machine after its last row's events
(`FrameReturns`), at the binding that keeps what the function was given
(`entryName`), and a place it refers to holds a value in the store the read
selects. The postconditions are derived at the end from reads that reach a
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
    ∀ p held, (R.reading src n later s h).place x = some p → (R.reading src n later s h).entry.get? p = some held →
      (∀ w, held ≠ .owned w) →
      (R.setting src).refValid (R.history src atEnd.trace) (.binding h.act (entryName x)) = true ∧
        ∀ q formed, held = .ref q formed →
          ((if atEntry then (R.reading src n later s h).entry else atEnd.store).get? q).isSome = true

def ReturnedReferencesValid : Prop := BeforeReads ReturnedReferenceValid

/-! ## The returns of library and host functions (#2176) -/

/-- What the clauses of the return of a library or a host function read is
there. No run of the caller's symbolic code goes through such a callee, so this
does not follow as `ReturnsReadThere` does. A library function's parameters
stay bound while it runs, and EFF-5 holds what the other arguments write apart
from them; the machine binds none of a host function, whose postconditions read
through none (`DeclarationAgrees.host`). -/
def SuppliedReturnsReadThere : Prop :=
  RowsPassArguments → EntryArgumentsApart → SuppliedEntriesMeet →
    BeforeReads fun R src _ _ m prior =>
      ReturnReadsOf R src (fun callee => (R.declaration src callee).isSome = true) m prior

/-- Where a close of a shared object returned, called in the caller's strand
or started and joined later (`FrameReturns`), the state its result hands back
satisfies the invariants its type carries, as the caller's contract has them
(`Prelude.closedInvariants`). No definition promises them. The value is the
one the object's state held while no strand held it
(`DescribePremises.closes`), and such a state satisfies the invariants of the
type the object was made with (`ObjectStatesKept`). That the result's payload
has that type is owed here too: no statement gives it yet of a handle that came
from another function. -/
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

/-! ## What a callee guarantees (#2180) -/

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
binds (`FormsProof.exitReads_of`, of `ExitNamed` and `RouteFits`). #2180 gives
those two, and each referent its source (`ExitSources`). -/
def BodyGuarantees (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events entry given dests resume,
      CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume) →
      PassesCall (R.symbolic src) (SPt.of g.point) →
      ∃ start before info after,
        SymCode.into (R.symbolic src) start = .continuation (SPt.of g.point) before info after ∧
        ∀ st inputs a1 args, ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
          ArgumentsGiven R src st before info (R.reading src made earlier s g) inputs store events
            (.call entry given dests resume) a1 args →
        ∀ a2 params result atEnd h rs,
          BodyKept R src prior s made earlier g store events (.call entry given dests resume) (st.applyAll before) info
            a1 args a2 params result atEnd h rs →
          GoesOn R src m prior s f start (st.applyAll before) info after a1 args a2 params result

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
          ∃ a2 params result atEnd,
            StoreKept R src prior s made earlier g store events (.joinOne dest next) (st.applyAll before) info a1 args
              a2 params result atEnd ∧
            GoesOn R src m prior s f start (st.applyAll before) info after a1 args a2 params result

/-- What a returned call guarantees: one that ran a body in the caller's
strand, and one a started context ran, at its join. -/
structure ReturnGivesGuarantees (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  body : BodyGuarantees R src m prior
  joined : JoinGuarantees R src m prior

def ReturnsGiveGuarantees : Prop :=
  ReturnedReferencesValid → SuppliedReturnsReadThere → ClosedStatesHold → OfCalls ReturnGivesGuarantees

/-! ## Calls made in place, and calls of the host (#2192) -/

/-- What a call of the host is. The activation goes on from one of the call's
continuations, by an arrival after the call that is `StoreKept`: what the host
wrote is apart from what another root reads, and lies where the call's row says.
The outcome has the declared type and meets the postconditions
(`HostMeets.outcomes`, `HostGives`). A call that ends the execution goes on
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
          ArgumentsGiven R src st before info (R.reading src made earlier s g) inputs store events
            (.host fn args waits dest writes next) a1 values →
          ∃ a2 params result atEnd,
            StoreKept R src prior s made earlier g store events (.host fn args waits dest writes next)
              (st.applyAll before) info a1 values a2 params result atEnd ∧
            GoesOn R src m prior s f start (st.applyAll before) info after a1 values a2 params result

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
          ArgumentsGiven R src st before info (R.reading src made earlier s g) inputs store events c a1 args →
          ∃ a2 params result atEnd,
            StoreKept R src prior s made earlier g store events c (st.applyAll before) info a1 args a2 params result
              atEnd ∧
            GoesOn R src m prior s f start (st.applyAll before) info after a1 args a2 params result
  ends : R.Described src env start (m :: prior) → ∀ s f st, Ready m s f → m.strand? s = some st →
    PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ store events rs,
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) →
      R.EndsAt src m prior s f rs (m.afterRow s store events)

/-- The calls that enter no body: those a row makes in place, and those of the
host, which are read by its declaration (`SuppliedReturnsReadThere`). -/
def InPlaceCallsDescribed : Prop :=
  SuppliedReturnsReadThere →
    OfCalls fun R src env start m prior =>
      InPlaceCallDescribed R src env start m prior ∧ HostCallDescribed R src env start m prior

end Kernel
