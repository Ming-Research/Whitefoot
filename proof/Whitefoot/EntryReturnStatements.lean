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
  its function's entry asks (`EntryArrival`).
- `ReturnsKeepStore` (#1993): what a call that ran a body did to the store
  (`StoreKept`).
- `ReturnsGiveGuarantees` (#1994): what its callee guarantees, and the way on
  from the return (`GoesOn`); and the same of a started call that is joined.
- `InPlaceCallsDescribed` (#1995): all of it for a call that a row makes in
  place, which enters no body.

The parts meet at the row that made the call (`CallRow`), the arrival its
arguments are evaluated at (`ArgumentsAt`) and the arrival after the call: the
second and the fourth part give one, and the third speaks of any that is
`StoreKept`, so neither proof needs the other's.

`EntriesDescribed` and `ReturnsGiveGuarantees` rest on no limit; the other two
may use `DescribePremises.lengths` until #1997 removes it, since they alone
owe that a call's writes are apart from what another root reads
(`PlaceApart`).
-/

namespace Kernel

/-! ## The call and what came of it -/

/-- The row by which activation `f.act` of strand `s` left the machine `made`
for a call: the last machine before the newest at which the activation
executed a row next, and what that row ended with, `c` its control. -/
structure CallRow (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt)
    (strand : Strand SourcePt) (store : Store) (events : List RowEvent) (c : Control SourcePt) : Prop where
  before : (made :: earlier) <:+ prior
  ready : Ready made s g
  own : g.act = f.act
  last : ∀ n later, (n :: later) <:+ prior → earlier.length < later.length → ∀ g', g'.act = f.act → ¬ Ready n s g'
  running : made.strand? s = some strand
  row : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events c

/-- The arrival `a1` at which the arguments of a call are evaluated, on the
way from the point of the frame `g` that makes it to the continuation
`start`, `args` being the valuations there. -/
structure ArgumentsAt (R : Reader) (src : SourceProgram) (made : Machine SourcePt) (earlier : List (Machine SourcePt))
    (s : StrandId) (g : Frame SourcePt) (start : SPt) (before : List (Act (R.setting src)))
    (info : CallInfo (R.setting src)) (after : List (Act (R.setting src))) (st : State (R.setting src))
    (inputs : SValuation → Prop) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop) : Prop where
  into : SymCode.into (R.symbolic src) start = .continuation (SPt.of g.point) before info after
  state : R.stateAt src (SPt.of g.point) = some st
  traced : R.Traced src s g.act (made :: earlier) (SPt.of g.point) (R.reading src made earlier s g) inputs
  taken : ActsTaken (R.setting src) st before (R.reading src made earlier s g) a1 inputs args
  entry : a1.entry = (R.reading src made earlier s g).entry
  place : a1.place = (R.reading src made earlier s g).place

/-- What a call did to the caller's store: `a1` is the arrival its arguments
are evaluated at, and `a2` the one after it, with the callee's parameters
`params` and its result.

`call` is `CallReturned` but for what its clauses' reads hold
(`ReadUse.available`), which `ClauseReadsAvailable` gives from the
postconditions. So it owes that every place outside the call's row is as it
was; that each reference the row writes through has one target, at which the
version and the store have one shape (`writesAlike`, in `rowPlaces`), the
write lies under a declared one and apart from what every other root reads,
before the call and after it (`PlaceApart`); that the call brings into view no
part on which the version and the store differed (`shownAlike`); and where the
state finds each reference the return's clauses read through
(`ReturnSelectionSource`). `reads` names the machine whose history the return
has and whose store the clauses read through the parameters. -/
structure StoreKept (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) (st : State (R.setting src))
    (info : CallInfo (R.setting src)) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
    (a2 : ArrivalAt (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting))
    (result : RootEntry (R.setting src).toRelSetting) : Prop where
  same : a1.sameBut a2
  given : ∀ v, args v → CoversUnder (R.setting src) st a1 v → ReturnArgs (R.setting src) st info v params
  call : ∀ v, args v → CoversUnder (R.setting src) st a1 v →
    (∀ s tag, (s, tag) ∈ info.returnClauses → ∀ u ∈ s.readUses,
      u.available (R.setting src) (returnFrame (R.setting src) params result a1.store a2.store a2.history)) →
    CallReturned (R.setting src) st info v a1 a2 params result
  reads : ∃ n ∈ ms, a2.history = R.history src n.trace ∧
    ∀ e ∈ params, ∀ p ∈ heldPlaces e.held, a2.store.get? p = n.store.get? p

/-- What a call guarantees the caller, and how the caller goes on from the
arrival `a2` after it: the result is one of the callee's result type, the
postconditions and the invariants hold in the frame of the return, the acts
after the call take its result, each write giving its place what the act says
(`WriteGives`), and the transfers after them reach the caller's arrival in the
newest machine. The last arrival there has the entry store and the places `a2`
has, what the state reads of it is untouched, and the versions follow the
store. -/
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
    R.Way src start b out (SPt.of f.point) last to_ ∧
    last.entry = a2.entry ∧ last.place = a2.place ∧
    (∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ v, to_ v →
      CoversUnder (R.setting src) state last v →
        Untouched (R.setting src) state v last (R.reading src m prior s f)) ∧
    VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) to_

/-- The callee of a call that ran a body, at its end: `n` is the machine, with
`later` before it, at which its frame `h` executes the row that returns `rs`
to the caller's activation. -/
structure CalleeEnds (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId)
    (caller : ActId) (earlier : List (Machine SourcePt)) (n : Machine SourcePt) (later : List (Machine SourcePt))
    (h : Frame SourcePt) (rs : List Owned) : Prop where
  before : (n :: later) <:+ prior
  after : earlier.length < later.length
  ready : Ready n s h
  returns : ∃ strand g callers store events, n.strand? s = some strand ∧ strand.frames = h :: g :: callers ∧
    g.act = caller ∧
    execRow strand.reach (Code.rowAt (R.code src) h.point h.act) n.store [] = .ok store events (.ret rs)

/-- `StoreKept` for a call that ran a body: the result is what the callee
returned, the return has the history of its end, and what the caller's state
reads after the call is what the store holds there, the results' destinations
being written by the return after it. -/
structure BodyKept (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId)
    (caller : ActId) (earlier : List (Machine SourcePt)) (st : State (R.setting src))
    (info : CallInfo (R.setting src)) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
    (a2 : ArrivalAt (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting))
    (result : RootEntry (R.setting src).toRelSetting) (n : Machine SourcePt) (later : List (Machine SourcePt))
    (h : Frame SourcePt) (rs : List Owned) : Prop
    extends StoreKept R src prior st info a1 args a2 params result where
  ends : CalleeEnds R src prior s caller earlier n later h rs
  returned : result.held = .owned (packResults rs)
  history : a2.history = R.history src n.trace
  settled : ∀ v, FromCall st info a1 a2 result.held args v →
    CoversUnder (R.setting src) (callContinuation (R.setting src) st info) a2 v →
      Untouched (R.setting src) (callContinuation (R.setting src) st info) v a2 { a2 with store := n.store }

/-! ## What each part takes -/

/-- A part takes what `EntriesAndReturns` takes, and that each reference read
through selects one target (`ReferencesSelect`, #1999). -/
def OfEntries (S : ∀ (_ : Reader) (_ : SourceProgram) (_ : Env) (_ : Machine SourcePt)
    (_ : List (Machine SourcePt)), Prop) : Prop :=
  StepStaysCovered → AcceptedCodeFormed → OthersAndAtomic → RowTakesActs → ReferencesSelect → ClauseReadsAvailable →
    EveryDescribed S

/-! ## Entries (#1992) -/

/-- The first arrival of an activation, as the machine reads it, meets what
its function's entry asks, and the transfers from there reach its point. The
program's first activation has it from the trusted base; another from the
state of its caller, which covers the call or the start and derived the
requirements there. The arguments are apart where a caller's row writes one of
them (`comparedApart`), by EFF-5's judgment of the call over the same boundary
(`CallReading`). -/
def EntryDescribed (R : Reader) (src : SourceProgram) (_ : Env) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → R.lastPoint src prior s f = none →
    ∃ start sig, SymCode.into (R.symbolic src) start = .entry sig ∧
      EntryArrival (R.setting src) sig (R.reading src m prior s f) ∧
      ∃ last to_, R.Way src start (R.reading src m prior s f) (fun _ => True) (SPt.of f.point) last to_ ∧
        Settles (R.symbolic src) (R.derives src) (SPt.of f.point) to_ last (R.reading src m prior s f) ∧
        VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) to_

def EntriesDescribed : Prop := OfEntries EntryDescribed

/-! ## The store after a call that ran a body (#1993) -/

/-- A call that ran a body and returned leaves the caller an arrival that is
`BodyKept`. Its store is the caller's with only the places of the call's row
taken from the machine, so it is no machine's own; `BodyKept.settled` says
that the caller reads nothing that tells the two apart. -/
def ReturnKeepsStore (R : Reader) (src : SourceProgram) (_ : Env) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events entry given dests resume,
      CallRow R src prior s f made earlier g strand store events (.call entry given dests resume) →
    ∀ start before info after st inputs a1 args,
      ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
      ArgumentsGiven R src st before info (R.reading src made earlier s g) inputs store events
        (.call entry given dests resume) a1 args →
      ∃ a2 params result n later h rs,
        BodyKept R src prior s f.act earlier (st.applyAll before) info a1 args a2 params result n later h rs

def ReturnsKeepStore : Prop := OfEntries ReturnKeepsStore

/-! ## What a callee guarantees (#1994) -/

/-- After a call that ran a body the activation goes on from one of the call's
continuations, whatever arrival after the call is `BodyKept`. The callee's run
reached its end (`Reader.EndsAt`), whose state derived the postconditions, and
each clause the end reads has a value there, a referent its source
(`ExitSources`). -/
def BodyGuarantees (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events entry given dests resume,
      CallRow R src prior s f made earlier g strand store events (.call entry given dests resume) →
      PassesCall (R.symbolic src) (SPt.of g.point) →
      ∃ start before info after,
        SymCode.into (R.symbolic src) start = .continuation (SPt.of g.point) before info after ∧
        ∀ st inputs a1 args, ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
          ArgumentsGiven R src st before info (R.reading src made earlier s g) inputs store events
            (.call entry given dests resume) a1 args →
        ∀ a2 params result n later h rs,
          BodyKept R src prior s f.act earlier (st.applyAll before) info a1 args a2 params result n later h rs →
          GoesOn R src m prior s f start (st.applyAll before) info after a1 args a2 params result

/-- What a joined call guarantees. The row that joins a started call [WAIT-3]
evaluates none of its arguments, which the start did, so this gives the
arrival they were evaluated at and what the callee did to the store as well. -/
def JoinGuarantees (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events dest next,
      CallRow R src prior s f made earlier g strand store events (.joinOne dest next) →
      PassesCall (R.symbolic src) (SPt.of g.point) →
      (R.symbolic src).opens g.point = [] ∧
        ∃ start before info after st inputs a1 args,
          ArgumentsAt R src made earlier s g start before info after st inputs a1 args ∧
          ∃ a2 params result,
            StoreKept R src (m :: prior) (st.applyAll before) info a1 args a2 params result ∧
            GoesOn R src m prior s f start (st.applyAll before) info after a1 args a2 params result

/-- What a returned call guarantees: one that ran a body in the caller's
strand, and one a started context ran, at its join. -/
structure ReturnGivesGuarantees (R : Reader) (src : SourceProgram) (_ : Env) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  body : BodyGuarantees R src m prior
  joined : JoinGuarantees R src m prior

def ReturnsGiveGuarantees : Prop := OfEntries ReturnGivesGuarantees

/-! ## Calls made in place (#1995) -/

/-- What a call is that a row makes in place, of an operation's table row for
one, and enters no body for.

- `returns`: the activation goes on from one of the call's continuations, by
  an arrival after the call that is `StoreKept`: what the call wrote is apart
  from what another root reads (`PlaceApart`), as after a call that ran a
  body, and the step ran the row's function (`rowExecuted`) at operands that
  agree with the symbolic ones (`rowAgrees`).
- `ends`: a row that returns what the call gave it is at an end that names
  it. -/
structure InPlaceCallDescribed (R : Reader) (src : SourceProgram) (env : Env) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  returns : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events c,
      CallRow R src prior s f made earlier g strand store events c →
      (∀ entry given dests resume, c ≠ .call entry given dests resume) → (∀ dest next, c ≠ .joinOne dest next) →
      PassesCall (R.symbolic src) (SPt.of g.point) →
      ∃ start before info after,
        SymCode.into (R.symbolic src) start = .continuation (SPt.of g.point) before info after ∧
        ∀ st inputs a1 args, ArgumentsAt R src made earlier s g start before info after st inputs a1 args →
          ArgumentsGiven R src st before info (R.reading src made earlier s g) inputs store events c a1 args →
          ∃ a2 params result,
            StoreKept R src (m :: prior) (st.applyAll before) info a1 args a2 params result ∧
            GoesOn R src m prior s f start (st.applyAll before) info after a1 args a2 params result
  ends : R.Described src env (m :: prior) → ∀ s f st, Ready m s f → m.strand? s = some st →
    PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ store events rs,
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) →
      R.EndsAt src (m :: prior) s f rs

def InPlaceCallsDescribed : Prop := OfEntries InPlaceCallDescribed

end Kernel
