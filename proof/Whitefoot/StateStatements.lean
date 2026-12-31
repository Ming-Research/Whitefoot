module

public import Whitefoot.StateCode
public import Whitefoot.ReadyArrivals

/-!
# The statements of part L8

The sentences of chapter 11's state that state a consequence, each a closed
`Prop` that quantifies over every setting (`StateSetting`), every
derivation (`derives`, part L9) and every symbolic code, so that the parts
that define them later make each an instance. Where the state a statement
is about asks the derivation, it takes as premises that the derivation is
sound where the obligation's reads hold values and point where the state
records (`DerivesSound`) and that
the obligations are derived; a transfer that reads names in scope for
clauses it adds takes that those reads hold values at the arrival
(`ReadsHeld`, `HeldAt`), which part L4 gives.
The entry and a call's continuation ask no derivation: their owed relations
are derived in other states, the caller's at the call and the callee's at its
exits, so `EntryCovered` and `CallContinuationCovered` take them as holding,
which part L7's `OwedInstancesHold` gives for the written requirements and
`ExitDerivedGivesReturn` for the written postconditions, and
`CallDerivedGivesInvariants` and `ExitDerivedGivesInvariants` for the type
invariants REL-3 gives as requirements and postconditions
(`InvariantsAtEntry`, `InvariantsAtReturn`). The entry also takes that the
reads of its clauses are available in its frame (`ReadUse.available`, in
`EntryArrival`), which no part gives yet. Each statement over a state takes that the state is well formed
(`State.WellFormed`) and that what is applied to it is formed in it
(`Act.formedIn`, `joinFormed`, `HeaderInfo.formedIn`, `CallInfo.formedIn`),
and each takes `StateLaws` where it needs what the setting's parts give. The
interface statements at the end (`TransfersExtend` and its seven clauses
`EntryWellFormed`, `ActsExtend`, `ValuesForExtends`, `HeaderExtends`,
`CallExtends`, `LocalInvariantExtends` and `JoinExtends`; `ReadMapMeans`,
`ValuesForCovered`, `ValueActsCovered`, `StoreChangeKeepsCovered`,
`EdgeActsCovered`, `CallWritesCovered`, `CallReadMapAgrees`,
`UntouchedKeepsCovered`, and the five parts of a loop's header
`HeaderOverlayObserved`, `HeaderIterationsKept`, `HeaderSummariesAgree`,
`HeaderBinderCovered` and `HeaderInvariantsCovered`) are what the proof
pieces of part L8 take of one another as premises
(`research/investigations/spec-redesign/LEAN-L8.md`, "The pieces of the
proofs"). `lake exe theorems`
says which are proved.
-/

@[expose] public section


namespace Kernel

/-- STATE-1, second sentence: a state a sound derivation finds contradictory
has no arrival whose stores hold the named constants as the setting folds
them. A state computes with the folded values, so it says nothing of an
arrival whose stores hold others. Proved in `StateProof/Basics.lean`. -/
def ContradictoryHasNoArrival : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (st : State σ),
    DerivesSound σ derives →
    contradictoryIn derives st = true → ∀ a : ArrivalAt σ, StoresFold a → ¬ Covers σ st a

/-- STATE-1, third sentence: along one path facts are only added, so every
state a step, a loop's header, a call's continuation or a local invariant
computes from a contradictory state is contradictory, and so is a join of
contradictory inputs; an uninhabited instance's body has no arrival, and
every obligation in it holds at every arrival it has. -/
def UninhabitedBodyDerivesAll : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (st : State σ),
    StateLaws σ → st.WellFormed = true → Contradictory σ st →
      (∀ acts, st.actsFormed acts = true → Contradictory σ (st.applyAll acts)) ∧
      (∀ (h : HeaderInfo) nexts, h.formedIn st nexts = true → Contradictory σ (header σ derives st h)) ∧
      (∀ info : CallInfo σ, info.formedIn st = true → Contradictory σ (callContinuation σ st info)) ∧
      (∀ inv site, Contradictory σ (st.localInvariant derives inv site)) ∧
      ∀ (j : String) (fork : State σ) (inputs : List (State σ)), joinFormed j fork inputs = true →
        (∀ i ∈ inputs, i.WellFormed = true ∧ Contradictory σ i) → Contradictory σ (join σ j fork inputs)

/-- STATE-3: a write keeps the arrival covered. A write of a place puts at
the place its root's version names what the write leaves, and the state's
new version gives that content there and the old content elsewhere; a write
through a reference does so at the path whose condition holds. -/
def WriteKeepsCovered : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (a a' : ArrivalAt σ) (v : SValuation) (root : String)
    (place : SPath) (w : WriteKind) (ver : String),
    StateLaws σ → st.WellFormed = true → CoversUnder σ st a v →
    ((Act.write root place w ver).formedIn st = true → ActTaken σ st v a a' (.write root place w ver) →
        ∃ u, CoversUnder σ (st.perform (.write root place w ver)) a' u ∧ ActOutput st (.write root place w ver) v u) ∧
      ((Act.through root place w ver).formedIn st = true → ActTaken σ st v a a' (.through root place w ver) →
        ∃ u, CoversUnder σ (st.perform (.through root place w ver)) a' u ∧ ActOutput st (.through root place w ver) v u)

/-- STATE-6 and STATE-2's entry row: the entry state covers every arrival at
a function's entry whose parameters and referents hold values of their types
and whose requirements, written and REL-3's type invariants, hold, as the
call's derived obligations give them, where the reads of those clauses are
available in the entry frame. -/
def EntryCovered : Prop :=
  ∀ (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ),
    StateLaws σ → EntryArrival σ sig a → Covers σ (stateAtEntry σ sig) a

/-- STATE-2: each fact a source row admits holds at every arrival where the
row says it enters: a value's type, a measure's cells, a row's result facts,
a branch's condition on the edge it takes, a selection's arm on its edge, a
reference's formation, a constant's read and a counted binder's edge. Every
act but a write that is formed in a well-formed state keeps the arrival
covered. -/
def SourceFactsHold : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (a a' : ArrivalAt σ) (v : SValuation) (act : Act σ),
    StateLaws σ → st.WellFormed = true → act.formedIn st = true → CoversUnder σ st a v →
    (∀ root place w ver, act ≠ .write root place w ver) → (∀ r place w ver, act ≠ .through r place w ver) →
    ActTaken σ st v a a' act → ∃ w, CoversUnder σ (st.perform act) a' w ∧ ActOutput st act v w

/-- STATE-2's local invariant row: a local invariant's relation, once
derived by a sound derivation, holds at its point, where what it reads holds
values there and the stores hold the named constants as folded. Use the same input constraint for the read sources and
the witness that the preceding acts delivered to this point. -/
def LocalInvariantHolds : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (st : State σ) (inv : LocalInvariant)
    (site : String) (a : ArrivalAt σ) (out : SValuation → Prop),
    StateLaws σ → DerivesSound σ derives → st.WellFormed = true →
    st.bindingsApart (Stated.rel inv.rel).names = true →
    ReadsAvailable σ st a [.rel inv.rel] out →
    ReadsHeld σ st a (st.readsFor [.rel inv.rel]) → StoresFold a →
    ∀ v, out v → CoversUnder σ st a v →
      ∃ w, CoversUnder σ (st.localInvariant derives inv site) a w ∧ KeepsInputs st v w

/-- The forms a state carries hold under a valuation, in the frame of the
state's values: a carried form is no fact, so STATE-1's meaning leaves it
out, but a later join reads it as a fact of each of its inputs [STATE-4]. -/
def CarriedHold (σ : StateSetting) (st : State σ) (v : SValuation) (entry now : Store)
    (history : σ.History) : Prop :=
  ∀ c ∈ st.carried, Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (.rel c.rel)

/-- STATE-4: a join keeps covered an arrival that took one of its inputs and
that the input's state covered, where that state holds the fork's facts and
carried forms, its own carried forms hold and the stores hold each named
const at its folded value: the basis does not leave the
input out, the theory step being sound, each root holds the content of the
version that input passes, and every bound holds. -/
def JoinKeepsCovered : Prop :=
  ∀ (σ : StateSetting) (j : String) (fork : State σ) (inputs : List (State σ)) (i : Nat) (st : State σ)
    (a : ArrivalAt σ),
    StateLaws σ → joinFormed j fork inputs = true → (∀ s ∈ inputs, s.WellFormed = true) →
    inputs[i]? = some st → a.took j = some i →
    fork.facts ⊆ st.facts → fork.carried ⊆ st.carried →
    ∀ v, CoversUnder σ st a v → CarriedHold σ st v a.entry a.store a.history →
      ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) →
      CoversUnder σ (join σ j fork inputs) a v ∧
        CarriedHold σ (join σ j fork inputs) v a.entry a.store a.history

/-- STATE-4: each bound a join records holds, and so does each form it
carries, under a valuation that covers the input taken, which the basis
does not leave out, where that input's state holds the fork's facts and
carried forms, its own carried forms hold and the stores hold each named
const at its folded value, by which a form's coefficients are computed
[REL-2]: the theory step's supremum of a bounded form bounds it in every
remaining input, and a state form whose margin is at most 0 is bounded by the fact or carried form it comes from
and the bounds the join records of its places' moves. A bound of a payload's
part holds where the joined value holds the variant that has the payload,
the bound's route. The bounds this join
records are its facts of the join's source that no input holds, since no
input holds a fact of a name the join gives a bound (`joinFormed`). -/
def JoinBoundsHold : Prop :=
  ∀ (σ : StateSetting) (j : String) (fork : State σ) (inputs : List (State σ)) (i : Nat) (st : State σ)
    (a : ArrivalAt σ) (v : SValuation),
    StateLaws σ → joinFormed j fork inputs = true → (∀ s ∈ inputs, s.WellFormed = true) →
    inputs[i]? = some st → a.took j = some i → CoversUnder σ st a v →
    fork.facts ⊆ st.facts → fork.carried ⊆ st.carried → CarriedHold σ st v a.entry a.store a.history →
    ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) →
    basisContradictory σ st = false →
    (∀ fact ∈ (join σ j fork inputs).facts, fact.source = .join →
      (∀ s ∈ inputs, s.facts.all (·.id != fact.id) = true) →
      fact.Selected
        (frameOf σ (join σ j fork inputs) (evalAll σ v (join σ j fork inputs)) a.entry a.store a.history) →
      Holds σ.toRelSetting
        (frameOf σ (join σ j fork inputs) (evalAll σ v (join σ j fork inputs)) a.entry a.store a.history)
        fact.stated) ∧
      CarriedHold σ (join σ j fork inputs) v a.entry a.store a.history

/-- The arrivals at a loop's header, one per iteration: the arrival on
entering the loop, which the entering state covers, and each arrival from a
next-header input whose state covers it, which keeps the place of each root and
what holds a value (`UnwrittenKept`) and the
input each join the entering state names took, with the counted binder at the lower
endpoint's value and then at the previous binder plus one, below the upper
endpoint. The incoming state supplies a path for each live holder.
An expired binding keeps its contents without a usable path. The reads
of the endpoints and of the invariants hold values where each batch is
derived, the references the invariants read through point where that batch's
state records, and the stores hold the named constants as folded. -/
inductive HeaderArrival (σ : StateSetting) (entering : State σ) (h : HeaderInfo) (nexts : List (State σ)) :
    State σ → ArrivalAt σ → SValuation → Prop
  | base (a : ArrivalAt σ) (v : SValuation) :
      CoversUnder σ entering a v → CarriedHold σ entering v a.entry a.store a.history →
      BinderHolds σ h entering a false → SummaryInputs σ entering entering h v a →
      ReadsHeld σ entering a (entering.valueReads h.endpoints) →
      ReadsHeld σ (baseBatchState entering h) a ((baseBatchState entering h).readsFor h.stated) →
      StoresFold a → ReadSources σ (baseBatchState entering h) v a (h.stated.flatMap Stated.readUses) →
      HeaderArrival σ entering h nexts entering a v
  | next (previous : State σ) (prev a : ArrivalAt σ) (st : State σ) (u v : SValuation) :
      HeaderArrival σ entering h nexts previous prev u → st ∈ nexts →
      CoversUnder σ st a v → KeepsInputs entering u v →
      UnwrittenKept σ entering h prev a → BinderHolds σ h entering a true →
      NextBinder entering h prev a → TookKept entering prev a →
      SummaryInputs σ entering st h v a →
      ReadsHeld σ (nextBatchState st h) a
        ((nextBatchState st h).readsFor h.stated ++ (nextBatchState st h).valueReads h.endpoints) →
      StoresFold a → ReadSources σ (nextBatchState st h) v a (h.stated.flatMap Stated.readUses) →
      HeaderArrival σ entering h nexts st a v

/-- STATE-5, the skeleton's first instance of a step staying covered: an
arbitrary iteration of a loop. Where the header lists what its next inputs
write (`HeaderInfo.keptByNexts`) and its invariants' base batch and every
next-header batch are derived by a sound derivation, the header's
state covers the arrival at the header in every iteration. The invariant
reads use the output constraint of this edge, including the choices
already made at enclosing headers. -/
def HeaderCoversEveryIteration : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (entering : State σ) (h : HeaderInfo)
    (nexts : List (State σ)) (a : ArrivalAt σ),
    DerivesSound σ derives → StateLaws σ →
    entering.WellFormed = true → (∀ s ∈ nexts, s.WellFormed = true) → h.formedIn entering nexts = true →
    h.keptByNexts entering nexts = true →
    (headerValues σ derives entering h).bindingsApart (h.stated.flatMap Stated.names).eraseDups = true →
    headerRejection derives h entering nexts = none →
    ∀ input v (out : SValuation → Prop), out v → HeaderArrival σ entering h nexts input a v →
      ReadsAvailable σ (headerValues σ derives entering h) a h.stated
        (FromHeader entering input h a out) →
      ∃ w, CoversUnder σ (header σ derives entering h) a w ∧ KeepsInputs entering v w ∧
        SummaryFrom σ entering input h v w a ∧ (∀ x ∈ h.rootValues entering a, w.own x.1 = x.2) ∧
        CarriedHold σ (header σ derives entering h) w a.entry a.store a.history

/-- CALL-6, the skeleton's second instance of a step staying covered: the
return of a call, a recursive one among them. Where the callee's
postconditions hold at the exit it returned from, which for a callee of the
caller's component is the induction hypothesis on the order in which the
component's calls return, and the type invariants REL-3 gives as
postconditions hold there, the continuation's state covers the caller's
arrival after the return under a valuation that gives the call's result the
value returned: the caller's values that the call does not write are its
activation's own, whatever the callee's activation held. -/
def CallContinuationCovered : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (info : CallInfo σ) (a a' : ArrivalAt σ) (v : SValuation)
    (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting),
    StateLaws σ → st.WellFormed = true → info.formedIn st = true →
    CoversUnder σ st a v → CallReturned σ st info v a a' params result → ReturnArgs σ st info v params →
    ResultEntry σ info result →
    PostconditionsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history) →
    InvariantsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history) →
    ∃ v', CoversUnder σ (callContinuation σ st info) a' v' ∧ KeepsInputs st v v' ∧
      contentIn (evalAll σ v' (callContinuation σ st info)) info.result = some result.held ∧
      CallInputs st info a' v'

/-- A valuation keeps an activation's entry at an arrival: each parameter's
version at the function's entry has the content the activation's entry
store holds at the parameter's place, its value there or, for a reference
parameter, its reference. -/
def EntryKept (σ : StateSetting) (sig : EntrySig σ) (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Prop :=
  ∀ x ty isRef, (x, ty, isRef) ∈ sig.params →
    ∃ ver p, (x, ver) ∈ st.roots ∧ st.rootVer x = some ver ∧
      st.isVer (entryVerName x) = true ∧ st.tyOf (entryVerName x) = some ty ∧
      a.place x = some p ∧ a.entry.get? p = contentIn (evalAll σ v st) (entryVerName x)

/-- The frame a call's return reads at an exit: its parameters are the
function's, in order, each of the parameter's type and holding what the
activation's entry store holds at the parameter's place, a value of that
type, and its result binder is the contract's, holding the content of the
returned value `r`, of the type `r` has in the state and a value of it. The
parameter types here and the types of their entry versions agree by way of
the signature. -/
def ExitReturnFrame (σ : StateSetting) (sig : EntrySig σ) (st : State σ) (r : String) (a : ArrivalAt σ)
    (v : SValuation) (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting) : Prop :=
  params.map (fun e => (e.name, e.ty)) = sig.params.map (fun p => (p.1, p.2.1)) ∧
  (∀ e ∈ params, ∃ p, a.place e.name = some p ∧ a.entry.get? p = some e.held) ∧
  (∀ e ∈ params, typedHeld σ e.held e.ty = true) ∧
  result.name = sig.contract.result ∧ contentIn (evalAll σ v st) (st.canon r) = some result.held ∧
  st.tyOf (st.canon r) = some result.ty ∧ typedHeld σ result.held result.ty = true

/-- The sources of what an owed obligation reads at a return: in the frame
the exit's state describes for it, the frame of the return or of its route's
fields, each read is available and each reference points where that state
records. The valuation keeps the join choices, the values and the places the
exit's own state gives, so an assembly reads the sources in that state. -/
def ExitSources (σ : StateSetting) (sig : EntrySig σ) (st : State σ) (r : String) (v : SValuation)
    (ret : RelFrame σ.toRelSetting) (o : Obligation) (purpose : Option (String × Bool) := none) : Prop :=
  ∀ w g, w.took = v.took → (∀ x, (st.rootVer x).isSome = true → w.place x = v.place x) →
    (∀ n ∈ st.nodes, contentIn (evalAll σ w (exitState sig st r o)) n.name = contentIn (evalAll σ v st) n.name) →
    ModelsUnder σ (exitState sig st r o) g w →
    ((exitRoute sig.contract o = none ∧ g = ret) ∨
      ∃ i rt, exitRoute sig.contract o = some (i, rt) ∧ payloadFrame σ ret sig.contract.result rt = some g) →
    ExitFrameSources σ sig.contract (exitState sig st r o) w g (ExitOccurrence.mk o purpose).readUses

/-- CALL-6's written postconditions at a return, for a function whose body
the program gives, which `CallContinuationCovered` takes as holding: where a
sound derivation derives each obligation an exit owes [REL-6] in the state
`exitState` gives it (the exit's state with the result binder reading the
returned value `r` and each parameter its value at entry [REL-3], a routed
postcondition's with `r` on its route), the exit's state covers the
arrival at the exit under a valuation that keeps the activation's entry,
`variantOf` numbers every route of the contract, each route's variant number
is its variant's in the result's type, the reads of roots each owed
obligation makes reach what the frame of the return holds, the references it
reads through point where that state records (`ExitSources`), the stores hold
the named constants as folded, and the returned value holds a
variant the exit admits, every written postcondition holds in the frame of
the return read at that exit, between the activation's entry store and its
store at the exit; a routed one the exit does not select holds because the
returned value does not hold its variant. The type invariants REL-3 gives as
postconditions are `ExitDerivedGivesInvariants`'s. Carrying that frame to the caller's
stores, which differ only in the callee's own bindings, is the assembly's. A
function whose definition the build supplies owes nothing at its exits
(`owedAtExit`), so its postconditions are the trusted base's. -/
def ExitDerivedGivesReturn : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (sig : EntrySig σ) (info : CallInfo σ)
    (ex : ExitInfo) (variantOf : Route → Option Nat) (st : State σ) (r : String) (a : ArrivalAt σ)
    (v : SValuation) (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting),
    DerivesSound σ derives → StateLaws σ → st.WellFormed = true → st.readsVal r = true →
    info.contract = sig.contract →
    sig.contract.params = sig.params.map (·.1) →
    (sig.contract.result :: sig.contract.params).Nodup →
    (∀ e ∈ sig.contract.ensures, ∀ rt, e.route = some rt →
      routeFailure σ.toRelSetting sig.ctx rt = none ∧
      statedFailure σ.toRelSetting (routedCtx σ.toRelSetting sig.ctx rt) .postcondition e.body = none) →
    ExitDerived sig derives (exitState sig st r)
      (owedAtExit sig.contract ex false variantOf ++ invariantsOwedAtExit info) →
    (∀ o ∈ owedAtExit sig.contract ex false variantOf,
      exitReads σ sig.contract (returnFrame σ params result a.entry a.store a.history) o = true) →
    (∀ o ∈ owedAtExit sig.contract ex false variantOf, ExitSources σ sig st r v (returnFrame σ params result a.entry a.store a.history) o none) →
    StoresFold a →
    CoversUnder σ st a v → EntryKept σ sig st a v →
    ExitReturnFrame σ sig st r a v params result →
    (∀ e ∈ sig.contract.ensures, ∀ rt, e.route = some rt → (variantOf rt).isSome = true) →
    (∀ rt n, variantOf rt = some n → ∃ vs, σ.variants result.ty = some vs ∧ indexIn rt.variant vs = some n) →
    (∀ ns, ex.mayHold = some ns → ∃ w n, result.held = .owned w ∧ w.tag? = some n ∧ n ∈ ns) →
    PostconditionsAtReturn σ info (returnFrame σ params result a.entry a.store a.history)

/-- REL-6's type invariants at a call, which `EntryCovered` takes as holding
in the callee's entry frame (`InvariantsAtEntry`): where a sound derivation
derives in the caller's state each one the call owes
(`invariantsOwedAtCall`), and the entry frame binds the parameters to the
call's arguments, each holds in that frame. The premises are those of
`OwedInstancesHold` for the written requirements; none says that a carried
invariant holds. -/
def CallDerivedGivesInvariants : Prop :=
  ∀ (σ : StateSetting) (D : Derivation σ.toRelSetting) (st : D.State) (sig : EntrySig σ) (args : List Term)
    (caller : RelFrame σ.toRelSetting) (a : ArrivalAt σ),
    σ.toRelSetting.IntsHaveNoMeasure → sig.formed = true → DerivationSound σ.toRelSetting D →
    (∀ o ∈ invariantsOwedAtCall σ sig args, D.derives st o = true) → D.models st caller →
    ArgsBind σ.toRelSetting caller (entryFrame σ sig a) sig.contract.params args →
    InvariantsAtEntry σ sig a

/-- REL-6's type invariants at an exit, which `CallContinuationCovered` takes
as holding in the frame of the return (`InvariantsAtReturn`): where a sound
derivation derives each one the exit owes (`invariantsOwedAtExit`) in the
state `exitState` gives it, each holds in the frame of the return read at
that exit. The premises are those of `ExitDerivedGivesReturn` for an unrouted
postcondition; none says that a carried invariant holds. -/
def ExitDerivedGivesInvariants : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (sig : EntrySig σ) (info : CallInfo σ)
    (st : State σ) (r : String) (a : ArrivalAt σ) (v : SValuation) (params : List (RootEntry σ.toRelSetting))
    (result : RootEntry σ.toRelSetting),
    DerivesSound σ derives → StateLaws σ → st.WellFormed = true → st.readsVal r = true →
    sig.contract.params = sig.params.map (·.1) →
    (sig.contract.result :: sig.contract.params).Nodup →
    (∀ o ∈ invariantsOwedAtExit info, derives (exitState sig st r o) o = true) →
    (∀ o ∈ invariantsOwedAtExit info,
      exitReads σ sig.contract (returnFrame σ params result a.entry a.store a.history) o = true) →
    (∀ o ∈ invariantsOwedAtExit info, ExitSources σ sig st r v (returnFrame σ params result a.entry a.store a.history) o none) →
    StoresFold a →
    CoversUnder σ st a v → EntryKept σ sig st a v →
    ExitReturnFrame σ sig st r a v params result →
    InvariantsAtReturn σ info (returnFrame σ params result a.entry a.store a.history)

/-- A symbolic code's obligations at its loop headers are derived: the
judgment of each header's batches rejects nothing. That the invariants are
formed is `formationRejections`' to judge. -/
def HeadersAccepted {C P : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] (c : C)
    (derives : State σ → Obligation → Bool) : Prop :=
  ∀ q e eacts h est, SymCode.into c q = .header e eacts h → stateAt c derives e = some est →
    headerRejection derives h (est.applyAll eacts)
      ((SymCode.nextInputs c q).filterMap fun (p, acts) => (stateAt c derives p).map (·.applyAll acts)) = none

/-- The skeleton's statement that a step stays covered by the symbolic state:
every arrival a symbolic run reaches is covered by the state its point
holds, for a sound derivation whose header obligations are derived, over a
formed symbolic code (`CodeFormed`). Its two instances are
`HeaderCoversEveryIteration` and `CallContinuationCovered`; with
`ArrivalsDescribedIn`, every ready strand of an execution is covered, part L8's
share of SAFE-2 (`DescribedRunsCovered`). -/
def StepStaysCovered : Prop :=
  ∀ {C P : Type} (σ : StateSetting) [BEq P] [LawfulBEq P] [SymCode C P σ] (c : C)
    (derives : State σ → Obligation → Bool) (p : P) (a : ArrivalAt σ) (inputs : SValuation → Prop),
    StateLaws σ → DerivesSound σ derives → HeadersAccepted σ c derives →
    CodeFormed σ c derives → SymRun σ c derives p a inputs →
    ∃ st v, stateAt c derives p = some st ∧ inputs v ∧ CoversUnder σ st a v ∧
      CarriedHold σ st v a.entry a.store a.history

/-- A symbolic code that describes an execution (`ArrivalsDescribedIn`) covers
every ready strand of it (`ArrivalsCoveredIn`), where a step
stays covered (`StepStaysCovered`) and the code meets that statement's
premises. Proved in `StateProof/Described.lean`. -/
def DescribedRunsCovered : Prop :=
  ∀ {C P P' : Type} (σ : StateSetting) [BEq P] [LawfulBEq P] [SymCode C P σ] [BEq P'] [PointReading P']
    (sym : C) (derives : State σ → Obligation → Bool)
    (hist : Array Event → σ.History) (joinOf : P' → Option String) (preds : P' → List P') (opens : P' → List (String × String))
    (referent : String → Option String) (pointOf : P' → P) (own : P' → Prop),
    StepStaysCovered → StateLaws σ → DerivesSound σ derives → HeadersAccepted σ sym derives →
    CodeFormed σ sym derives → ∀ ms, ArrivalsDescribedIn σ sym derives hist joinOf preds opens referent pointOf own ms →
    ArrivalsCoveredIn σ sym derives hist joinOf preds opens referent pointOf own ms

/-- What a join says at an execution's arrivals: under the premises of
`DescribedRunsCovered`, each ready strand of the execution is covered by
the state at its point under a valuation that makes true each bound a join
recorded there, where the bound's condition holds, and each form the joins
carry to there. `JoinBoundsHold` is of one join, whose inputs it takes as
covered; this is of every join an execution reaches, whose inputs' cover
`StepStaysCovered` gives. Proved in `StateProof/Described.lean`. -/
def JoinBoundsAtArrivals : Prop :=
  ∀ {C P P' : Type} (σ : StateSetting) [BEq P] [LawfulBEq P] [SymCode C P σ] [BEq P'] [PointReading P']
    (sym : C) (derives : State σ → Obligation → Bool)
    (hist : Array Event → σ.History) (joinOf : P' → Option String) (preds : P' → List P') (opens : P' → List (String × String))
    (referent : String → Option String) (pointOf : P' → P) (own : P' → Prop),
    StepStaysCovered → StateLaws σ → DerivesSound σ derives → HeadersAccepted σ sym derives →
    CodeFormed σ sym derives → ∀ ms, ArrivalsDescribedIn σ sym derives hist joinOf preds opens referent pointOf own ms →
    ∀ x ∈ readyArrivals σ hist joinOf preds opens referent (fromStart ms), own x.1 →
      ∃ st v, stateAt sym derives (pointOf x.1) = some st ∧ CoversUnder σ st x.2 v ∧
        (∀ fact ∈ st.facts, fact.source = .join → v.holds fact.cond = true →
          fact.Selected (frameOf σ st (evalAll σ v st) x.2.entry x.2.store x.2.history) →
          Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) x.2.entry x.2.store x.2.history) fact.stated) ∧
        CarriedHold σ st v x.2.entry x.2.store x.2.history

/-- CALL-6's rejection names a route whose postconditions, with the
requirements, the derivation finds contradictory, in a contract whose
requirements alone it does not. Proved in `StateProof/Basics.lean`. -/
def Call6RejectsContradictoryRoute : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (sig : EntrySig σ) (resultTy : σ.Ty)
    (r : RejectionCall6),
    call6Rejection σ derives sig resultTy = some r →
    Uninhabited derives (stateAtEntry σ sig) = false ∧
      ∃ posts, (r.route, posts) ∈ routesOf sig.contract ∧
        contradictoryIn derives (routeState σ sig resultTy r.route posts) = true

/-! ## What the proof pieces take of one another

Each statement below is one a piece of part L8's proofs proves and others
take as a premise (`LEAN-L8.md`, "The pieces of the proofs"). -/

namespace State

variable {σ : StateSetting}

/-- A state extends another for the valuations `P` holds of: every node of
the first is a node of the second, each fact of the first is a fact of the
second from the same source whose condition holds under each such valuation
wherever the old one does, and so is each join it records. -/
def ExtendsWhere (P : SValuation → Prop) (st st' : State σ) : Prop :=
  (∀ n ∈ st.nodes, n ∈ st'.nodes) ∧
  (∀ f ∈ st.facts, ∃ f' ∈ st'.facts, f'.stated = f.stated ∧ f'.source = f.source ∧ f'.route = f.route ∧
    ∀ v, P v → v.holds f.cond = true → v.holds f'.cond = true) ∧
  (∀ e ∈ st.joins, ∃ e' ∈ st'.joins, e'.2 = e.2 ∧ ∀ v, P v → v.holds e.1 = true → v.holds e'.1 = true)

/-- A state extends another for every valuation, and carries each form the
other carries. -/
def Extends (st st' : State σ) : Prop :=
  ExtendsWhere (fun _ => True) st st' ∧ st.carried ⊆ st'.carried

end State

/-- A function's entry state is well formed. Proved in
`StateProof/Extend/Entry.lean`. -/
def EntryWellFormed : Prop :=
  ∀ (σ : StateSetting), StateLaws σ →
    ∀ sig : EntrySig σ, sig.formed = true → (stateAtEntry σ sig).WellFormed = true

/-- An act formed in a state extends it and keeps it well formed. Proved in
`StateProof/Extend/Acts.lean`. -/
def ActsExtend : Prop :=
  ∀ (σ : StateSetting), StateLaws σ →
    ∀ (st : State σ) (act : Act σ), st.WellFormed = true → act.formedIn st = true →
      st.Extends (st.perform act) ∧ (st.perform act).WellFormed = true

/-- The reads `valuesFor` makes extend a state and keep it well formed and
its known formals the same, and its private inputs have names of their own,
none a node of the state. Proved in `StateProof/Extend/ValuesFor.lean`. -/
def ValuesForExtends : Prop :=
  ∀ (σ : StateSetting), StateLaws σ →
    ∀ (st : State σ) (xs : List String) (ev : String → Option String) (us : Option (List ReadUse)),
      st.WellFormed = true → (∀ r ver, ev r = some ver → st.isVer ver = true) →
      let (t, m) := st.valuesFor xs ev us
      st.Extends t ∧ t.WellFormed = true ∧ t.sameFormals st = true ∧
        (m.inputs.map (·.name)).Nodup ∧ ∀ i ∈ m.inputs, st.has i.name = false

/-- A loop's header formed in a state extends it and keeps it well formed,
through each state it is computed by: its versions and summaries
(`headerSummaries`) and then its counted binder (`headerValues`). Proved in
`StateProof/Extend/Header.lean`. -/
def HeaderExtends : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool), StateLaws σ →
    ∀ (st : State σ) (h : HeaderInfo) (nexts : List (State σ)), st.WellFormed = true →
      h.formedIn st nexts = true →
      st.Extends (headerSummaries st h) ∧ (headerSummaries st h).WellFormed = true ∧
      (headerSummaries st h).Extends (headerValues σ derives st h) ∧
      (headerValues σ derives st h).WellFormed = true ∧
      st.Extends (header σ derives st h) ∧ (header σ derives st h).WellFormed = true

/-- A call's continuation formed in a state extends it and keeps it well
formed. Proved in `StateProof/Extend/Call.lean`. -/
def CallExtends : Prop :=
  ∀ (σ : StateSetting), StateLaws σ →
    ∀ (st : State σ) (info : CallInfo σ), st.WellFormed = true → info.formedIn st = true →
      st.Extends (callContinuation σ st info) ∧ (callContinuation σ st info).WellFormed = true

/-- A local invariant extends a state and keeps it well formed. Proved in
`StateProof/Extend/ValuesFor.lean`. -/
def LocalInvariantExtends : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool), StateLaws σ →
    ∀ (st : State σ) (inv : LocalInvariant) (site : String), st.WellFormed = true →
      st.Extends (st.localInvariant derives inv site) ∧ (st.localInvariant derives inv site).WellFormed = true

/-- A join of well-formed inputs is well formed, and extends each input the
basis does not leave out for the valuations that took it. Proved in
`StateProof/Extend/Join.lean`. -/
def JoinExtends : Prop :=
  ∀ (σ : StateSetting), StateLaws σ →
    ∀ (j : String) (fork : State σ) (inputs : List (State σ)), joinFormed j fork inputs = true →
      (∀ s ∈ inputs, s.WellFormed = true) →
      (join σ j fork inputs).WellFormed = true ∧
      ∀ i s, inputs[i]? = some s →
        (basisContradictory σ s = false ∨ inputs.all (basisContradictory σ ·) = true) →
        State.ExtendsWhere (fun v => v.took j = some i) s (join σ j fork inputs)

/-- A function's entry state is well formed, and each transfer of part L8
extends the state it is applied to and keeps it well formed, where what it
is applied to is formed in it: an act, the reads `valuesFor` makes, a loop's
header, a call's continuation and a local invariant; a loop's header does so
through each state it is computed by, its versions and summaries
(`headerSummaries`) and then its counted binder (`headerValues`), each
extending the one before and well formed; and a join extends each
of its inputs that the basis does not leave out for the valuations that
took that input, the forms it carries being only those every input carries.
Each conjunct is one of the seven statements above, and
`StateProof/Extend.lean` proves this one from them. -/
def TransfersExtend : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool), StateLaws σ →
    (∀ sig : EntrySig σ, sig.formed = true → (stateAtEntry σ sig).WellFormed = true) ∧
    (∀ (st : State σ) (act : Act σ), st.WellFormed = true → act.formedIn st = true →
      st.Extends (st.perform act) ∧ (st.perform act).WellFormed = true) ∧
    (∀ (st : State σ) (xs : List String) (ev : String → Option String) (us : Option (List ReadUse)),
      st.WellFormed = true → (∀ r ver, ev r = some ver → st.isVer ver = true) →
      let (t, m) := st.valuesFor xs ev us
      st.Extends t ∧ t.WellFormed = true ∧ t.sameFormals st = true ∧
        (m.inputs.map (·.name)).Nodup ∧ ∀ i ∈ m.inputs, st.has i.name = false) ∧
    (∀ (st : State σ) (h : HeaderInfo) (nexts : List (State σ)), st.WellFormed = true →
      h.formedIn st nexts = true →
      st.Extends (headerSummaries st h) ∧ (headerSummaries st h).WellFormed = true ∧
      (headerSummaries st h).Extends (headerValues σ derives st h) ∧
      (headerValues σ derives st h).WellFormed = true ∧
      st.Extends (header σ derives st h) ∧ (header σ derives st h).WellFormed = true) ∧
    (∀ (st : State σ) (info : CallInfo σ), st.WellFormed = true → info.formedIn st = true →
      st.Extends (callContinuation σ st info) ∧ (callContinuation σ st info).WellFormed = true) ∧
    (∀ (st : State σ) (inv : LocalInvariant) (site : String), st.WellFormed = true →
      st.Extends (st.localInvariant derives inv site) ∧ (st.localInvariant derives inv site).WellFormed = true) ∧
    ∀ (j : String) (fork : State σ) (inputs : List (State σ)), joinFormed j fork inputs = true →
      (∀ s ∈ inputs, s.WellFormed = true) →
      (join σ j fork inputs).WellFormed = true ∧
      ∀ i s, inputs[i]? = some s →
        (basisContradictory σ s = false ∨ inputs.all (basisContradictory σ ·) = true) →
        State.ExtendsWhere (fun v => v.took j = some i) s (join σ j fork inputs)

/-- Compare a single requested suffix, using the original subscript
values. The proof of substitution supplies the same subscript values in
the second frame. A failing subscript has no selected terminal value.
No other offset or sibling field need agree. -/
def ReadUse.sameObservation (σ : StateSetting) (u : ReadUse) (ty : σ.Ty)
    (f : RelFrame σ.toRelSetting) (source target : Owned) (projected : Bool) : Prop :=
  underBinders σ.toRelSetting (fun env =>
    let path := u.term.observation fun t =>
      ((evalInt σ.toRelSetting env t).map ObservationStep.index).getD .missing
    let parts := observePath σ (fun _ => none) path [] ty (some source) projected
    parts.all (fun p => p.support || p.typed) = true ∧
      parts = observePath σ (fun _ => none) path [] ty (some target) projected) f u.scope

/-- A range has its captured length and a private vector for indexed
selections, and each of its element places holds an owned value or nothing,
as the vector reads them. The projection type has the logical slot map of
`StateLaws.projection_slots`. A plain selection reads its own type.
Only the selected store is used, even in the presence of both maps. -/
def ReadUse.selectionAgrees (σ : StateSetting) (m : ReadMap) (u : ReadUse)
    (f : RelFrame σ.toRelSetting) (s : Store) (ty : σ.Ty) (h : Held)
    (target : RootEntry σ.toRelSetting) : Prop :=
  match h with
  | .owned _ => False
  | .ref p _ =>
    m.length u.root = none ∧ target.ty = ty ∧
    ∃ w w', s.get? p = some (.owned w) ∧ target.held = .owned w' ∧
      u.sameObservation σ ty f w w' false
  | .range _ es _ =>
    es.Nodup ∧ (∀ p ∈ es, (s.get? p).isSome = (ownedAt s p).isSome) ∧
    (σ.element ty).isSome = true ∧ (m.length u.root).isSome = true ∧
    match u.term with
    | .measure (.deref _) "len" =>
      target.ty = σ.int 64 false ∧ target.held = .owned (.int 64 false (Int.ofNat es.length))
    | _ =>
      u.term.belowSlot = true ∧ target.ty = σ.projectionTy ty ∧
      ∃ ps : Parts, target.held = .owned (.agg false 0 ps) ∧ ps.length = es.length ∧
        u.sameObservation σ ty f (projectRange s es) (.agg false 0 ps) true

/-- A root occurrence can read a mapped name or a declared constant
with the same placement (including absence for a folded constant).
A direct selection needs only the chosen leg of the referent mapping.
Its validity is that of the source binding even for an entry read. -/
def ReadUse.Agrees (σ : StateSetting) (m : ReadMap) (f g : RelFrame σ.toRelSetting)
    (u : ReadUse) : Prop :=
  match u.selection, u.mapped m with
  | none, none =>
    (σ.constant u.root).isSome = true ∧ f.lookup u.root = none ∧ g.lookup u.root = none ∧
    f.now.get? ⟨.constant u.root, []⟩ = g.now.get? ⟨.constant u.root, []⟩ ∧
    f.entry.get? ⟨.constant u.root, []⟩ = g.entry.get? ⟨.constant u.root, []⟩
  | none, some y =>
    ∃ e e', f.lookup u.root = some e ∧ g.lookup y = some e' ∧
      e'.held = e.held ∧ e'.ty = e.ty ∧ typedHeld σ e.held e.ty = true
  | some atEntry, some y =>
    ∃ e ty e', f.lookup u.root = some e ∧ σ.refValid f.history e.root = true ∧
      σ.referent e.ty = some ty ∧ g.lookup y = some e' ∧
      u.selectionAgrees σ m f (if atEntry then f.entry else f.now) ty e.held e'
  | some _, none => False

def ReadMapAgrees (σ : StateSetting) (m : ReadMap) (s : Stated) (f g : RelFrame σ.toRelSetting) : Prop :=
  f.bound = [] ∧ g.bound = [] ∧ ∀ u ∈ s.readUses, u.Agrees σ m f g

/-- Formation evidence for the clause fed to the checked rewrite.
A selected postcondition has already undergone L7's simultaneous
substitution. Its source is the formed clause under the route binders. A type
invariant read over a value has its binder replaced by the parameter or
result that holds the value, or by a reference parameter's referent. Its
source is the clause formed under a binder of that value's type. -/
def MapSource (σ : RelSetting) (ctx : PlaceCtx σ) (k : PlaceKind) (s : Stated) : Prop :=
  statedFailure σ ctx k s = none ∨
    (k = .postcondition ∧ ∃ (e : Ensures) (result : String) (ty : σ.Ty),
      ctx.results = [(result, ty)] ∧ e.formedForMap σ ctx = true ∧ (e.atResult result).1 = s) ∨
    ∃ (binder : String) (ty : σ.Ty) (clause : Stated) (value : Term),
      statedFailure σ { ctx with binder := some (binder, ty) } .typeInvariant clause = none ∧
      ((∃ x, value = .name x ∧ (ctx.params.lookup x = some ty ∨ ctx.results = [(x, ty)])) ∨
        ∃ x rty, value = .deref (.name x) ∧ ctx.params.lookup x = some rty ∧ σ.referent rty = some ty) ∧
      clause.substMany [(binder, value)] = s

/-- A successful, capture-avoiding rewrite has the source meaning.
The frames need agree only on the reads being replaced. A paired
selection has a separate occurrence for each version. Proved in
`StateProof/ReadMap.lean`. -/
def ReadMapMeans : Prop :=
  ∀ (σ : StateSetting) (ctx : PlaceCtx σ.toRelSetting) (k : PlaceKind)
    (m : ReadMap) (s body : Stated) (avoid : List String) (f g : RelFrame σ.toRelSetting),
    StateLaws σ → MapSource σ.toRelSetting ctx k s →
    s.checkedValues σ m avoid = some body → ReadMapAgrees σ m s f g →
    (Holds σ.toRelSetting f s ↔ Holds σ.toRelSetting g body)

/-- A successful mapped lookup has actual content. An in-range
default cannot stand for an independent input or an absent read.
For a range it is the selected terminal, not the enclosing private
vector, that must be typed (see `selectionAgrees`). -/
def MappedContent (σ : StateSetting) (st : State σ) (v : SValuation)
    (f : RelFrame σ.toRelSetting) (y : String) : Prop :=
  ∃ e, f.lookup y = some e ∧ st.tyOf y = some e.ty ∧
    contentIn (evalAll σ v st) y = some e.held

/-- Piece 4b. Prepare the independent inputs with
`prepare_inputs` first. The premises concern the original frame,
the versions requested and the raw assignments. Contents in the
extended state, its coverage and agreement of the resulting map
are conclusions. The binding and each version of a selection have
separate occurrences, including under a binder prefix. Proved in
`StateProof/ValuesFor.lean`. -/
def ValuesForCovered : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (xs : List String) (ev : String → Option String)
    (us : List ReadUse) (a : ArrivalAt σ) (v : SValuation),
    StateLaws σ → st.WellFormed = true → st.bindingsApart xs = true →
    (∀ r ver, ev r = some ver → ver = entryVerName r ∧ st.isVer ver = true ∧
      ∀ cur, st.rootVer r = some cur → st.tyOf ver = st.tyOf cur) →
    (∀ u ∈ us, u.root ∈ xs) →
    CoversUnder σ st a v → HeldAt σ st a xs → ReadSources σ st v a us →
    let (t, m) := st.valuesFor xs ev (some us)
    let f := pointFrame σ st v a
    let g := frameOf σ t (evalAll σ v t) a.entry a.store a.history
    (∀ x h, (m.batch σ f).lookup x = some h → v.own x = h) →
    CoversUnder σ t a v ∧
    (∀ x y, m.name x = some y →
      ∃ r ver e, st.names.lookup x = some r ∧ st.rootVer r = some ver ∧
        f.lookup x = some e ∧ typedHeld σ e.held e.ty = true ∧ st.tyOf ver = some e.ty ∧
        contentIn (evalAll σ v t) y = contentIn (evalAll σ v st) ver ∧
        MappedContent σ t v g y) ∧
    (∀ u ∈ us, ∀ y, u.mapped m = some y → MappedContent σ t v g y ∧ u.Agrees σ m f g) ∧
    ∀ (s body : Stated) (avoid : List String), s.readUses ⊆ us → s.checkedValues σ m avoid = some body →
      ReadMapAgrees σ m s f g

/-- The acts that make values keep a covered arrival covered: a literal, a
read, a read through a reference, a row's application, a construction, a
measure's read of a place or of what a reference names, a run's length, a part of a run, the
entries a key set selects, a constant's read, a value of its own, a reference's formation and a payload
binder's referent, each formed in a well-formed state. Proved by piece 1
(#894). -/
def ValueActsCovered : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (a a' : ArrivalAt σ) (v : SValuation) (act : Act σ),
    StateLaws σ → st.WellFormed = true → act.formedIn st = true → CoversUnder σ st a v →
    (∃ name w ty, act = .lit name w ty) ∨ (∃ name root path, act = .read name root path) ∨
      (∃ name ref path, act = .readThrough name ref path) ∨
      (∃ name r args ty, act = .row name r args ty) ∨ (∃ name ref path m, act = .measureThrough name ref path m) ∨
      (∃ name k, act = .constant name k) ∨ (∃ name ty, act = .own name ty) ∨
      (∃ name root path ty e, act = .form name root path ty e) ∨
      (∃ name len root path ty sel e, act = .formRange name len root path ty sel e) ∨
      (∃ name ref path ty, act = .refPart name ref path ty) ∨
      (∃ name tag fields ty, act = .construct name tag fields ty) ∨
      (∃ name root path m, act = .measureAt name root path m) ∨ (∃ name ref, act = .lengthOf name ref) ∨
      (∃ name len ref mode lo hi ty e, act = .slice name len ref mode lo hi ty e) ∨
      (∃ name len map set ty e, act = .entries name len map set ty e) →
    ActTaken σ st v a a' act → ∃ w, CoversUnder σ (st.perform act) a' w ∧ ActOutput st act v w

/-- Two arrivals agree on what a state reads of the store, the roots of
`except` left out: the later store holds at an ordinary root's place what
the earlier one held there, and gives a formal referent's observations what
the earlier one gave them, region by region as `formalAgreement` compares
them, through the capture the contents `memo` name. An
observation is compared with all it depends on, the tags and descriptors
met on its path among them, so a write inside a referent keeps it where it
is apart from those (`StateProof.readsKept_put`). A referent that is no range
and is observed also keeps whether it has a content and the types whose
range it lies in, which an observation below a failing selection does not
tell. -/
def ReadsKept {σ : StateSetting} (st : State σ) (memo : List (String × Option Held)) (a a' : ArrivalAt σ)
    (except : String → Bool) : Prop :=
  ∀ r ∈ st.roots, except r.1 = false → ∀ p, a.place r.1 = some p →
    match st.formal? r.1 with
    | none => a'.store.get? p = a.store.get? p
    | some d => ∀ h ty, contentIn memo d.capture = some h → st.tyOf (entryVerName r.1) = some ty →
        observedEach st d memo a.entry ty (captureContents a'.store h) =
          observedEach st d memo a.entry ty (captureContents a.store h) ∧
        ((∀ b es ks, h ≠ .range b es ks) → observedEach st d memo a.entry ty (captureContents a.store h) ≠ [] →
          (captureContents a'.store h).isSome = (captureContents a.store h).isSome ∧
          ∀ t : σ.Ty, (captureContents a'.store h).all (fun w => inTypeRange σ (.owned w) t) =
            (captureContents a.store h).all (fun w => inTypeRange σ (.owned w) t))

/-- `CoversUnder` with the roots of `except` left out: nothing is said of
the store at those roots' places. With none left out it is `CoversUnder`
(`StateProof.coversExcept_none`). -/
def CoversExcept (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (except : String → Bool) : Prop :=
  v.took = a.took ∧ v.place = a.place ∧ v.choosesIn st ∧
  (∀ r ∈ st.roots, except r.1 = false → ∃ p, a.place r.1 = some p ∧
    RootAgreement st (evalAll σ v st) a.entry a.store r.1 r.2 p) ∧
  FactsHold σ st v a.entry a.store a.history

/-- A change of the store that keeps what a state reads keeps the arrival
covered: the arrival after it has the same activation entry, join choices,
places of the state's roots and constants, and the reads of every root but
those of `except` give what they gave (`ReadsKept`). The valuation may give
places to further roots, where it gives each node of the state the content
it had. A write leaves the written root out and proves the agreement of
that root's new version itself; an act that places a new root leaves none
out. Proved in `StateProof/Edges.lean`. -/
def StoreChangeKeepsCovered : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (a a' : ArrivalAt σ) (v v' : SValuation) (except : String → Bool),
    st.WellFormed = true → CoversUnder σ st a v →
    v'.took = v.took → v'.place = a'.place → evalAll σ v' st = evalAll σ v st →
    a'.entry = a.entry → a'.took = a.took → (∀ r ∈ st.roots, a'.place r.1 = a.place r.1) →
    ConstantsKept σ.toRelSetting a.store a'.store →
    ReadsKept st (evalAll σ v st) a a' except →
    CoversExcept σ st a' v' except

/-- The acts of an edge keep a covered arrival covered: a binding's coming
to exist, a branch's edge, a selection's arm, a counted binder's edge, the
entry of an atomic statement's block and a root's leaving scope, each formed
in a well-formed state. `StateProof.edgeActsCovered_of` proves it from
`TransfersExtend` and `ValuesForCovered`. -/
def EdgeActsCovered : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (a a' : ArrivalAt σ) (v : SValuation) (act : Act σ),
    StateLaws σ → st.WellFormed = true → act.formedIn st = true → CoversUnder σ st a v →
    (∃ x root y ver, act = .declare x root y ver) ∨ (∃ c t site, act = .branch c t site) ∨
      (∃ s arms k site, act = .arm s arms k site) ∨ (∃ x u inside site, act = .binder x u inside site) ∨
      (∃ root ver ty site, act = .atomic root ver ty site) ∨ (∃ root, act = .leave root) →
    ActTaken σ st v a a' act → ∃ w, CoversUnder σ (st.perform act) a' w ∧ ActOutput st act v w

/-- A call's writes keep the returned arrival covered: the state with each
written root's new version, a table row's values in it (`callValued`), covers
the arrival after the
return under a valuation that keeps every node of the state before the call
and gives each version the writes make what the store holds of the written
root after the return (`CallInputs`), and the writes make only nodes whose
names begin with the call's site. Piece 9a proves it. -/
def CallWritesCovered : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (info : CallInfo σ) (a a' : ArrivalAt σ) (v : SValuation)
    (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting),
    StateLaws σ → st.WellFormed = true → info.formedIn st = true →
    CoversUnder σ st a v → CallReturned σ st info v a a' params result →
    ∃ w, CoversUnder σ (callValued σ st info) a' w ∧ KeepsInputs st v w ∧ CallInputs st info a' w ∧
      ∀ n ∈ (callValued σ st info).nodes, n ∈ st.nodes ∨ n.name.startsWith (info.site ++ " ") = true

/-- A counted occurrence maps to the exact unsigned extent of the
argument. Its binder prefix must leave the argument visible. -/
def ReadUse.CountAgrees (σ : StateSetting) (contract : Contract) (m : ReadMap)
    (f g : RelFrame σ.toRelSetting) (u : ReadUse) : Prop :=
  u.CountAvailable σ f ∧ (∀ b ∈ u.scope, b.var ≠ u.root) ∧
  ∃ n z e, contractCount σ contract f u.root = some n ∧ m.length u.root = some z ∧
    u.mapped m = some z ∧ g.lookup z = some e ∧ e.held = .owned (.int 64 false n) ∧ e.ty = σ.int 64 false

/-- A substituted index can become defined when a captured count is
available. The original request still chooses the map leg. Only the
observations use the new binders and indices. -/
def ReadUse.SameLeg (u : ReadUse) (t : Term) : Prop :=
  (∀ b, u.term = .measure (.deref b) "len" ↔ t = .measure (.deref b) "len") ∧
    (u.term.belowSlot = true → t.belowSlot = true)

theorem ReadUse.sameLeg_self (u : ReadUse) : u.SameLeg u.term :=
  ⟨fun _ => Iff.rfl, id⟩

def ReadUse.PhysicalAgrees (σ : StateSetting) (m : ReadMap)
    (f g : RelFrame σ.toRelSetting) (u : ReadUse) : Prop :=
  match u.selection with
  | none => u.Agrees σ m f g
  | some early =>
    ∃ y e ty, u.mapped m = some y ∧ f.lookup u.root = some e ∧
      σ.refValid f.history e.root = true ∧ σ.referent e.ty = some ty ∧
      ∀ scope term, u.SameLeg term → ∃ target, g.lookup y = some target ∧
        ReadUse.selectionAgrees σ m { u with scope, term } f
          (if early then f.entry else f.now) ty e.held target

theorem ReadUse.PhysicalAgrees.original {σ : StateSetting} {m : ReadMap}
    {f g : RelFrame σ.toRelSetting} {u : ReadUse} (h : u.PhysicalAgrees σ m f g) :
    u.Agrees σ m f g := by
  unfold PhysicalAgrees at h
  cases sel : u.selection with
  | none => rw [sel] at h; exact h
  | some early =>
    rw [sel] at h
    obtain ⟨y, e, ty, mapped, found, valid, ref, obs⟩ := h
    obtain ⟨target, look, agrees⟩ := obs u.scope u.term u.sameLeg_self
    unfold Agrees
    rw [sel, mapped]
    exact ⟨e, ty, target, found, valid, ref, look, agrees⟩

def ContractMapAgrees (σ : StateSetting) (contract : Contract) (m : ReadMap) (s : Stated)
    (f g : RelFrame σ.toRelSetting) : Prop :=
  f.bound = [] ∧ g.bound = [] ∧
    ∀ u ∈ s.readUses, u.PhysicalAgrees σ m f g ∨ u.CountAgrees σ contract m f g

/-- What the statement of a call's reads asks of one clause of its
continuation, with the variant its route names: where the return frame's
result holds that variant and the map rewrites the clause, it reads the same
in the frame of the state's values as in the frame of the return. A clause
the map leaves a read of without a value, such as the referent of a
reference of several paths, adds no fact, so nothing is asked of it. -/
def ReturnClauseAgrees (σ : StateSetting) (m : ReadMap) (f g : RelFrame σ.toRelSetting)
    (contract : Contract) (c : Stated × Option String) : Prop :=
  (∀ variant ∈ c.2, evalRel σ.toRelSetting f (.isV (.name contract.result) false variant) = some true) →
    ∀ avoid body, c.1.checkedValues σ m avoid = some body → ContractMapAgrees σ contract m c.1 f g

/-- The reads of a call's continuation agree with the frame of its return:
where the state after the writes covers the returned arrival, the state of
the continuation's reads (`callReadMap`) covers it under a valuation that
keeps the nodes of the state before the call and the inputs of the versions
the writes made, gives the call's result the returned value, and under which each clause the continuation adds, a written
postcondition its route selects in the frame of the return or a type
invariant REL-3 gives as a postcondition, reads in the frame of the state's
values what it reads in the frame of the return (`ReturnClauseAgrees`).
Piece 9b proves it. -/
def CallReadMapAgrees : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (info : CallInfo σ) (a a' : ArrivalAt σ) (v w : SValuation)
    (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting),
    StateLaws σ → st.WellFormed = true → info.formedIn st = true →
    CoversUnder σ st a v → CallReturned σ st info v a a' params result → ReturnArgs σ st info v params →
    ResultEntry σ info result →
    CoversUnder σ (callValued σ st info) a' w → KeepsInputs st v w →
    (∀ n ∈ (callValued σ st info).nodes, n ∈ st.nodes ∨ n.name.startsWith (info.site ++ " ") = true) →
    let s := (callReadMap σ st info).1
    let m := (callReadMap σ st info).2
    let f := returnFrame σ params result a.store a'.store a'.history
    ∃ w', CoversUnder σ s a' w' ∧ KeepsInputs st w w' ∧
      contentIn (evalAll σ w' s) info.result = some result.held ∧
      (∀ n ∈ (callValued σ st info).nodes, w'.own n.name = w.own n.name) ∧
      let g := frameOf σ s (evalAll σ w' s) a'.entry a'.store a'.history
      (∃ e, g.lookup info.result = some e ∧ e.held = result.held ∧ e.ty = result.ty) ∧
      ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ m f g info.contract c

/-- A step of another source keeps a covered arrival covered: where it leaves
the activation's entry, its roots' places and the edges its joins took as
they were, and leaves untouched what the state reads (`Untouched`), the
valuation that covered the arrival before it covers it after it, and the
forms the state carries still hold. This is `SymRun.others`'s case of
`StepStaysCovered`. Proved by the twelfth piece (`StateProof/Untouched.lean`). -/
def UntouchedKeepsCovered : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (a a' : ArrivalAt σ) (v : SValuation),
    StateLaws σ → st.WellFormed = true → CoversUnder σ st a v →
    CarriedHold σ st v a.entry a.store a.history →
    a'.entry = a.entry → a'.place = a.place → a'.took = a.took → Untouched σ st v a a' →
    CoversUnder σ st a' v ∧ CarriedHold σ st v a'.entry a'.store a'.history

/-! ### A loop's header, in five parts

`StateProof/Header.lean` proves `HeaderCoversEveryIteration` from
`HeaderExtends` and four of the statements below, the header's versions
(`HeaderIterationsKept`), its summaries (`HeaderSummariesAgree`), its counted
binder (`HeaderBinderCovered`) and its invariants (`HeaderInvariantsCovered`);
`HeaderOverlayObserved` is what the first of them takes of the overlay.
`HeaderVersionReads` says what a header version keeps of the entering one, and
`ChangedPlaceCoversRow` that the places a header lists cover what its calls'
rows select. -/

/-- The premises an arrival at a loop's header is read under: the setting's
laws, the well-formed states, the header formed in them and listing what its
next inputs write, and the arrival. -/
def ArrivesAtHeader (σ : StateSetting) (entering : State σ) (h : HeaderInfo) (nexts : List (State σ))
    (input : State σ) (a : ArrivalAt σ) (v : SValuation) : Prop :=
  StateLaws σ ∧ entering.WellFormed = true ∧ (∀ s ∈ nexts, s.WellFormed = true) ∧
    h.formedIn entering nexts = true ∧ h.keptByNexts entering nexts = true ∧ HeaderArrival σ entering h nexts input a v

/-- A valuation gives a header what the arrival has for it: the entering
state's values are those `v` gives, the places and the joins' inputs are the
arrival's, and the header's own value of each root it overlays is what the
arrival's store holds there. -/
def HeaderInputs (σ : StateSetting) (entering : State σ) (h : HeaderInfo) (a : ArrivalAt σ)
    (v w : SValuation) : Prop :=
  KeepsInputs entering v w ∧ w.took = a.took ∧ w.place = a.place ∧
    ∀ x ∈ h.rootValues entering a, w.own x.1 = x.2

/-- A valuation `w'` gives the entering state and the header's versions and
summaries what `w` gives them: the contents of their nodes, and each value of
a node's own. -/
def KeepsHeaderValues (σ : StateSetting) (entering : State σ) (h : HeaderInfo) (w w' : SValuation) : Prop :=
  evalAll σ w' entering = evalAll σ w entering ∧
  evalAll σ w' (headerSummaries entering h) = evalAll σ w (headerSummaries entering h) ∧
  ∀ x, (headerSummaries entering h).has x = true → w'.own x = w.own x

/-- STATE-5's overlay leaves a formal's observations of a content those of
the content it takes the changed places from: where the two contents are
observed alike in each region, so are the overlay of the first by the second,
at any changed places, and the second. A range's contents have its elements' type and one
length. -/
def HeaderOverlayObserved : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (d : FormalReads) (memo : List (String × Option Held)) (entry : Store)
    (ty : σ.Ty) (o x : Owned) (pats : List ChangedPlace),
    StateLaws σ → (d.mode.isSome = true → (σ.element ty).isSome = true ∧ o.partCount = x.partCount) →
    observedEach st d memo entry ty (some o) = observedEach st d memo entry ty (some x) →
      observedEach st d memo entry ty (some (headerOverlay σ d.mode.isSome o x ty pats)) =
        observedEach st d memo entry ty (some x)

/-- A part's path follows a symbolic path at a type: a field and a payload
field step to their part's number, and a subscript to some slot of the value's
slot sequence, whichever it names. A captured range is its own sequence. -/
inductive StepsTo (σ : StateSetting) : Bool → σ.Ty → SPath → Path → σ.Ty → Prop where
  | here (projected : Bool) (ty : σ.Ty) : StepsTo σ projected ty [] [] ty
  | field {projected : Bool} {ty el t : σ.Ty} {f : String} {i : Nat} {rest : SPath} {q : Path} :
      σ.field ty f = some (i, el) → StepsTo σ false el rest q t → StepsTo σ projected ty (.field f :: rest) (i :: q) t
  | payload {projected : Bool} {ty el t : σ.Ty} {vn f : String} {i : Nat} {rest : SPath} {q : Path} :
      σ.payloadField ty vn f = some (i, el) → StepsTo σ false el rest q t →
        StepsTo σ projected ty (.payload vn f :: rest) (i :: q) t
  | index {projected : Bool} {ty el t : σ.Ty} {x : String} {rest : SPath} {q : Path} (k : Nat) :
      σ.element ty = some el → StepsTo σ false el rest q t →
        StepsTo σ projected ty (.index x :: rest) ((if projected then [] else σ.slotsPath ty) ++ k :: q) t

/-- STATE-5's reading of a changed place's own path, from a value of a type: a
part is the place's where its path follows the place's at the types. The whole
slot sequence stands for a last subscript, and a measure is the word that
stores it. -/
inductive ChangedPlace.NamesFrom (σ : StateSetting) (projected : Bool) (ty : σ.Ty) (c : ChangedPlace) :
    Path → Prop where
  | part {p : Path} {t : σ.Ty} : c.word = none → (∀ x, c.path.getLast? ≠ some (.index x)) →
      StepsTo σ projected ty c.path p t → c.NamesFrom σ projected ty p
  | slots {p : Path} {t : σ.Ty} {x : String} : c.word = none → c.path.getLast? = some (.index x) →
      StepsTo σ projected ty c.path.dropLast p t → (σ.element t).isSome = true →
        c.NamesFrom σ projected ty (p ++ if projected && c.path.dropLast.isEmpty then [] else σ.slotsPath t)
  | word {p q : Path} {t : σ.Ty} {m : String} {w : Owned} : c.word = some m → StepsTo σ projected ty c.path p t →
      σ.measurePath t w m = some q → c.NamesFrom σ projected ty (p ++ q)

/-- STATE-5's reading of a changed place: its own path's from the root, or,
below an unknown tail, from any value that some path `T` below the known
prefix leads to [REF-1]. This speaks of the types alone. The parts a content
gives are fewer: those of the variant each enum holds. -/
def ChangedPlace.Names (σ : StateSetting) (projected : Bool) (ty : σ.Ty) (c : ChangedPlace) (p : Path) : Prop :=
  match c.above with
  | none => c.NamesFrom σ projected ty p
  | some R => ∃ (T : SPath) (q r : Path) (t : σ.Ty), StepsTo σ projected ty (R ++ T) q t ∧
      c.NamesFrom σ (projected && q.isEmpty) t r ∧ p = q ++ r

/-- The parts a header's overlay takes from `h`, place after place. -/
def overlayParts (σ : StateSetting) (projected : Bool) (h : Owned) (ty : σ.Ty) : Owned → List ChangedPlace → List Path
  | _, [] => []
  | o, c :: cs => c.partsIn σ projected o ty ++ overlayParts σ projected h ty (overlayPlace σ projected o h ty c) cs

/-- The slot sequences it may lengthen: those of the windows a measure of which
it takes. -/
def overlayRooms (σ : StateSetting) (projected : Bool) (h : Owned) (ty : σ.Ty) : Owned → List ChangedPlace → List Path
  | _, [] => []
  | o, c :: cs => c.roomsIn σ projected o ty ++ overlayRooms σ projected h ty (overlayPlace σ projected o h ty c) cs

/-- What a value is above its parts: an aggregate with its tag, and whether it
is an allocation, or no aggregate. -/
def Owned.header (w : Owned) : Option (Bool × Nat) := w.shape.map fun s => (s.1, s.2.1)

/-- The content `o` has a part at `q`, inside no map, which may hold no value,
that can hold `h`'s there, and `h` holds the value the part is directly in. -/
def PartOfBoth (o h : Owned) (q : Path) : Prop :=
  q = [] ∨ ((o.setAt q (h.at? q)).isSome = true ∧ (h.at? q.dropLast).isSome = true ∧ o.unmapped q = true)

/-- STATE-5 of a header version, for every valuation, where the loop does not
change the whole root. The version is the entering content with parts taken
from the header's own value, each a part that a changed place names. It reads
as the entering content along every path neither at, above nor below such a
part. Above one it holds a value where the entering content does, with the same
tag and the same number of parts, but that a window whose measure changes may
have more slots, with no value in them. At and below one it reads as the own
value, where both contents have the part. An own value that is no owned one has
no parts, and the version is then the entering content. -/
def HeaderVersionReads : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (v : SValuation) (name entering : String) (pats : List ChangedPlace)
    (projected : Bool) (ty cur : σ.Ty) (o : Owned),
    st.WellFormed = true → (⟨name, .ver (.header entering pats projected), ty⟩ : SNode σ) ∈ st.nodes →
    pats.any (·.whole) = false → st.tyOf entering = some cur → contentValue (evalAll σ v st) entering = some o →
    ∃ z, contentIn (evalAll σ v st) name = some (.owned z) ∧
      ((∀ h, v.own name ≠ some (.owned h)) → z = o) ∧
      ∀ h, v.own name = some (.owned h) →
        (∀ p ∈ overlayParts σ projected h cur o pats, ∃ c ∈ pats, c.Names σ projected cur p) ∧
        (∀ q, (∀ p ∈ overlayParts σ projected h cur o pats, ¬ p <+: q ∧ ¬ q <+: p) →
          (∀ s ∈ overlayRooms σ projected h cur o pats, ¬ q <+: s) → z.at? q = o.at? q) ∧
        (∀ q, (∀ p ∈ overlayParts σ projected h cur o pats, ¬ p <+: q) →
          (z.at? q).map Owned.header = (o.at? q).map Owned.header ∧
          (q ∉ overlayRooms σ projected h cur o pats → shapeAt (some z) q = shapeAt (some o) q)) ∧
        ∀ p ∈ overlayParts σ projected h cur o pats, PartOfBoth o h p → ∀ q, p <+: q → z.at? q = h.at? q

/-- The changed place of an entry of a call's row covers what the entry
selects: every part it names, at any positions, lies at or below a part of the
place. A key a map stores no entry for has no parts, so below an entry only
stored ones are asked about. -/
def ChangedPlaceCoversRow : Prop :=
  ∀ (σ : StateSetting) (idx : String → Option Int) (ty : σ.Ty) (w : Owned) (projected : Bool) (base : SPath)
    (r : RowRegion) (c : ChangedPlace), StateLaws σ → r.changed base = some c →
    ∀ part ∈ ({ r with path := base ++ r.path } : RowRegion).parts σ idx ty (some w) projected, part.support = false →
      (∀ q s k, w.at? q = some (.keyed s) → q ++ [k] <+: part.path → k ∈ s.keys ∨ q ++ [k] = part.path) →
      ∃ p ∈ c.partsIn σ projected w ty, p <+: part.path

/-- The changed place of a write below an unknown tail covers what the write
selects wherever the tail leads: at every path `T` below the known prefix `R`,
every part an entry names below the location's own `base` lies at or below a
part of the place [REF-1, STATE-5]. The entry is one of a call's row, or an
assignment's place. -/
def ChangedPlaceCoversTail : Prop :=
  ∀ (σ : StateSetting) (idx : String → Option Int) (ty : σ.Ty) (w : Owned) (projected : Bool) (R T base : SPath)
    (r : RowRegion) (c : ChangedPlace), StateLaws σ → r.changed base = some c →
    ∀ part ∈ ({ r with path := R ++ T ++ base ++ r.path } : RowRegion).parts σ idx ty (some w) projected,
      part.support = false →
      (∀ q s k, w.at? q = some (.keyed s) → q ++ [k] <+: part.path → k ∈ s.keys ∨ q ++ [k] = part.path) →
      ∃ p ∈ (c.belowAny R).partsIn σ projected w ty, p <+: part.path

/-- STATE-5's header versions: at every arrival at the header, each root of
the header's state that no summary gives agrees with the arrival's stores
under a valuation that gives the overlaid roots what the arrival has for
them. A root no step of the loop changes keeps the entering version, and a
changed one takes the changed places from its own value. -/
def HeaderIterationsKept : Prop :=
  ∀ (σ : StateSetting) (entering : State σ) (h : HeaderInfo) (nexts : List (State σ)) (input : State σ)
    (a : ArrivalAt σ) (v w : SValuation),
    ArrivesAtHeader σ entering h nexts input a v → HeaderInputs σ entering h a v w →
    ∀ r ∈ (headerSummaries entering h).roots, h.summaries.any (·.1 == r.1) = false →
      ∃ p, a.place r.1 = some p ∧
        RootAgreement (headerSummaries entering h) (evalAll σ w (headerSummaries entering h))
          a.entry a.store r.1 r.2 p

/-- STATE-5's summaries: each summary and each input it reserves is a node of
the header's state, and at every arrival some valuation gives the header what the
arrival has for it and the summaries what this input delivers
(`SummaryFrom`), under which each summarized root agrees with the arrival's
stores and each fact the versions and summaries add holds. -/
def HeaderSummariesAgree : Prop :=
  ∀ (σ : StateSetting) (entering : State σ) (h : HeaderInfo) (nexts : List (State σ)) (input : State σ)
    (a : ArrivalAt σ) (v : SValuation),
    ArrivesAtHeader σ entering h nexts input a v →
    let st := headerSummaries entering h
    (∀ r ts, (r, ts) ∈ h.summaries → ∀ key ∈ h.summaryName r :: h.choiceNames r ts,
      st.has key = true) ∧
    ∃ w, HeaderInputs σ entering h a v w ∧ SummaryFrom σ entering input h v w a ∧
      (∀ r ∈ st.roots, h.summaries.any (·.1 == r.1) = true →
        ∃ p, a.place r.1 = some p ∧ RootAgreement st (evalAll σ w st) a.entry a.store r.1 r.2 p) ∧
      ∀ fact ∈ st.facts, fact ∉ entering.facts → w.holds fact.cond = true →
        (fact.Selected (frameOf σ st (evalAll σ w st) a.entry a.store a.history) →
          Holds σ.toRelSetting (frameOf σ st (evalAll σ w st) a.entry a.store a.history) fact.stated) ∧
        (fact.source = .type → ∀ x ∈ fact.stated.names, st.isVal x = true →
          (contentIn (evalAll σ w st) x).isSome = true)

/-- STATE-5's counted binder: a valuation under which the header's versions
and summaries cover an arrival extends, by the binder's value there and the
endpoints' reads, to one under which the state with the binder and its
endpoint facts covers it. Proved in `StateProof/Header/Binder.lean`. -/
def HeaderBinderCovered : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (entering : State σ) (h : HeaderInfo)
    (nexts : List (State σ)) (input : State σ) (a : ArrivalAt σ) (v w : SValuation),
    DerivesSound σ derives → ArrivesAtHeader σ entering h nexts input a v → KeepsInputs entering v w →
    CoversUnder σ (headerSummaries entering h) a w →
      ∃ w', CoversUnder σ (headerValues σ derives entering h) a w' ∧ KeepsHeaderValues σ entering h w w'

/-- STATE-5's invariants: where a sound derivation derives them in the base
batch and in every next-header batch, a valuation the edge into the header
gives, under which the header's values cover an arrival, extends to one
under which the header's state, with the invariants, covers it. Proved in
`StateProof/Header/Invariants.lean`. -/
def HeaderInvariantsCovered : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (entering : State σ) (h : HeaderInfo)
    (nexts : List (State σ)) (input : State σ) (a : ArrivalAt σ) (v w : SValuation)
    (out : SValuation → Prop),
    DerivesSound σ derives → ArrivesAtHeader σ entering h nexts input a v →
    (headerValues σ derives entering h).bindingsApart (h.stated.flatMap Stated.names).eraseDups = true →
    headerRejection derives h entering nexts = none →
    ReadsAvailable σ (headerValues σ derives entering h) a h.stated (FromHeader entering input h a out) →
    FromHeader entering input h a out w →
    CoversUnder σ (headerValues σ derives entering h) a w →
      ∃ w', CoversUnder σ (header σ derives entering h) a w' ∧ KeepsHeaderValues σ entering h w w'

end Kernel
