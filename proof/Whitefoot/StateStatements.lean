import Whitefoot.StateCode

/-!
# The statements of part L8

The sentences of chapter 11's state that state a consequence, each a closed
`Prop` that quantifies over every setting (`StateSetting`), every
derivation (`derives`, part L9) and every symbolic code, so that the parts
that define them later make each an instance. Where the state a statement
is about asks the derivation, it takes as premises that the derivation is
sound (`DerivationSound`, part L7's) and that the obligations are derived.
The entry and a call's continuation ask none: their owed relations are
derived in other states, the caller's at the call and the callee's at its
exits, so `EntryCovered` and `CallContinuationCovered` take them as holding,
which part L7's `OwedInstancesHold` and `ExitDerivedGivesReturn` give. Each
statement takes `StateLaws` for what the setting's parts give. `theorems.txt` lists
each with its part and whether it is proved; `lake exe theorems` checks the
list against this library.
-/

namespace Kernel

/-- STATE-1, second sentence: a state a sound derivation finds contradictory
has no arrival. -/
def ContradictoryHasNoArrival : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (st : State σ),
    DerivationSound σ.toRelSetting (stateDerivation σ derives) →
    contradictoryIn derives st = true → ∀ a : ArrivalAt σ, ¬ Covers σ st a

theorem contradictoryHasNoArrival : ContradictoryHasNoArrival := by
  intro σ derives st hsound hc a hcov
  obtain ⟨v, _, _, hch, _, hfacts⟩ := hcov
  have hm : Models σ st { entry := a.entry, now := a.store, history := a.history, roots := [] } := by
    refine ⟨v, ?_⟩
    unfold ModelsUnder
    exact ⟨hch, fun e he => (by simp at he), hfacts⟩
  have h := hsound st Obligation.falsum _ hc hm
  simp [ObligationHolds, Obligation.falsum, Holds, falsumRel, evalRel, evalVal, Cmp.eval] at h

/-- STATE-1, third sentence: along one path facts are only added, so every
state a step, a loop's header, a call's continuation or a local invariant
computes from a contradictory state is contradictory, and so is a join of
contradictory inputs; an uninhabited instance's body has no arrival, and
every obligation in it holds at every arrival it has. -/
def UninhabitedBodyDerivesAll : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (st : State σ),
    Contradictory σ st →
      (∀ acts, Contradictory σ (st.applyAll acts)) ∧
      (∀ h : HeaderInfo, Contradictory σ (header σ derives st h)) ∧
      (∀ info : CallInfo σ, Contradictory σ (callContinuation σ st info)) ∧
      (∀ inv site, Contradictory σ (st.localInvariant derives inv site)) ∧
      ∀ (j : String) (fork : State σ) (inputs : List (State σ)),
        (∀ i ∈ inputs, Contradictory σ i) → Contradictory σ (join σ j fork inputs)

/-- STATE-3: a write keeps the arrival covered. A write of a place puts at
the place its root's version names what the write leaves, and the state's
new version gives that content there and the old content elsewhere; a write
through a reference does so at the path whose condition holds. -/
def WriteKeepsCovered : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (a a' : ArrivalAt σ) (v : SValuation) (root : String)
    (place : SPath) (w : WriteKind) (ver : String),
    CoversUnder σ st a v →
    (st.has ver = false ∧ ∀ i : Nat, st.has (ver ++ "#" ++ toString i) = false ∧
      st.has (ver ++ "?" ++ toString i) = false) →
    (ActTaken σ st v a a' (.write root place w ver) → Covers σ (st.perform (.write root place w ver)) a') ∧
      (ActTaken σ st v a a' (.through root place w ver) → Covers σ (st.perform (.through root place w ver)) a')

/-- STATE-6 and STATE-2's entry row: the entry state covers every arrival at
a function's entry whose parameters hold values of their types and whose
requirements hold, as the call's derived obligations give them. -/
def EntryCovered : Prop :=
  ∀ (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ),
    StateLaws σ → EntryArrival σ sig a → Covers σ (stateAtEntry σ sig) a

/-- STATE-2: each fact a source row admits holds at every arrival where the
row says it enters: a value's type, a measure's cells, a row's result facts,
a branch's condition on the edge it takes, a selection's arm on its edge, a
reference's formation, a constant's read and a counted binder's edge. Every
act but a write keeps the arrival covered. -/
def SourceFactsHold : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (a a' : ArrivalAt σ) (v : SValuation) (act : Act σ),
    StateLaws σ → CoversUnder σ st a v →
    (∀ root place w ver, act ≠ .write root place w ver) → (∀ r place w ver, act ≠ .through r place w ver) →
    ActTaken σ st v a a' act → Covers σ (st.perform act) a'

/-- STATE-2's local invariant row: a local invariant's relation, once
derived by a sound derivation, holds at its point. -/
def LocalInvariantHolds : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (st : State σ) (inv : LocalInvariant)
    (site : String) (a : ArrivalAt σ),
    DerivationSound σ.toRelSetting (stateDerivation σ derives) → Covers σ st a →
    Covers σ (st.localInvariant derives inv site) a

/-- The forms a state carries hold under a valuation, in the frame of the
state's values: a carried form is no fact, so STATE-1's meaning leaves it
out, but a later join reads it as a fact of each of its inputs [STATE-4]. -/
def CarriedHold (σ : StateSetting) (st : State σ) (v : SValuation) (entry now : Store)
    (history : σ.History) : Prop :=
  ∀ c ∈ st.carried, Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (.rel c.rel)

/-- STATE-4: a join keeps covered an arrival that took one of its inputs and
that the input's state covered, where that state holds the fork's facts and
carried forms and its own carried forms hold: the basis does not leave the
input out, the theory step being sound, each root holds the content of the
version that input passes, and every bound holds. -/
def JoinKeepsCovered : Prop :=
  ∀ (σ : StateSetting) (j : String) (fork : State σ) (inputs : List (State σ)) (i : Nat) (st : State σ)
    (a : ArrivalAt σ),
    StateLaws σ → inputs[i]? = some st → a.took j = some i →
    fork.facts ⊆ st.facts → fork.carried ⊆ st.carried →
    (∃ v, CoversUnder σ st a v ∧ CarriedHold σ st v a.entry a.store a.history) →
    Covers σ (join σ j fork inputs) a

/-- STATE-4: each bound a join records holds, and so does each form it
carries, under a valuation that covers the input taken, which the basis
does not leave out, where that input's state holds the fork's facts and
carried forms and its own carried forms hold: the theory step's supremum of
a bounded form bounds it in every remaining input, and a state form whose
margin is at most 0 is bounded by the fact or carried form it comes from
and the bounds the join records of its places' moves. -/
def JoinBoundsHold : Prop :=
  ∀ (σ : StateSetting) (j : String) (fork : State σ) (inputs : List (State σ)) (i : Nat) (st : State σ)
    (a : ArrivalAt σ) (v : SValuation),
    StateLaws σ → inputs[i]? = some st → a.took j = some i → CoversUnder σ st a v →
    fork.facts ⊆ st.facts → fork.carried ⊆ st.carried → CarriedHold σ st v a.entry a.store a.history →
    basisContradictory σ st = false →
    (∀ fact ∈ (join σ j fork inputs).facts, fact.source = .join →
      Holds σ.toRelSetting
        (frameOf σ (join σ j fork inputs) (evalAll σ v (join σ j fork inputs)) a.entry a.store a.history)
        fact.stated) ∧
      CarriedHold σ (join σ j fork inputs) v a.entry a.store a.history

/-- The arrivals at a loop's header, one per iteration: the arrival on
entering the loop, which the entering state covers, and each arrival from a
next-header input whose state covers it and which differs from an earlier
header arrival only at the places the header lists as written, with the
counted binder at the lower endpoint's value and then at `b + 1`. -/
inductive HeaderArrival (σ : StateSetting) (entering : State σ) (h : HeaderInfo) (nexts : List (State σ)) :
    ArrivalAt σ → Prop
  | base (a : ArrivalAt σ) : Covers σ entering a → BinderHolds σ h entering a false →
      HeaderArrival σ entering h nexts a
  | next (prev a : ArrivalAt σ) (st : State σ) : HeaderArrival σ entering h nexts prev → st ∈ nexts →
      Covers σ st a → UnwrittenKept σ entering h prev a → BinderHolds σ h entering a true →
      HeaderArrival σ entering h nexts a

/-- STATE-5, the skeleton's first instance of a step staying covered: an
arbitrary iteration of a loop. Where its invariants' formation, base batch
and every next-header batch are derived by a sound derivation, the header's
state covers the arrival at the header in every iteration. -/
def HeaderCoversEveryIteration : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (entering : State σ) (h : HeaderInfo)
    (formed : Option Failure) (nexts : List (State σ)) (a : ArrivalAt σ),
    DerivationSound σ.toRelSetting (stateDerivation σ derives) → StateLaws σ →
    headerRejection derives h formed entering nexts = none →
    HeaderArrival σ entering h nexts a → Covers σ (header σ derives entering h) a

/-- The roots of a callee's exit frame are the call's arguments: each
parameter passed by value holds its argument's value before the call, and
each reference parameter the caller's reference. -/
def ReturnArgs (σ : StateSetting) (st : State σ) (info : CallInfo σ) (v : SValuation)
    (params : List (RootEntry σ.toRelSetting)) : Prop :=
  ∀ e ∈ params,
    (∃ x, info.values.lookup e.name = some x ∧ contentIn (evalAll σ v st) (st.canon x) = some e.held) ∨
      ∃ r, info.refs.lookup e.name = some r ∧ contentIn (evalAll σ v st) (st.canon r) = some e.held

/-- CALL-6, the skeleton's second instance of a step staying covered: the
return of a call, a recursive one among them. Where the callee's
postconditions hold at the exit it returned from, which for a callee of the
caller's component is the induction hypothesis on the order in which the
component's calls return, the continuation's state covers the caller's
arrival after the return: the caller's values that the call does not write
are its activation's own, whatever the callee's activation held. -/
def CallContinuationCovered : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (info : CallInfo σ) (a a' : ArrivalAt σ) (v : SValuation)
    (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting),
    StateLaws σ → CoversUnder σ st a v → CallReturned σ st info v a a' → ReturnArgs σ st info v params →
    result.name = info.contract.result →
    PostconditionsAtReturn σ info (returnFrame σ params result a.store a'.store a'.history) →
    Covers σ (callContinuation σ st info) a'

/-- A valuation keeps an activation's entry at an arrival: each parameter's
version at the function's entry has the content the activation's entry
store holds at the parameter's place, its value there or, for a reference
parameter, its reference. -/
def EntryKept (σ : StateSetting) (sig : EntrySig σ) (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Prop :=
  ∀ x ty isRef, (x, ty, isRef) ∈ sig.params →
    ∃ p, a.place x = some p ∧ a.entry.get? p = contentIn (evalAll σ v st) (entryVerName x)

/-- The frame a call's return reads at an exit: its parameters are the
function's, in order, each holding what the activation's entry store holds
at the parameter's place, and its result binder is the contract's, holding
the content of the returned value `r`. -/
def ExitReturnFrame (σ : StateSetting) (sig : EntrySig σ) (st : State σ) (r : String) (a : ArrivalAt σ)
    (v : SValuation) (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting) : Prop :=
  params.map (·.name) = sig.params.map (·.1) ∧
  (∀ e ∈ params, ∃ p, a.place e.name = some p ∧ a.entry.get? p = some e.held) ∧
  result.name = sig.contract.result ∧ contentIn (evalAll σ v st) (st.canon r) = some result.held

/-- CALL-6's postconditions at a return, for a function whose body the
program gives, which `CallContinuationCovered` takes as holding: where a
sound derivation derives each obligation an exit owes [REL-6] in the state
`exitState` gives it (the exit's state with the result binder reading the
returned value `r` and each parameter its value at entry [REL-3], a routed
postcondition's with `r` on its route), the exit's state covers the
arrival at the exit under a valuation that keeps the activation's entry,
each route's variant number is its variant's in the result's type, and the
returned value holds a variant the exit admits, every postcondition holds
in the frame of the return read at that exit, between the activation's
entry store and its store at the exit; a routed one the exit does not
select holds because the returned value does not hold its variant. Carrying
that frame to the caller's stores, which differ only in the callee's own
bindings, is the assembly's. A function whose definition the build supplies
owes nothing at its exits (`owedAtExit`), so its postconditions are the
trusted base's. -/
def ExitDerivedGivesReturn : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (sig : EntrySig σ) (info : CallInfo σ)
    (ex : ExitInfo) (variantOf : Route → Option Nat) (st : State σ) (r : String) (a : ArrivalAt σ)
    (v : SValuation) (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting),
    DerivationSound σ.toRelSetting (stateDerivation σ derives) →
    info.contract = sig.contract →
    (∀ o ∈ owedAtExit sig.contract ex false variantOf, derives (exitState sig st r o) o = true) →
    CoversUnder σ st a v → EntryKept σ sig st a v →
    ExitReturnFrame σ sig st r a v params result →
    (∀ rt n, variantOf rt = some n → ∃ vs, σ.variants result.ty = some vs ∧ indexIn rt.variant vs = some n) →
    (∀ ns, ex.mayHold = some ns → ∃ w n, result.held = .owned w ∧ w.tag? = some n ∧ n ∈ ns) →
    PostconditionsAtReturn σ info (returnFrame σ params result a.entry a.store a.history)

/-- A symbolic code's obligations at its loop headers are derived: the
judgment of each header's invariants rejects nothing. -/
def HeadersAccepted {C P : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] (c : C)
    (derives : State σ → Obligation → Bool) : Prop :=
  ∀ q e eacts h est, SymCode.into c q = .header e eacts h → stateAt c derives e = some est →
    headerRejection derives h (SymCode.formed c q) (est.applyAll eacts)
      ((SymCode.nextInputs c q).filterMap fun (p, acts) => (stateAt c derives p).map (·.applyAll acts)) = none

/-- The skeleton's statement that a step stays covered by the symbolic state:
every arrival a symbolic run reaches is covered by the state its point
holds, for a sound derivation whose header obligations are derived. Its
two instances are `HeaderCoversEveryIteration` and
`CallContinuationCovered`; with `Describes`, every arrival of every
execution is covered, part L8's share of SAFE-2. -/
def StepStaysCovered : Prop :=
  ∀ {C P : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] (c : C) (derives : State σ → Obligation → Bool)
    (p : P) (a : ArrivalAt σ),
    StateLaws σ → DerivationSound σ.toRelSetting (stateDerivation σ derives) → HeadersAccepted σ c derives →
    SymRun σ c derives p a → ∃ st, stateAt c derives p = some st ∧ Covers σ st a

/-- CALL-6's rejection names a route whose postconditions, with the
requirements, the derivation finds contradictory, in a contract whose
requirements alone it does not. -/
def Call6RejectsContradictoryRoute : Prop :=
  ∀ (σ : StateSetting) (derives : State σ → Obligation → Bool) (sig : EntrySig σ) (resultTy : σ.Ty)
    (r : RejectionCall6),
    call6Rejection σ derives sig resultTy = some r →
    Uninhabited derives (stateAtEntry σ sig) = false ∧
      ∃ posts, (r.route, posts) ∈ routesOf sig.contract ∧
        contradictoryIn derives (routeState σ sig resultTy r.route posts) = true

end Kernel
