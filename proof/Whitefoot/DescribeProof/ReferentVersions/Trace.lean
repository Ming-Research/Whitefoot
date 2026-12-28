import Whitefoot.DescribeProof.ReferencesSelect.JoinNames
import Whitefoot.DescribeProof.ReferentVersions.HeaderEdges

/-!
# Following the symbolic run of one activation (#2199)

Use the trace refinement of the run to retain the source of entry
arguments and the actual call that supplied each return. The extra
steps of the execution do not change the symbolic state.
-/

namespace Kernel.ReferentVersions

open StateProof FormsProof DescribeProof DescribeProof.FormalsApart

variable {R : Reader} {src : SourceProgram} {s : StrandId} {id : ActId} {row : List RowEntry}

private theorem decompose {σ : StateSetting} {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    {p q : SPt} {a b : ArrivalAt σ} {prior after : SValuation → Prop}
    (step : SymStep c derives p a prior q b after) :
    ∃ st acts mid out, stateAt c derives p = some st ∧ ActsTaken σ st acts a mid prior out ∧
      Arriving c derives p acts st mid out q b after := by
  cases step with
  | step _ _ _ _ _ _ _ _ into state taken => exact ⟨_, _, _, _, state, taken, .step into⟩
  | join _ j fork inputs i _ _ _ _ _ _ _ into input state taken =>
    exact ⟨_, _, _, _, state, taken, .join j fork inputs i into input⟩
  | headerEnter _ _ _ h _ _ _ _ _ into state taken =>
    exact ⟨_, _, _, _, state, taken, .headerEnter h into⟩
  | headerNext _ _ e _ eacts h _ est _ _ _ _ into next entering state taken =>
    exact ⟨_, _, _, _, state, taken, .headerNext e eacts h est into next entering⟩
  | invariant _ _ _ inv site _ _ _ _ _ into state taken =>
    exact ⟨_, _, _, _, state, taken, .invariant inv site into⟩

/-- Placement and source evidence at the start of a list of acts.
The ownership row belongs to this activation, including on return. -/
def ActsSupport {σ : StateSetting} (row : List RowEntry) (id : ActId)
    (st : State σ) (acts : List (Act σ)) (a : ArrivalAt σ) (prior : SValuation → Prop) : Prop :=
  Separate st a ∧ ∃ (α : Type) (body : Body α) (saved : Store), body.row = row ∧
    ParameterWritesApart saved body id ∧ EditsAt st acts a prior saved body id

theorem ActsSupport.apply {σ : StateSetting} {st : State σ} {acts : List (Act σ)}
    {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (support : ActsSupport row id st acts a prior) (laws : StateLaws σ)
    (well : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (taken : ActsTaken σ st acts a b prior out) (start : ValuesUnder row st a prior) :
    ValuesUnder row (st.applyAll acts) b out := by
  obtain ⟨sep, _, body, saved, rfl, apart, edits⟩ := support
  exact values_acts laws sep apart taken well formed start edits

/-- The local cases of the induction, at the points of the one function `fn`
the activation runs. The header takes the values after the incoming acts. A
return only needs the values before reading measures. -/
structure TraceCases (R : Reader) (src : SourceProgram) (s : StrandId) (id : ActId) (fn : String)
    (row : List RowEntry) (history : List (Machine SourcePt)) : Prop where
  params : ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn →
    ∀ st, R.stateAt src p = some st → ∀ r d, st.formal? r = some d → ParameterRoot st d
  acts : ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn →
    ∀ st, R.stateAt src p = some st → ValuesUnder row st a prior → ∀ acts mid out, ActsTaken (R.setting src) st acts a mid prior out →
    ∀ q b after, Arriving (R.symbolic src) (R.derives src) p acts st mid out q b after →
    st.actsFormed acts = true ∧ ActsSupport row id st acts a prior
  header : ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn →
    ∀ st, R.stateAt src p = some st → ∀ acts mid out, ActsTaken (R.setting src) st acts a mid prior out →
    ValuesUnder row (st.applyAll acts) mid out →
    ∀ q e eacts h est, SymCode.into (R.symbolic src) q = .header e eacts h →
    R.stateAt src e = some est → ((e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) →
    HeaderSupport row (est.applyAll eacts) (st.applyAll acts) h
      (nextStates (R.symbolic src) (R.derives src) q) mid out
  returned : ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn → ∀ q a1 args a2,
    R.CallEnded src s id ms p q a a1 args a2 →
    ∀ pre post info st, SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some st → ValuesUnder row st a prior →
    ActsTaken (R.setting src) st pre a a1 prior args →
    ∀ params result, (∀ v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      CallReturned (R.setting src) (st.applyAll pre) info v a1 a2 params result ∧
      ReturnArgs (R.setting src) (st.applyAll pre) info v params) →
    ResultEntry (R.setting src) info result →
    PostconditionsAtReturn (R.setting src) info (returnFrame (R.setting src) params result a1.store a2.store a2.history) →
    InvariantsAtReturn (R.setting src) info (returnFrame (R.setting src) params result a1.store a2.store a2.history) →
    ∀ b after, ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll pre) info) post a2 b
      (FromCall (st.applyAll pre) info a1 a2 result.held args) after → (∃ v, after v) →
    ActsSupport row id st pre a prior ∧
    (ValuesUnder row (st.applyAll pre) a1 args →
      ValuesUnder row (callContinuation (R.setting src) (st.applyAll pre) info) a2
        (FromCall (st.applyAll pre) info a1 a2 result.held args)) ∧
    ActsSupport row id (callContinuation (R.setting src) (st.applyAll pre) info) post a2
      (FromCall (st.applyAll pre) info a1 a2 result.held args)

variable {fn : String} {ms history : List (Machine SourcePt)} {p : SPt} {a b : ArrivalAt (R.setting src)}
  {prior : SValuation → Prop}

theorem TraceCases.settled (cases_ : TraceCases R src s id fn row history) (know : RunsKnown R src)
    (sub : ms <:+ history) (earlier : R.Traced src s id ms p a prior) (name : p.fn = fn)
    (before : ValuesAt row (R.symbolic src) (R.derives src) p a prior)
    (settle : Settles (R.symbolic src) (R.derives src) p prior a b) (took : b.took = a.took) :
    ValuesAt row (R.symbolic src) (R.derives src) p b prior := by
  intro st state v given cover
  obtain ⟨T, u, found, hu, first⟩ := know.covered _ _ _ (traced_run earlier)
  have eq := Option.some.inj (found.symm.trans state)
  subst T
  exact values_settled know.laws (know.states _ _ state) state (cases_.params _ _ _ _ sub earlier name st state)
    settle took ⟨u, hu, first⟩ (before st state) given cover

theorem TraceCases.traced (cases_ : TraceCases R src s id fn row history) (know : RunsKnown R src)
    (trace : R.Traced src s id ms p a prior) :
    ms <:+ history → p.fn = fn → ValuesAt row (R.symbolic src) (R.derives src) p a prior := by
  induction trace with
  | entry ms p sig a into arrival _ _ =>
    intro _ _ st state v _ cover
    have made := state_made know.formed.1 state
    rw [into] at made
    simp only [transfer, transferRule, Option.map_some, Option.some.injEq] at made
    subst st
    exact values_entry know.laws arrival (entry_state know.laws arrival.1) cover
  | along ms p q a b prior after earlier step _ ih =>
    intro sub name
    have name := (ReferencesSelect.step_fn know.reads step).trans name
    obtain ⟨st, acts, mid, out, state, taken, goes⟩ := decompose step
    obtain ⟨formed, support⟩ :=
      cases_.acts _ _ _ _ sub earlier name st state (ih sub name st state) acts mid out taken q b after goes
    have acted := support.apply know.laws (know.states _ _ state) formed taken (ih sub name st state)
    intro T dest
    refine values_step know.laws know.formed know.states state goes acted ?_ T dest
    intro e eacts h est into enter edge
    exact header_at_transfer know.laws know.formed know.states dest into state enter edge acted
      (cases_.header _ _ _ _ sub earlier name st state acts mid out taken acted q e eacts h est into enter edge)
  | returned ms p q a b prior after a1 args a2 earlier back ended ih =>
    intro sub name T state w given cover
    have name := (ReferencesSelect.return_fn know.reads back).trans name
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.mp (state_made know.formed.1 state)
    obtain ⟨_, _, formed⟩ := FormsProof.formed_nexts know.formed state
    subst eq
    cases back with
    | mk _ _ pre post info st _ _ _ _ _ _ _ params result into at_ taken ret entry posts invs rest =>
      rw [into] at made formed
      simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
      simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
      subst made
      have grown := acts_wellFormed know.laws (know.states _ _ at_) formed.1.1
      have called := ((transfersExtend _ (R.derives src) know.laws).2.2.2.2.1 _ info grown formed.1.2).2
      have wf := acts_wellFormed know.laws called formed.2
      obtain ⟨before, call, continuation⟩ := cases_.returned _ _ _ _ sub earlier name _ _ _ _ ended pre post info st
        into at_ (ih sub name st at_) taken params result ret entry posts invs _ _ rest ⟨w, given⟩
      have argsHeld := before.apply know.laws (know.states _ _ at_) formed.1.1 taken (ih sub name st at_)
      have values := continuation.apply know.laws called formed.2 rest (call argsHeld)
      exact (values w given (covers_down know.laws wf cover)).measures know.laws wf
  | later _ _ _ _ _ _ ih => exact fun sub => ih ((List.suffix_cons _ _).trans sub)
  | settles _ _ _ _ _ earlier _ _ settle _ took ih =>
    exact fun sub name => cases_.settled know sub earlier name (ih sub name) settle took

theorem TraceCases.standing (cases_ : TraceCases R src s id fn row history) (know : RunsKnown R src)
    {m : Machine SourcePt} (sub : m :: ms <:+ history) (standing : R.Standing src m ms s id p a prior)
    (name : p.fn = fn) :
    ValuesAt row (R.symbolic src) (R.derives src) p a prior := by
  obtain ⟨_, trace, rfl | ⟨_, _, _, _, took, settle, _⟩⟩ := standing
  · exact cases_.traced know trace sub name
  · exact cases_.settled know sub trace name (cases_.traced know trace sub name) settle took

end Kernel.ReferentVersions
