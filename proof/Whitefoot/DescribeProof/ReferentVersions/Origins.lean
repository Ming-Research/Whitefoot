import Whitefoot.DescribeProof.ReferentVersions.Trace
import Whitefoot.DescribeProof.ReferentVersions.InPlace

/-!
# The two origins of a parameter read (#2199)

A transfer at the caller's point can also begin at the continuation of
an operation evaluated by that row. The full argument list and the
prefix of the remaining acts are separate transfers. Only the former
must be taken in full.
-/

namespace Kernel.ReferentVersions

open DescribeProof DescribeProof.FormalsApart

theorem ActsSupport.prefixOf {σ : StateSetting} {row : List RowEntry} {id : ActId}
    {st : State σ} {a : ArrivalAt σ} {inputs : SValuation → Prop} {pre post : List (Act σ)}
    (all : ActsSupport row id st (pre ++ post) a inputs) : ActsSupport row id st pre a inputs := by
  obtain ⟨sep, α, body, saved, eq, apart, edits⟩ := all
  refine ⟨sep, α, body, saved, eq, apart, ?_⟩
  intro before act after split
  exact edits before act (after ++ post) (by rw [split, List.append_assoc, List.cons_append])

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {id : ActId} {row : List RowEntry} {p : SPt} {st : State (R.setting src)}
  {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}

/-- The origin records which activation supplies the row. -/
def Origin (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (id : ActId) (p : SPt) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) : Prop :=
  (R.stateAt src p = some st ∧ R.Standing src m prior s id p a inputs) ∨
  ∃ f : Frame SourcePt, f.readAct = id ∧ SPt.of f.point = p ∧ EdgeFrom R src m prior s f st a inputs

theorem origin_of_start (start : VersionStart R src m prior p st a inputs) :
    ∃ s id, Origin R src m prior s id p st a inputs := by
  rcases start with ⟨state, s, id, stands⟩ | ⟨s, f, point, edge⟩
  · exact ⟨s, id, .inl ⟨state, stands⟩⟩
  · exact ⟨s, f.readAct, .inr ⟨f, rfl, point, edge⟩⟩

/-- Source evidence for the edits of the current row, and the placement
of parameter bindings at cuts. The latter identifies captured slots
with the array of places saved at entry. -/
structure OriginCases (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (id : ActId) (row : List RowEntry) : Prop where
  trace : TraceCases R src s id row (m :: prior)
  edits : ∀ p st a inputs, Origin R src m prior s id p st a inputs →
    ∀ acts, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
    ActsSupport row id st acts a inputs
  roots : ∀ p st a inputs, Origin R src m prior s id p st a inputs →
    ∀ pre post, (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src) →
    ∀ r d, (st.applyAll pre).formal? r = some d → ParameterRoot (st.applyAll pre) d

theorem OriginCases.start (cases_ : OriginCases R src m prior s id row)
    (know : RunsKnown R src) (accepts : R.Accepts src) (origin : Origin R src m prior s id p st a inputs) :
    st.WellFormed = true ∧ ValuesUnder row st a inputs := by
  rcases origin with ⟨state, stands⟩ | ⟨f, rfl, rfl, edge⟩
  · exact ⟨know.states _ _ state, cases_.trace.standing know ⟨[], rfl⟩ stands st state⟩
  constructor
  · cases edge with
    | point _ _ state _ => exact know.states _ _ state
    | called _ _ _ _ _ _ _ _ _ _ _ into state =>
      exact (call_continues know accepts into state).2.2.2.1
  intro w given cover
  refine at_origin (P := ValueAt (R.setting src) row) know accepts ?_ ?_ edge given cover
  · intro S held state stands
    exact cases_.trace.standing know ⟨[], rfl⟩ stands S state
  · intro S held state stands acts listed b out taken
    have support := cases_.edits _ _ _ _ (.inl ⟨state, stands⟩) acts listed
    exact support.apply know.laws (know.states _ _ state)
      (transfers_formed R src accepts know.reads _ _ _ listed) taken
      (cases_.trace.standing know ⟨[], rfl⟩ stands S state)

/-- Recover the invariant at any covered prefix, including one before
a holder read. Identifying the capture with a place in the entry store
is only needed later when a consumer requests a direct walk. -/
theorem OriginCases.values (cases_ : OriginCases R src m prior s id row)
    (know : RunsKnown R src) (accepts : R.Accepts src) (origin : Origin R src m prior s id p st a inputs)
    {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    {b out} (taken : ActsTaken (R.setting src) st pre a b inputs out) :
    ValuesUnder row (st.applyAll pre) b out := by
  obtain ⟨well, initial⟩ := cases_.start know accepts origin
  have formed := transfers_formed R src accepts know.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have support := cases_.edits _ _ _ _ origin _ listed
  exact support.prefixOf.apply know.laws well formed.1 taken initial

theorem versions_from_origins (know : RunsKnown R src) (accepts : R.Accepts src)
    (localCases : ∀ s id p st a inputs, Origin R src m prior s id p st a inputs →
      ∃ row, OriginCases R src m prior s id row)
    (env : Env) (start : EntryStart) : ReferentVersionsHeld R src env start m prior := by
  rintro p st a inputs from_ _ pre post listed rfl b out taken v given cover
  obtain ⟨s, id, origin⟩ := origin_of_start from_
  obtain ⟨row, cases_⟩ := localCases _ _ _ _ _ _ origin
  have values := cases_.values know accepts origin listed taken v given cover
  exact values_at_cut values know.laws cover (cases_.roots _ _ _ _ origin pre post listed) post

end Kernel.ReferentVersions
