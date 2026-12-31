module

public import Whitefoot.StateProof.HeaderMeasures

/-! # Plain measures along the actual list of acts, before a join or closure -/

@[expose] public section


namespace Kernel.StateProof
open Extend Growing

variable {σ : StateSetting} {s : State σ} {a b : ArrivalAt σ}
  {prior out : SValuation → Prop} {v w : SValuation} {acts : List (Act σ)}

/-- Classify only newly demanded names. In particular, this premise has
no coverage hypothesis for the performed state. -/
def ActDemands (act : Act σ) : Prop :=
  ∀ (st : State σ) (u z : SValuation) (start finish : ArrivalAt σ),
    st.WellFormed = true → act.formedIn st = true →
    CoversUnder σ st start u → ActTaken σ st u start finish act → ActOutput st act u z →
    ∀ p, PlainlyRead (st.perform act) p → PlainlyRead st p ∨ TypedName (st.perform act) z p.1

theorem NoDemand.act {act : Act σ} (no : ∀ st : State σ, NoDemand st (st.perform act)) :
    ActDemands act :=
  fun st _ _ _ _ _ _ _ _ _ p hp => .inl (no st p hp)

theorem ActInputs.measures (trace : ActInputs σ s acts a b v w)
    (laws : StateLaws σ) (wf : s.WellFormed = true) (formed : s.actsFormed acts = true)
    (cov : CoversUnder σ s a v) (typed : MeasuresTyped σ s v)
    (source : ∀ act ∈ acts, ActDemands act) : MeasuresTyped σ (s.applyAll acts) w := by
  induction trace with
  | nil => exact typed
  | @cons st act rest start middle finish u z last batch fresh taken output after _ ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨sub,next⟩ := Identities.perform_ok laws wf formed.1
    have kept : KeepsInputs st u z := by
      intro n hn
      have same := output.1 n hn
      rw [evalAll_supply u st batch fresh] at same
      exact same
    refine ih next formed.2 after ?_ (fun x hx => source x (List.mem_cons_of_mem _ hx))
    intro p hp
    rcases source act List.mem_cons_self st _ z start middle wf formed.1
      (coversUnder_supply batch fresh cov) taken output p hp with old | new
    · exact typed.inherited (wellFormed_iff.mp wf) (wellFormed_iff.mp next) sub kept old
    · exact new

theorem acts_measures (laws : StateLaws σ) (taken : ActsTaken σ s acts a b prior out)
    (wf : s.WellFormed = true) (formed : s.actsFormed acts = true)
    (input : prior v) (cov : CoversUnder σ s a v) (typed : MeasuresTyped σ s v)
    (source : ∀ act ∈ acts, ActDemands act) :
    ∃ w, out w ∧ KeepsInputs s v w ∧
      ((s.applyAll acts).WellFormed = true ∧ CoversUnder σ (s.applyAll acts) b w) ∧
      MeasuresTyped σ (s.applyAll acts) w ∧ ActInputs σ s acts a b v w := by
  obtain ⟨w,done,kept,after,trace⟩ := acts_inputs laws taken wf formed input cov
  exact ⟨w,done,kept,after,trace.measures laws wf formed cov typed source,trace⟩

namespace NoDemand

theorem write (st : State σ) (root : String) (path : SPath) (edit : WriteKind) (ver : String) :
    NoDemand st (st.write root path edit ver) := by
  unfold State.write
  repeat' split
  all_goals first | exact refl _ | exact same (addNode_facts st ver _ _)

theorem through (st : State σ) (ref : String) (targets : List RefTarget) (path : SPath)
    (edit : WriteKind) (ver : String) (region : State.ThroughSource) :
    NoDemand st (st.writeThrough ref targets path edit ver region) := by
  unfold State.writeThrough
  refine foldl_inv (NoDemand st) _ ?_ _ (refl _)
  rintro t ⟨target,i⟩ _ old
  dsimp only
  split
  · split
    · exact old.trans (same ((addNode_facts _ _ _ _).trans (addNode_facts t _ _ _)))
    · exact old
  · exact old

theorem addSame (st : State σ) (x : String) (sv : SVal) (ty : σ.Ty) :
    NoDemand st (st.addSame x sv ty) := by
  unfold State.addSame
  split
  · exact alias _ _ _ _
  · exact value _ _ _ _

theorem place (st : State σ) (x root : String) (path : SPath) :
    NoDemand st (st.readPlace x root path) := by
  unfold State.readPlace
  split
  · exact readInto _ _ _ _
  · split
    · exact value _ _ _ _
    · exact refl _

theorem readThrough (st : State σ) (x ref : String) (path : SPath) :
    NoDemand st (st.readThrough x ref path) := by
  unfold State.readThrough
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first | exact refl _ | exact readVer _ _ _ _ | exact alias _ _ _ _ | exact value _ _ _ _

theorem measured (st : State σ) (x root : String) (path : SPath) (m : String) :
    NoDemand st (st.readMeasured x root path m) := by
  unfold State.readMeasured
  split
  · exact place _ _ _ _
  · split
    · exact refl _
    · split
      · exact refl _
      · dsimp only
        split
        · exact same (alias_facts _ _ _)
        · exact same (addNode_facts _ _ _ _)

theorem measuredThrough (st : State σ) (x ref : String) (path : SPath) (m : String) :
    NoDemand st (st.readMeasuredThrough x ref path m) := by
  unfold State.readMeasuredThrough
  split
  · exact readThrough _ _ _ _
  · split
    · exact refl _
    · split
      · exact same (alias_facts _ _ _)
      · exact same (addNode_facts _ _ _ _)

theorem constant (st : State σ) (x c : String) : NoDemand st (st.constRead x c) := by
  have root : NoDemand st (st.constRoot c) := by
    unfold State.constRoot
    dsimp only
    split
    · exact same (addNode_facts _ _ _ _)
    · exact refl _
  have old := root.trans (readInto _ x (State.constRootName c) [])
  unfold State.constRead
  dsimp only
  split
  · exact (old.trans (fact _ _ _ _ _ rfl)).trans (fact _ _ _ _ _ rfl)
  · exact old

theorem binderEdge (st : State σ) (x hi : String) (inside : Bool) (site : String) :
    NoDemand st (st.binderEdge x hi inside site) := by
  have old := endpoints st [x,hi]
  unfold State.binderEdge
  generalize st.valuesFor [x,hi] (fun _ => none) (some []) = pair at old ⊢
  obtain ⟨t,m⟩ := pair
  dsimp only at old ⊢
  split
  · refine old.trans (fact _ _ _ _ _ ?_)
    unfold State.termOf
    repeat' split
    all_goals rfl
  · exact old

end NoDemand

theorem write_measures {root ver : String} {path : SPath} {edit : WriteKind}
    (laws : StateLaws σ) (taken : ActsTaken σ s [.write root path edit ver] a b prior out)
    (wf : s.WellFormed = true) (formed : s.actsFormed [.write root path edit ver] = true)
    (input : prior v) (cov : CoversUnder σ s a v) (typed : MeasuresTyped σ s v) :
    ∃ w, out w ∧ KeepsInputs s v w ∧
      ((s.perform (.write root path edit ver)).WellFormed = true ∧
        CoversUnder σ (s.perform (.write root path edit ver)) b w) ∧
      MeasuresTyped σ (s.perform (.write root path edit ver)) w ∧
      ActInputs σ s [.write root path edit ver] a b v w := by
  refine acts_measures laws taken wf formed input cov typed ?_
  intro act ha
  obtain rfl := List.mem_singleton.mp ha
  exact NoDemand.act fun st => NoDemand.write st _ _ _ _

end Kernel.StateProof
