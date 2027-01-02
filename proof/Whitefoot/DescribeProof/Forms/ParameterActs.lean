module

public import Whitefoot.DescribeProof.Forms.ParameterRoots
public import Whitefoot.DescribeProof.KnownReferents.Holds
public import Whitefoot.StateProof.Edges

/-!
# Observation inputs along a source walk (part L8, #2123)

An assignment can replace a parameter's current version. Only a leave
can remove the root. At that act the source walk excludes every input
of every formal observation, and Good identifies these with the state's.
-/

@[expose] public section


namespace Kernel.FormsProof.ParameterRoots

open StateProof StateProof.Extend DescribeProof DescribeProof.KnownReferents

variable {σ : StateSetting} {st : State σ} {F : DescribeProof.KnownReferents.Fixes}

private theorem set_present {r : String} (s : State σ) (root ver : String)
    (h : (s.rootVer r).isSome = true) : ((s.setRoot root ver).rootVer r).isSome = true := by
  by_cases eq : r = root
  · rw [eq, setRoot_rootVer_self]; rfl
  · rw [setRoot_rootVer_ne _ _ eq]; exact h

private theorem declared {r : String} (s : State σ) (x root v ver : String)
    (h : (s.rootVer r).isSome = true) : ((s.declare x root v ver).rootVer r).isSome = true := by
  unfold State.declare
  dsimp only
  split
  · rename_i ty _
    exact set_present (r := r) (s.addNode ver (.ver (.value (s.canon v))) ty) root ver
      (by rw [addNode_rootVer]; exact h)
  · exact h

private theorem present_after (laws : StateLaws σ) (well : WF st) {a : Act σ}
    (calm : Calm F a) (formed : a.formedIn st = true) (plain : Formed.lets a = false)
    (r : String) (h : (st.rootVer r).isSome = true) : ((st.perform a).rootVer r).isSome = true := by
  cases q : a.quiet with
  | true => rw [(perform_quiet laws well a formed q).1.rootVer]; exact h
  | false =>
    cases a with
    | constant name k => exact absurd calm id
    | leave root => cases plain
    | declare x root v ver => exact declared st x root v ver h
    | write root place wk ver =>
      change ((st.write root (place.canonical st.canon) (st.canonWrite wk) ver).rootVer r).isSome = true
      unfold State.write
      split
      · split
        · apply set_present
          rw [addNode_rootVer]; exact h
        · exact h
      · exact h
    | through ref place wk ver =>
      change ((st.writeThrough ref (st.targetsOf st.nodes.length ref) (place.canonical st.canon)
        (st.canonWrite wk) ver { locs := st.locationsOf }).rootVer r).isSome = true
      rw [writeThrough_eq]
      refine fold_keeps (P := fun s : State σ => (s.rootVer r).isSome = true) _ _ h fun s hs a _ => ?_
      obtain ⟨t, i⟩ := a
      unfold throughStep
      dsimp only
      split
      · split
        · apply set_present
          rw [addNode_rootVer, addNode_rootVer]; exact hs
        · exact hs
      · exact hs
    | atomic root ver ty site =>
      have shape := StateProof.atomic_shape well.wellFormed formed
      rw [HeaderSummary.rootVer_of_roots (st := st.setRoot root ver) shape.roots r]
      exact set_present st root ver h
    | _ => simp [Act.quiet] at q

/-- The parameter names used by a formal descriptor stay in scope. -/
def ParamsStay (F : DescribeProof.KnownReferents.Fixes) : Prop :=
  ∀ e ∈ F.known, ∀ x ∈ e.2.params, F.stays x

private theorem calm_step (laws : StateLaws σ) (sound : F.Sound) (stay : ParamsStay F) (well : WF st)
    (good : DescribeProof.KnownReferents.Good F st)
    (inputs : ParameterRoots st) {a : Act σ} (calm : Calm F a) (formed : a.formedIn st = true) :
    ParameterRoots (st.perform a) := by
  cases plain : Formed.lets a with
  | false =>
    exact inputs.kept well (RootTypes.perform_wf laws well formed) (RootTypes.keeps_act laws well formed).nodes
      ((calm_good laws sound well good calm formed).known.trans good.known.symm)
      (present_after laws well calm formed plain)
  | true =>
    obtain ⟨root, rfl⟩ : ∃ root, a = .leave root := by
      cases a <;> simp [Formed.lets] at plain ⊢
    obtain ⟨_, _, off, localRoot⟩ : ¬ F.passed root ∧ (∀ e ∈ F.known, e.1 ≠ root) ∧
        (∀ e ∈ F.known, e.2.parameter ≠ root) ∧ ¬ F.stays root := calm
    apply inputs.leave well
    intro e mem
    have source : e ∈ F.known := by rw [← good.known]; exact mem
    intro named
    rcases List.mem_cons.mp named with eq | param
    · exact off e source eq.symm
    · exact localRoot (stay e source root param)

theorem walk (laws : StateLaws σ) (sound : F.Sound) (stay : ParamsStay F) {acts : List (Act σ)}
    (walks : DescribeProof.KnownReferents.Walks F acts) :
    ∀ {s : State σ}, WF s → DescribeProof.KnownReferents.Good F s → ParameterRoots s →
      s.actsFormed acts = true → ParameterRoots (s.applyAll acts) := by
  intro s w g inputs hf
  refine DescribeProof.KnownReferents.Walks.keeps laws sound (P := ParameterRoots)
    (fun s a w g inputs c ha => calm_step laws sound stay w g inputs c ha) ?_ walks w g inputs hf
  intro s x root v ver w _ inputs hd
  refine inputs.kept w (RootTypes.perform_wf laws w hd) (RootTypes.keeps_act laws w hd).nodes
    (declare_state hd).choose_spec.2.2.2.2.2.1 ?_
  exact fun _ h => declared s x root v ver h

end Kernel.FormsProof.ParameterRoots
