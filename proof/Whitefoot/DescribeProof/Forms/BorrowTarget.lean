module

public import Whitefoot.DescribeProof.RootTypes.Evaluated

/-!
# Assignment of a direct borrow (#2182)

The target is evaluated after the value. A subscript there could stop
before any write is recorded. The accepted edge requires a reference
to be stored in a whole binding, so this target has no such step.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof.RootTypes

variable {σ : StateSetting}

private theorem kept_write {st : State σ} {made : List String} {act : Act σ}
    {before after : List (Act σ)} (kept : st.temporariesKept made (before ++ act :: after) = true) :
    (st.applyAll before).bindsWhole act = true := by
  induction before generalizing st made with
  | nil =>
    simp only [List.nil_append, State.temporariesKept, Bool.and_eq_true] at kept
    exact kept.1.2.1
  | cons x xs ih =>
    rw [List.cons_append, State.temporariesKept, Bool.and_eq_true] at kept
    exact ih kept.2

private theorem bare_target {rd : ActReads σ} {tag : String} {fuel : Nat} {p : Tree}
    {as : List (Act σ)} {q : PlaceAt} (found : placeActs rd tag fuel p = some (as, q))
    (direct : q.through = none) (whole : q.path = []) (own : ∀ r, q.root = some r → constantOfRoot r = none) (prm : RowParams) (src : Source) (act : ActId) :
    ∃ name, ∀ k : KeyedPlace → Row SourcePt,
      withPlace prm src act rd.names fuel p k =
        if fuel = 1 then .outside "a place nested deeper than its tokens" else k { place := Place.binding act name } := by
  cases fuel with
  | zero => simp [placeActs] at found
  | succ fuel =>
    unfold placeActs at found
    split at found
    · next x steps hk =>
      obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp found
      dsimp only at h
      split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        cases direct
      · cases steps with
        | nil =>
          cases h
          have hr := ActReads.base_own hr (own r rfl)
          refine ⟨r, fun k => ?_⟩
          cases fuel <;> simp [withPlace, hk, hr, withSteps]
        | cons s ss =>
          dsimp only at h
          split at h
          · obtain ⟨⟨_, _⟩, _, h⟩ := Option.map_eq_some_iff.mp h
            cases h
            cases direct
          · obtain ⟨⟨bs, path⟩, hit, h⟩ := Option.map_eq_some_iff.mp h
            cases h
            change path = [] at whole
            subst path
            exact False.elim (steps_as _ _ _ _ _ hit)
    · cases found

theorem borrow_target {rd : ActReads σ} {tag v : String} {fuel : Nat} {p : Tree}
    {acts ws after : List (Act σ)} {st : State σ} {ty t : σ.Ty}
    (laws : StateLaws σ) (wf : st.WellFormed = true)
    (writes : targetActs rd fuel tag v p = some ws) (formed : st.actsFormed (acts ++ ws) = true)
    (kept : st.temporariesKept [] (acts ++ ws ++ after) = true)
    (typed : valueTy (st.applyAll acts) v = some ty) (refers : σ.referent ty = some t)
    (prm : RowParams) (src : Source) (act : ActId) :
    ∃ name, ∀ k : KeyedPlace → Row SourcePt,
      withPlace prm src act rd.names fuel p k =
        if fuel = 1 then .outside "a place nested deeper than its tokens" else k { place := Place.binding act name } := by
  unfold targetActs at writes
  obtain ⟨⟨as, q⟩, found, h⟩ := Option.bind_eq_some_iff.mp writes
  dsimp only at h
  obtain ⟨a, write, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [← List.append_assoc acts as, List.append_assoc (acts ++ as), List.singleton_append] at kept
  have whole := kept_write kept
  obtain ⟨one, two⟩ := formed_append formed
  have good := StateProof.Extend.wellFormed_iff.mp (acts_wellFormed laws wf one)
  have value := (keeps_acts laws good (formed_append two).1).value typed
  unfold valueTy at value
  rw [applyAll_append] at whole
  cases direct : q.through with
  | some r =>
    simp only [PlaceAt.writing, direct, Option.some.injEq] at write
    subst a
    simp [State.bindsWhole, value, refers] at whole
  | none =>
    simp only [PlaceAt.writing, direct] at write
    obtain ⟨r, root, rfl⟩ := Option.map_eq_some_iff.mp write
    have writable := (formed_append two).2
    simp only [State.actsFormed, Act.formedIn, Bool.and_eq_true] at writable
    refine bare_target found direct ?_ (fun r' at_ => ?_) prm src act
    rotate_left
    · cases root.symm.trans at_
      exact State.writtenKept_plain writable.1.1.2.2
    cases path : q.path with
    | nil => rfl
    | cons s ss => simp [State.bindsWhole, value, refers, path] at whole

end Kernel.FormsProof
