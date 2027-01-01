module

public import Whitefoot.DescribeProof.ArgumentExtent
public import Whitefoot.DescribeProof.Expressions.RunNames

/-! # A descriptor's offsets are already named before its extent -/

@[expose] public section

namespace Kernel.DescribeProof.ArgumentReplay

open StateProof StateProof.Growing FormsProof

variable {σ : StateSetting} {st : State σ} {acts : List (Act σ)} {rd : ActReads σ}
  {name root i : String} {fuel : Nat} {p : Tree} {q : PlaceAt} {path base : SPath}

/-- An alias may itself have no node. Its canonical name does. -/
private theorem made_has (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (made : ActsMake acts i) :
    (st.applyAll acts).has ((st.applyAll acts).canon i) = true := by
  induction acts generalizing st with
  | nil =>
    obtain ⟨_, mem, _⟩ := made
    cases mem
  | cons act rest ih =>
    obtain ⟨first, later⟩ := RootTypes.formed_cons formed
    have well := (Identities.perform_ok laws wf first).2
    obtain ⟨one, mem, main⟩ := made
    rcases List.mem_cons.mp mem with same | tail
    · subst one
      obtain ⟨ty, typed⟩ := main_typed laws wf main first
      have kept := keepsNames_acts laws rest well later
      change ((st.perform act).applyAll rest).has (((st.perform act).applyAll rest).canon i) = true
      rw [kept.canon (RootTypes.known_of_ty typed)]
      exact kept.has _ (has_of_tyOf typed)
    · exact ih well later ⟨one, tail, main⟩

private theorem storage_made (wild : WildPlaces rd)
    (found : placeActs rd name fuel p = some (acts, q)) (storage : q.storageRoot = some (root, path)) :
    ∀ j ∈ path.subscripts, ActsMake acts j := by
  have made := (place_made found).1
  unfold PlaceAt.storageRoot at storage
  split at storage
  · cases storage
    exact made
  · obtain ⟨rp, ref, rest⟩ := Option.bind_eq_some_iff.mp storage
    obtain ⟨_, ok, result⟩ := Option.bind_eq_some_iff.mp rest
    have valid := of_guard_some ok
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at valid
    cases result
    intro j mem
    rw [Extend.subscripts_append] at mem
    rcases List.mem_append.mp mem with inherited | own
    · cases fuel with
      | zero => unfold placeActs at found; cases found
      | succ fuel =>
        obtain ⟨_, r, _, _, _, direct | binding | run⟩ := place_cases found
        · obtain ⟨_, _, _, _, none⟩ := direct
          rw [none] at ref
          cases ref
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, atRef⟩ := binding
          rw [atRef] at ref
          have star := wild r rp ref j inherited
          obtain ⟨s, hs, is⟩ := List.mem_filterMap.mp inherited
          have step : s = .index "*" := by
            cases s with
            | index k => exact congrArg SStep.index ((Option.some.inj is).trans star)
            | _ => cases is
          rw [step] at hs
          have clear := valid.2
          rw [List.contains_iff_mem.mpr hs] at clear
          cases clear
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, atRef⟩ := run
          rw [atRef] at ref
          obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp ref
          cases valid.1
    · exact made j own

private theorem last_index {j : String} (last : path.getLast? = some (.index j)) :
    j ∈ path.subscripts := by
  obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
  exact List.mem_filterMap.mpr ⟨.index j, List.mem_append_right _ List.mem_cons_self, rfl⟩

private theorem selector_positions {sel : RunSelector} (target : sel.target path = some (base, i)) :
    base ⊆ path ∧ ∀ j ∈ (sel.capture i).operands, j ∈ path.subscripts := by
  cases sel <;> unfold RunSelector.target at target
  · obtain ⟨s, last, step⟩ := Option.bind_eq_some_iff.mp target
    cases s with
    | field | payload => cases step
    | index =>
      cases step
      refine ⟨List.dropLast_subset _, ?_⟩
      simpa [RunSelector.capture, Capture.operands, Capture.positions, Capture.parent?] using last_index last
  · obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp target
    cases step
    exact ⟨List.dropLast_subset _, by simp [RunSelector.capture, Capture.operands, Capture.positions, Capture.parent?]⟩
  · obtain ⟨s, last, step⟩ := Option.bind_eq_some_iff.mp target
    cases s with
    | field | payload => cases step
    | index =>
      obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp step
      cases result
      refine ⟨List.Subset.trans (List.dropLast_subset _) (List.dropLast_subset _), ?_⟩
      simpa [RunSelector.capture, Capture.operands, Capture.positions, Capture.parent?] using last_index last

theorem descriptor_offsets {sel : RunSelector} {x : String}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (wild : WildPlaces rd) (found : placeActs rd name fuel p = some (acts, q))
    (storage : q.storageRoot = some (root, path)) (target : sel.target path = some (base, i))
    (fresh : (st.applyAll acts).fresh x = true) :
    let T := withExtent (st.applyAll acts) x
    x ∉ (base.canonical T.canon).subscripts ∧ x ∉ ((sel.capture i).canonical T.canon).operands := by
  obtain ⟨sub, positions⟩ := selector_positions target
  have earlier : ∀ j ∈ path.subscripts, (withExtent (st.applyAll acts) x).canon j ≠ x := by
    intro j mem eq
    have has := made_has laws wf formed (storage_made wild found storage j mem)
    change ((st.applyAll acts).addValue x .own (σ.int 64 false)).canon j = x at eq
    rw [addValue_canon] at eq
    rw [eq, (fresh_parts fresh).1] at has
    cases has
  dsimp only
  constructor
  · intro mem
    rw [ValueActs.subscripts_canonical] at mem
    obtain ⟨j, hj, same⟩ := List.mem_map.mp mem
    obtain ⟨s, hs, hit⟩ := List.mem_filterMap.mp hj
    exact earlier j (List.mem_filterMap.mpr ⟨s, sub hs, hit⟩) same
  · intro mem
    cases sel with
    | all => cases mem
    | page | segment =>
      exact earlier i (positions i List.mem_cons_self) (List.mem_singleton.mp mem).symm

/-- Replay the place and both descriptor acts together. In particular,
the extent is not an independent input to the argument comparison. -/
theorem descriptor_block {sel : RunSelector} {ty : σ.Ty}
    (counts : CountType σ) (wild : WildPlaces rd)
    (found : placeActs rd name fuel p = some (acts, q))
    (storage : q.storageRoot = some (root, path)) (target : sel.target path = some (base, i))
    (before : Replayable acts) :
    Replayable (acts ++ descriptorActs name root base ty sel i) := by
  intro st a a' b b' v w u z laws wf formed eq cv cw left right
  obtain ⟨first, last⟩ := RootTypes.formed_append formed
  obtain ⟨_, _, l, cl, l'⟩ := cut left cv
  obtain ⟨_, _, r, cr, r'⟩ := cut right cw
  have fresh : (st.applyAll acts).fresh (name ++ " extent") = true := (RootTypes.formed_cons last).1
  obtain ⟨baseOk, argsOk⟩ := descriptor_offsets laws wf first wild found storage target fresh
  rw [State.applyAll_append]
  exact replay_extent (name := name) (len := name ++ " length") (root := root)
    (path := base) (ty := ty) (sel := sel.capture i) (x := name ++ " extent")
    laws counts (Identities.acts_ok laws acts st wf first).2 last baseOk argsOk
    (before laws wf first eq cv cw l r) cl cr l' r'

end Kernel.DescribeProof.ArgumentReplay
