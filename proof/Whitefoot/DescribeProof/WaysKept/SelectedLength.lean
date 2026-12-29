import Whitefoot.DescribeProof.WaysKept.MapNumbers
import Whitefoot.StateProof.Header.Binder

/-! # A reference to the number of selected entries in two stores (#2316) -/

namespace Kernel.WaysKept

variable {σ : StateSetting}

/-- The same path comparison as for ordinary targets suffices for a
selected length when the map's fixed table remains at its old place. -/
theorem target_moves_with_tables {st : State σ} {v : SValuation} {s t : Store} {r : RefTarget} {h : Held} {ty : σ.Ty}
    (laws : StateLaws σ) (heads : HeadsKept s t h) (tables : TablesKept s t h)
    (selected : ∀ (ty' : σ.Ty) (g : Held) (path : SPath) (q : Place),
      SelectionSource st v r ty' g path → selectedPlace σ s (contentIndex (evalAll σ v st)) ty' g path = some q →
      LiesAlong h q → selectedPlace σ t (contentIndex (evalAll σ v st)) ty' g path = some q)
    (owned : ∀ b : Place, LiesAlong h b → (ownedAt s b).isSome = true → (ownedAt t b).isSome = true)
    (at_ : targetAt σ st v s r h ty = true) : targetAt σ st v t r h ty = true := by
  cases length : r.entriesLength with
  | false => exact target_moves_from (fun u g path q source found above =>
      selected u g path q source found above.along) (fun b above => owned b above.along) length at_
  | true =>
  cases h with
  | owned _ => rw [StateProof.HeaderBinder.targetAt_owned] at at_; cases at_
  | range b es ks =>
    have eq : ∀ S, targetAt σ st v S r (.range b es ks) ty =
        targetAt σ st v S { r with entriesLength := false } (.range b es ks) ty := by
      intro S
      simp [targetAt]
    rw [eq] at at_ ⊢
    refine target_moves_from (fun u g path q source found above =>
      selected u g path q ?_ found above.along) (fun b above => owned b above.along) rfl at_
    cases source with
    | root _ _ _ _ a b c d e => exact .root _ _ _ _ a b c d e
    | element _ _ _ _ a b c => exact .element _ _ _ _ a b c
  | ref q ks =>
  cases hp : v.place r.root with
  | none => simp [targetAt, hp] at at_
  | some p =>
  cases hr : st.rootVer r.root with
  | none => simp [targetAt, hp, hr] at at_
  | some ver =>
  cases hv : st.isVer ver with
  | false => simp [targetAt, hp, hr, hv] at at_
  | true =>
  cases hty : st.tyOf ver with
  | none => simp [targetAt, hp, hr, hv, hty] at at_
  | some baseTy =>
  cases hb : parentIn (evalAll σ v st) (st.projectionOf r.root) p with
  | none => simp [targetAt, hp, hr, hv, hty, hb] at at_
  | some parent =>
  have origin := SelectionSource.root (st := st) (v := v) (tg := r) p ver baseTy parent hp hr hv hty hb
  let memo := evalAll σ v st
  let known : Store → Option Place := fun S =>
    if r.path.isEmpty then some p else selectedPlace σ S (contentIndex memo) baseTy parent r.path
  let checks := fun S => (known S).any (numberAt σ S (st.projectionOf r.root).isSome r.path.isEmpty
    parent (pathTy σ baseTy r.path) (.ref q ks) q)
  have move : checks s = true → checks t = true ∧
      ((st.projectionOf r.root).isSome = true → ∃ b es keys, parent = .range b es keys) := by
    intro ok
    obtain ⟨m, find, good⟩ := (Option.any_eq_true _ _).mp ok
    obtain ⟨cover, range, next⟩ := MapPaths.physical laws heads tables good
    refine ⟨(Option.any_eq_true _ _).mpr ⟨m, ?_, next⟩, range⟩
    simp only [known] at find ⊢
    split at find
    · next e => rw [ite_eq_left e]; exact find
    · next e =>
      rw [ite_eq_right e]
      exact selected _ _ _ _ origin find (.inl ⟨q, List.mem_cons_self, cover⟩)
  by_cases plain : r.capture = .plain
  · have eq : ∀ S, targetAt σ st v S r (.ref q ks) ty = ((pathTy σ baseTy r.path).any (σ.sameTy ty) &&
        selectedPlace σ S (contentIndex memo) baseTy parent r.path == some q) := by
      intro S
      simp [targetAt, hp, hr, hv, hty, hb, plain, memo]
    rw [eq, Bool.and_eq_true, beq_iff_eq] at at_ ⊢
    exact ⟨at_.1, selected _ _ _ _ origin at_.2 (.inl ⟨q, List.mem_cons_self, ov_covers_refl _⟩)⟩
  cases saved : r.capture.isSaved with
  | true =>
    have eq : ∀ S, targetAt σ st v S r (.ref q ks) ty =
        (!r.capture.isRun && σ.sameTy ty (σ.int 64 false) && checks S) := by
      intro S
      simp [targetAt, hp, hr, hv, hty, hb, plain, saved, length, checks, known, memo]
    rw [eq, Bool.and_eq_true] at at_ ⊢
    exact ⟨at_.1, (move at_.2).1⟩
  | false =>
    cases taken : r.capture with
    | plain => exact absurd taken plain
    | saved _ => rw [taken] at saved; cases saved
    | element source below =>
      cases hs : (st.tyOf source).bind σ.referent with
      | none => simp [targetAt, hp, hr, hv, hty, hb, taken, hs, Capture.isSaved] at at_
      | some sourceTy =>
      cases hg : contentIn (evalAll σ v st) source with
      | none => simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, Capture.isSaved] at at_
      | some g =>
      let src := st.rangeSource r.root ""
      let number := fun S => src.number σ (some p) (src.projection.bind (contentIn memo)) (some g)
        (st.tyOf source) (some baseTy) (src.stored (some p) (some parent) S) below r.path
      have eq : ∀ S, targetAt σ st v S r (.ref q ks) ty =
          ((number S).any (fun w => w.held == .ref q ks) && σ.sameTy ty (σ.int 64 false) && checks S) := by
        intro S
        simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, length, Capture.isSaved,
          checks, known, memo, number, src, State.rangeSource]
      rw [eq, Bool.and_eq_true, Bool.and_eq_true] at at_ ⊢
      obtain ⟨next, range⟩ := move at_.2
      obtain ⟨w, found, holds⟩ := (Option.any_eq_true _ _).mp at_.1.1
      exact ⟨⟨(Option.any_eq_true _ _).mpr ⟨w, MapPaths.recompute laws heads tables
        (src := src) (memo := memo) hb range (eq_of_beq holds) found, holds⟩, at_.1.2⟩, next⟩
    | _ => simp [targetAt, hp, hr, hv, hty, hb, taken, Capture.isSaved] at at_

end Kernel.WaysKept
