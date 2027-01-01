module

public import Whitefoot.DescribeProof.WaysKept.MapNumbers
public import Whitefoot.StateProof.Header.Binder

/-! # A reference to the number of selected entries in two stores (#2316) -/

@[expose] public section


namespace Kernel.WaysKept

variable {σ : StateSetting}

/-- A scalar uses only the root walk. The captured selection contributes
its number, without a walk through any of the selected elements. -/
theorem length_target_moves {st : State σ} {v : SValuation} {s t : Store} {r : RefTarget}
    {q : Place} {ks : List Place} {ty : σ.Ty}
    (laws : StateLaws σ) (heads : HeadsKept s t (.ref q ks)) (tables : TablesKept s t (.ref q ks))
    (selected : ∀ p ver baseTy parent, v.place r.root = some p → st.rootVer r.root = some ver →
      st.isVer ver = true → st.tyOf ver = some baseTy →
      parentIn (evalAll σ v st) (st.projectionOf r.root) p = some parent → ∀ m : Place,
      selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent r.path = some m → m.covers q = true →
      selectedPlace σ t (contentIndex (evalAll σ v st)) baseTy parent r.path = some m)
    (length : r.entriesLength = true) (at_ : targetAt σ st v s r (.ref q ks) ty = true) :
    targetAt σ st v t r (.ref q ks) ty = true := by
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
  have origin := selected p ver baseTy parent hp hr hv hty hb
  let memo := evalAll σ v st
  let known : Store → Option Place := fun S =>
    if r.path.isEmpty then some p else selectedPlace σ S (contentIndex memo) baseTy parent r.path
  let checks := fun S => (known S).any (numberAt σ S (st.projectionOf r.root).isSome r.path.isEmpty
    parent (pathTy σ baseTy r.path) (.ref q ks) q)
  have move : checks s = true → checks t = true := by
    intro ok
    obtain ⟨m, find, good⟩ := (Option.any_eq_true _ _).mp ok
    obtain ⟨cover, next⟩ := MapPaths.physical laws heads tables good
    refine (Option.any_eq_true _ _).mpr ⟨m, ?_, next⟩
    simp only [known] at find ⊢
    split at find
    · next e => rw [ite_eq_left e]; exact find
    · next e =>
      rw [ite_eq_right e]
      exact origin _ find cover
  by_cases plain : r.capture = .plain
  · have eq : ∀ S, targetAt σ st v S r (.ref q ks) ty = ((pathTy σ baseTy r.path).any (σ.sameTy ty) &&
        selectedPlace σ S (contentIndex memo) baseTy parent r.path == some q) := by
      intro S
      simp [targetAt, hp, hr, hv, hty, hb, plain, memo]
    rw [eq, Bool.and_eq_true, beq_iff_eq] at at_ ⊢
    exact ⟨at_.1, origin _ at_.2 (ov_covers_refl _)⟩
  cases saved : r.capture.isSaved with
  | true =>
    have eq : ∀ S, targetAt σ st v S r (.ref q ks) ty =
        (!r.capture.isRun && σ.sameTy ty (σ.int 64 false) && checks S) := by
      intro S
      simp [targetAt, hp, hr, hv, hty, hb, plain, saved, length, checks, known, memo]
    rw [eq, Bool.and_eq_true] at at_ ⊢
    exact ⟨at_.1, move at_.2⟩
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
      let given : Bool := if below.isEmpty then g == .ref q ks else
        (EntriesWord.ofView σ sourceTy g below).any (·.held == .ref q ks)
      have eq : ∀ S, targetAt σ st v S r (.ref q ks) ty =
          (given && σ.sameTy ty (σ.int 64 false) && checks S) := by
        intro S
        simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, length, Capture.isSaved,
          checks, known, memo, given]
      rw [eq, Bool.and_eq_true] at at_ ⊢
      exact ⟨at_.1, move at_.2⟩
    | _ => simp [targetAt, hp, hr, hv, hty, hb, taken, Capture.isSaved] at at_

/-- What a borrow adds to the check of a length does not ask the store, so once it is
found the length is checked as that of a saved reference is. -/
theorem length_saved {st : State σ} {v : SValuation} {s : Store} {r : RefTarget} {q : Place} {ks : List Place}
    {ty : σ.Ty} {l : HeaderLoc} (none_ : l.mode = none) (length : r.entriesLength = true) (other : r.capture ≠ .plain)
    (at_ : targetAt σ st v s r (.ref q ks) ty = true) (t : Store) :
    targetAt σ st v t { r with capture := .saved l } (.ref q ks) ty = targetAt σ st v t r (.ref q ks) ty := by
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
  let memo := evalAll σ v st
  let checks := fun S => (if r.path.isEmpty then some p else selectedPlace σ S (contentIndex memo) baseTy parent r.path).any
    (numberAt σ S (st.projectionOf r.root).isSome r.path.isEmpty parent (pathTy σ baseTy r.path) (.ref q ks) q)
  have new : targetAt σ st v t { r with capture := .saved l } (.ref q ks) ty =
      (σ.sameTy ty (σ.int 64 false) && checks t) := by
    simp [targetAt, hp, hr, hv, hty, hb, length, Capture.isSaved, Capture.isRun, Capture.mode?, none_, checks, memo]
  cases saved : r.capture.isSaved with
  | true =>
    have eq : ∀ S, targetAt σ st v S r (.ref q ks) ty =
        (!r.capture.isRun && σ.sameTy ty (σ.int 64 false) && checks S) := by
      intro S
      simp [targetAt, hp, hr, hv, hty, hb, other, saved, length, checks, memo]
    rw [eq, Bool.and_eq_true, Bool.and_eq_true] at at_
    rw [new, eq, at_.1.1, Bool.true_and]
  | false =>
    cases taken : r.capture with
    | plain => exact absurd taken other
    | saved _ => rw [taken] at saved; cases saved
    | element source below =>
      cases hs : (st.tyOf source).bind σ.referent with
      | none => simp [targetAt, hp, hr, hv, hty, hb, taken, hs, Capture.isSaved] at at_
      | some sourceTy =>
      cases hg : contentIn (evalAll σ v st) source with
      | none => simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, Capture.isSaved] at at_
      | some g =>
      let given : Bool := if below.isEmpty then g == .ref q ks else
        (EntriesWord.ofView σ sourceTy g below).any (·.held == .ref q ks)
      have eq : ∀ S, targetAt σ st v S r (.ref q ks) ty =
          (given && σ.sameTy ty (σ.int 64 false) && checks S) := by
        intro S
        simp [targetAt, hp, hr, hv, hty, hb, taken, hs, hg, length, Capture.isSaved,
          checks, memo, given]
      rw [eq, Bool.and_eq_true, Bool.and_eq_true] at at_
      rw [new, eq, at_.1.1, Bool.true_and]
    | _ => simp [targetAt, hp, hr, hv, hty, hb, taken, Capture.isSaved] at at_

/-- The same path comparison as for ordinary targets suffices for a
selected length when the map's fixed table remains at its old place. -/
theorem target_moves_at_anchors {st : State σ} {v : SValuation} {s t : Store} {r : RefTarget} {h : Held} {ty : σ.Ty}
    (laws : StateLaws σ) (heads : HeadsKept s t h) (tables : r.entriesLength = true → TablesKept s t h)
    (selected : ∀ (ty' : σ.Ty) (g : Held) (path : SPath) (q : Place),
      SelectionSource st v r ty' g path → selectedPlace σ s (contentIndex (evalAll σ v st)) ty' g path = some q →
      AboveAnchor h q → selectedPlace σ t (contentIndex (evalAll σ v st)) ty' g path = some q)
    (owned : ∀ b : Place, AboveAnchor h b → (ownedAt s b).isSome = true → (ownedAt t b).isSome = true)
    (at_ : targetAt σ st v s r h ty = true) : targetAt σ st v t r h ty = true := by
  cases length : r.entriesLength with
  | false => exact target_moves_from (fun u g path q source found above =>
      selected u g path q source found above) (fun b above => owned b above) length at_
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
      selected u g path q ?_ found above) (fun b above => owned b above) rfl at_
    cases source with
    | root _ _ _ _ a b c d e => exact .root _ _ _ _ a b c d e
    | element _ _ _ _ a b c => exact .element _ _ _ _ a b c
  | ref q ks =>
    exact length_target_moves laws heads (tables length) (fun p ver baseTy parent hp hr hv ht hb m path above =>
      selected _ _ _ m (.root p ver baseTy parent hp hr hv ht hb) path ⟨q, List.mem_cons_self, above⟩) length at_

/-- The same path comparison as for ordinary targets suffices for a
selected length when the map's fixed table remains at its old place. -/
theorem target_moves_with_tables {st : State σ} {v : SValuation} {s t : Store} {r : RefTarget} {h : Held} {ty : σ.Ty}
    (laws : StateLaws σ) (heads : HeadsKept s t h) (tables : TablesKept s t h)
    (selected : ∀ (ty' : σ.Ty) (g : Held) (path : SPath) (q : Place),
      SelectionSource st v r ty' g path → selectedPlace σ s (contentIndex (evalAll σ v st)) ty' g path = some q →
      LiesAlong h q → selectedPlace σ t (contentIndex (evalAll σ v st)) ty' g path = some q)
    (owned : ∀ b : Place, LiesAlong h b → (ownedAt s b).isSome = true → (ownedAt t b).isSome = true)
    (at_ : targetAt σ st v s r h ty = true) : targetAt σ st v t r h ty = true := by
  exact target_moves_at_anchors laws heads (fun _ => tables)
    (fun u g path q source found above => selected u g path q source found above.along)
    (fun b above => owned b above.along) at_

/-- Use the caller's slot comparison for both ordinary targets and lengths. -/
theorem HeadsKept.target_with_tables (laws : StateLaws σ) {s t : Store} {h : Held} (heads : HeadsKept s t h) {st : State σ} {v : SValuation} {tg : RefTarget} {ty : σ.Ty}
    (present : ∀ q ∈ heldPlaces h, (ownedAt s q).isSome = true → (ownedAt t q).isSome = true)
    (slots : ∀ (p : Place) (a b : Owned) (el tp : σ.Ty) (path : SPath) (r : Path),
      WalkOrigin st v tg p el path → path ≠ [] → AboveAnchor h (p.below r) → ownedAt s p = some a → ownedAt t p = some b → LiesAlong h (p.below r) →
      walkPath σ (contentIndex (evalAll σ v st)) a el path = some (r, tp) → SlotsAbove σ el a b r)
    (tables : tg.entriesLength = true → TablesKept s t h) (at_ : targetAt σ st v s tg h ty = true) : targetAt σ st v t tg h ty = true := by
  exact target_moves_at_anchors laws heads tables (fun _ _ _ _ => heads.selected_from present slots)
    (fun b above => heads.holds present b above.along) at_

end Kernel.WaysKept
