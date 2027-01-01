module

public import Whitefoot.ObligationProblem.CursorSteps
public import Whitefoot.ObligationProblem.Translate
public import Whitefoot.ObligationProblem.LeafProof
public import Whitefoot.ObligationProblem.Evaluated
public import Whitefoot.StateProof.CheckedClauses
public import Whitefoot.ObligationProblem.TheoryProof
public import Whitefoot.RelSubstitution

/-!
# A term's translation has its value

`Reading` says what a frame and a valuation of a problem's atoms share: each
read is the integer its version holds, and each version a name is read at
holds the integers of the value the frame binds the name to. Under it the
translation of a term has the term's value wherever it has one, and the
literals the translation asks for (`Res.need`) give it one (`termTr_den`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (Affine Lit Interp PathVal)
open StateProof

variable {σ : StateSetting}

/-! ## The translation's own steps -/

theorem bind_ok {α β : Type} {x : Tr σ α} {g : α → Tr σ β} {b : β} (h : (x >>= g) = .ok b) :
    ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error e => cases (show (Except.error e : Tr σ β) = .ok b from h)
  | ok a => exact ⟨a, rfl, h⟩

theorem pure_ok {α : Type} {a b : α} (h : (pure a : Tr σ α) = .ok b) : a = b := by
  cases (show (Except.ok a : Tr σ α) = .ok b from h)
  rfl

theorem map_ok {α β : Type} {x : Tr σ α} {g : α → β} {b : β} (h : x.map g = .ok b) :
    ∃ a, x = .ok a ∧ g a = b := by
  cases x with
  | error e => cases (show (Except.error e : Tr σ β) = .ok b from h)
  | ok a =>
    cases (show (Except.ok (g a) : Tr σ β) = .ok b from h)
    exact ⟨a, rfl, rfl⟩

theorem endAt_ok {E : Env σ} {C : Ctx} {v : Nat} {p : List Der.Step} {l : Label} {a : Der.Atom}
    (h : E.endAt C v p l = .ok a) : ∃ n, labelAt E.labels l = some n ∧ E.readAt C v (p ++ [.sel n]) = .ok a := by
  unfold Env.endAt at h
  obtain ⟨n, hn, h⟩ := bind_ok h
  refine ⟨n, ?_, h⟩
  unfold Env.label at hn
  split at hn
  · next k hk =>
    cases hn
    exact hk
  · cases hn

theorem label_ok {E : Env σ} {l : Label} {n : Nat} (h : E.label l = .ok n) : labelAt E.labels l = some n := by
  unfold Env.label at h
  split at h
  · next k hk =>
    cases h
    exact hk
  · cases h

/-! ## Literals -/

theorem holds_and {I : Interp} : ∀ {ls : List Lit}, (Der.bandAll ls).holds I ↔ ∀ l ∈ ls, l.holds I := by
  intro ls
  induction ls with
  | nil =>
    have h : (0 : Affine).eval I.val = 0 := Der.Affine.eval_ofConst _ _
    simp [Der.bandAll, Lit.top, Lit.holds, h]
  | cons l ls ih =>
    cases ls with
    | nil => simp [Der.bandAll]
    | cons m ls =>
      simp only [Der.bandAll, Lit.holds, ih, List.mem_cons, forall_eq_or_imp]

theorem holds_or {I : Interp} : ∀ {ls : List Lit}, (Der.borAll ls).holds I ↔ ∃ l ∈ ls, l.holds I := by
  intro ls
  induction ls with
  | nil =>
    have h : (1 : Affine).eval I.val = 1 := Der.Affine.eval_ofConst _ _
    simp [Der.borAll, Lit.bot, Lit.holds, h]
  | cons l ls ih =>
    cases ls with
    | nil => simp [Der.borAll]
    | cons m ls =>
      simp only [Der.borAll, Lit.holds, ih, List.mem_cons, exists_eq_or_imp]

theorem holds_under {I : Interp} {ps : List Lit} {l : Lit} :
    (under ps l).holds I ↔ ((∀ p ∈ ps, p.holds I) → l.holds I) := by
  unfold under
  rw [holds_or]
  constructor
  · rintro ⟨m, hm, h⟩ hp
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 hm
      exact absurd (hp p hpm) ((Der.Lit.holds_neg I p).1 h)
    · rw [List.mem_singleton.1 hm] at h
      exact h
  · intro h
    by_cases hp : ∀ p ∈ ps, p.holds I
    · exact ⟨l, List.mem_append_right _ (List.mem_singleton.2 rfl), h hp⟩
    · have : ∃ p, p ∈ ps ∧ ¬ p.holds I := by
        apply Classical.byContradiction
        intro hn
        exact hp fun p hpm => Classical.byContradiction fun hh => hn ⟨p, hpm, hh⟩
      obtain ⟨p, hpm, hh⟩ := this
      exact ⟨p.neg, List.mem_append_left _ (List.mem_map_of_mem hpm), (Der.Lit.holds_neg I p).2 hh⟩

theorem holds_isOne {I : Interp} {a : Der.Atom} : (isOne a).holds I ↔ I.val a = 1 := by
  simp only [isOne, Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var,
    Der.Affine.eval_ofConst]
  omega

theorem holds_exists {I : Interp} {a : Der.Atom} : (exists_ a).holds I ↔ 1 ≤ I.val a := by
  simp only [exists_, Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var,
    Der.Affine.eval_ofConst]
  omega

theorem both_some {a b : Option (List Lit)} {ds : List Lit} (h : both a b = some ds) :
    ∃ x y, a = some x ∧ b = some y ∧ ds = x ++ y := by
  unfold both at h
  split at h
  · next x y => exact ⟨x, y, rfl, rfl, (Option.some.inj h).symm⟩
  · cases h

/-- A part of a value of a type is a value of the part's type. -/
theorem part_typed (laws : StateLaws σ) {o : ObservationStep} {w w' : Owned} {ty el : σ.Ty} {pt : Path}
    (hw : σ.typed w ty = true) (hp : o.part σ w ty = some (pt, el)) (ha : w.at? pt = some w') :
    σ.typed w' el = true := by
  cases o with
  | field f =>
    simp only [ObservationStep.part] at hp
    obtain ⟨⟨i, t⟩, h1, h2⟩ := rel_map_some hp
    cases h2
    refine laws.parts (fun _ => none) w ty [.field f] [i] t w' hw ?_ ha
    simp only [walkPath, h1, ha, Option.map_some]
  | payload v f =>
    simp only [ObservationStep.part] at hp
    cases h1 : σ.variants ty with
    | none => simp [h1] at hp
    | some vs =>
      cases h5 : σ.payloadField ty v f with
      | none => simp [h1, h5] at hp
      | some p =>
        obtain ⟨i, t⟩ := p
        simp only [h1, h5] at hp
        split at hp
        · next ht =>
          cases hp
          refine laws.parts (fun _ => none) w ty [.payload v f] [i] _ w' hw ?_ ha
          simp only [walkPath, h1, h5, ht, ha, Option.map_some, ↓reduceIte]
        · cases hp
  | index z =>
    simp only [ObservationStep.part] at hp
    cases h1 : σ.element ty with
    | none => simp [h1] at hp
    | some t =>
      cases h3 : σ.slot ty w z with
      | none => simp [h1, h3] at hp
      | some k =>
        simp only [h1, h3, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        refine laws.parts (fun _ => some z) w ty [.index ""] (σ.toRelSetting.slotPath ty k) t w' hw ?_ ha
        simp only [walkPath, h1, h3, ha, Option.map_some, List.append_nil]
  | _ => cases hp

/-! ## What a version holds at a path -/

/-- Below the path `p` the version `v` holds the integers of the value `w`. -/
def Sub (σ : StateSetting) (L : Labels) (I : Interp) (v : Nat) (p : List PathVal) (w : Owned) (ty : σ.Ty) : Prop :=
  ∀ q, I.mem v (p ++ q) = leaf σ L q w ty

theorem leaf_end {L : Labels} (n : Nat) (hl : partStep L (.sel n) = none) (w : Owned) (ty : σ.Ty) :
    leaf σ L [.sel n] w ty = endLeaf σ L w ty (.sel n) := by
  simp only [leaf, hl, List.isEmpty_nil, ↓reduceIte]

/-- What a frame and a valuation of a problem's atoms share. -/
structure Reading (E : Env σ) (C : Ctx) (f : RelFrame σ.toRelSetting) (I : Interp) : Prop where
  read : ∀ {v p a}, E.readAt C v p = .ok a → I.val a = I.mem v (p.map (Der.Step.val I.val))
  selected : ∀ {x m c ty e w}, E.st.scalarBase x m ≠ x →
    readAt σ.toRelSetting f false (.name x) = some (c, ty, e) → c.value? = some w →
    (∀ a, E.exAt x = .ok a → I.val a = 1) ∧ ∃ z, σ.measure ty m w = some z ∧ ∀ o, E.nameVer (.node (E.st.scalarBase x m)) = .ok o →
    ∃ u t, Sub σ E.labels I o.1 (o.2.map (Der.Step.val I.val)) u t ∧ σ.measure t m u = some z
  chosen : ∀ {x m}, E.st.scalarBase x m ≠ x → σ.constant x = none ∧
    ∀ e w, f.bound.lookup x = none → f.bound.lookup (E.st.scalarBase x m) = none →
      f.lookup x = some e → e.held = .owned w →
        evalVal σ.toRelSetting f (.measure (.name (E.st.scalarBase x m)) m) =
            evalVal σ.toRelSetting f (.measure (.name x) m) ∧
          typeOf σ.toRelSetting f.tyOf (.measure (.name (E.st.scalarBase x m)) m) =
            typeOf σ.toRelSetting f.tyOf (.measure (.name x) m)
  alike : ∀ {x m}, f.bound.lookup x = none → f.bound.lookup (E.alike x) = none →
    evalVal σ.toRelSetting f (.measure (.name (E.alike x)) m) = evalVal σ.toRelSetting f (.measure (.name x) m) ∧
      typeOf σ.toRelSetting f.tyOf (.measure (.name (E.alike x)) m) =
        typeOf σ.toRelSetting f.tyOf (.measure (.name x) m)
  shared : ∀ {v p y o n}, E.lengthOf v p = some y → E.nameVer (.node y) = .ok o →
    labelAt E.labels (.measure "len") = some n →
      I.mem o.1 (o.2.map (Der.Step.val I.val) ++ [.sel n]) = I.mem v (p.map (Der.Step.val I.val) ++ [.sel n])
  bound : ∀ x, f.bound.lookup x = (C.bound.lookup x).map I.val
  term : ∀ {t a}, E.key (.term t) = .ok a → (t.names.any fun x => (C.bound.lookup x).isSome) = false →
    ∀ z, evalInt σ.toRelSetting f t = some z → I.val a = z
  made : ∀ {t a}, E.key (.made t) = .ok a → (t.names.any fun x => (C.bound.lookup x).isSome) = false →
    (I.val a = 1 ↔ (evalInt σ.toRelSetting f t).isSome = true)
  name : ∀ {x k ty typed}, C.bound.lookup x = none → E.nameAt C x = some (k, ty, typed) →
    σ.constant x = none ∧ ∀ e, f.lookup x = some e → e.ty = ty ∧ ∀ w, e.held = .owned w →
      inTypeRange σ (.owned w) ty = true ∧ (typed = true → σ.typed w ty = true) ∧
        ∀ v, E.nameVer k = .ok v → Sub σ E.labels I v.1 (v.2.map (Der.Step.val I.val)) w ty
  here : ∀ {x k ty typed}, C.bound.lookup x = none → E.nameAt C x = some (k, ty, typed) →
    typed = true ∨ (defaultHeld σ ty).isSome = true ∨ x ∈ C.read ∨ x ∈ E.made ∨
      (∃ a, E.exAt x = .ok a ∧ 1 ≤ I.val a) → ∃ e w, f.lookup x = some e ∧ e.held = .owned w
  ex : ∀ {x k ty typed a}, C.bound.lookup x = none → E.nameAt C x = some (k, ty, typed) → defaultHeld σ ty = none →
    E.exAt x = .ok a → ∀ e w, f.lookup x = some e → e.held = .owned w → 1 ≤ I.val a
  const : ∀ {x t z}, C.bound.lookup x = none → E.nameAt C x = none → σ.constant x = some (t, some z) →
    evalVal σ.toRelSetting f (.name x) = some (.int z)

variable {E : Env σ} {C : Ctx} {f : RelFrame σ.toRelSetting} {I : Interp}

theorem Reading.endAt (R : Reading E C f I) {v : Nat} {p : List Der.Step} {l : Label} {a : Der.Atom}
    (h : E.endAt C v p l = .ok a) {w : Owned} {ty : σ.Ty}
    (hs : Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) :
    ∃ n, labelAt E.labels l = some n ∧ I.val a = leaf σ E.labels [.sel n] w ty := by
  obtain ⟨n, hn, hr⟩ := endAt_ok h
  refine ⟨n, hn, ?_⟩
  rw [R.read hr, List.map_append]
  exact hs [.sel n]

theorem Reading.tag (R : Reading E C f I) {v : Nat} {p : List Der.Step} {a : Der.Atom}
    (h : E.endAt C v p .tag = .ok a) {w : Owned} {ty : σ.Ty}
    (hs : Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) : I.val a = ((w.tag?.getD 0 : Nat) : Int) := by
  obtain ⟨n, hn, ha⟩ := R.endAt h hs
  have hl := labelAt_spec hn
  rw [ha, leaf_end n (by simp only [partStep, hl])]
  simp only [endLeaf, hl]

theorem Reading.measure (R : Reading E C f I) {v : Nat} {p : List Der.Step} {a : Der.Atom} {m : String}
    (h : E.endAt C v p (.measure m) = .ok a) {w : Owned} {ty : σ.Ty}
    (hs : Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) : I.val a = (σ.measure ty m w).getD 0 := by
  obtain ⟨n, hn, ha⟩ := R.endAt h hs
  have hl := labelAt_spec hn
  rw [ha, leaf_end n (by simp only [partStep, hl])]
  simp only [endLeaf, hl]

theorem Reading.lengthAt (R : Reading E C f I) {v : Nat} {p : List Der.Step} {a : Der.Atom}
    (h : E.lengthAt C v p = .ok a) {w : Owned} {ty : σ.Ty}
    (hs : Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) : I.val a = (σ.measure ty "len" w).getD 0 := by
  unfold Env.lengthAt at h
  split at h
  · next y found =>
    obtain ⟨o, ho, h⟩ := bind_ok h
    obtain ⟨n, hn, hr⟩ := endAt_ok h
    have hl := labelAt_spec hn
    rw [R.read hr, List.map_append]
    refine (R.shared found ho hn).trans ?_
    rw [hs [.sel n], leaf_end n (by simp only [partStep, hl])]
    simp only [endLeaf, hl]
  · exact R.measure h hs

theorem checkedSource_some {t : Term} {x m : String} (h : E.checkedSource m t = some x) :
    t = .name x ∧ E.st.scalarBase x m ≠ x := by
  unfold Env.checkedSource at h
  split at h
  · split at h
    · cases h
    · next ne => cases h; exact ⟨rfl, ne⟩
  · cases h

theorem Reading.measureAt (R : Reading E C f I) {v : Nat} {p : List Der.Step} {a : Der.Atom}
    {m : String} {t : Term} {c : Cursor} {ty : σ.Ty} {e : Bool} {w : Owned} {z : Int}
    (h : E.measureAt C t v p m = .ok a) (hr : readAt σ.toRelSetting f false t = some (c, ty, e))
    (hw : c.value? = some w) (hz : σ.measure ty m w = some z)
    (hs : Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) : I.val a = z := by
  unfold Env.measureAt at h
  split at h
  · split at h
    · rw [R.measure h hs, hz]; rfl
    · next ne =>
      obtain ⟨o, ho, ha⟩ := bind_ok h
      obtain ⟨_, z', hz', atVersion⟩ := R.selected ne hr hw
      rw [hz] at hz'
      cases hz'
      obtain ⟨u, t', sub, eq⟩ := atVersion o ho
      rw [R.measure ha sub, eq]; rfl
  · rw [R.measure h hs, hz]; rfl

theorem Reading.measured (R : Reading E C f I) {v : Nat} {p : List Der.Step} {a : Der.Atom} {m : String}
    (h : E.endAt C v p (.measured m) = .ok a) {w : Owned} {ty : σ.Ty}
    (hs : Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) :
    I.val a = if (σ.measure ty m w).isSome then 1 else 0 := by
  obtain ⟨n, hn, ha⟩ := R.endAt h hs
  have hl := labelAt_spec hn
  rw [ha, leaf_end n (by simp only [partStep, hl])]
  simp only [endLeaf, hl]

theorem Reading.present (R : Reading E C f I) {v : Nat} {p : List Der.Step} {a : Der.Atom}
    (h : E.endAt C v p .present = .ok a) {w : Owned} {ty : σ.Ty}
    (hs : Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) :
    I.val a = if inTypeRange σ (.owned w) ty then 1 else 0 := by
  obtain ⟨n, hn, ha⟩ := R.endAt h hs
  have hl := labelAt_spec hn
  rw [ha, leaf_end n (by simp only [partStep, hl])]
  simp only [endLeaf, hl]

/-! ## What a translation says of a term -/

/-- What a translated term that reads a version along a path says of it. -/
structure AtDen (E : Env σ) (C : Ctx) (f : RelFrame σ.toRelSetting) (I : Interp) (r : Res σ) (v : Nat)
    (p : List Der.Step) (ty : σ.Ty) (t : Term) : Prop where
  val : evalVal σ.toRelSetting f t = relValueOf (readAt σ.toRelSetting f false t)
  read : ∀ c ty0 e, readAt σ.toRelSetting f false t = some (c, ty0, e) → Plain c ∧ ty0 = ty ∧
    ∀ w, c.value? = some w → Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty ∧
      (r.sure = true → ∃ b s z, w = .int b s z) ∧ (r.typed = true → σ.typed w ty = true)
  need : C.needs = true → ∀ ds, r.need = some ds → (∀ d ∈ ds, d.holds I) →
    ∃ c e w, readAt σ.toRelSetting f false t = some (c, ty, e) ∧ c.value? = some w ∧
      inTypeRange σ (.owned w) ty = true

/-- What an expression a term is translated to says of it. -/
structure NumDen (C : Ctx) (f : RelFrame σ.toRelSetting) (I : Interp) (r : Res σ) (e : Affine) (t : Term) : Prop where
  val : ∀ x, evalVal σ.toRelSetting f t = some x → (r.sure = true → ∃ z, x = .int z) ∧
    ∀ z, x = .int z → e.eval I.val = z
  need : C.needs = true → r.ints = true → ∀ ds, r.need = some ds → (∀ d ∈ ds, d.holds I) →
    ∃ z, evalVal σ.toRelSetting f t = some (.int z)

theorem Res.ints_of_sure {r : Res σ} (h : r.sure = true) : r.ints = true := by
  unfold Res.ints
  rw [h]
  rfl

/-- What a term's translation says of it. -/
def Den (E : Env σ) (C : Ctx) (f : RelFrame σ.toRelSetting) (I : Interp) (r : Res σ) (t : Term) : Prop :=
  (match r.shape with
    | .num e => NumDen C f I r e t
    | .at v p ty => AtDen E C f I r v p ty t) ∧
  ∀ l ∈ r.facts, l.holds I

theorem Den.part {r : Res σ} {t : Term} {v : Nat} {p : List Der.Step} {ty : σ.Ty} (D : Den E C f I r t)
    (h : r.shape = .at v p ty) : AtDen E C f I r v p ty t := by
  have h1 := D.1
  rw [h] at h1
  exact h1

/-- More literals that hold. -/
theorem Den.more {r : Res σ} {t : Term} (D : Den E C f I r t) {fs : List Lit} (h : ∀ l ∈ fs, l.holds I) :
    Den E C f I { r with facts := fs ++ r.facts } t := by
  obtain ⟨shape, sure, typed, need, facts⟩ := r
  refine ⟨?_, fun l hl => (List.mem_append.1 hl).elim (h l) (D.2 l)⟩
  cases shape with
  | num e =>
    have N : NumDen C f I ⟨.num e, sure, typed, need, facts⟩ e t := D.1
    exact (⟨N.val, N.need⟩ : NumDen C f I ⟨.num e, sure, typed, need, fs ++ facts⟩ e t)
  | «at» v p ty =>
    have A : AtDen E C f I ⟨.at v p ty, sure, typed, need, facts⟩ v p ty t := D.1
    exact (⟨A.val, A.read, A.need⟩ : AtDen E C f I ⟨.at v p ty, sure, typed, need, fs ++ facts⟩ v p ty t)

theorem valueOf_some {x : Option (ReadSoFar σ.toRelSetting)} {v : Val} (h : relValueOf x = some v) :
    ∃ c ty e w, x = some (c, ty, e) ∧ c.value? = some w ∧ v = Val.ofOwned w := by
  cases x with
  | none => cases h
  | some r =>
    obtain ⟨c, ty, e⟩ := r
    cases hc : c.value? with
    | none => simp [relValueOf, hc] at h
    | some w => exact ⟨c, ty, e, w, rfl, hc, by simpa [relValueOf, hc] using h.symm⟩

theorem valueOf_of {c : Cursor} {ty : σ.Ty} {e : Bool} {w : Owned} (h : c.value? = some w) :
    relValueOf (σ := σ.toRelSetting) (some (c, ty, e)) = some (Val.ofOwned w) := by
  simp [relValueOf, h]

/-- The expression of a translated term, whatever its shape, is its value. -/
theorem Den.num (R : Reading E C f I) {r : Res σ} {t : Term} {e : Affine} (D : Den E C f I r t)
    (h : r.num E C = .ok e) : NumDen C f I r e t := by
  unfold Res.num at h
  cases hs : r.shape with
  | num e' =>
    have h1 := D.1
    rw [hs] at h h1
    cases h
    exact h1
  | «at» v p ty =>
    rw [hs] at h
    have A := D.part hs
    obtain ⟨a, ha, rfl⟩ := map_ok h
    refine ⟨fun x hx => ?_, fun hn hsu ds hd hh => ?_⟩
    · rw [A.val] at hx
      obtain ⟨c, ty0, b, w, h1, h2, rfl⟩ := valueOf_some hx
      obtain ⟨_, _, h3⟩ := A.read _ _ _ h1
      obtain ⟨h4, h5, _⟩ := h3 w h2
      refine ⟨fun hsu => ?_, fun z hz => ?_⟩
      · obtain ⟨b, s, z, rfl⟩ := h5 hsu
        exact ⟨z, rfl⟩
      · obtain ⟨b, s, rfl⟩ := rel_ofOwned_int hz
        rw [Der.Affine.eval_var, R.read ha]
        have h6 := h4 []
        rw [List.append_nil] at h6
        rw [h6]
        rfl
    · obtain ⟨c, b, w, h1, h2, h4⟩ := A.need hn ds hd hh
      obtain ⟨_, _, h3⟩ := A.read _ _ _ h1
      have h5 : ∃ b s z, w = .int b s z := by
        unfold Res.ints at hsu
        rw [hs, Bool.or_eq_true] at hsu
        rcases hsu with hsu | hsu
        · exact (h3 w h2).2.1 hsu
        · obtain ⟨⟨lo, hi⟩, hr⟩ := Option.isSome_iff_exists.1 hsu
          unfold inTypeRange at h4
          rw [hr] at h4
          cases w with
          | int b s z => exact ⟨b, s, z, rfl⟩
          | _ => cases h4
      obtain ⟨b, s, z, rfl⟩ := h5
      exact ⟨z, by rw [A.val, h1, valueOf_of h2]; rfl⟩

/-- A part's facts hold where what they are under gives it a value. -/
theorem rangeFacts_hold (laws : StateLaws σ) (R : Reading E C f I) {v : Nat} {p : List Der.Step} {ty : σ.Ty}
    {ls : List Lit} (h : rangeFacts E C v p ty = .ok ls) {w : Owned} (ht : σ.typed w ty = true)
    (hs : Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) : ∀ l ∈ ls, l.holds I := by
  unfold rangeFacts at h
  split at h
  · next lo hi hr =>
    obtain ⟨a, ha, h⟩ := bind_ok h
    cases pure_ok h
    obtain ⟨b, s, z, rfl, h1, h2⟩ := laws.ranges w ty lo hi ht hr
    have h3 : I.val a = z := by
      rw [R.read ha]
      have h6 := hs []
      rw [List.append_nil] at h6
      rw [h6]
      rfl
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var, Der.Affine.eval_ofConst]
      omega
    · rw [List.mem_singleton.1 hl]
      simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var, Der.Affine.eval_ofConst]
      omega
  · next vs hr hv =>
    split at h
    · obtain ⟨a, ha, h⟩ := bind_ok h
      cases pure_ok h
      obtain ⟨hp, t, ps, rfl, h1⟩ := laws.variants w ty vs ht hv
      have h3 : I.val a = (t : Int) := R.tag ha hs
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var,
          Der.Affine.eval_ofConst]
        omega
      · rw [List.mem_singleton.1 hl]
        simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var,
          Der.Affine.eval_ofConst]
        omega
    · cases h
      intro l hl
      cases hl
  · cases h
    intro l hl
    cases hl

theorem presentFacts_hold (laws : StateLaws σ) (R : Reading E C f I) {v : Nat} {p : List Der.Step} {ty : σ.Ty}
    {ls : List Lit} (h : presentFacts E C v p = .ok ls) {w : Owned} (ht : σ.typed w ty = true)
    (hs : Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) : ∀ l ∈ ls, l.holds I := by
  unfold presentFacts at h
  split at h
  · obtain ⟨a, ha, rfl⟩ := map_ok h
    intro l hl
    rw [List.mem_singleton.1 hl, holds_isOne, R.present ha hs, inTypeRange_of_typed laws ht]
    rfl
  · cases h
    intro l hl
    cases hl

/-- One selection. `inn` is what a subscript needs to have a value. -/
theorem step_den (laws : StateLaws σ) (R : Reading E C f I) {r r' : Res σ} {t t' : Term} {v : Nat}
    {p : List Der.Step} {s : Der.Step} {ty ty' : σ.Ty} {conds : Tr σ (List Lit)} {inner : Option (List Lit)}
    {o : ObservationStep} {inn : Prop} (D : Den E C f I r t) (hs : r.shape = .at v p ty)
    (hval : evalVal σ.toRelSetting f t' = relValueOf (readAt σ.toRelSetting f false t'))
    (hread : ∀ x, readAt σ.toRelSetting f false t' = some x →
      inn ∧ (readAt σ.toRelSetting f false t).bind (stepObs σ.toRelSetting o) = some x)
    (hback : inn → readAt σ.toRelSetting f false t' =
      (readAt σ.toRelSetting f false t).bind (stepObs σ.toRelSetting o))
    (ho : inn → partStep E.labels (s.val I.val) = some o)
    (hel : ∀ w pt el, o.part σ w ty = some (pt, el) → el = ty')
    (hinner : C.needs = true → ∀ ds, inner = some ds → (∀ d ∈ ds, d.holds I) → inn)
    (hconds : ∀ cs, conds = .ok cs → (∀ d ∈ cs, d.holds I) → inn → ∀ w, σ.typed w ty = true →
      Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty → (o.part σ w ty).isSome = true)
    (h : r.step E C v (p ++ [s]) ty' conds inner = .ok r') : Den E C f I r' t' := by
  have A := D.part hs
  -- a value the step reaches, and the integers its version holds below it
  have reach : ∀ c ty0 e, readAt σ.toRelSetting f false t' = some (c, ty0, e) → ∃ w w' pt c0 e0,
      readAt σ.toRelSetting f false t = some (c0, ty, e0) ∧ c0.value? = some w ∧ c = .value w' ∧ ty0 = ty' ∧
      o.part σ w ty = some (pt, ty') ∧ w.at? pt = some w' ∧
      Sub σ E.labels I v ((p ++ [s]).map (Der.Step.val I.val)) w' ty' := by
    intro c ty0 e hr
    obtain ⟨hin, hb⟩ := hread _ hr
    obtain ⟨⟨c0, t0, e0⟩, h1, h2⟩ := rel_bind_some hb
    obtain ⟨hpl, rfl, hw⟩ := A.read _ _ _ h1
    obtain ⟨w, w', pt, h3, h4, h5, h6⟩ := step_some hpl h2
    have := hel _ _ _ h5
    subst this
    refine ⟨w, w', pt, c0, e0, h1, h3, h4, rfl, h5, h6, fun q => ?_⟩
    rw [List.map_append, List.append_assoc]
    show I.mem v (p.map (Der.Step.val I.val) ++ (s.val I.val :: q)) = _
    rw [(hw w h3).1 (s.val I.val :: q)]
    exact leaf_step (ho hin) h5 h6
  have rd : ∀ (sure typed : Bool), sure = ((σ.range ty').isSome && r.typed) → typed = r.typed →
      ∀ c ty0 e, readAt σ.toRelSetting f false t' = some (c, ty0, e) → Plain c ∧ ty0 = ty' ∧
        ∀ w, c.value? = some w → Sub σ E.labels I v ((p ++ [s]).map (Der.Step.val I.val)) w ty' ∧
          (sure = true → ∃ b s z, w = .int b s z) ∧ (typed = true → σ.typed w ty' = true) := by
    intro sure typed e1 e2 c ty0 e hr
    obtain ⟨w, w', pt, c0, e0, h1, h2, rfl, h4, h5, h6, h7⟩ := reach c ty0 e hr
    refine ⟨Or.inr ⟨w', rfl⟩, h4, fun u hu => ?_⟩
    cases (show some w' = some u from hu)
    have ht : r.typed = true → σ.typed w' ty' = true := fun ht =>
      part_typed laws (((A.read _ _ _ h1).2.2 w h2).2.2 ht) h5 h6
    refine ⟨h7, fun hsu => ?_, fun hty => ht (e2 ▸ hty)⟩
    rw [e1, Bool.and_eq_true] at hsu
    obtain ⟨⟨lo, hi⟩, hr'⟩ := Option.isSome_iff_exists.1 hsu.1
    obtain ⟨b, s, z, hz, _⟩ := laws.ranges w' ty' lo hi (ht hsu.2) hr'
    exact ⟨b, s, z, hz⟩
  unfold Res.step at h
  dsimp only at h
  split at h
  · next hn =>
    cases h
    refine ⟨⟨hval, rd _ _ rfl rfl, fun hn' => ?_⟩, fun l hl => ?_⟩
    · rw [hn'] at hn
      cases hn
    · cases hl
  · next hn =>
    split at h
    · next hty =>
      obtain ⟨cs, hcs, h⟩ := bind_ok h
      obtain ⟨fs, hfs, h⟩ := bind_ok h
      cases pure_ok h
      -- where the needs hold, the step reaches a value of its type
      have give : ∀ ds, (both r.need inner).map (· ++ cs) = some ds → (∀ d ∈ ds, d.holds I) →
          ∃ w', readAt σ.toRelSetting f false t' = some (.value w', ty', (readAt σ.toRelSetting f false t').any (·.2.2)) ∧
            σ.typed w' ty' = true := by
        intro ds hds hh
        obtain ⟨ds', h1, rfl⟩ := Option.map_eq_some_iff.1 hds
        obtain ⟨x, y, hx, hy, rfl⟩ := both_some h1
        have hin := hinner (by simpa using hn) y hy fun d hd => hh d (by simp [hd])
        obtain ⟨c, e, w, h2, h3, _⟩ := A.need (by simpa using hn) x hx fun d hd => hh d (by simp [hd])
        obtain ⟨hpl, _, hw⟩ := A.read _ _ _ h2
        obtain ⟨hsub, _, htw⟩ := hw w h3
        obtain ⟨⟨pt, el⟩, hp⟩ := Option.isSome_iff_exists.1
          (hconds cs hcs (fun d hd => hh d (by simp [hd])) hin w (htw hty) hsub)
        have := hel _ _ _ hp
        subst this
        obtain ⟨w', ha⟩ := Option.isSome_iff_exists.1 (laws.part_present ty el w o pt (htw hty) hp)
        have h4 : readAt σ.toRelSetting f false t' = some (.value w', el, e) := by
          rw [hback hin, h2]
          exact step_back e hpl h3 hp ha
        exact ⟨w', by rw [h4]; rfl, part_typed laws (htw hty) hp ha⟩
      refine ⟨⟨hval, rd _ _ rfl hty.symm, fun _ ds hds hh => ?_⟩, fun l hl => ?_⟩
      · obtain ⟨w', h1, h2⟩ := give ds hds hh
        exact ⟨_, _, w', h1, rfl, inTypeRange_of_typed laws h2⟩
      · rcases List.mem_append.1 hl with hl | hl
        · exact D.2 l hl
        · unfold partFacts at hfs
          split at hfs
          · next ds hds =>
            obtain ⟨rs, hrs, hfs⟩ := bind_ok hfs
            obtain ⟨ps, hps, hfs⟩ := bind_ok hfs
            cases pure_ok hfs
            obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
            rw [holds_under]
            intro hh
            obtain ⟨w', h1, h2⟩ := give ds hds hh
            obtain ⟨_, _, h3⟩ := rd _ _ rfl rfl _ _ _ h1
            have hsub := (h3 w' rfl).1
            rcases List.mem_append.1 hm with hm | hm
            · exact rangeFacts_hold laws R hrs h2 hsub m hm
            · exact presentFacts_hold laws R hps h2 hsub m hm
          · cases hfs
            cases hl
    · next hty =>
      obtain ⟨a, ha, h⟩ := bind_ok h
      cases pure_ok h
      have hty' : r.typed = false := by simpa using hty
      refine ⟨⟨hval, rd _ _ rfl hty'.symm, fun _ ds hds hh => ?_⟩, D.2⟩
      obtain ⟨ds', h1, rfl⟩ := Option.map_eq_some_iff.1 hds
      obtain ⟨x, y, hx, hy, rfl⟩ := both_some h1
      have hin := hinner (by simpa using hn) y hy fun d hd => hh d (by simp [hd])
      obtain ⟨c, e, w, h2, h3, _⟩ := A.need (by simpa using hn) x hx fun d hd => hh d (by simp [hd])
      obtain ⟨hpl, _, hw⟩ := A.read _ _ _ h2
      have hsub := (hw w h3).1
      have hone : I.val a = 1 := holds_isOne.1 (hh (isOne a) (by simp))
      obtain ⟨n, hnl, hr⟩ := endAt_ok ha
      rw [R.read hr, List.map_append, List.map_append, List.append_assoc] at hone
      have h4 := hsub (s.val I.val :: [.sel n])
      have hl := labelAt_spec hnl
      rw [show I.mem v (p.map (Der.Step.val I.val) ++ ([s].map (Der.Step.val I.val) ++
        [Der.Step.sel n].map (Der.Step.val I.val))) = leaf σ E.labels (s.val I.val :: [.sel n]) w ty from h4] at hone
      simp only [leaf, ho hin] at hone
      cases hp : o.part σ w ty with
      | none =>
        rw [hp] at hone
        cases hone
      | some q =>
        obtain ⟨pt, el⟩ := q
        have := hel _ _ _ hp
        subst this
        rw [hp] at hone
        dsimp only at hone
        cases hat : w.at? pt with
        | none =>
          rw [hat] at hone
          cases hone
        | some w' =>
          rw [hat] at hone
          dsimp only at hone
          have hne : partStep E.labels (PathVal.sel n) = none := by simp only [partStep, hl]
          rw [hne] at hone
          simp only [List.isEmpty_nil, ↓reduceIte, endLeaf, hl] at hone
          refine ⟨.value w', e, w', ?_, rfl, ?_⟩
          · rw [hback hin, h2]
            exact step_back e hpl h3 hp hat
          · cases hr2 : inTypeRange σ (.owned w') el with
            | true => rfl
            | false =>
              rw [hr2] at hone
              cases hone

/-! ## Terms -/

theorem add_den {a b : Term} {x y : Res σ} {e e' : Affine} (X : NumDen C f I x e a) (Y : NumDen C f I y e' b)
    (t : Term) (g : Int → Int → Int) (e'' : Affine) (fs : List Lit)
    (ht : evalVal σ.toRelSetting f t =
      match (evalVal σ.toRelSetting f a).bind Val.asInt, (evalVal σ.toRelSetting f b).bind Val.asInt with
      | some m, some n => some (.int (g m n))
      | _, _ => none)
    (he : ∀ m n, evalInt σ.toRelSetting f a = some m → evalInt σ.toRelSetting f b = some n →
      e.eval I.val = m → e'.eval I.val = n → e''.eval I.val = g m n) (hf : ∀ l ∈ fs, l.holds I) :
    Den E C f I ⟨.num e'', true, true, x.needs y, fs⟩ t := by
  refine ⟨⟨fun v hv => ?_, fun hn _ ds hds hh => ?_⟩, hf⟩
  · rw [ht] at hv
    split at hv
    · next m n hm hn =>
      cases hv
      refine ⟨fun _ => ⟨_, rfl⟩, fun z hz => ?_⟩
      cases hz
      obtain ⟨u, hu, hu'⟩ := rel_bind_some hm
      obtain ⟨u2, hu2, hu2'⟩ := rel_bind_some hn
      have a1 : u = .int m := by
        cases u with
        | int k => cases (show some k = some m from hu'); rfl
        | other _ => cases hu'
      have a2 : u2 = .int n := by
        cases u2 with
        | int k => cases (show some k = some n from hu2'); rfl
        | other _ => cases hu2'
      exact he m n hm hn ((X.val _ hu).2 m a1) ((Y.val _ hu2).2 n a2)
    · cases hv
  · unfold Res.needs at hds
    split at hds
    · next hs =>
      rw [Bool.and_eq_true] at hs
      obtain ⟨p, q, hp, hq, rfl⟩ := both_some hds
      obtain ⟨m, hm⟩ := X.need hn hs.1 p hp fun d hd => hh d (List.mem_append_left _ hd)
      obtain ⟨n, hn'⟩ := Y.need hn hs.2 q hq fun d hd => hh d (List.mem_append_right _ hd)
      exact ⟨g m n, by rw [ht, hm, hn']; rfl⟩
    · cases hds

/-! ### The one spelling of a row -/

theorem checkedIn_spec {t : Term} {c : String × String × String} (h : c ∈ E.checkedIn t) :
    c.2.2 = E.st.scalarBase c.1 c.2.1 ∧ E.st.scalarBase c.1 c.2.1 ≠ c.1 ∧ c.1 ∈ evaluated t ∧
      ∃ k ty typed, E.nameAt C c.1 = some (k, ty, typed) := by
  obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
  split at h
  · next nm y s m ty node =>
    split at h
    · cases h
    · next ne =>
      cases h
      refine ⟨rfl, ne, hx, ?_⟩
      unfold Env.nameAt
      rw [node]
      exact ⟨_, _, _, rfl⟩
  · cases h

/-- Where a row has a value, each checked observation it reads is there. -/
theorem Reading.checked_there (R : Reading E C f I) {t : Term} {v : Val}
    (free : ∀ c ∈ E.checkedIn t, C.bound.lookup c.1 = none) (h : evalVal σ.toRelSetting f t = some v) :
    ∀ c ∈ E.checkedIn t, ∃ e w, f.lookup c.1 = some e ∧ e.held = .owned w := by
  intro c hc
  obtain ⟨_, ne, used, _⟩ := checkedIn_spec (C := C) hc
  exact val_has t v h c.1 used (R.chosen ne).1 (by rw [R.bound, free c hc]; rfl)

mutual
theorem measured_evaluated : ∀ (t : Term) {c : String × String}, c ∈ measuredIn t → c.1 ∈ evaluated t
  | .measure (.name x) m, c, h => by
    simp only [measuredIn, List.mem_singleton] at h
    subst h
    simp only [evaluated, List.mem_singleton]
  | .measure (.field t f) _, _, h => measured_evaluated (.field t f) h
  | .measure (.payload t v f) _, _, h => measured_evaluated (.payload t v f) h
  | .measure (.measure t m) _, _, h => measured_evaluated (.measure t m) h
  | .measure (.index a b) _, _, h => measured_evaluated (.index a b) h
  | .measure (.add a b) _, _, h => measured_evaluated (.add a b) h
  | .measure (.sub a b) _, _, h => measured_evaluated (.sub a b) h
  | .measure (.mul a b) _, _, h => measured_evaluated (.mul a b) h
  | .measure (.row q tys args) _, _, h => measured_evaluated (.row q tys args) h
  | .measure (.lit ..) _, _, h | .measure (.flt ..) _, _, h | .measure (.entry _) _, _, h
  | .measure (.deref _) _, _, h => by simp [measuredIn] at h
  | .field t _, _, h => by
    simp only [measuredIn] at h
    simpa only [evaluated] using measured_evaluated t h
  | .payload t _ _, _, h => by
    simp only [measuredIn] at h
    simpa only [evaluated] using measured_evaluated t h
  | .index a b, _, h | .add a b, _, h | .sub a b, _, h | .mul a b, _, h => by
    simp only [measuredIn, List.mem_append] at h
    simp only [evaluated, List.mem_append]
    exact h.imp (measured_evaluated a) (measured_evaluated b)
  | .row _ _ args, _, h => by
    simp only [measuredIn] at h
    simpa only [evaluated] using measuredEach_evaluated args h
  | .name _, _, h | .lit .., _, h | .flt .., _, h | .entry _, _, h | .deref _, _, h => by
    simp [measuredIn] at h

theorem measuredEach_evaluated : ∀ (ts : Terms) {c : String × String}, c ∈ measuredEach ts → c.1 ∈ evaluatedEach ts
  | .nil, _, h => by simp [measuredEach] at h
  | .cons t r, _, h => by
    simp only [measuredEach, List.mem_append] at h
    simp only [evaluatedEach, List.mem_append]
    exact h.imp (measured_evaluated t) (measuredEach_evaluated r)
end

/-- A measure read of another name than its own is of a checked observation. -/
theorem checkedIn_of {t : Term} {x m : String} (used : x ∈ evaluated t) (ne : E.st.scalarBase x m ≠ x) :
    (x, m, E.st.scalarBase x m) ∈ E.checkedIn t := by
  refine List.mem_filterMap.2 ⟨x, used, ?_⟩
  have ne' := ne
  unfold State.scalarBase at ne'
  split at ne'
  · next node =>
    split at ne'
    · next checks =>
      simp only [Bool.and_eq_true, beq_iff_eq] at checks
      obtain ⟨⟨⟨rfl, _⟩, _⟩, _⟩ := checks
      rw [node]
      exact ite_eq_right ne
    · exact absurd rfl ne'
  · exact absurd rfl ne'

/-- Each checked measure is that of its version then, and each read of a place
that of the first such read, so the one spelling has the row's value. -/
theorem Reading.rowKey_value (R : Reading E C f I) {t : Term}
    (free : ∀ c ∈ E.checkedIn t, C.bound.lookup c.1 = none ∧ C.bound.lookup c.2.2 = none)
    (named : ∀ c ∈ E.rowReads t, C.bound.lookup c.1 = none ∧ C.bound.lookup c.2.2 = none)
    (there : ∀ c ∈ E.checkedIn t, ∃ e w, f.lookup c.1 = some e ∧ e.held = .owned w) :
    evalVal σ.toRelSetting f (E.rowKey t) = evalVal σ.toRelSetting f t := by
  refine ContractMeasures.number_agrees (fun b hb => ?_) t
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  obtain ⟨f1, f2⟩ := named c hc
  obtain ⟨⟨x, m⟩, used, rfl⟩ := List.mem_map.1 hc
  dsimp only at f1 f2 ⊢
  have b1 : f.bound.lookup x = none := by rw [R.bound, f1]; rfl
  have b2 : f.bound.lookup (E.alike (E.st.scalarBase x m)) = none := by rw [R.bound, f2]; rfl
  by_cases ne : E.st.scalarBase x m = x
  · rw [ne] at b2 ⊢
    have same := R.alike (m := m) b1 b2
    exact ⟨same.1, fun _ => same.2, rfl⟩
  · have mem := checkedIn_of (measured_evaluated t used) ne
    obtain ⟨e, w, look, held⟩ := there _ mem
    have b3 : f.bound.lookup (E.st.scalarBase x m) = none := by rw [R.bound, (free _ mem).2]; rfl
    have both := (R.chosen ne).2 e w b1 b3 look held
    have same := R.alike (m := m) b3 b2
    exact ⟨same.1.trans both.1, fun _ => same.2.trans both.2, rfl⟩

theorem Reading.checked_one (R : Reading E C f I) {t : Term} {c : String × String × String}
    (hc : c ∈ E.checkedIn t) (free : C.bound.lookup c.1 = none) {e : RootEntry σ.toRelSetting} {w : Owned}
    (look : f.lookup c.1 = some e) (held : e.held = .owned w) {a : Der.Atom} (h : E.exAt c.1 = .ok a) :
    I.val a = 1 := by
  obtain ⟨_, ne, _, _⟩ := checkedIn_spec (C := C) hc
  have hb : f.bound.lookup c.1 = none := by rw [R.bound, free]; rfl
  have read : readAt σ.toRelSetting f false (.name c.1) = some (.held e.root e.held, e.ty, false) := by
    simp only [readAt, hb, look]
  exact (R.selected ne read (w := w) (by rw [held]; rfl)).1 a h

theorem opaque_free {t : Term} {e : Affine} (h : opaqueTerm E C t = .ok e) :
    (∃ a, E.key (.term (E.rowKey t)) = .ok a ∧ Affine.var a = e) ∧
      ((E.rowKey t).names.any fun x => (C.bound.lookup x).isSome) = false ∧
      (∀ c ∈ E.checkedIn t, C.bound.lookup c.1 = none ∧ C.bound.lookup c.2.2 = none) ∧
      ∀ c ∈ E.rowReads t, C.bound.lookup c.1 = none ∧ C.bound.lookup c.2.2 = none := by
  unfold opaqueTerm at h
  split at h
  · cases h
  · next hb =>
    have all : ∀ x ∈ (E.rowKey t).names ++ (E.checkedIn t ++ E.rowReads t).flatMap (fun c => [c.1, c.2.2]),
        C.bound.lookup x = none := by
      intro x hx
      cases hl : C.bound.lookup x with
      | none => rfl
      | some a => exact absurd (List.any_eq_true.2 ⟨x, hx, by rw [hl]; rfl⟩) hb
    have each : ∀ c ∈ E.checkedIn t ++ E.rowReads t, C.bound.lookup c.1 = none ∧ C.bound.lookup c.2.2 = none :=
      fun c hc => ⟨all _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, List.mem_cons_self⟩)),
        all _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, List.mem_cons_of_mem _ List.mem_cons_self⟩))⟩
    refine ⟨map_ok h, ?_, fun c hc => each c (List.mem_append_left _ hc),
      fun c hc => each c (List.mem_append_right _ hc)⟩
    rw [List.any_eq_false]
    intro x hx some'
    rw [all x (List.mem_append_left _ hx)] at some'
    cases some'

theorem opaque_den (R : Reading E C f I) {t : Term} {e : Affine} (h : opaqueTerm E C t = .ok e) :
    ∀ z, evalInt σ.toRelSetting f t = some z → e.eval I.val = z := by
  obtain ⟨⟨a, ha, rfl⟩, hb, free, named⟩ := opaque_free h
  intro z hz
  rw [Der.Affine.eval_var]
  obtain ⟨v, hv, _⟩ := rel_bind_some hz
  refine R.term ha hb z ?_
  unfold evalInt
  rw [R.rowKey_value free named (R.checked_there (fun c hc => (free c hc).1) hv)]
  exact hz

theorem listMapM_each {α β : Type} {g : α → Tr σ β} : ∀ {xs : List α} {ys : List β}, xs.mapM g = .ok ys →
    ∀ x ∈ xs, ∃ y ∈ ys, g x = .ok y
  | [], _, _, _, hx => by cases hx
  | x :: xs, ys, h, x', hx => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨zs, hzs, h⟩ := bind_ok h
    cases pure_ok h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, List.mem_cons_self, hy⟩
    · obtain ⟨z, hz, eq⟩ := listMapM_each hzs x' hx
      exact ⟨z, List.mem_cons_of_mem _ hz, eq⟩

/-- What a row needs says that its one spelling is an integer and that each
checked observation is there, which make the row that integer. -/
theorem opaque_made (R : Reading E C f I) {t : Term} {e : Affine} {need : Option (List Lit)} {ds : List Lit}
    (h : opaqueTerm E C t = .ok e) (hn : C.needs = true) (hneed : opaqueNeed E C t = .ok need)
    (hds : need = some ds) (hh : ∀ d ∈ ds, d.holds I) : ∃ z, evalInt σ.toRelSetting f t = some z := by
  obtain ⟨_, hb, free, named⟩ := opaque_free h
  unfold opaqueNeed at hneed
  rw [ite_eq_left hn] at hneed
  obtain ⟨a, ha, hneed⟩ := bind_ok hneed
  obtain ⟨es, hes, hneed⟩ := bind_ok hneed
  cases pure_ok hneed
  cases hds
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((R.made ha hb).1 (holds_isOne.1 (hh _ List.mem_cons_self)))
  have there : ∀ c ∈ E.checkedIn t, ∃ e w, f.lookup c.1 = some e ∧ e.held = .owned w := by
    intro c hc
    obtain ⟨_, _, _, k, ty, typed, node⟩ := checkedIn_spec (C := C) hc
    refine R.here (free c hc).1 node ?_
    cases supplied : E.madeChecked c.1 with
    | true =>
      unfold Env.madeChecked at supplied
      have mem := (Bool.and_eq_true_iff.1 supplied).1
      exact .inr (.inr (.inr (.inl (by simpa using mem))))
    | false =>
      obtain ⟨l, hl, exists'⟩ := listMapM_each hes c (List.mem_filter.2 ⟨hc, by rw [supplied]; rfl⟩)
      obtain ⟨b, atom, rfl⟩ := map_ok exists'
      exact .inr (.inr (.inr (.inr ⟨b, atom, holds_exists.1 (hh _ (List.mem_cons_of_mem _ hl))⟩)))
  refine ⟨z, ?_⟩
  unfold evalInt at hz ⊢
  rw [← R.rowKey_value free named there]
  exact hz

theorem name_den (R : Reading E C f I) {x : String} {r : Res σ}
    (h : termTr E C (.name x) = .ok r) : Den E C f I r (.name x) := by
  unfold termTr at h
  cases hb : C.bound.lookup x with
  | some a =>
    rw [hb] at h
    cases h
    have hf : f.bound.lookup x = some (I.val a) := by rw [R.bound, hb]; rfl
    have hv : evalVal σ.toRelSetting f (.name x) = some (.int (I.val a)) := by simp only [evalVal, hf]
    refine ⟨⟨fun v h => ?_, fun _ _ _ _ _ => ⟨_, hv⟩⟩, fun l hl => by cases hl⟩
    rw [hv] at h
    cases h
    exact ⟨fun _ => ⟨_, rfl⟩, fun z hz => by cases hz; exact Der.Affine.eval_var _ _⟩
  | none =>
    rw [hb] at h
    dsimp only at h
    have hf : f.bound.lookup x = none := by rw [R.bound, hb]; rfl
    cases hn : E.nameAt C x with
    | none =>
      rw [hn] at h
      dsimp only at h
      split at h
      · next ty z hc =>
        cases h
        have hv := R.const hb hn hc
        refine ⟨⟨fun v h => ?_, fun _ _ _ _ _ => ⟨_, hv⟩⟩, fun l hl => by cases hl⟩
        rw [hv] at h
        cases h
        exact ⟨fun _ => ⟨_, rfl⟩, fun z hz => by cases hz; exact Der.Affine.eval_ofConst _ _⟩
      · cases h
    | some q =>
      obtain ⟨k, ty, typed⟩ := q
      rw [hn] at h
      dsimp only at h
      obtain ⟨v, hv, h⟩ := bind_ok h
      obtain ⟨need, hneed, h⟩ := bind_ok h
      cases pure_ok h
      obtain ⟨hcon, hname⟩ := R.name hb hn
      have hcr : constRead σ.toRelSetting f false x = none := by simp only [constRead, hcon]
      have hrd : readAt σ.toRelSetting f false (.name x) =
          (f.lookup x).map fun e => (.held e.root e.held, e.ty, false) := by
        simp only [readAt, hf]
        cases f.lookup x with
        | none => exact hcr
        | some e => rfl
      refine ⟨⟨?_, fun c ty0 e h => ?_, fun hns ds hds hh => ?_⟩, fun l hl => by cases hl⟩
      · rw [hrd]
        simp only [evalVal, hf]
        cases hl : f.lookup x with
        | none => simp only [hcr, hcon, Option.map_none, Option.bind_none, relValueOf] <;> rfl
        | some e => cases hh : e.held <;> simp [relValueOf, Cursor.value?, hh]
      · rw [hrd] at h
        obtain ⟨e', h1, h2⟩ := rel_map_some h
        cases h2
        obtain ⟨h3, h4⟩ := hname e' h1
        refine ⟨Or.inl ⟨_, _, rfl⟩, h3, fun w hw => ?_⟩
        have hw' : e'.held = .owned w := by
          cases hh : e'.held with
          | owned u =>
            rw [hh] at hw
            cases (show some u = some w from hw)
            rfl
          | ref _ _ => rw [hh] at hw; cases hw
          | range _ _ _ => rw [hh] at hw; cases hw
        obtain ⟨h5, h6, h7⟩ := h4 w hw'
        refine ⟨h7 v hv, fun hsu => ?_, h6⟩
        obtain ⟨⟨lo, hi⟩, hr⟩ := Option.isSome_iff_exists.1 hsu
        unfold inTypeRange at h5
        rw [hr] at h5
        cases w with
        | int b s z => exact ⟨b, s, z, rfl⟩
        | _ => cases h5
      · cases hds
        have hex : ∃ e w, f.lookup x = some e ∧ e.held = .owned w := by
          refine R.here hb hn ?_
          unfold nameNeed at hneed
          split at hneed
          · next hc =>
            simp only [Bool.or_eq_true, hns, Bool.not_true, Bool.false_eq_true, or_false,
              List.contains_iff_mem] at hc
            rcases hc with ((hc | hc) | hc) | hc
            · exact Or.inl hc
            · exact Or.inr (Or.inl hc)
            · exact Or.inr (Or.inr (Or.inl hc))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 hc).1))))
          · obtain ⟨a, ha, rfl⟩ := map_ok hneed
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, holds_exists.1 (hh _ (List.mem_singleton.2 rfl))⟩)))
        obtain ⟨e, w, h1, h2⟩ := hex
        obtain ⟨h3, h4⟩ := hname e h1
        exact ⟨.held e.root e.held, false, w, by rw [hrd, h1, ← h3]; rfl, by rw [h2]; rfl, (h4 w h2).1⟩

/-- The slot a subscript inside a value's length selects. -/
theorem slot_conds (laws : StateLaws σ) (R : Reading E C f I) {v : Nat} {p : List Der.Step} {e : Affine}
    {ty el : σ.Ty} {cs : List Lit} (h : slotConds E C v p ty e = .ok cs) (hh : ∀ d ∈ cs, d.holds I)
    (he : σ.element ty = some el) {w : Owned} (ht : σ.typed w ty = true)
    (hs : Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) :
    ((ObservationStep.index (e.eval I.val)).part σ w ty).isSome = true := by
  unfold slotConds at h
  obtain ⟨a, ha, h⟩ := bind_ok h
  cases pure_ok h
  obtain ⟨n, hn, _⟩ := laws.measure_present ty "len" w ht (laws.element_len ty el he)
  have h1 := R.lengthAt ha hs
  rw [hn] at h1
  have whole : σ.selectsElement ty = true := by
    cases hs : σ.selectsElement ty with
    | true => rfl
    | false =>
      have := hh (.le (Der.Affine.ofConst 1)) (List.mem_append_left _ (by rw [hs]; exact List.mem_cons_self))
      simp only [Lit.holds, Der.Affine.eval_ofConst] at this
      omega
  have h2 := hh _ (List.mem_append_right _ List.mem_cons_self)
  have h3 := hh _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.add_def, Der.Affine.eval_sub, Der.Affine.eval_add,
    Der.Affine.eval_var, Der.Affine.eval_ofConst, h1, Option.getD_some] at h2 h3
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (laws.slot_inside ty el w (e.eval I.val) n ht he whole hn
    (by omega) (by omega))
  simp only [ObservationStep.part, he, hk, Option.isSome_some]

theorem tag_conds (laws : StateLaws σ) (R : Reading E C f I) {v : Nat} {p : List Der.Step} {n : Nat}
    {ty : σ.Ty} {vn fl : String} {e : Nat × σ.Ty} {cs : List Lit} (h : tagConds E C v p n = .ok cs)
    (hh : ∀ d ∈ cs, d.holds I) (hv : (σ.variants ty).bind (indexIn vn) = some n)
    (hp : σ.payloadField ty vn fl = some e) {w : Owned} (ht : σ.typed w ty = true)
    (hs : Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) :
    ((ObservationStep.payload vn fl).part σ w ty).isSome = true := by
  unfold tagConds at h
  obtain ⟨a, ha, h⟩ := bind_ok h
  cases pure_ok h
  obtain ⟨vs, hvs, hi⟩ := rel_bind_some hv
  obtain ⟨hp', t, ps, rfl, _⟩ := laws.variants w ty vs ht hvs
  have h1 := R.tag ha hs
  have h2 := hh _ (List.mem_singleton.2 rfl)
  simp only [Der.variantLit, ↓reduceIte, Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub,
    Der.Affine.eval_var, Der.Affine.eval_ofConst, h1, Owned.tag?, Option.getD_some] at h2
  have h3 : t = n := by omega
  simp [ObservationStep.part, hvs, hp, Owned.tag?, hi, h3]

theorem measure_den (laws : StateLaws σ) (R : Reading E C f I) {t : Term} {m : String} {r r' : Res σ}
    (hr : termTr E C t = .ok r) (D : Den E C f I r t) (h : termTr E C (.measure t m) = .ok r') :
    Den E C f I r' (.measure t m) := by
  unfold termTr at h
  rw [hr] at h
  obtain ⟨r0, h0, h⟩ := bind_ok h
  cases h0
  cases hs : r.shape with
  | num e => rw [hs] at h; cases h
  | «at» v p ty =>
    rw [hs] at h
    dsimp only at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨need, hneed, h⟩ := bind_ok h
    cases pure_ok h
    have A := D.part hs
    -- a value whose measure the term is
    have hm : ∀ c e w, readAt σ.toRelSetting f false t = some (c, ty, e) → c.value? = some w →
        evalVal σ.toRelSetting f (.measure t m) = (σ.measure ty m w).map Val.int := by
      intro c e w h1 h2
      obtain ⟨hpl, _, _⟩ := A.read _ _ _ h1
      simp only [evalVal, h1]
      rcases hpl with ⟨rt, hd, rfl⟩ | ⟨u, rfl⟩
      · simp only [Cursor.measure, h2, Option.bind_some]
      · simp only [Cursor.measure, h2, Option.bind_some]
    refine ⟨⟨fun x hx => ?_, fun hn _ ds hds hh => ?_⟩, D.2⟩
    · cases h1 : readAt σ.toRelSetting f false t with
      | none => simp [evalVal, h1] at hx
      | some q =>
        obtain ⟨c, ty0, e⟩ := q
        obtain ⟨hpl, rfl, hw⟩ := A.read _ _ _ h1
        cases h2 : c.value? with
        | none =>
          simp only [evalVal, h1] at hx
          rcases hpl with ⟨rt, hd, rfl⟩ | ⟨u, rfl⟩
          · simp only [Cursor.measure, h2, Option.bind_none, Option.map_none] at hx
            cases hx
          · cases h2
        | some w =>
          rw [hm c e w h1 h2] at hx
          obtain ⟨z, hz, rfl⟩ := rel_map_some hx
          refine ⟨fun _ => ⟨z, rfl⟩, fun z' hz' => ?_⟩
          cases hz'
          rw [Der.Affine.eval_var]
          exact R.measureAt ha h1 h2 hz (hw w h2).1
    · unfold measureNeed at hneed
      rw [hn] at hneed
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hneed
      split at hneed
      · next hty =>
        cases hneed
        dsimp only at hds
        split at hds
        · next hhm =>
          obtain ⟨c, e, w, h1, h2, _⟩ := A.need hn ds hds hh
          obtain ⟨z, hz, _⟩ := laws.measure_present ty m w (((A.read _ _ _ h1).2.2 w h2).2.2 hty) hhm
          exact ⟨z, by rw [hm c e w h1 h2, hz]; rfl⟩
        · cases hds
      · split at hneed
        · next x hx =>
          have base : ∃ ds', r.need = some ds' ∧ ∀ d ∈ ds', d.holds I := by
            split at hneed
            · obtain ⟨_, _, h⟩ := bind_ok hneed
              obtain ⟨_, _, h⟩ := bind_ok h
              obtain ⟨_, _, rfl⟩ := map_ok h
              obtain ⟨ds', h1, rfl⟩ := Option.map_eq_some_iff.1 hds
              exact ⟨ds', h1, fun d hd => hh d (List.mem_append_left _ hd)⟩
            · cases hneed
              exact ⟨ds, hds, hh⟩
          obtain ⟨ds', hd, held⟩ := base
          obtain ⟨c, e, w, h1, h2, _⟩ := A.need hn ds' hd held
          obtain ⟨rfl, ne⟩ := checkedSource_some hx
          obtain ⟨_, z, hz, _⟩ := R.selected ne h1 h2
          exact ⟨z, by rw [hm c e w h1 h2, hz]; rfl⟩
        · obtain ⟨b, hb, rfl⟩ := map_ok hneed
          obtain ⟨ds', h1, rfl⟩ := Option.map_eq_some_iff.1 hds
          obtain ⟨c, e, w, h2, h3, _⟩ := A.need hn ds' h1 fun d hd => hh d (List.mem_append_left _ hd)
          have h4 := holds_isOne.1 (hh (isOne b) (List.mem_append_right _ (List.mem_singleton.2 rfl)))
          rw [R.measured hb ((A.read _ _ _ h2).2.2 w h3).1] at h4
          cases hz : σ.measure ty m w with
          | none => rw [hz] at h4; cases h4
          | some z => exact ⟨z, by rw [hm c e w h2 h3, hz]; rfl⟩

/-- A term's translation has the term's value. -/
theorem termTr_den (laws : StateLaws σ) (R : Reading E C f I) :
    ∀ (t : Term) (r : Res σ), termTr E C t = .ok r → Den E C f I r t
  | .lit b s z, r, h => by
    unfold termTr at h
    cases h
    refine ⟨⟨fun v h => ?_, fun _ _ _ _ _ => ⟨z, rfl⟩⟩, fun l hl => by cases hl⟩
    cases h
    exact ⟨fun _ => ⟨_, rfl⟩, fun z hz => by cases hz; exact Der.Affine.eval_ofConst _ _⟩
  | .flt .., _, h => by unfold termTr at h; cases h
  | .name x, r, h => name_den R h
  | .field t fl, r', h => by
    unfold termTr at h
    obtain ⟨r, hr, h⟩ := bind_ok h
    have D := termTr_den laws R t r hr
    cases hs : r.shape with
    | num e => rw [hs] at h; cases h
    | «at» v p ty =>
      rw [hs] at h
      dsimp only at h
      split at h
      · next i ty' hf =>
        obtain ⟨n, hn, h⟩ := bind_ok h
        have hl := labelAt_spec (label_ok hn)
        refine step_den (o := .field fl) (inn := True) laws R D hs (rel_evalVal_field _ f t fl)
          (fun x hx => ⟨trivial, by rw [← hx, rel_readAt_field]; rfl⟩) (fun _ => rel_readAt_field _ f false t fl)
          (fun _ => by simp only [Der.Step.val, partStep, hl]) (fun w pt el hp => ?_) (fun _ _ _ _ => trivial)
          (fun cs _ _ _ w _ _ => ?_) h
        · simp only [ObservationStep.part, hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
          exact hp.2.symm
        · simp only [ObservationStep.part, hf, Option.map_some, Option.isSome_some]
      · cases h
  | .payload t vn fl, r', h => by
    unfold termTr at h
    obtain ⟨r, hr, h⟩ := bind_ok h
    have D := termTr_den laws R t r hr
    cases hs : r.shape with
    | num e => rw [hs] at h; cases h
    | «at» v p ty =>
      rw [hs] at h
      dsimp only at h
      split at h
      · next n i ty' hv hf =>
        obtain ⟨k, hn, h⟩ := bind_ok h
        have hl := labelAt_spec (label_ok hn)
        refine step_den (o := .payload vn fl) (inn := True) laws R D hs (rel_evalVal_payload _ f t vn fl)
          (fun x hx => ⟨trivial, by rw [← hx, rel_readAt_payload]; rfl⟩)
          (fun _ => rel_readAt_payload _ f false t vn fl)
          (fun _ => by simp only [Der.Step.val, partStep, hl]) (fun w pt el hp => ?_) (fun _ _ _ _ => trivial)
          (fun cs hcs hh _ w hw hsub => tag_conds laws R hcs hh hv hf hw hsub) h
        simp only [ObservationStep.part, hf] at hp
        split at hp
        · split at hp
          · next hi _ =>
            cases hi
            cases hp
            rfl
          · cases hp
        · cases hp
      · cases h
  | .index t i, r', h => by
    unfold termTr at h
    obtain ⟨r, hr, h⟩ := bind_ok h
    obtain ⟨ri, hri, h⟩ := bind_ok h
    have D := termTr_den laws R t r hr
    have Di := termTr_den laws R i ri hri
    cases hs : r.shape with
    | num e => rw [hs] at h; cases h
    | «at» v p ty =>
      rw [hs] at h
      dsimp only at h
      split at h
      · next ty' he =>
        obtain ⟨e, hne, h⟩ := bind_ok h
        obtain ⟨r1, hstep, h⟩ := bind_ok h
        cases pure_ok h
        have N := Di.num R hne
        have hval : ∀ z, (evalVal σ.toRelSetting f i).bind Val.asInt = some z → e.eval I.val = z := by
          intro z hz
          obtain ⟨u, hu, hu'⟩ := rel_bind_some hz
          cases u with
          | int k =>
            cases (show some k = some z from hu')
            exact (N.val _ hu).2 _ rfl
          | other _ => cases hu'
        refine Den.more ?_ Di.2
        refine step_den (o := .index (e.eval I.val))
          (inn := (evalVal σ.toRelSetting f i).bind Val.asInt = some (e.eval I.val)) laws R D hs
          (rel_evalVal_index _ f t i) (fun x hx => ?_) (fun hin => ?_) (fun _ => rfl) (fun w pt el hp => ?_)
          (fun hn ds hds hh => ?_) (fun cs hcs hh _ w hw hsub => slot_conds laws R hcs hh he hw hsub) hstep
        · cases hz : (evalVal σ.toRelSetting f i).bind Val.asInt with
          | none => simp [readAt, hz] at hx
          | some z =>
            have := hval z hz
            subst this
            refine ⟨rfl, ?_⟩
            rw [← hx]
            simp only [readAt, hz] <;> rfl
        · simp only [readAt, hin] <;> rfl
        · simp only [ObservationStep.part, he] at hp
          split at hp
          · next h1 _ =>
            cases h1
            cases hp
            rfl
          · cases hp
        · split at hds
          · next hsu =>
            obtain ⟨z, hz⟩ := N.need hn hsu ds hds hh
            have h1 : (evalVal σ.toRelSetting f i).bind Val.asInt = some z := by rw [hz]; rfl
            rw [hval z h1]
            exact h1
          · cases hds
      · cases h
  | .measure t m, r', h => by
    have h' := h
    unfold termTr at h'
    obtain ⟨r, hr, _⟩ := bind_ok h'
    exact measure_den laws R hr (termTr_den laws R t r hr) h
  | .add a b, r, h => by
    unfold termTr at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨e, he, h⟩ := bind_ok h
    obtain ⟨e', he', h⟩ := bind_ok h
    cases pure_ok h
    have X := termTr_den laws R a x hx
    have Y := termTr_den laws R b y hy
    refine add_den (X.num R he) (Y.num R he') _ (· + ·) _ _ (by
      simp only [evalVal]
      cases (evalVal σ.toRelSetting f a).bind Val.asInt <;>
        cases (evalVal σ.toRelSetting f b).bind Val.asInt <;> rfl) (fun m n _ _ h1 h2 => ?_)
      fun l hl => (List.mem_append.1 hl).elim (X.2 l) (Y.2 l)
    rw [Der.Affine.add_def, Der.Affine.eval_add, h1, h2]
  | .sub a b, r, h => by
    unfold termTr at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨e, he, h⟩ := bind_ok h
    obtain ⟨e', he', h⟩ := bind_ok h
    cases pure_ok h
    have X := termTr_den laws R a x hx
    have Y := termTr_den laws R b y hy
    refine add_den (X.num R he) (Y.num R he') _ (· - ·) _ _ (by
      simp only [evalVal]
      cases (evalVal σ.toRelSetting f a).bind Val.asInt <;>
        cases (evalVal σ.toRelSetting f b).bind Val.asInt <;> rfl) (fun m n _ _ h1 h2 => ?_)
      fun l hl => (List.mem_append.1 hl).elim (X.2 l) (Y.2 l)
    rw [Der.Affine.sub_def, Der.Affine.eval_sub, h1, h2]
  | .mul a b, r, h => by
    unfold termTr at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨e, he, h⟩ := bind_ok h
    obtain ⟨e', he', h⟩ := bind_ok h
    obtain ⟨e'', he'', h⟩ := bind_ok h
    cases pure_ok h
    have X := termTr_den laws R a x hx
    have Y := termTr_den laws R b y hy
    refine add_den (X.num R he) (Y.num R he') _ (· * ·) _ _ (by
      simp only [evalVal]
      cases (evalVal σ.toRelSetting f a).bind Val.asInt <;>
        cases (evalVal σ.toRelSetting f b).bind Val.asInt <;> rfl) (fun m n h3 h4 h1 h2 => ?_)
      fun l hl => (List.mem_append.1 hl).elim (X.2 l) (Y.2 l)
    unfold mulTr at he''
    split at he''
    · next hc =>
      cases he''
      rw [Der.Affine.eval_scale, h2, ← h1, Der.TheoryProof.eval_of_isConst hc]
    · split at he''
      · next hc =>
        cases he''
        rw [Der.Affine.eval_scale, h1, ← h2, Der.TheoryProof.eval_of_isConst hc, Int.mul_comm]
      · refine opaque_den R he'' _ ?_
        have h3' : (evalVal σ.toRelSetting f a).bind Val.asInt = some m := h3
        have h4' : (evalVal σ.toRelSetting f b).bind Val.asInt = some n := h4
        simp only [evalInt, evalVal, h3', h4']
        rfl
  | .row q tys args, r, h => by
    unfold termTr at h
    obtain ⟨e, he, h⟩ := bind_ok h
    obtain ⟨need, hneed, h⟩ := bind_ok h
    cases pure_ok h
    have N : NumDen C f I ⟨.num e, false, true, need, []⟩ e (.row q tys args) := by
      refine ⟨fun v hv => ⟨fun h => (by cases h), fun z hz => ?_⟩, fun hn _ ds hds hh => ?_⟩
      · refine opaque_den R he z ?_
        rw [hz] at hv
        simp only [evalInt, hv]
        rfl
      · obtain ⟨z, hz⟩ := opaque_made R he hn hneed hds hh
        obtain ⟨u, hu, hu'⟩ := rel_bind_some (show (evalVal σ.toRelSetting f (.row q tys args)).bind Val.asInt = some z
          from hz)
        cases u with
        | int k => exact ⟨k, hu⟩
        | other _ => cases hu'
    exact ⟨N, fun l hl => by cases hl⟩
  | .entry _, _, h => by unfold termTr at h; cases h
  | .deref _, _, h => by unfold termTr at h; cases h

/-! ## What a term's value says of its parts -/

/-- A reading in a context that also asks what terms need. -/
theorem Reading.needed (R : Reading E C f I) : Reading E { C with needs := true } f I where
  read := fun h => R.read h
  selected := R.selected
  chosen := R.chosen
  alike := R.alike
  shared := R.shared
  bound := R.bound
  term := fun h hb => R.term h hb
  made := fun h hb => R.made h hb
  name := fun hb hn => R.name hb hn
  here := fun hb hn => R.here hb hn
  ex := fun hb hn => R.ex hb hn
  const := fun hb hn => R.const hb hn

/-- What a value read is, as a reader knows it. -/
def MadeAs.Fits (k : MadeAs) (w : Owned) : Prop :=
  (k = .int → ∃ b s z, w = .int b s z) ∧ (k = .tag → w.tag?.isSome = true)

theorem last_holds (R : Reading E C f I) {k : MadeAs} {r : Res σ} {t : Term} {ls : List Lit}
    (D : Den E C f I r t) (h : lastMade E C k r = .ok ls) {c : Cursor} {ty0 : σ.Ty} {e : Bool} {w : Owned}
    (h1 : readAt σ.toRelSetting f false t = some (c, ty0, e)) (h2 : c.value? = some w) (hk : k.Fits w) :
    ∀ l ∈ ls, l.holds I := by
  unfold lastMade at h
  split at h
  · cases h
    intro l hl
    cases hl
  · cases hs : r.shape with
    | num _ =>
      rw [hs] at h
      cases h
      intro l hl
      cases hl
    | «at» v p ty =>
      rw [hs] at h
      dsimp only at h
      have hsub := (((D.part hs).read _ _ _ h1).2.2 w h2).1
      unfold partMade at h
      obtain ⟨a, ha, h⟩ := bind_ok h
      have hp := R.present ha hsub
      cases hr : σ.range ty with
      | some q =>
        obtain ⟨lo, up⟩ := q
        rw [hr] at h
        dsimp only at h
        split at h
        · next hi =>
          obtain ⟨x, hx, h⟩ := bind_ok h
          cases pure_ok h
          intro l hl
          rw [List.mem_singleton.1 hl, holds_under]
          intro hh
          obtain ⟨b, s, z, rfl⟩ := hk.1 hi
          have h6 := hsub []
          rw [List.append_nil] at h6
          have h3 : I.val x = z := by
            rw [R.read hx, h6]
            rfl
          have l1 := hh _ List.mem_cons_self
          have l2 := hh _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var,
            Der.Affine.eval_ofConst, h3] at l1 l2
          have h7 : inTypeRange σ (.owned (.int b s z)) ty = true := by
            simp only [inTypeRange, hr, Bool.and_eq_true, decide_eq_true_eq]
            omega
          rw [holds_isOne, hp, h7]
          rfl
        · cases pure_ok h
          intro l hl
          cases hl
      | none =>
        rw [hr] at h
        dsimp only at h
        have whole : inTypeRange σ (.owned w) ty = true → ls = [isOne a] → ∀ l ∈ ls, l.holds I := by
          intro h7 he l hl
          rw [he] at hl
          rw [List.mem_singleton.1 hl, holds_isOne, hp, h7]
          rfl
        cases hv : σ.variants ty with
        | none =>
          rw [hv] at h
          dsimp only at h
          exact whole (by simp only [inTypeRange, hr, hv]) (pure_ok h).symm
        | some vs =>
          cases vs with
          | nil =>
            rw [hv] at h
            dsimp only at h
            exact whole (by simp only [inTypeRange, hr, hv]) (pure_ok h).symm
          | cons v0 vs =>
            rw [hv] at h
            dsimp only at h
            split at h
            · next ht =>
              obtain ⟨x, hx, h⟩ := bind_ok h
              cases pure_ok h
              intro l hl
              rw [List.mem_singleton.1 hl, holds_under]
              intro hh
              have h5 := R.tag hx hsub
              have h6 := hk.2 ht
              cases w with
              | agg hp' tg ps =>
                have h5' : I.val x = (tg : Int) := h5
                have l1 := hh _ List.mem_cons_self
                simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var,
                  Der.Affine.eval_ofConst, h5'] at l1
                have h7 : inTypeRange σ (.owned (.agg hp' tg ps)) ty = true := by
                  simp only [inTypeRange, hr, hv, decide_eq_true_eq]
                  omega
                rw [holds_isOne, hp, h7]
                rfl
              | _ => cases h6
            · cases pure_ok h
              intro l hl
              cases hl

/-- The value a selection's base has. -/
theorem base_value {r : Res σ} {t : Term} {v : Nat} {p : List Der.Step} {ty ty' : σ.Ty} {o : ObservationStep}
    {c : Cursor} {e : Bool} (D : Den E C f I r t) (hs : r.shape = .at v p ty)
    (h : (readAt σ.toRelSetting f false t).bind (stepObs σ.toRelSetting o) = some (c, ty', e)) :
    ∃ w c0 e0 pt, readAt σ.toRelSetting f false t = some (c0, ty, e0) ∧ c0.value? = some w ∧
      evalVal σ.toRelSetting f t = some (Val.ofOwned w) ∧ o.part σ w ty = some (pt, ty') := by
  have A := D.part hs
  obtain ⟨⟨c0, t0, e0⟩, h1, h2⟩ := rel_bind_some h
  obtain ⟨hpl, hty, _⟩ := A.read _ _ _ h1
  subst hty
  obtain ⟨w, w', pt, h3, _, h5, _⟩ := step_some hpl h2
  exact ⟨w, c0, e0, pt, h1, h3, by rw [A.val, h1]; exact valueOf_of h3, h5⟩

theorem part_tagged {w : Owned} {ty : σ.Ty} {vn fl : String} {q : Path × σ.Ty}
    (h : (ObservationStep.payload vn fl).part σ w ty = some q) : w.tag?.isSome = true := by
  simp only [ObservationStep.part] at h
  split at h
  · split at h
    · next ht => exact (Bool.and_eq_true_iff.1 ht).1
    · cases h
  · cases h

/-- What a reader knows of the value a term has. -/
def MadeAs.Of (k : MadeAs) (f : RelFrame σ.toRelSetting) (t : Term) (x : Val) : Prop :=
  (k = .int → ∃ z, x = .int z) ∧
    (k = .tag → ∀ c ty e w, readAt σ.toRelSetting f false t = some (c, ty, e) → c.value? = some w →
      w.tag?.isSome = true)

theorem MadeAs.Of.fits {k : MadeAs} {t : Term} {w : Owned} {c : Cursor} {ty : σ.Ty} {e : Bool}
    (h : k.Of f t (Val.ofOwned w)) (h1 : readAt σ.toRelSetting f false t = some (c, ty, e))
    (h2 : c.value? = some w) : k.Fits w := by
  refine ⟨fun hk => ?_, fun hk => h.2 hk _ _ _ _ h1 h2⟩
  obtain ⟨z, hz⟩ := h.1 hk
  obtain ⟨b, s, hw⟩ := rel_ofOwned_int hz
  exact ⟨b, s, z, hw⟩

theorem MadeAs.of_value (t : Term) (x : Val) : MadeAs.value.Of f t x :=
  ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem MadeAs.of_int (t : Term) (z : Int) : MadeAs.int.Of f t (.int z) :=
  ⟨fun _ => ⟨z, rfl⟩, fun h => (by cases h)⟩

theorem mem_madeAtom {e : Tr σ Der.Atom} {l : Lit} (h : l ∈ madeAtom e) : ∃ a, e = .ok a ∧ l = isOne a := by
  cases e with
  | error _ => exact absurd h List.not_mem_nil
  | ok a => exact ⟨a, rfl, List.mem_singleton.1 h⟩

/-- Where a term has a value, so do the parts along it. -/
theorem madeTr_holds (laws : StateLaws σ) (R : Reading E C f I) :
    ∀ (t : Term) (k : MadeAs) (ls : List Lit), madeTr E C k t = .ok ls →
      ∀ x, evalVal σ.toRelSetting f t = some x → k.Of f t x → ∀ l ∈ ls, l.holds I
  | .name x, _, ls, h, v, hv, _ => by
    unfold madeTr at h
    cases hb : C.bound.lookup x with
    | some a =>
      rw [hb] at h
      cases h
      intro l hl
      cases hl
    | none =>
      rw [hb] at h
      dsimp only at h
      cases hn : E.nameAt C x with
      | none =>
        rw [hn] at h
        cases h
        intro l hl
        cases hl
      | some q =>
        obtain ⟨vk, ty, typed⟩ := q
        rw [hn] at h
        dsimp only at h
        unfold nameNeed at h
        split at h
        · cases h
          intro l hl
          cases hl
        · next hc =>
          obtain ⟨a, ha, rfl⟩ := map_ok h
          intro l hl
          rw [List.mem_singleton.1 hl, holds_exists]
          have hd : defaultHeld σ ty = none := by
            cases hd : defaultHeld σ ty with
            | none => rfl
            | some _ => exact absurd (by simp [hd]) hc
          obtain ⟨hcon, _⟩ := R.name hb hn
          have hf : f.bound.lookup x = none := by rw [R.bound, hb]; rfl
          simp only [evalVal, hf] at hv
          cases hl' : f.lookup x with
          | none => simp [hl', constRead, hcon] at hv
          | some e =>
            cases hh : e.held with
            | owned w => exact R.ex hb hn hd ha e w hl' hh
            | ref _ _ => simp [hl', hh] at hv
            | range _ _ _ => simp [hl', hh] at hv
  | .field t fl, k, ls, h, v, hv, hk => by
    unfold madeTr at h
    obtain ⟨r, hr, h⟩ := bind_ok h
    obtain ⟨l1, h1, h⟩ := bind_ok h
    obtain ⟨l2, h2, h⟩ := bind_ok h
    cases pure_ok h
    rw [rel_evalVal_field] at hv
    obtain ⟨c, ty, e, w, hrd, hw, rfl⟩ := valueOf_some hv
    have hr' := hr
    unfold termTr at hr'
    obtain ⟨r0, hr0, hr'⟩ := bind_ok hr'
    cases hs : r0.shape with
    | num _ => rw [hs] at hr'; cases hr'
    | «at» u p ty0 =>
      obtain ⟨w0, _, _, _, _, _, g3, _⟩ := base_value (o := .field fl) (termTr_den laws R t r0 hr0) hs
        (by rw [← hrd, rel_readAt_field]; rfl)
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact madeTr_holds laws R t .value l1 h1 _ g3 (MadeAs.of_value _ _) l hl
      · exact last_holds R (termTr_den laws R _ r hr) h2 hrd hw (hk.fits hrd hw) l hl
  | .payload t vn fl, k, ls, h, v, hv, hk => by
    unfold madeTr at h
    obtain ⟨r, hr, h⟩ := bind_ok h
    obtain ⟨l1, h1, h⟩ := bind_ok h
    obtain ⟨l2, h2, h⟩ := bind_ok h
    cases pure_ok h
    rw [rel_evalVal_payload] at hv
    obtain ⟨c, ty, e, w, hrd, hw, rfl⟩ := valueOf_some hv
    have hr' := hr
    unfold termTr at hr'
    obtain ⟨r0, hr0, hr'⟩ := bind_ok hr'
    cases hs : r0.shape with
    | num _ => rw [hs] at hr'; cases hr'
    | «at» u p ty0 =>
      obtain ⟨w0, c0, e0, pt, g1, g2, g3, g4⟩ := base_value (o := .payload vn fl) (termTr_den laws R t r0 hr0) hs
        (by rw [← hrd, rel_readAt_payload]; rfl)
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · refine madeTr_holds laws R t .tag l1 h1 _ g3 ⟨fun h => (by cases h), fun _ c1 ty1 e1 w1 j1 j2 => ?_⟩ l hl
        rw [g1] at j1
        cases j1
        rw [g2] at j2
        cases j2
        exact part_tagged g4
      · exact last_holds R (termTr_den laws R _ r hr) h2 hrd hw (hk.fits hrd hw) l hl
  | .index t i, k, ls, h, v, hv, hk => by
    unfold madeTr at h
    obtain ⟨r, hr, h⟩ := bind_ok h
    obtain ⟨l1, h1, h⟩ := bind_ok h
    obtain ⟨l3, h3, h⟩ := bind_ok h
    obtain ⟨l2, h2, h⟩ := bind_ok h
    cases pure_ok h
    rw [rel_evalVal_index] at hv
    obtain ⟨c, ty, e, w, hrd, hw, rfl⟩ := valueOf_some hv
    have hr' := hr
    unfold termTr at hr'
    obtain ⟨r0, hr0, hr'⟩ := bind_ok hr'
    obtain ⟨ri, _, hr'⟩ := bind_ok hr'
    cases hs : r0.shape with
    | num _ => rw [hs] at hr'; cases hr'
    | «at» u p ty0 =>
      cases hz : (evalVal σ.toRelSetting f i).bind Val.asInt with
      | none =>
        rw [rel_readAt_index_none _ _ hz] at hrd
        cases hrd
      | some z =>
        obtain ⟨w0, _, _, _, _, _, g3, _⟩ := base_value (o := .index z) (termTr_den laws R t r0 hr0) hs
          (by rw [← hrd, rel_readAt_index_some _ _ hz]; rfl)
        obtain ⟨u, hu, hu'⟩ := rel_bind_some hz
        intro l hl
        rcases List.mem_append.1 hl with hl | hl
        · exact madeTr_holds laws R t .value l1 h1 _ g3 (MadeAs.of_value _ _) l hl
        · rcases List.mem_append.1 hl with hl | hl
          · cases u with
            | int j => exact madeTr_holds laws R i .int l3 h3 _ hu (MadeAs.of_int _ _) l hl
            | other _ => cases hu'
          · exact last_holds R (termTr_den laws R _ r hr) h2 hrd hw (hk.fits hrd hw) l hl
  | .measure t m, _, ls, h, v, hv, _ => by
    unfold madeTr at h
    obtain ⟨r, hr, h⟩ := bind_ok h
    have D := termTr_den laws R t r hr
    cases hs : r.shape with
    | num _ =>
      rw [hs] at h
      cases pure_ok h
      intro l hl
      cases hl
    | «at» u p ty =>
      rw [hs] at h
      dsimp only at h
      have A := D.part hs
      cases hrd : readAt σ.toRelSetting f false t with
      | none => simp [evalVal, hrd] at hv
      | some q =>
        obtain ⟨c, ty0, e⟩ := q
        obtain ⟨hpl, hty, hw⟩ := A.read _ _ _ hrd
        rw [hty] at hrd
        have hv' : (c.value?.bind (σ.measure ty m)).map Val.int = some v := by
          simp only [evalVal, hrd] at hv
          rcases hpl with ⟨rt, hd, rfl⟩ | ⟨u, rfl⟩
          · exact hv
          · exact hv
        obtain ⟨z, hz, _⟩ := rel_map_some hv'
        obtain ⟨w, h2, h3⟩ := rel_bind_some hz
        have g3 : evalVal σ.toRelSetting f t = some (Val.ofOwned w) := by
          rw [A.val, hrd]
          exact valueOf_of h2
        split at h
        · exact madeTr_holds laws R t .value ls h _ g3 (MadeAs.of_value _ _)
        · split at h
          · next y hy =>
            cases h
            obtain ⟨rfl, ne⟩ := checkedSource_some hy
            obtain ⟨present, _, _, atVersion⟩ := R.selected ne hrd h2
            intro l hl
            unfold Env.checkedMade at hl
            rcases List.mem_append.1 hl with hl | hl
            · obtain ⟨b, hb, rfl⟩ := mem_madeAtom hl
              exact holds_isOne.2 (present b hb)
            · obtain ⟨b, hb, rfl⟩ := mem_madeAtom hl
              obtain ⟨o, ho, hb⟩ := bind_ok hb
              obtain ⟨_, _, sub, eq⟩ := atVersion o ho
              rw [holds_isOne, R.measured hb sub, eq]
              rfl
          · obtain ⟨l1, h1, h⟩ := bind_ok h
            obtain ⟨b, hb, h⟩ := bind_ok h
            cases pure_ok h
            intro l hl
            rcases List.mem_append.1 hl with hl | hl
            · exact madeTr_holds laws R t .value l1 h1 _ g3 (MadeAs.of_value _ _) l hl
            · rw [List.mem_singleton.1 hl, holds_isOne, R.measured hb (hw w h2).1, h3]
              rfl
  | .lit .., _, _, h, _, _, _ => by unfold madeTr at h; cases h; intro l hl; cases hl
  | .flt .., _, _, h, _, _, _ => by unfold madeTr at h; cases h; intro l hl; cases hl
  | .entry _, _, _, h, _, _, _ => by unfold madeTr at h; cases h; intro l hl; cases hl
  | .deref _, _, _, h, _, _, _ => by unfold madeTr at h; cases h; intro l hl; cases hl
  | .row .., _, _, h, _, _, _ => by unfold madeTr at h; cases h; intro l hl; cases hl
  | .add .., _, _, h, _, _, _ => by unfold madeTr at h; cases h; intro l hl; cases hl
  | .sub .., _, _, h, _, _, _ => by unfold madeTr at h; cases h; intro l hl; cases hl
  | .mul .., _, _, h, _, _, _ => by unfold madeTr at h; cases h; intro l hl; cases hl

theorem madeHere_holds (laws : StateLaws σ) (R : Reading E C f I) {k : MadeAs} {t : Term} {x : Val}
    (hx : evalVal σ.toRelSetting f t = some x) (hk : k.Of f t x) : ∀ l ∈ madeHere E C k t, l.holds I := by
  unfold madeHere
  split
  · intro l hl
    cases hl
  · split
    · next ls h => exact madeTr_holds laws R.needed t k ls h x hx hk
    · intro l hl
      cases hl

end Kernel.ObligationProblem
