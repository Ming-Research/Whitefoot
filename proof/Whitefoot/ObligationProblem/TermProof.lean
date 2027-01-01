module

public import Whitefoot.ObligationProblem.CursorSteps
public import Whitefoot.ObligationProblem.Translate
public import Whitefoot.ObligationProblem.LeafProof
public import Whitefoot.ObligationProblem.TermTypes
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
  alike : ∀ {x}, C.bound.lookup x = none → C.bound.lookup (E.alike x) = none →
    E.alike x = x ∨ σ.constant (E.alike x) = none ∧ σ.constant x = none ∧
      (f.lookup (E.alike x)).map (fun e => (e.held, e.ty)) = (f.lookup x).map fun e => (e.held, e.ty)
  shared : ∀ {v p y o n}, E.lengthOf v p = some y → E.nameVer (.node y) = .ok o →
    labelAt E.labels (.measure "len") = some n →
      I.mem o.1 (o.2.map (Der.Step.val I.val) ++ [.sel n]) = I.mem v (p.map (Der.Step.val I.val) ++ [.sel n])
  bound : ∀ x, f.bound.lookup x = (C.bound.lookup x).map I.val
  agree : ∀ x a b, f.tyOf x = some a → E.typeName C x = some b → a = b
  term : ∀ {s a}, E.key (.term s) = .ok a → ((s.fill I.val).names.any fun x => (C.bound.lookup x).isSome) = false →
    ∀ z, evalInt σ.toRelSetting f (s.fill I.val) = some z → I.val a = z
  made : ∀ {s a}, E.key (.made s) = .ok a → ((s.fill I.val).names.any fun x => (C.bound.lookup x).isSome) = false →
    (I.val a = 1 ↔ (evalInt σ.toRelSetting f (s.fill I.val)).isSome = true)
  name : ∀ {c x k ty typed}, c = C.cond ∨ c = [] → C.bound.lookup x = none →
    E.nameAt { C with cond := c } x = some (k, ty, typed) →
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

theorem Reading.floatAt_val (R : Reading E C f I) {v : Nat} {p : List Der.Step} {a : Der.Atom} {k : Nat}
    (h : E.endAt C v p (.floatAt k) = .ok a) {w : Owned} {ty : σ.Ty}
    (hs : Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) :
    I.val a = floatAt k w := by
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
    {ls : List Lit} (h : presentFacts E C v p ty = .ok ls) {w : Owned} (ht : σ.typed w ty = true)
    (hs : Sub σ E.labels I v (p.map (Der.Step.val I.val)) w ty) : ∀ l ∈ ls, l.holds I := by
  unfold presentFacts at h
  split at h
  · obtain ⟨a, ha, h⟩ := bind_ok h
    have one : (isOne a).holds I := by
      rw [holds_isOne, R.present ha hs, inTypeRange_of_typed laws ht]
      rfl
    split at h
    · next n hn =>
      split at h
      · obtain ⟨b, hb, h⟩ := bind_ok h
        cases pure_ok h
        intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · exact one
        obtain ⟨bits, rfl⟩ := laws.float_values w ty n ht hn
        rw [List.mem_singleton.1 hl, holds_isOne, R.floatAt_val hb hs]
        simp [floatAt]
      · cases pure_ok h
        simpa using one
    · cases pure_ok h
      simpa using one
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

/-! ### A row's operands -/

mutual
theorem Spelled.fill_reads (val val' : Der.Atom → Int) :
    ∀ s : Spelled, ((s.fill val).normAt false).formedReads = ((s.fill val').normAt false).formedReads
  | .term _ => by simp only [Spelled.fill]
  | .int .. => by simp only [Spelled.fill, Term.normAt, Term.formedReads]
  | .row _ _ args => by
    simp only [Spelled.fill, Term.normAt, Term.formedReads, SpelledArgs.fill_reads val val' args]
  | .add a b | .sub a b | .mul a b => by
    simp only [Spelled.fill, Term.normAt, Term.formedReads, Spelled.fill_reads val val' a,
      Spelled.fill_reads val val' b]

theorem SpelledArgs.fill_reads (val val' : Der.Atom → Int) :
    ∀ s : SpelledArgs, (Terms.normAt (s.fill val)).formedReads = (Terms.normAt (s.fill val')).formedReads
  | .nil => by simp only [SpelledArgs.fill]
  | .cons s r => by
    simp only [SpelledArgs.fill, Terms.normAt, Terms.formedReads, Spelled.fill_reads val val' s,
      SpelledArgs.fill_reads val val' r]
end

/-- The names of a filled term are those its spelling has. -/
theorem Spelled.fill_names (val val' : Der.Atom → Int) (s : Spelled) : (s.fill val).names = (s.fill val').names :=
  congrArg (fun ts => (ts.filterMap Term.root?).eraseDups) (Spelled.fill_reads val val' s)

theorem opaque_free {t : Term} {s : Spelled} {e : Affine} (h : opaqueTerm E C t s = .ok e) :
    (∃ a, E.key (.term s) = .ok a ∧ Affine.var a = e) ∧
      ((s.fill I.val).names.any fun x => (C.bound.lookup x).isSome) = false := by
  unfold opaqueTerm at h
  split at h
  · cases h
  · next hb =>
    refine ⟨map_ok h, ?_⟩
    rw [Spelled.fill_names I.val (fun _ => 0), List.any_eq_false]
    intro x hx bound
    exact hb (List.any_eq_true.2 ⟨x, List.mem_append_right _ hx, bound⟩)

theorem opaque_den (R : Reading E C f I) {t : Term} {s : Spelled} {e : Affine} (h : opaqueTerm E C t s = .ok e)
    {z : Int} (hz : evalInt σ.toRelSetting f (s.fill I.val) = some z) : e.eval I.val = z := by
  obtain ⟨⟨a, ha, rfl⟩, hb⟩ := opaque_free (I := I) h
  rw [Der.Affine.eval_var]
  exact R.term ha hb z hz

/-- Two terms have one value and one type in a frame. -/
def Agree (f : RelFrame σ.toRelSetting) (t' t : Term) : Prop :=
  evalVal σ.toRelSetting f t' = evalVal σ.toRelSetting f t ∧
    typeOf σ.toRelSetting f.tyOf t' = typeOf σ.toRelSetting f.tyOf t

/-- `Agree` of each of a row's operands. -/
def AgreeEach (f : RelFrame σ.toRelSetting) (t' t : Terms) : Prop :=
  evalVals σ.toRelSetting f t' = evalVals σ.toRelSetting f t ∧
    typesOf σ.toRelSetting f.tyOf t' = typesOf σ.toRelSetting f.tyOf t

theorem row_agrees (q : String) (tys : List String) {ts' ts : Terms} (h : AgreeEach f ts' ts) :
    Agree f (.row q tys ts') (.row q tys ts) :=
  ⟨by simp only [evalVal, h.1, h.2], by simp only [typeOf, h.2]⟩

theorem row_valued {q : String} {tys : List String} {args : Terms} {v : Val}
    (h : evalVal σ.toRelSetting f (.row q tys args) = some v) : ∃ vs, evalVals σ.toRelSetting f args = some vs := by
  simp only [evalVal] at h
  split at h
  · next hvs => exact ⟨_, hvs⟩
  · cases h

theorem cons_valued {t : Term} {r : Terms} {vs : List Val} (h : evalVals σ.toRelSetting f (.cons t r) = some vs) :
    (∃ v, evalVal σ.toRelSetting f t = some v) ∧ ∃ vs', evalVals σ.toRelSetting f r = some vs' := by
  simp only [evalVals] at h
  split at h
  · next h1 h2 => exact ⟨⟨_, h1⟩, _, h2⟩
  · cases h

/-- What an operand's spelling says of it: the operand's value and type, where
the operand has a value and where what it needs holds. -/
structure OperandDen (C : Ctx) (f : RelFrame σ.toRelSetting) (I : Interp) (x : Operand) (t : Term) : Prop where
  val : (∃ v, evalVal σ.toRelSetting f t = some v) → Agree f (x.1.fill I.val) t
  need : C.needs = true → ∀ ds, x.2 = some ds → (∀ d ∈ ds, d.holds I) → Agree f (x.1.fill I.val) t

/-- `OperandDen` of a row's operands. -/
structure OperandsDen (C : Ctx) (f : RelFrame σ.toRelSetting) (I : Interp) (x : SpelledArgs × Option (List Lit))
    (ts : Terms) : Prop where
  val : (∃ vs, evalVals σ.toRelSetting f ts = some vs) → AgreeEach f (x.1.fill I.val) ts
  need : C.needs = true → ∀ ds, x.2 = some ds → (∀ d ∈ ds, d.holds I) → AgreeEach f (x.1.fill I.val) ts

/-- Two operands of a sum, a difference or a product. -/
theorem pair_den {a b : Term} {x y : Operand} (X : OperandDen C f I x a) (Y : OperandDen C f I y b)
    (op : Spelled → Spelled → Spelled) (top : Term → Term → Term) (g : Int → Int → Int)
    (hfill : (op x.1 y.1).fill I.val = top (x.1.fill I.val) (y.1.fill I.val))
    (hval : ∀ a b, evalVal σ.toRelSetting f (top a b) =
      match (evalVal σ.toRelSetting f a).bind Val.asInt, (evalVal σ.toRelSetting f b).bind Val.asInt with
      | some m, some n => some (.int (g m n))
      | _, _ => none)
    (hty : ∀ a b, typeOf σ.toRelSetting f.tyOf (top a b) = typeOf σ.toRelSetting f.tyOf a) :
    OperandDen C f I (op x.1 y.1, both x.2 y.2) (top a b) := by
  have join : Agree f (x.1.fill I.val) a → Agree f (y.1.fill I.val) b →
      Agree f ((op x.1 y.1).fill I.val) (top a b) := fun h k =>
    ⟨by rw [hfill, hval, hval, h.1, k.1], by rw [hfill, hty, hty, h.2]⟩
  refine ⟨fun ⟨v, hv⟩ => ?_, fun hn ds hds hh => ?_⟩
  · rw [hval] at hv
    split at hv
    · next h1 h2 =>
      obtain ⟨u, hu, _⟩ := rel_bind_some h1
      obtain ⟨u', hu', _⟩ := rel_bind_some h2
      exact join (X.val ⟨u, hu⟩) (Y.val ⟨u', hu'⟩)
    · cases hv
  · obtain ⟨p, q, hp, hq, rfl⟩ := both_some hds
    exact join (X.need hn p hp fun d hd => hh d (List.mem_append_left _ hd))
      (Y.need hn q hq fun d hd => hh d (List.mem_append_right _ hd))

theorem name_den (R : Reading E C f I) {x : String} {r : Res σ}
    (h : nameTr E C x = .ok r) : Den E C f I r (.name x) := by
  unfold nameTr at h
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
      obtain ⟨hcon, hname⟩ := R.name (.inl rfl) hb hn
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

theorem intForm_eq (laws : StateLaws σ) {ty : σ.Ty} {w : Nat × Bool} (h : intForm σ ty = some w) :
    σ.int w.1 w.2 = ty :=
  laws.same_ty _ _ (List.find?_some (p := fun w : Nat × Bool => σ.sameTy (σ.int w.1 w.2) ty) h)

/-- A condition says at which version a name is read, and nothing else of it. -/
theorem nameAt_cond {C : Ctx} {c : Cond} {x : String} {k : VerKey} {ty : σ.Ty} {typed : Bool}
    (h : E.nameAt { C with cond := c } x = some (k, ty, typed)) : ∃ k', E.nameAt C x = some (k', ty, typed) := by
  unfold Env.nameAt at h ⊢
  split at h
  · cases h
    exact ⟨_, rfl⟩
  · cases h

theorem nameAt_cond_none {C : Ctx} {c : Cond} {x : String} (h : E.nameAt { C with cond := c } x = none) :
    E.nameAt C x = none := by
  unfold Env.nameAt at h ⊢
  split at h
  · cases h
  · rfl

theorem typeName_cond (C : Ctx) (c : Cond) (x : String) :
    E.typeName { C with cond := c } x = E.typeName C x := by
  unfold Env.typeName
  dsimp only
  cases C.bound.lookup x with
  | some _ => rfl
  | none =>
    dsimp only
    cases h : E.nameAt { C with cond := c } x with
    | none => rw [nameAt_cond_none h]
    | some q =>
      obtain ⟨k, ty, typed⟩ := q
      obtain ⟨k', h'⟩ := nameAt_cond h
      rw [h']

/-- A reading under every condition. -/
theorem Reading.plain (R : Reading E C f I) : Reading E { C with cond := [] } f I where
  read := fun h => R.read h
  selected := R.selected
  alike := R.alike
  shared := R.shared
  bound := R.bound
  agree := fun x a b h k => R.agree x a b h (by rw [typeName_cond] at k; exact k)
  term := fun h hb => R.term h hb
  made := fun h hb => R.made h hb
  name := fun hc hb hn => R.name (.inr (hc.elim id id)) hb hn
  here := fun hb hn => by
    obtain ⟨_, h⟩ := nameAt_cond hn
    exact R.here hb h
  ex := fun hb hn => by
    obtain ⟨_, h⟩ := nameAt_cond hn
    exact R.ex hb h
  const := fun hb hn => R.const hb (nameAt_cond_none hn)

/-- Two reads so far are at one value, at a root's content whatever the root. -/
def ReadAlike (r' r : Option (ReadSoFar σ.toRelSetting)) : Prop :=
  r' = r ∨ ∃ a b h ty e, r' = some (.held a h, ty, e) ∧ r = some (.held b h, ty, e)

theorem ReadAlike.bind {α : Type} {r' r : Option (ReadSoFar σ.toRelSetting)} (h : ReadAlike r' r)
    (g : ReadSoFar σ.toRelSetting → Option α) (hg : ∀ a b h ty e, g (.held a h, ty, e) = g (.held b h, ty, e)) :
    r'.bind g = r.bind g := by
  rcases h with rfl | ⟨a, b, h, ty, e, rfl, rfl⟩
  · rfl
  · exact hg a b h ty e

theorem ReadAlike.value {r' r : Option (ReadSoFar σ.toRelSetting)} (h : ReadAlike r' r) :
    relValueOf r' = relValueOf r := by
  rcases h with rfl | ⟨a, b, h, ty, e, rfl, rfl⟩
  · rfl
  · cases h <;> rfl

theorem ReadAlike.measure {r' r : Option (ReadSoFar σ.toRelSetting)} (h : ReadAlike r' r) (m : String) :
    relMeasureOf σ.toRelSetting m r' = relMeasureOf σ.toRelSetting m r := by
  rcases h with rfl | ⟨a, b, h, ty, e, rfl, rfl⟩
  · rfl
  · cases h <;> rfl

theorem oneName_same (R : Reading E C f I) (x : String) :
    ReadAlike (readAt σ.toRelSetting f false (.name (E.oneName C x))) (readAt σ.toRelSetting f false (.name x)) ∧
      Agree f (.name (E.oneName C x)) (.name x) := by
  unfold Env.oneName
  split
  · next free =>
    rw [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none] at free
    rcases R.alike free.1 free.2 with eq | ⟨c', c, same⟩
    · rw [eq]
      exact ⟨.inl rfl, rfl, rfl⟩
    have b : List.lookup x f.bound = none := by rw [R.bound, free.1]; rfl
    have b' : List.lookup (E.alike x) f.bound = none := by rw [R.bound, free.2]; rfl
    cases l : f.lookup x with
    | none =>
      cases l' : f.lookup (E.alike x) with
      | none =>
        refine ⟨.inl ?_, ?_, ?_⟩
        · simp only [readAt, b, b', l, l', constRead, c, c']
        · simp only [evalVal, b, b', l, l', constRead, c, c']
        · simp only [typeOf, RelFrame.tyOf, b, b', l, l', c, c']
      | some e' => rw [l, l'] at same; cases same
    | some e =>
      cases l' : f.lookup (E.alike x) with
      | none => rw [l, l'] at same; cases same
      | some e' =>
        rw [l, l'] at same
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
        refine ⟨.inr ⟨e'.root, e.root, e.held, e.ty, false, ?_, ?_⟩, ?_, ?_⟩
        · simp only [readAt, b', l', same.1, same.2]
        · simp only [readAt, b, l]
        · simp only [evalVal, b, b', l, l', same.1]
        · simp only [typeOf, RelFrame.tyOf, b, b', l, l', same.2]
  · exact ⟨.inl rfl, rfl, rfl⟩

/-- A read by the one names of its reads is that read. -/
theorem renamed_same (R : Reading E C f I) : ∀ t : Term,
    ReadAlike (readAt σ.toRelSetting f false (E.renamed C t)) (readAt σ.toRelSetting f false t) ∧
      Agree f (E.renamed C t) t
  | .name x => by
    simp only [Env.renamed]
    exact oneName_same R x
  | .field t fl => by
    simp only [Env.renamed]
    have ih := renamed_same R t
    have read : readAt σ.toRelSetting f false (.field (E.renamed C t) fl) =
        readAt σ.toRelSetting f false (.field t fl) := by
      rw [rel_readAt_field, rel_readAt_field]
      exact ih.1.bind _ fun a b h ty e => by cases h <;> rfl
    exact ⟨.inl read, by rw [rel_evalVal_field, rel_evalVal_field, read], by simp only [typeOf, ih.2.2]⟩
  | .payload t vn fl => by
    simp only [Env.renamed]
    have ih := renamed_same R t
    have read : readAt σ.toRelSetting f false (.payload (E.renamed C t) vn fl) =
        readAt σ.toRelSetting f false (.payload t vn fl) := by
      rw [rel_readAt_payload, rel_readAt_payload]
      exact ih.1.bind _ fun a b h ty e => by cases h <;> rfl
    exact ⟨.inl read, by rw [rel_evalVal_payload, rel_evalVal_payload, read], by simp only [typeOf, ih.2.2]⟩
  | .index t i => by
    simp only [Env.renamed]
    have ih := renamed_same R t
    have at' := (renamed_same R i).2.1
    have read : readAt σ.toRelSetting f false (.index (E.renamed C t) (E.renamed C i)) =
        readAt σ.toRelSetting f false (.index t i) := by
      cases hz : (evalVal σ.toRelSetting f i).bind Val.asInt with
      | none => rw [rel_readAt_index_none _ _ hz, rel_readAt_index_none _ _ (by rw [at', hz])]
      | some z =>
        rw [rel_readAt_index_some _ _ hz, rel_readAt_index_some _ _ (z := z) (by rw [at', hz])]
        exact ih.1.bind _ fun a b h ty e => by cases h <;> rfl
    exact ⟨.inl read, by rw [rel_evalVal_index, rel_evalVal_index, read], by simp only [typeOf, ih.2.2]⟩
  | .measure t m => by
    simp only [Env.renamed]
    have ih := renamed_same R t
    exact ⟨.inl (by rw [rel_readAt_measure, rel_readAt_measure]),
      by rw [rel_evalVal_measure, rel_evalVal_measure, ih.1.measure], by simp only [typeOf, ih.2.2]⟩
  | .lit .. | .flt .. | .entry _ | .deref _ | .row .. | .add .. | .sub .. | .mul .. => by
    simp only [Env.renamed]
    exact ⟨.inl rfl, rfl, rfl⟩

/-- An operand known by its spelling has its value. -/
theorem spelling_den (R : Reading E C f I) (t : Term) : OperandDen C f I (E.spelling C t) t ∧
    ∀ b s e, (E.spelling C t).1 = .int b s e → ∀ v, evalVal σ.toRelSetting f t = some v → ∃ z, v = .int z := by
  have same : Agree f ((E.spelling C t).1.fill I.val) t := by
    simp only [Env.spelling, Spelled.fill]
    exact (renamed_same R t).2
  exact ⟨⟨fun _ => same, fun _ _ _ _ => same⟩, fun _ _ _ h => by cases h⟩

/-- What an operand that is a read says, from what its translation does. -/
theorem readOperand_den (laws : StateLaws σ) (R : Reading E C f I) {t : Term} {tr : Tr σ (Res σ)}
    (D : ∀ r e, tr = .ok r → r.num E C = .ok e → NumDen C f I r e t) {x : Operand}
    (h : readOperand E C t tr = .ok x) :
    OperandDen C f I x t ∧ ∀ b s e, x.1 = .int b s e → ∀ v, evalVal σ.toRelSetting f t = some v → ∃ z, v = .int z := by
  have plain := spelling_den R t
  unfold readOperand at h
  split at h
  · next w hw =>
    split at h
    · next r =>
      split at h
      · next sure =>
        obtain ⟨e, he, rfl⟩ := map_ok h
        have N := D r e rfl he
        obtain ⟨ty, hty, form⟩ := Option.bind_eq_some_iff.1 hw
        have val : (∃ v, evalVal σ.toRelSetting f t = some v) → Agree f (.lit w.1 w.2 (e.eval I.val)) t := by
          rintro ⟨v, hv⟩
          obtain ⟨h1, h2⟩ := N.val v hv
          obtain ⟨z, rfl⟩ := h1 sure
          refine ⟨?_, ?_⟩
          · rw [hv, h2 z rfl]
            simp only [evalVal]
          · rw [val_ty R.agree t ty _ hty hv, ← intForm_eq laws form]
            simp only [typeOf]
        refine ⟨⟨val, fun hn ds hds hh => val ?_⟩, fun _ _ _ _ v hv => (N.val v hv).1 sure⟩
        obtain ⟨z, hz⟩ := N.need hn (Res.ints_of_sure sure) ds hds hh
        exact ⟨_, hz⟩
      · cases h
        exact plain
    · cases h
      exact plain
    · cases h
  · cases h
    exact plain

theorem sharedRead_both (laws : StateLaws σ) (R : Reading E C f I) {t : Term} {tr : Tr σ (Res σ)}
    (D : ∀ r, tr = .ok r → Den E C f I r t) {x : Operand} (h : sharedRead E C t tr = .ok x) :
    OperandDen C f I x t ∧ ∀ b s e, x.1 = .int b s e → ∀ v, evalVal σ.toRelSetting f t = some v → ∃ z, v = .int z := by
  unfold sharedRead at h
  split at h
  · next y =>
    refine readOperand_den laws R (fun r e hr he => ?_) h
    have N : NumDen { C with cond := [] } f I r e (.name (E.oneName C y)) := (name_den R.plain hr).num R.plain he
    have same := (oneName_same R y).2.1
    exact ⟨fun v hv => N.val v (same.trans hv), fun hn hi ds hds hh => by
      obtain ⟨z, hz⟩ := N.need hn hi ds hds hh
      exact ⟨z, same.symm.trans hz⟩⟩
  · split at h
    · exact readOperand_den laws R (fun r e hr he => (D r hr).num R he) h
    · cases h
      exact spelling_den R _

/-- An operand read as an expression is an integer where it has a value. -/
theorem sharedRead_int (laws : StateLaws σ) (R : Reading E C f I) {t : Term} {tr : Tr σ (Res σ)}
    (D : ∀ r, tr = .ok r → Den E C f I r t) {b : Nat} {s : Bool} {e : Affine} {need : Option (List Lit)}
    (h : sharedRead E C t tr = .ok (.int b s e, need)) {v : Val} (hv : evalVal σ.toRelSetting f t = some v) :
    ∃ z, v = .int z := (sharedRead_both laws R D h).2 b s e rfl v hv

theorem sharedRead_den (laws : StateLaws σ) (R : Reading E C f I) {t : Term} {tr : Tr σ (Res σ)}
    (D : ∀ r, tr = .ok r → Den E C f I r t) {x : Operand} (h : sharedRead E C t tr = .ok x) :
    OperandDen C f I x t := (sharedRead_both laws R D h).1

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
    obtain ⟨has, hhas, h⟩ := bind_ok h
    cases pure_ok h
    have A := D.part hs
    have hfacts : ∀ l ∈ has, l.holds I := by
      intro l hl
      cases need with
      | none =>
        cases (show (Except.ok [] : Tr σ (List Lit)) = .ok has from hhas)
        cases hl
      | some ds =>
        unfold measuredFacts at hhas
        dsimp only at hhas
        split at hhas
        · next hc =>
          have hty : r.typed = true := (Bool.and_eq_true_iff.1 hc).1
          obtain ⟨b, hb, rfl⟩ := map_ok hhas
          rw [List.mem_singleton.1 hl]
          refine holds_under.2 fun hh => ?_
          unfold measureNeed at hneed
          cases hn : C.needs with
          | false =>
            rw [hn] at hneed
            cases hneed
          | true =>
            rw [hn, hty] at hneed
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hneed
            have hds := Except.ok.inj hneed
            split at hds
            · next hhm =>
              obtain ⟨c, e, w, h1, h2, _⟩ := A.need hn ds hds hh
              have hw := (A.read _ _ _ h1).2.2 w h2
              obtain ⟨z, hz, _⟩ := laws.measure_present ty m w (hw.2.2 hty) hhm
              rw [holds_isOne, R.measured hb hw.1, hz]
              rfl
            · cases hds
        · cases hhas
          cases hl
    -- a value whose measure the term is
    have hm : ∀ c e w, readAt σ.toRelSetting f false t = some (c, ty, e) → c.value? = some w →
        evalVal σ.toRelSetting f (.measure t m) = (σ.measure ty m w).map Val.int := by
      intro c e w h1 h2
      obtain ⟨hpl, _, _⟩ := A.read _ _ _ h1
      simp only [evalVal, h1]
      rcases hpl with ⟨rt, hd, rfl⟩ | ⟨u, rfl⟩
      · simp only [Cursor.measure, h2, Option.bind_some]
      · simp only [Cursor.measure, h2, Option.bind_some]
    refine ⟨⟨fun x hx => ?_, fun hn _ ds hds hh => ?_⟩,
      fun l hl => (List.mem_append.1 hl).elim (D.2 l) (hfacts l)⟩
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

mutual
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
  | .name x, r, h => name_den R (by unfold termTr at h; exact h)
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
      · refine opaque_den R he'' ?_
        simp only [Spelled.fill, evalInt, evalVal, h1, h2, Option.bind_some, Val.asInt]
  | .row q tys args, r, h => by
    unfold termTr at h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨e, he, h⟩ := bind_ok h
    obtain ⟨need, hneed, h⟩ := bind_ok h
    cases pure_ok h
    have O := spellArgs_den laws R args x hx
    have filled : (Spelled.row q tys x.1).fill I.val = .row q tys (x.1.fill I.val) := by simp only [Spelled.fill]
    have N : NumDen C f I ⟨.num e, false, true, need, []⟩ e (.row q tys args) := by
      refine ⟨fun v hv => ⟨fun h => (by cases h), fun z hz => ?_⟩, fun hn _ ds hds hh => ?_⟩
      · refine opaque_den R he ?_
        rw [hz] at hv
        unfold evalInt
        rw [filled, (row_agrees q tys (O.val (row_valued hv))).1, hv]
        rfl
      · unfold opaqueNeed at hneed
        rw [ite_eq_left hn] at hneed
        obtain ⟨a, ha, rfl⟩ := map_ok hneed
        obtain ⟨ds', hds', rfl⟩ := Option.map_eq_some_iff.1 hds
        have same := (row_agrees q tys (O.need hn ds' hds' fun d hd => hh d (List.mem_cons_of_mem _ hd))).1
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1
          ((R.made ha (opaque_free (I := I) he).2).1 (holds_isOne.1 (hh _ List.mem_cons_self)))
        unfold evalInt at hz
        rw [filled, same] at hz
        obtain ⟨u, hu, hu'⟩ := rel_bind_some hz
        cases u with
        | int k => exact ⟨k, hu⟩
        | other _ => cases hu'
    exact ⟨N, fun l hl => by cases hl⟩
  | .entry _, _, h => by unfold termTr at h; cases h
  | .deref _, _, h => by unfold termTr at h; cases h

/-- A row or arithmetic among the operands of a row has its spelling's value. -/
theorem spellTr_den (laws : StateLaws σ) (R : Reading E C f I) :
    ∀ (t : Term) (x : Operand), spellTr E C t = some (.ok x) → OperandDen C f I x t
  | .row q tys args, x, h => by
    unfold spellTr at h
    obtain ⟨y, hy, h⟩ := bind_ok (Option.some.inj h)
    cases pure_ok h
    have O := spellArgs_den laws R args y hy
    have filled : (Spelled.row q tys y.1).fill I.val = .row q tys (y.1.fill I.val) := by simp only [Spelled.fill]
    refine ⟨fun ⟨v, hv⟩ => ?_, fun hn ds hds hh => ?_⟩
    · rw [filled]
      exact row_agrees q tys (O.val (row_valued hv))
    · rw [filled]
      exact row_agrees q tys (O.need hn ds hds hh)
  | .add a b, x, h => by
    unfold spellTr at h
    obtain ⟨y, hy, h⟩ := bind_ok (Option.some.inj h)
    obtain ⟨z, hz, h⟩ := bind_ok h
    cases pure_ok h
    have Y : OperandDen C f I y a := by
      split at hy
      · next s hs => exact spellTr_den laws R a y (hs.trans (congrArg some hy))
      · exact sharedRead_den laws R (fun r hr => termTr_den laws R a r hr) hy
    have Z : OperandDen C f I z b := by
      split at hz
      · next s hs => exact spellTr_den laws R b z (hs.trans (congrArg some hz))
      · exact sharedRead_den laws R (fun r hr => termTr_den laws R b r hr) hz
    exact pair_den Y Z .add .add (· + ·) (by simp only [Spelled.fill]) (fun a b => by
      simp only [evalVal]
      cases (evalVal σ.toRelSetting f a).bind Val.asInt <;>
        cases (evalVal σ.toRelSetting f b).bind Val.asInt <;> rfl) (fun a b => by simp only [typeOf])
  | .sub a b, x, h => by
    unfold spellTr at h
    obtain ⟨y, hy, h⟩ := bind_ok (Option.some.inj h)
    obtain ⟨z, hz, h⟩ := bind_ok h
    cases pure_ok h
    have Y : OperandDen C f I y a := by
      split at hy
      · next s hs => exact spellTr_den laws R a y (hs.trans (congrArg some hy))
      · exact sharedRead_den laws R (fun r hr => termTr_den laws R a r hr) hy
    have Z : OperandDen C f I z b := by
      split at hz
      · next s hs => exact spellTr_den laws R b z (hs.trans (congrArg some hz))
      · exact sharedRead_den laws R (fun r hr => termTr_den laws R b r hr) hz
    exact pair_den Y Z .sub .sub (· - ·) (by simp only [Spelled.fill]) (fun a b => by
      simp only [evalVal]
      cases (evalVal σ.toRelSetting f a).bind Val.asInt <;>
        cases (evalVal σ.toRelSetting f b).bind Val.asInt <;> rfl) (fun a b => by simp only [typeOf])
  | .mul a b, x, h => by
    unfold spellTr at h
    obtain ⟨y, hy, h⟩ := bind_ok (Option.some.inj h)
    obtain ⟨z, hz, h⟩ := bind_ok h
    cases pure_ok h
    have Y : OperandDen C f I y a := by
      split at hy
      · next s hs => exact spellTr_den laws R a y (hs.trans (congrArg some hy))
      · exact sharedRead_den laws R (fun r hr => termTr_den laws R a r hr) hy
    have Z : OperandDen C f I z b := by
      split at hz
      · next s hs => exact spellTr_den laws R b z (hs.trans (congrArg some hz))
      · exact sharedRead_den laws R (fun r hr => termTr_den laws R b r hr) hz
    exact pair_den Y Z .mul .mul (· * ·) (by simp only [Spelled.fill]) (fun a b => by
      simp only [evalVal]
      cases (evalVal σ.toRelSetting f a).bind Val.asInt <;>
        cases (evalVal σ.toRelSetting f b).bind Val.asInt <;> rfl) (fun a b => by simp only [typeOf])
  | .lit .., _, h | .flt .., _, h | .name _, _, h | .entry _, _, h | .field .., _, h | .payload .., _, h
  | .deref _, _, h | .index .., _, h | .measure .., _, h => by unfold spellTr at h; cases h

theorem spellArgs_den (laws : StateLaws σ) (R : Reading E C f I) :
    ∀ (ts : Terms) (x : SpelledArgs × Option (List Lit)), spellArgs E C ts = .ok x → OperandsDen C f I x ts
  | .nil, x, h => by
    unfold spellArgs at h
    cases h
    have same : AgreeEach f (SpelledArgs.nil.fill I.val) (.nil : Terms) := by
      simp only [SpelledArgs.fill]
      exact ⟨rfl, rfl⟩
    exact ⟨fun _ => same, fun _ _ _ _ => same⟩
  | .cons t r, x, h => by
    unfold spellArgs at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨z, hz, h⟩ := bind_ok h
    cases pure_ok h
    have Y : OperandDen C f I y t := by
      split at hy
      · next s hs => exact spellTr_den laws R t y (hs.trans (congrArg some hy))
      · exact sharedRead_den laws R (fun r hr => termTr_den laws R t r hr) hy
    have Z := spellArgs_den laws R r z hz
    have join : Agree f (y.1.fill I.val) t → AgreeEach f (z.1.fill I.val) r →
        AgreeEach f ((SpelledArgs.cons y.1 z.1).fill I.val) (.cons t r) := fun h k =>
      ⟨by simp only [SpelledArgs.fill, evalVals, h.1, k.1], by simp only [SpelledArgs.fill, typesOf, h.2, k.2]⟩
    refine ⟨fun ⟨vs, hv⟩ => ?_, fun hn ds hds hh => ?_⟩
    · obtain ⟨v, vs'⟩ := cons_valued hv
      exact join (Y.val v) (Z.val vs')
    · obtain ⟨p, q, hp, hq, rfl⟩ := both_some hds
      exact join (Y.need hn p hp fun d hd => hh d (List.mem_append_left _ hd))
        (Z.need hn q hq fun d hd => hh d (List.mem_append_right _ hd))
end

/-! ## What a term's value says of its parts -/

/-- A reading in a context that also asks what terms need. -/
theorem Reading.needed (R : Reading E C f I) : Reading E { C with needs := true } f I where
  read := fun h => R.read h
  selected := R.selected
  alike := R.alike
  shared := R.shared
  bound := R.bound
  agree := R.agree
  term := fun h hb => R.term h hb
  made := fun h hb => R.made h hb
  name := fun hc hb hn => R.name hc hb hn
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
          obtain ⟨hcon, _⟩ := R.name (.inl rfl) hb hn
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
