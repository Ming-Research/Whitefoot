module

public import Whitefoot.ObligationProblem.CompareProof

/-!
# A relation's translation has its truth value

`RelReading` adds to `Reading` what the domain predicates of a problem hold.
Under it a translated relation's literal holds where the relation is true and
fails where it is false, and the literals the translation asks for
(`RelRes.need`) give it a truth value (`relTr_den`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (Affine Lit Interp PathVal)
open StateProof

variable {σ : StateSetting}

/-! ## Types of the terms that have a value -/

section Types

variable {τ : RelSetting} {f : RelFrame τ} {T : String → Option τ.Ty}

/-- A read's type in a frame is the one another assignment gives it, where the
two agree on each name both know. -/
theorem read_ty (hT : ∀ x a b, f.tyOf x = some a → T x = some b → a = b) :
    ∀ (t : Term) (e : Bool) (a : τ.Ty) (r : ReadSoFar τ), typeOf τ T t = some a →
      readAt τ f e t = some r → typeOf τ f.tyOf t = some a
  | .name x, e, a, r, h, hr => by
    simp only [typeOf] at h ⊢
    have hs : ∃ b, f.tyOf x = some b := by
      simp only [readAt] at hr
      unfold RelFrame.tyOf
      cases hb : List.lookup x f.bound with
      | some z => exact ⟨_, rfl⟩
      | none =>
        cases hl : f.lookup x with
        | some e' => exact ⟨_, rfl⟩
        | none =>
          rw [hb, hl] at hr
          cases hc : τ.constant x with
          | some p => exact ⟨_, rfl⟩
          | none => simp [constRead, hc] at hr
    obtain ⟨b, hb⟩ := hs
    rw [hb, hT x b a hb h]
  | .entry t, e, a, r, h, hr => by
    rw [rel_readAt_entry] at hr
    obtain ⟨r', h1, _⟩ := rel_map_some hr
    simp only [typeOf] at h ⊢
    exact read_ty hT t true a r' h h1
  | .field t fl, e, a, r, h, hr => by
    rw [rel_readAt_field] at hr
    obtain ⟨r', h1, _⟩ := rel_bind_some hr
    simp only [typeOf] at h ⊢
    obtain ⟨b, h2, h3⟩ := rel_bind_some h
    rw [read_ty hT t e b r' h2 h1]
    exact h3
  | .payload t v fl, e, a, r, h, hr => by
    rw [rel_readAt_payload] at hr
    obtain ⟨r', h1, _⟩ := rel_bind_some hr
    simp only [typeOf] at h ⊢
    obtain ⟨b, h2, h3⟩ := rel_bind_some h
    rw [read_ty hT t e b r' h2 h1]
    exact h3
  | .deref t, e, a, r, h, hr => by
    rw [rel_readAt_deref] at hr
    obtain ⟨r', h1, _⟩ := rel_bind_some hr
    simp only [typeOf] at h ⊢
    obtain ⟨b, h2, h3⟩ := rel_bind_some h
    rw [read_ty hT t e b r' h2 h1]
    exact h3
  | .index t i, e, a, r, h, hr => by
    cases hz : (evalVal τ f i).bind Val.asInt with
    | none => rw [rel_readAt_index_none τ f hz] at hr; cases hr
    | some z =>
      rw [rel_readAt_index_some τ f hz] at hr
      obtain ⟨r', h1, _⟩ := rel_bind_some hr
      simp only [typeOf] at h ⊢
      obtain ⟨b, h2, h3⟩ := rel_bind_some h
      rw [read_ty hT t e b r' h2 h1]
      exact h3
  | .lit .., _, _, _, _, hr => by simp [readAt] at hr
  | .flt .., _, _, _, _, hr => by simp [readAt] at hr
  | .measure .., _, _, _, _, hr => by simp [readAt] at hr
  | .row .., _, _, _, _, hr => by simp [readAt] at hr
  | .add .., _, _, _, _, hr => by simp [readAt] at hr
  | .sub .., _, _, _, _, hr => by simp [readAt] at hr
  | .mul .., _, _, _, _, hr => by simp [readAt] at hr

theorem read_of_value {x : Option (ReadSoFar τ)} {v : Val} (h : relValueOf x = some v) : ∃ r, x = some r := by
  cases x with
  | none => cases h
  | some r => exact ⟨r, rfl⟩

theorem read_of_measure {x : Option (ReadSoFar τ)} {m : String} {v : Val} (h : relMeasureOf τ m x = some v) :
    ∃ r, x = some r := by
  cases x with
  | none => cases h
  | some r => exact ⟨r, rfl⟩

theorem int_of_some {x : Option Val} {z : Int} (h : x.bind Val.asInt = some z) : ∃ v, x = some v := by
  obtain ⟨v, h1, _⟩ := rel_bind_some h
  exact ⟨v, h1⟩

theorem measure_ty (hT : ∀ x a b, f.tyOf x = some a → T x = some b → a = b) {t : Term} {m : String}
    {e : Bool} {a : τ.Ty} {r : ReadSoFar τ} (h : typeOf τ T (.measure t m) = some a)
    (hr : readAt τ f e t = some r) : typeOf τ f.tyOf (.measure t m) = some a := by
  simp only [typeOf] at h ⊢
  obtain ⟨b, h2, h3⟩ := rel_bind_some h
  rw [read_ty hT t e b r h2 hr]
  exact h3

theorem entry_ty (hT : ∀ x a b, f.tyOf x = some a → T x = some b → a = b) :
    ∀ (t : Term) (a : τ.Ty) (v : Val), typeOf τ T t = some a →
      evalVal τ f (.entry t) = some v → typeOf τ f.tyOf t = some a
  | .entry t, a, v, h, hv => by
    rw [rel_evalVal_entry_entry] at hv
    simp only [typeOf] at h ⊢
    exact entry_ty hT t a v h hv
  | .measure t m, a, v, h, hv => by
    rw [rel_evalVal_entry_measure] at hv
    obtain ⟨r, hr⟩ := read_of_measure hv
    exact measure_ty hT h hr
  | .name x, a, v, h, hv => by
    have hv' : ((readAt τ f true (.name x)).bind fun (c, _, _) => c.value?).map Val.ofOwned = some v := by
      simpa only [evalVal] using hv
    obtain ⟨w, h1, _⟩ := rel_map_some hv'
    obtain ⟨r, h2, _⟩ := rel_bind_some h1
    exact read_ty hT _ true a r h h2
  | .field t fl, a, v, h, hv => by
    rw [rel_evalVal_entry_field] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ true a r h hr
  | .payload t vn fl, a, v, h, hv => by
    rw [rel_evalVal_entry_payload] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ true a r h hr
  | .deref t, a, v, h, hv => by
    rw [rel_evalVal_entry_deref] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ true a r h hr
  | .index t i, a, v, h, hv => by
    rw [rel_evalVal_entry_index] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ true a r h hr
  | .lit .., _, _, _, hv => by rw [rel_evalVal_entry_lit] at hv; cases hv
  | .flt .., _, _, _, hv => by rw [rel_evalVal_entry_flt] at hv; cases hv
  | .row .., _, _, _, hv => by rw [rel_evalVal_entry_row] at hv; cases hv
  | .add .., _, _, _, hv => by rw [rel_evalVal_entry_add] at hv; cases hv
  | .sub .., _, _, _, hv => by rw [rel_evalVal_entry_sub] at hv; cases hv
  | .mul .., _, _, _, hv => by rw [rel_evalVal_entry_mul] at hv; cases hv

mutual
/-- `read_ty` of any term that has a value. -/
theorem val_ty (hT : ∀ x a b, f.tyOf x = some a → T x = some b → a = b) :
    ∀ (t : Term) (a : τ.Ty) (v : Val), typeOf τ T t = some a →
      evalVal τ f t = some v → typeOf τ f.tyOf t = some a
  | .lit .., _, _, h, _ => by simpa only [typeOf] using h
  | .flt .., _, _, h, _ => by simpa only [typeOf] using h
  | .name x, a, v, h, hv => by
    simp only [typeOf] at h ⊢
    have hs : ∃ b, f.tyOf x = some b := by
      simp only [evalVal] at hv
      unfold RelFrame.tyOf
      cases hb : List.lookup x f.bound with
      | some z => exact ⟨_, rfl⟩
      | none =>
        cases hl : f.lookup x with
        | some e' => exact ⟨_, rfl⟩
        | none =>
          cases hc : τ.constant x with
          | some p => exact ⟨_, rfl⟩
          | none =>
            rw [hb, hl] at hv
            simp [constRead, hc] at hv
    obtain ⟨b, hb⟩ := hs
    rw [hb, hT x b a hb h]
  | .entry t, a, v, h, hv => by
    simp only [typeOf] at h ⊢
    exact entry_ty hT t a v h hv
  | .field t fl, a, v, h, hv => by
    rw [rel_evalVal_field] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ false a r h hr
  | .payload t vn fl, a, v, h, hv => by
    rw [rel_evalVal_payload] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ false a r h hr
  | .deref t, a, v, h, hv => by
    rw [rel_evalVal_deref] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ false a r h hr
  | .index t i, a, v, h, hv => by
    rw [rel_evalVal_index] at hv
    obtain ⟨r, hr⟩ := read_of_value hv
    exact read_ty hT _ false a r h hr
  | .measure t m, a, v, h, hv => by
    rw [rel_evalVal_measure] at hv
    obtain ⟨r, hr⟩ := read_of_measure hv
    exact measure_ty hT h hr
  | .row r tys args, a, v, h, hv => by
    simp only [typeOf] at h ⊢
    simp only [evalVal] at hv
    cases h1 : tys.mapM τ.named with
    | none => simp [h1] at h
    | some ts =>
      cases h2 : typesOf τ T args with
      | none => simp [h1, h2] at h
      | some ats =>
        cases h3 : evalVals τ f args with
        | none =>
          rw [h1, h3] at hv
          cases h4 : typesOf τ f.tyOf args <;> simp [h4] at hv
        | some vs =>
          rw [h1, h2] at h
          rw [vals_ty hT args ats vs h2 h3]
          exact h
  | .add x y, a, v, h, hv => by
    simp only [typeOf] at h ⊢
    simp only [evalVal] at hv
    cases h1 : (evalVal τ f x).bind Val.asInt with
    | none => rw [h1] at hv; simp at hv
    | some z =>
      obtain ⟨w, hw⟩ := int_of_some h1
      exact val_ty hT x a w h hw
  | .sub x y, a, v, h, hv => by
    simp only [typeOf] at h ⊢
    simp only [evalVal] at hv
    cases h1 : (evalVal τ f x).bind Val.asInt with
    | none => rw [h1] at hv; simp at hv
    | some z =>
      obtain ⟨w, hw⟩ := int_of_some h1
      exact val_ty hT x a w h hw
  | .mul x y, a, v, h, hv => by
    simp only [typeOf] at h ⊢
    simp only [evalVal] at hv
    cases h1 : (evalVal τ f x).bind Val.asInt with
    | none => rw [h1] at hv; simp at hv
    | some z =>
      obtain ⟨w, hw⟩ := int_of_some h1
      exact val_ty hT x a w h hw

theorem vals_ty (hT : ∀ x a b, f.tyOf x = some a → T x = some b → a = b) :
    ∀ (ts : Terms) (as : List τ.Ty) (vs : List Val), typesOf τ T ts = some as →
      evalVals τ f ts = some vs → typesOf τ f.tyOf ts = some as
  | .nil, _, _, h, _ => by simpa only [typesOf] using h
  | .cons t r, as, vs, h, hv => by
    simp only [typesOf] at h ⊢
    simp only [evalVals] at hv
    cases h1 : typeOf τ T t with
    | none => simp [h1] at h
    | some a =>
      cases h2 : typesOf τ T r with
      | none => simp [h1, h2] at h
      | some as' =>
        cases h3 : evalVal τ f t with
        | none => simp [h3] at hv
        | some v =>
          cases h4 : evalVals τ f r with
          | none => simp [h3, h4] at hv
          | some vs' =>
            rw [h1, h2] at h
            rw [val_ty hT t a v h1 h3, vals_ty hT r as' vs' h2 h4]
            exact h
end

end Types

/-! ## Relations -/

/-- A reading that also gives each domain predicate its row's value. -/
structure RelReading (E : Env σ) (C : Ctx) (f : RelFrame σ.toRelSetting) (I : Interp) : Prop
    extends Reading E C f I where
  doms : ∀ {d k}, E.dom d = .ok k → ∀ zs,
    I.dom k zs = d.holds zs

/-- That what a relation's translation needs holds, where it was asked for it. -/
def Met (C : Ctx) (I : Interp) (x : RelRes) : Prop :=
  C.needs = false ∨ ∃ ds, x.need = some ds ∧ ∀ d ∈ ds, d.holds I

/-- What a relation's translation says of it. -/
structure RelDen (C : Ctx) (f : RelFrame σ.toRelSetting) (I : Interp) (x : RelRes) (r : Rel) : Prop where
  truth : Met C I x → ∀ b, evalRel σ.toRelSetting f r = some b → (x.lit.holds I ↔ b = true) ∧ ∀ l ∈ x.made, l.holds I
  need : C.needs = true → ∀ ds, x.need = some ds → (∀ d ∈ ds, d.holds I) →
    ∃ b, evalRel σ.toRelSetting f r = some b
  facts : ∀ l ∈ x.facts, l.holds I

variable {E : Env σ} {C : Ctx} {f : RelFrame σ.toRelSetting} {I : Interp}

theorem operands_den (laws : StateLaws σ) (R : Reading E C f I) :
    ∀ (ts : Terms) (x : List Affine × Option (List Lit) × List Lit), operandsTr E C ts.toList = .ok x →
      (∀ vs, evalVals σ.toRelSetting f ts = some vs → vs = (x.1.map (Affine.eval I.val)).map Val.int) ∧
      (C.needs = true → ∀ ds, x.2.1 = some ds → (∀ d ∈ ds, d.holds I) →
        ∃ vs, evalVals σ.toRelSetting f ts = some vs) ∧ ∀ l ∈ x.2.2, l.holds I
  | .nil, x, h => by
    simp only [Terms.toList, operandsTr] at h
    cases h
    refine ⟨fun vs hv => ?_, fun _ _ _ _ => ⟨[], by simp only [evalVals]⟩, fun l hl => by cases hl⟩
    simp only [evalVals] at hv
    cases hv
    rfl
  | .cons t r, x, h => by
    simp only [Terms.toList, operandsTr] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    split at h
    · cases h
    · next hsu =>
      have hsu' : y.sure = true := by simpa using hsu
      obtain ⟨e, he, h⟩ := bind_ok h
      obtain ⟨rest, hr, h⟩ := bind_ok h
      cases pure_ok h
      have D := termTr_den laws R t y hy
      have N := D.num R he
      obtain ⟨h1, h2, h3⟩ := operands_den laws R r rest hr
      refine ⟨fun vs hv => ?_, fun hn ds hds hh => ?_, fun l hl => ?_⟩
      · simp only [evalVals] at hv
        cases h4 : evalVal σ.toRelSetting f t with
        | none => simp [h4] at hv
        | some v =>
          cases h5 : evalVals σ.toRelSetting f r with
          | none => simp [h4, h5] at hv
          | some vs' =>
            simp only [h4, h5] at hv
            cases hv
            obtain ⟨h6, h7⟩ := N.val v h4
            obtain ⟨z, rfl⟩ := h6 hsu'
            rw [h1 vs' h5, List.map_cons, List.map_cons, h7 z rfl]
      · obtain ⟨a, b, ha, hb, rfl⟩ := both_some hds
        obtain ⟨z, hz⟩ := N.need hn (Res.ints_of_sure hsu') a ha fun d hd => hh d (List.mem_append_left _ hd)
        obtain ⟨vs, hvs⟩ := h2 hn b hb fun d hd => hh d (List.mem_append_right _ hd)
        exact ⟨.int z :: vs, by simp only [evalVals, hz, hvs]⟩
      · exact (List.mem_append.1 hl).elim (D.2 l) (h3 l)

/-- A predicate's literal holds where the predicate does, at constants too. -/
theorem domLit_den (R : RelReading E C f I) {d : DomKey σ} {es : List Affine} {l : Lit} (h : domLit E d es = .ok l) :
    l.holds I ↔ d.holds (es.map (Affine.eval I.val)) = true := by
  unfold domLit at h
  split at h
  · next hc =>
    cases pure_ok h
    have he : es.map (Affine.eval I.val) = es.map (·.const) := List.map_congr_left fun e hm => by
      have h1 : e.coeffs.isEmpty = true := List.all_eq_true.1 hc e hm
      simp only [Affine.eval, List.isEmpty_iff.1 h1, List.foldl_nil]
    rw [he]
    cases d.holds (es.map (·.const)) with
    | true => exact ⟨fun _ => rfl, fun _ => Int.le_refl 0⟩
    | false =>
      refine ⟨fun h1 => ?_, fun h1 => by cases h1⟩
      have h2 : (1 : Int) ≤ 0 := h1
      omega
  · obtain ⟨k, hk, h⟩ := bind_ok h
    cases pure_ok h
    simp only [Lit.holds]
    rw [R.doms hk]

/-- A domain atom's translation, for whichever relation its row's value is. -/
theorem domain_den (laws : StateLaws σ) (R : RelReading E C f I) {q : String} {tys ats : List σ.Ty}
    {args : Terms} {x : RelRes} {r : Rel} (h : domainTr E C q tys args.toList ats = .ok x)
    (ht : typesOf σ.toRelSetting (E.typeName C) args = some ats)
    (he : typesOf σ.toRelSetting f.tyOf args = some ats → evalRel σ.toRelSetting f r = evalQuery σ.toRelSetting f q tys args)
    (hs : ∀ b, evalRel σ.toRelSetting f r = some b → ∃ vs, evalVals σ.toRelSetting f args = some vs) :
    RelDen C f I x r := by
  unfold domainTr at h
  obtain ⟨y, hy, h⟩ := bind_ok h
  obtain ⟨k, hk, h⟩ := bind_ok h
  obtain ⟨m, hm, h⟩ := bind_ok h
  cases pure_ok h
  obtain ⟨h1, h2, h3⟩ := operands_den laws R.toReading args y hy
  have hkd : k.holds I ↔ (DomKey.at ⟨q, tys, ats, false⟩ (y.1.map (Affine.eval I.val)) == some true) = true :=
    domLit_den R hk
  have hmd : m.holds I ↔ (DomKey.at ⟨q, tys, ats, false⟩ (y.1.map (Affine.eval I.val))).isSome = true :=
    domLit_den R hm
  have hq : ∀ vs, evalVals σ.toRelSetting f args = some vs →
      evalRel σ.toRelSetting f r = DomKey.at ⟨q, tys, ats, false⟩ (y.1.map (Affine.eval I.val)) := by
    intro vs hv
    have h4 := vals_ty R.agree args ats vs ht hv
    rw [he h4]
    simp only [evalQuery, h4, hv, DomKey.at]
    rw [← h1 vs hv]
    cases σ.rowValue q tys ats vs with
    | none => rfl
    | some v => cases v <;> rfl
  refine ⟨fun _ b hb => ?_, fun hn ds hds hh => ?_, h3⟩
  · obtain ⟨vs, hv⟩ := hs b hb
    have h5 := hq vs hv
    rw [hb] at h5
    refine ⟨?_, fun l hl => ?_⟩
    · rw [hkd, ← h5]
      cases b <;> simp
    · rw [List.mem_singleton.1 hl, hmd, ← h5]
      rfl
  · obtain ⟨ds', h5, rfl⟩ := rel_map_some hds
    obtain ⟨vs, hv⟩ := h2 hn ds' h5 fun d hd => hh d (List.mem_append_left _ hd)
    have h7 := hmd.1 (hh _ (List.mem_append_right ds' (List.mem_singleton.2 rfl)))
    rw [← hq vs hv] at h7
    exact Option.isSome_iff_exists.1 h7

theorem cmpLit_iff {op : Cmp} {a b : Affine} :
    (cmpLit op a b).holds I ↔ op.eval (a.eval I.val) (b.eval I.val) = true := by
  cases op <;> simp only [cmpLit, Lit.holds, Der.Affine.sub_def, Der.Affine.add_def, Der.Affine.one_def,
    Der.Affine.eval_add, Der.Affine.eval_sub, Der.Affine.eval_ofConst, Cmp.eval, decide_eq_true_eq] <;> omega

theorem needs_some {x y : Res σ} {ds : List Lit} (h : x.needs y = some ds) :
    x.ints = true ∧ y.ints = true ∧ ∃ a b, x.need = some a ∧ y.need = some b ∧ ds = a ++ b := by
  unfold Res.needs at h
  split at h
  · next hs =>
    rw [Bool.and_eq_true] at hs
    exact ⟨hs.1, hs.2, both_some h⟩
  · cases h

/-- What the operands of a row that has a value say. -/
theorem leafMade_hold (laws : StateLaws σ) (R : Reading E C f I) {t : Term} {v : Val}
    (hv : evalVal σ.toRelSetting f t = some v) : ∀ l ∈ leafMade E C t, l.holds I := by
  intro l hl
  unfold leafMade at hl
  split at hl
  · next b s e need read =>
    obtain ⟨z, rfl⟩ := sharedRead_int laws R (fun r hr => termTr_den laws R t r hr) read hv
    unfold orNone at hl
    split at hl
    · next ls hls => exact madeTr_holds laws R.needed t .int ls hls _ hv (MadeAs.of_int _ _) l hl
    · cases hl
  · cases hl

theorem ints_valued {a b : Term} {g : Int → Int → Int} {v : Val}
    (h : (match (evalVal σ.toRelSetting f a).bind Val.asInt, (evalVal σ.toRelSetting f b).bind Val.asInt with
      | some m, some n => some (Val.int (g m n))
      | _, _ => none) = some v) :
    (∃ m, evalVal σ.toRelSetting f a = some (.int m)) ∧ ∃ n, evalVal σ.toRelSetting f b = some (.int n) := by
  split at h
  · next m n hm hn =>
    obtain ⟨u, hu, hu'⟩ := rel_bind_some hm
    obtain ⟨u2, hu2, hu2'⟩ := rel_bind_some hn
    constructor
    · cases u with
      | int k => exact ⟨k, hu⟩
      | other _ => cases hu'
    · cases u2 with
      | int k => exact ⟨k, hu2⟩
      | other _ => cases hu2'
  · cases h

mutual
theorem madeParts_hold (laws : StateLaws σ) (R : Reading E C f I) : ∀ (t : Term) (v : Val),
    evalVal σ.toRelSetting f t = some v → ∀ l ∈ madeParts E C t, l.holds I
  | .row q tys args, v, hv, l, hl => by
    simp only [madeParts] at hl
    obtain ⟨vs, hvs⟩ := row_valued hv
    exact madeEach_hold laws R args vs hvs l hl
  | .add a b, v, hv, l, hl => by
    simp only [madeParts] at hl
    simp only [evalVal] at hv
    obtain ⟨⟨m, hm⟩, n, hn⟩ := ints_valued hv
    exact (List.mem_append.1 hl).elim (madeParts_hold laws R a _ hm l) (madeParts_hold laws R b _ hn l)
  | .sub a b, v, hv, l, hl => by
    simp only [madeParts] at hl
    simp only [evalVal] at hv
    obtain ⟨⟨m, hm⟩, n, hn⟩ := ints_valued hv
    exact (List.mem_append.1 hl).elim (madeParts_hold laws R a _ hm l) (madeParts_hold laws R b _ hn l)
  | .mul a b, v, hv, l, hl => by
    simp only [madeParts] at hl
    simp only [evalVal] at hv
    obtain ⟨⟨m, hm⟩, n, hn⟩ := ints_valued hv
    exact (List.mem_append.1 hl).elim (madeParts_hold laws R a _ hm l) (madeParts_hold laws R b _ hn l)
  | .lit .., _, hv, l, hl | .flt .., _, hv, l, hl | .name _, _, hv, l, hl | .entry _, _, hv, l, hl
  | .field .., _, hv, l, hl | .payload .., _, hv, l, hl | .deref _, _, hv, l, hl | .index .., _, hv, l, hl
  | .measure .., _, hv, l, hl => by
    simp only [madeParts] at hl
    exact leafMade_hold laws R hv l hl

theorem madeEach_hold (laws : StateLaws σ) (R : Reading E C f I) : ∀ (ts : Terms) (vs : List Val),
    evalVals σ.toRelSetting f ts = some vs → ∀ l ∈ madeEach E C ts, l.holds I
  | .nil, _, _, l, hl => by
    simp only [madeEach] at hl
    cases hl
  | .cons t r, vs, hv, l, hl => by
    simp only [madeEach] at hl
    obtain ⟨⟨v, h1⟩, vs', h2⟩ := cons_valued hv
    exact (List.mem_append.1 hl).elim (madeParts_hold laws R t v h1 l) (madeEach_hold laws R r vs' h2 l)
end

/-- The rows of a term that is an integer are integers, and what their operands
say holds. -/
theorem madeOf_hold (laws : StateLaws σ) (R : Reading E C f I) (hb : C.bound = []) : ∀ (t : Term) (z : Int),
    evalVal σ.toRelSetting f t = some (.int z) → ∀ l ∈ madeOf E C t, l.holds I
  | .row q tys args, z, hz, l, hl => by
    simp only [madeOf] at hl
    obtain ⟨vs, hvs⟩ := row_valued hz
    rcases List.mem_append.1 hl with hl | hl
    · unfold rowMade at hl
      split at hl
      · next x hx =>
        cases ha : findAt Key.same E.keys (.made (.row q tys x.1)) with
        | none => rw [ha] at hl; cases hl
        | some a =>
          rw [ha] at hl
          rw [List.mem_singleton.1 hl, holds_isOne]
          refine (R.made (a := a) (by unfold Env.key; rw [ha])
            (by rw [List.any_eq_false]; intro y _ h; rw [hb] at h; cases h)).2 ?_
          have same := (row_agrees q tys ((spellArgs_den laws R args x hx).val ⟨vs, hvs⟩)).1
          unfold evalInt
          rw [show (Spelled.row q tys x.1).fill I.val = .row q tys (x.1.fill I.val) by simp only [Spelled.fill],
            same, hz]
          rfl
      · cases hl
    · exact madeEach_hold laws R args vs hvs l hl
  | .add a b, z, hz, l, hl => by
    simp only [madeOf] at hl
    simp only [evalVal] at hz
    obtain ⟨⟨m, hm⟩, n, hn⟩ := ints_valued hz
    exact (List.mem_append.1 hl).elim (madeOf_hold laws R hb a m hm l) (madeOf_hold laws R hb b n hn l)
  | .sub a b, z, hz, l, hl => by
    simp only [madeOf] at hl
    simp only [evalVal] at hz
    obtain ⟨⟨m, hm⟩, n, hn⟩ := ints_valued hz
    exact (List.mem_append.1 hl).elim (madeOf_hold laws R hb a m hm l) (madeOf_hold laws R hb b n hn l)
  | .mul a b, z, hz, l, hl => by
    simp only [madeOf] at hl
    simp only [evalVal] at hz
    obtain ⟨⟨m, hm⟩, n, hn⟩ := ints_valued hz
    exact (List.mem_append.1 hl).elim (madeOf_hold laws R hb a m hm l) (madeOf_hold laws R hb b n hn l)
  | .lit .., _, _, _, hl | .flt .., _, _, _, hl | .name _, _, _, _, hl | .entry _, _, _, _, hl
  | .field .., _, _, _, hl | .payload .., _, _, _, hl | .deref _, _, _, _, hl | .index .., _, _, _, hl
  | .measure .., _, _, _, hl => by
    simp only [madeOf] at hl
    cases hl

/-- A term whose translation's needs hold has a value. -/
theorem Den.valued {t : Term} {r : Res σ} (D : Den E C f I r t) (hn : C.needs = true)
    {ds : List Lit} (hd : r.need = some ds) (hh : ∀ d ∈ ds, d.holds I) :
    ∃ v, evalVal σ.toRelSetting f t = some v := by
  cases hs : r.shape with
  | num e =>
    have h1 := D.1
    rw [hs] at h1
    have hi : r.ints = true := by
      unfold Res.ints
      rw [hs]
      exact Bool.or_true _
    obtain ⟨z, hz⟩ := h1.need hn hi ds hd hh
    exact ⟨_, hz⟩
  | «at» v p ty =>
    have A := D.part hs
    obtain ⟨c, e, w, h1, h2, _⟩ := A.need hn ds hd hh
    exact ⟨Val.ofOwned w, by rw [A.val, h1, valueOf_of h2]⟩

theorem cmp_den (laws : StateLaws σ) (R : Reading E C f I) {op : Cmp} {a b : Term} {x : RelRes}
    (h : relTr E C (.cmp op a b) = .ok x) : RelDen C f I x (.cmp op a b) := by
  unfold relTr at h
  obtain ⟨y, hy, h⟩ := bind_ok h
  obtain ⟨z, hz, h⟩ := bind_ok h
  split at h
  · next hs =>
    obtain ⟨c, hc, h⟩ := bind_ok h
    cases pure_ok h
    have Dy := termTr_den laws R a y hy
    have Dz := termTr_den laws R b z hz
    obtain ⟨equal, ranges⟩ := compareTr_den laws R Dy Dz hc
    have unordered : ordered op = false := by
      cases ho : ordered op with
      | false => rfl
      | true => simp [ho] at hs
    have relates : ∀ u w, evalVal σ.toRelSetting f a = some u → evalVal σ.toRelSetting f b = some w →
        ∃ t, evalRel σ.toRelSetting f (.cmp op a b) = some t ∧
          ((if op = .ne then (Der.valueEq c.1).neg else Der.valueEq c.1).holds I ↔ t = true) := by
      intro u w hu hw
      obtain ⟨t, he, hn, hold⟩ := equal u w hu hw
      cases op with
      | eq => exact ⟨t, he, hold⟩
      | ne =>
        refine ⟨!t, hn, ?_⟩
        simp only [↓reduceIte, Der.Lit.holds_neg, hold]
        cases t <;> simp
      | _ => cases unordered
    refine ⟨fun _ t ht => ⟨?_, fun l hl => by cases hl⟩, fun hn ds hds hh => ?_, fun l hl => ?_⟩
    · cases h1 : evalVal σ.toRelSetting f a with
      | none => simp [evalRel, h1] at ht
      | some u =>
        cases h2 : evalVal σ.toRelSetting f b with
        | none => cases u <;> simp [evalRel, h1, h2] at ht
        | some w =>
          obtain ⟨t', h3, hold⟩ := relates u w h1 h2
          rw [ht] at h3
          cases h3
          exact hold
    · obtain ⟨d1, d2, h1, h2, rfl⟩ := both_some hds
      obtain ⟨u, hu⟩ := Dy.valued hn h1 fun d hd => hh d (List.mem_append_left _ hd)
      obtain ⟨w, hw⟩ := Dz.valued hn h2 fun d hd => hh d (List.mem_append_right _ hd)
      obtain ⟨t, h3, _⟩ := relates u w hu hw
      exact ⟨t, h3⟩
    · rcases List.mem_append.1 hl with hl | hl
      · exact (List.mem_append.1 hl).elim (Dy.2 l) (Dz.2 l)
      · exact ranges l hl
  · next hs =>
    obtain ⟨e, he, h⟩ := bind_ok h
    obtain ⟨e', he', h⟩ := bind_ok h
    cases pure_ok h
    have Dy := termTr_den laws R a y hy
    have Dz := termTr_den laws R b z hz
    have Ny := Dy.num R he
    have Nz := Dz.num R he'
    refine ⟨fun hmet t ht => ?_, fun hn ds hds hh => ?_,
      fun l hl => (List.mem_append.1 hl).elim (Dy.2 l) (Dz.2 l)⟩
    · simp only [evalRel] at ht
      cases h1 : evalVal σ.toRelSetting f a with
      | none => simp [h1] at ht
      | some u =>
        cases h2 : evalVal σ.toRelSetting f b with
        | none => cases u <;> simp [h1, h2] at ht
        | some w =>
          obtain ⟨p1, p2⟩ := Ny.val u h1
          obtain ⟨p3, p4⟩ := Nz.val w h2
          cases u with
          | int m =>
            cases w with
            | int n =>
              simp only [h1, h2] at ht
              cases ht
              refine ⟨by rw [cmpLit_iff, p2 m rfl, p4 n rfl], fun l hl => ?_⟩
              dsimp only at hl
              rcases List.mem_append.1 hl with hl | hl
              · split at hl
                · next hb =>
                  rcases List.mem_append.1 hl with hl | hl
                  · exact madeOf_hold laws R (List.isEmpty_iff.1 hb) a m h1 l hl
                  · exact madeOf_hold laws R (List.isEmpty_iff.1 hb) b n h2 l hl
                · cases hl
              · rcases List.mem_append.1 hl with hl | hl
                · exact madeHere_holds laws R h1 (MadeAs.of_int _ _) l hl
                · exact madeHere_holds laws R h2 (MadeAs.of_int _ _) l hl
            | other _ => simp [h1, h2] at ht
          | other o =>
            cases w with
            | int n => simp [h1, h2] at ht
            | other o' =>
              exfalso
              by_cases hsu : y.sure = true
              · obtain ⟨_, hq⟩ := p1 hsu
                cases hq
              · by_cases hsu' : z.sure = true
                · obtain ⟨_, hq⟩ := p3 hsu'
                  cases hq
                · by_cases hop : ordered op = true
                  · cases op <;> simp_all [ordered]
                  · have hboth : (C.needs && y.ints && z.ints) = true := by
                      cases hb : (C.needs && y.ints && z.ints) with
                      | true => rfl
                      | false => exact absurd (by rw [hb]; simp [hop, hsu, hsu']) hs
                    have hneeds := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hboth).1).1
                    -- what the comparison needs makes both operands integers
                    rcases hmet with hmet | ⟨ds, hds, hh⟩
                    · rw [hmet] at hneeds
                      cases hneeds
                    · obtain ⟨s1, _, d1, _, g1, _, rfl⟩ := needs_some hds
                      obtain ⟨m, hm⟩ := Ny.need hneeds s1 d1 g1 fun d hd => hh d (List.mem_append_left _ hd)
                      rw [h1] at hm
                      cases hm
    · obtain ⟨s1, s2, d1, d2, h1, h2, rfl⟩ := needs_some hds
      obtain ⟨m, hm⟩ := Ny.need hn s1 d1 h1 fun d hd => hh d (List.mem_append_left _ hd)
      obtain ⟨n, hn'⟩ := Nz.need hn s2 d2 h2 fun d hd => hh d (List.mem_append_right _ hd)
      exact ⟨op.eval m n, by simp only [evalRel, hm, hn']⟩

theorem paired_den (laws : StateLaws σ) (R : Reading E C f I) {a b : Term} {x : RelRes}
    (h : relTr E C (.paired a b) = .ok x) : RelDen C f I x (.paired a b) := by
  unfold relTr at h
  obtain ⟨y, hy, h⟩ := bind_ok h
  have Dy := termTr_den laws R a y hy
  split at h
  · next hab =>
    have hx := pure_ok h
    have he := rel_term_beq_eq _ _ hab
    subst he
    subst hx
    have ht : Lit.top.holds I := by
      have h0 : (0 : Affine).eval I.val = 0 := Der.Affine.eval_ofConst _ _
      simp [Lit.top, Lit.holds, h0]
    have hv : ∀ v, evalVal σ.toRelSetting f a = some v → evalRel σ.toRelSetting f (.paired a a) = some true := by
      intro v hv
      cases v with
      | int z => simp [evalRel, hv]
      | other w => simp [evalRel, hv, same_refl w]
    refine ⟨fun _ t htr => ?_, fun hn ds hds hh => ?_, Dy.2⟩
    · cases h1 : evalVal σ.toRelSetting f a with
      | none => simp [evalRel, h1] at htr
      | some v =>
        rw [hv v h1] at htr
        cases htr
        exact ⟨⟨fun _ => rfl, fun _ => ht⟩, madeHere_holds laws R h1 (MadeAs.of_value _ _)⟩
    · obtain ⟨v, h1⟩ := Dy.valued hn hds hh
      exact ⟨true, hv v h1⟩
  · obtain ⟨z, hz, h⟩ := bind_ok h
    split at h
    · cases h
    · next hs =>
      have hs' : y.sure = true ∧ z.sure = true := by simpa using hs
      obtain ⟨e, he, h⟩ := bind_ok h
      obtain ⟨e', he', h⟩ := bind_ok h
      cases pure_ok h
      have Dz := termTr_den laws R b z hz
      have Ny := Dy.num R he
      have Nz := Dz.num R he'
      refine ⟨fun _ t ht => ⟨?_, fun l hl => by cases hl⟩, fun hn ds hds hh => ?_,
        fun l hl => (List.mem_append.1 hl).elim (Dy.2 l) (Dz.2 l)⟩
      · simp only [evalRel] at ht
        cases h1 : evalVal σ.toRelSetting f a with
        | none => simp [h1] at ht
        | some u =>
          cases h2 : evalVal σ.toRelSetting f b with
          | none => cases u <;> simp [h1, h2] at ht
          | some w =>
            obtain ⟨p1, p2⟩ := Ny.val u h1
            obtain ⟨p3, p4⟩ := Nz.val w h2
            obtain ⟨m, rfl⟩ := p1 hs'.1
            obtain ⟨n, rfl⟩ := p3 hs'.2
            simp only [h1, h2] at ht
            cases ht
            simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, p2 m rfl, p4 n rfl, beq_iff_eq]
            omega
      · obtain ⟨d1, d2, h1, h2, rfl⟩ := both_some hds
        obtain ⟨m, hm⟩ := Ny.need hn (Res.ints_of_sure hs'.1) d1 h1 fun d hd => hh d (List.mem_append_left _ hd)
        obtain ⟨n, hn'⟩ := Nz.need hn (Res.ints_of_sure hs'.2) d2 h2 fun d hd => hh d (List.mem_append_right _ hd)
        exact ⟨m == n, by simp only [evalRel, hm, hn']⟩

theorem isV_den (laws : StateLaws σ) (R : Reading E C f I) {t : Term} {neg : Bool} {vn : String} {x : RelRes}
    (h : relTr E C (.isV t neg vn) = .ok x) : RelDen C f I x (.isV t neg vn) := by
  unfold relTr at h
  obtain ⟨y, hy, h⟩ := bind_ok h
  have D := termTr_den laws R t y hy
  split at h
  · next v p ty hs =>
    have hk : t.isRow = false := by
      cases t with
      | row q tys args =>
        unfold termTr at hy
        obtain ⟨_, _, hy⟩ := bind_ok hy
        obtain ⟨_, _, hy⟩ := bind_ok hy
        obtain ⟨_, _, hy⟩ := bind_ok hy
        cases pure_ok hy
        cases hs
      | _ => rfl
    have A := D.part hs
    split at h
    · next n hi hr =>
      obtain ⟨a, ha, h⟩ := bind_ok h
      cases pure_ok h
      obtain ⟨vs, hvs, hn⟩ := rel_bind_some hi
      refine ⟨fun _ b hb => ⟨?_, ?_⟩, fun hns ds hds hh => ?_, D.2⟩
      · rw [RelSubst.evalRel_isV _ t neg vn hk] at hb
        cases h1 : readAt σ.toRelSetting f false t with
        | none => simp [h1] at hb
        | some r =>
          obtain ⟨c, ty0, e⟩ := r
          obtain ⟨_, rfl, h2⟩ := A.read c ty0 e h1
          simp only [h1, Option.bind_some, RelSubst.isVOf, hvs] at hb
          cases h3 : c.value? with
          | none => simp [h3] at hb
          | some w =>
            simp only [h3, hn] at hb
            cases h4 : w.tag? with
            | none => simp [h4] at hb
            | some tag =>
              simp only [h4] at hb
              have h5 := R.tag ha (h2 w h3).1
              rw [h4] at h5
              have h5' : I.val a = (tag : Int) := h5
              cases hb
              cases neg <;>
                simp only [Der.variantLit, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Lit.holds,
                  Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var, Der.Affine.eval_ofConst, h5',
                  beq_iff_eq, bne_iff_ne, ne_eq] <;> omega
      · rw [RelSubst.evalRel_isV _ t neg vn hk] at hb
        cases h1 : readAt σ.toRelSetting f false t with
        | none => simp [h1] at hb
        | some r =>
          obtain ⟨c, ty0, e⟩ := r
          have hty := (A.read c ty0 e h1).2.1
          simp only [h1, Option.bind_some, RelSubst.isVOf, hty, hvs] at hb
          cases h3 : c.value? with
          | none => simp [h3] at hb
          | some w =>
            simp only [h3, hn] at hb
            refine madeHere_holds laws R (x := Val.ofOwned w) (by rw [A.val, h1]; exact valueOf_of h3)
              ⟨fun h => (by cases h), fun _ c1 ty1 e1 w1 j1 j2 => ?_⟩
            rw [h1] at j1
            cases j1
            rw [h3] at j2
            cases j2
            cases h4 : w.tag? with
            | none => simp [h4] at hb
            | some _ => rfl
      · simp only [hns, ↓reduceIte] at hds
        obtain ⟨c, e, w, h1, h2, h3⟩ := A.need hns ds hds hh
        unfold inTypeRange at h3
        rw [hr, hvs] at h3
        cases vs with
        | nil => cases hn
        | cons v0 vs =>
          cases w with
          | agg hp tag ps =>
            refine ⟨if neg then tag != n else tag == n, ?_⟩
            rw [RelSubst.evalRel_isV _ t neg vn hk]
            simp only [h1, Option.bind_some, RelSubst.isVOf, h2, hvs, hn, Owned.tag?]
          | _ => cases h3
    · cases h
  · cases h

/-- A truth row of two truth values. -/
def onTruths : TruthRow → Bool → Bool → Bool
  | .band, p, q => p && q
  | .bor, p, q => p || q
  | .bxor, p, q => p != q
  | .bnot, _, _ => false

theorem rowLit_den {k : TruthRow} {a b l : Lit} {p q : Bool} (h : rowLit (σ := σ) k a b = .ok l)
    (ha : a.holds I ↔ p = true) (hb : b.holds I ↔ q = true) :
    l.holds I ↔ onTruths k p q = true := by
  cases k <;> cases h <;> simp only [Lit.holds, ha, hb, onTruths] <;> cases p <;> cases q <;> simp

theorem met_both {x y : RelRes} {l : Lit} {fs ms : List Lit} (h : Met C I ⟨l, both x.need y.need, fs, ms⟩) :
    Met C I x ∧ Met C I y := by
  rcases h with h | ⟨ds, hds, hh⟩
  · exact ⟨.inl h, .inl h⟩
  · obtain ⟨d1, d2, h1, h2, rfl⟩ := both_some hds
    exact ⟨.inr ⟨d1, h1, fun d hd => hh d (List.mem_append_left _ hd)⟩,
      .inr ⟨d2, h2, fun d hd => hh d (List.mem_append_right _ hd)⟩⟩

theorem truth2_den {k : TruthRow} {a b : Rel} {x y : RelRes} {l : Lit} (h : rowLit (σ := σ) k x.lit y.lit = .ok l)
    (X : RelDen C f I x a) (Y : RelDen C f I y b) :
    RelDen C f I ⟨l, both x.need y.need, x.facts ++ y.facts, x.made ++ y.made⟩ (.truth2 k a b) := by
  have hv : ∀ p q, evalRel σ.toRelSetting f a = some p → evalRel σ.toRelSetting f b = some q →
      evalRel σ.toRelSetting f (.truth2 k a b) = some (onTruths k p q) := by
    intro p q hp hq
    cases k <;> first | (cases h; done) | simp only [evalRel, hp, hq, onTruths]
  refine ⟨fun hmet t ht => ?_, fun hn ds hds hh => ?_, fun l hl => (List.mem_append.1 hl).elim (X.facts l) (Y.facts l)⟩
  · obtain ⟨mx, my⟩ := met_both hmet
    cases hp : evalRel σ.toRelSetting f a with
    | none => cases k <;> simp [evalRel, hp] at ht
    | some p =>
      cases hq : evalRel σ.toRelSetting f b with
      | none => cases k <;> simp [evalRel, hp, hq] at ht
      | some q =>
        rw [hv p q hp hq] at ht
        cases ht
        exact ⟨rowLit_den h (X.truth mx p hp).1 (Y.truth my q hq).1,
          fun l hl => (List.mem_append.1 hl).elim ((X.truth mx p hp).2 l) ((Y.truth my q hq).2 l)⟩
  · obtain ⟨d1, d2, h1, h2, rfl⟩ := both_some hds
    obtain ⟨p, hp⟩ := X.need hn d1 h1 fun d hd => hh d (List.mem_append_left _ hd)
    obtain ⟨q, hq⟩ := Y.need hn d2 h2 fun d hd => hh d (List.mem_append_right _ hd)
    exact ⟨_, hv p q hp hq⟩

/-- A translated relation's literal has the relation's truth value. -/
theorem relTr_den (laws : StateLaws σ) (R : RelReading E C f I) :
    ∀ (r : Rel) (x : RelRes), relTr E C r = .ok x → RelDen C f I x r
  | .truth1 .bnot a, x, h => by
    unfold relTr at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    cases pure_ok h
    have Y := relTr_den laws R a y hy
    refine ⟨fun hmet t ht => ?_, fun hn ds hds hh => ?_, Y.facts⟩
    · simp only [evalRel] at ht
      obtain ⟨p, hp, rfl⟩ := rel_map_some ht
      have hY := Y.truth hmet p hp
      refine ⟨?_, hY.2⟩
      simp only [Lit.holds, hY.1]
      cases p <;> simp
    · obtain ⟨p, hp⟩ := Y.need hn ds hds hh
      exact ⟨!p, by simp only [evalRel, hp, Option.map_some]⟩
  | .truth1 .band _, _, h => by unfold relTr at h; cases h
  | .truth1 .bor _, _, h => by unfold relTr at h; cases h
  | .truth1 .bxor _, _, h => by unfold relTr at h; cases h
  | .truth2 k a b, x, h => by
    unfold relTr at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨z, hz, h⟩ := bind_ok h
    obtain ⟨l, hl, h⟩ := bind_ok h
    cases pure_ok h
    exact truth2_den hl (relTr_den laws R a y hy) (relTr_den laws R b z hz)
  | .cmp op a b, x, h => cmp_den laws R.toReading h
  | .paired a b, x, h => paired_den laws R.toReading h
  | .isV t neg vn, x, h => isV_den laws R.toReading h
  | .defined q a b, x, h => by
    unfold relTr at h
    split at h
    · next ta tb ht =>
      have h' : domainTr E C q [ta] (Terms.cons a (.cons b .nil)).toList [ta, tb] = .ok x := h
      refine domain_den laws R h' ht (fun hf => ?_) fun t hb => ?_
      · have h1 : typeOf σ.toRelSetting f.tyOf a = some ta := by
          simp only [typesOf] at hf
          cases h2 : typeOf σ.toRelSetting f.tyOf a with
          | none => simp [h2] at hf
          | some u =>
            cases h3 : typeOf σ.toRelSetting f.tyOf b with
            | none => simp [h2, h3] at hf
            | some w =>
              simp only [h2, h3, Option.some.injEq, List.cons.injEq] at hf
              rw [hf.1]
        simp only [evalRel, h1]
      · simp only [evalRel] at hb
        split at hb
        · unfold evalQuery at hb
          split at hb
          · next vs _ hvs => exact ⟨vs, hvs⟩
          · cases hb
        · cases hb
    · cases h
  | .bare (.row q tys args), x, h => by
    unfold relTr at h
    split at h
    · next ts ats h1 h2 =>
      split at h
      · next hq =>
        have he : evalRel σ.toRelSetting f (.bare (.row q tys args)) = evalQuery σ.toRelSetting f q ts args := by
          simp only [evalRel, h1, hq, ↓reduceIte]
        refine domain_den laws R h h2 (fun _ => he) fun t hb => ?_
        rw [he] at hb
        unfold evalQuery at hb
        split at hb
        · next vs _ hvs => exact ⟨vs, hvs⟩
        · cases hb
      · cases h
    · cases h
  | .unchanged _, _, h => by unfold relTr at h; cases h
  | .bare (.lit ..), _, h => by unfold relTr at h; cases h
  | .bare (.flt ..), _, h => by unfold relTr at h; cases h
  | .bare (.name _), _, h => by unfold relTr at h; cases h
  | .bare (.entry _), _, h => by unfold relTr at h; cases h
  | .bare (.field ..), _, h => by unfold relTr at h; cases h
  | .bare (.payload ..), _, h => by unfold relTr at h; cases h
  | .bare (.deref _), _, h => by unfold relTr at h; cases h
  | .bare (.index ..), _, h => by unfold relTr at h; cases h
  | .bare (.measure ..), _, h => by unfold relTr at h; cases h
  | .bare (.add ..), _, h => by unfold relTr at h; cases h
  | .bare (.sub ..), _, h => by unfold relTr at h; cases h
  | .bare (.mul ..), _, h => by unfold relTr at h; cases h

end Kernel.ObligationProblem
