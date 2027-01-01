module

public import Whitefoot.ObligationProblem.TermProof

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

mutual
theorem same_refl : ∀ a : Owned, a.same a = true
  | .int _ _ _ | .float _ _ | .unit | .handle _ => by simp [Owned.same]
  | .agg h t ps => by simp [Owned.same, sameParts_refl ps]
  | .keyed s => by simp [Owned.same, sameSparse_refl s]

theorem sameParts_refl : ∀ a : Parts, Parts.same a a = true
  | .nil => rfl
  | .full v r => by simp [Parts.same, same_refl v, sameParts_refl r]
  | .vacant r => by simp [Parts.same, sameParts_refl r]

theorem sameSparse_refl : ∀ a : Sparse, Sparse.same a a = true
  | .nil _ => by simp [Sparse.same]
  | .cell g p r => by
    have entry : r.numbers.sameEntry p p = true := by cases r.numbers <;> simp [EntryDefault.sameEntry]
    simp [Sparse.same, sameParts_refl p, sameSparse_refl r, entry]
end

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

/-! ## Results of rows -/

/-- The value of an operand whose integer is `z`: that integer, or the float of
the given width whose bits it is. -/
def operandVal : Option Nat → Int → Val
  | none, z => .int z
  | some n, z => .other (.float n z.toNat)

/-- The integer a row's value is, the bits of a float, or 0. -/
def valLeaf : Val → Int
  | .int z => z
  | .other w => intLeaf w

def valTag : Val → Nat
  | .int _ => 0
  | .other w => w.tag?.getD 0

/-- Whether a row's value is one of its result's type, as far as a relation
reads it: an integer, a float of the type's width, or a value that holds a
variant. -/
def valFits (σ : StateSetting) (ty : σ.Ty) (x : Val) : Bool :=
  match σ.range ty, σ.floatOf ty, x with
  | some _, _, .int _ => true
  | some _, _, .other _ => false
  | none, some n, .other (.float m _) => m == n
  | none, some _, _ => false
  | none, none, .other w => w.tag?.isSome
  | none, none, .int _ => false

/-- What a row gives of operands with the given integers. -/
def DomKey.result (d : DomKey σ) (zs : List Int) : Option Val :=
  σ.rowValue d.row d.tys d.ats (List.zipWith operandVal (d.ats.map σ.floatOf) zs)

def subVal : PathVal → Int
  | .sub z => z
  | .sel _ => 0

/-- What a row's value holds below it: its integer, its tag, and whether it is
one of the row's type. -/
def rowEnd (L : Labels) (ty : Option σ.Ty) (x : Option Val) : List PathVal → Int
  | [] =>
    match x with
    | some u => valLeaf u
    | none => 0
  | [.sel n] =>
    match L[n]?, x with
    | some .tag, some u => ((valTag u : Nat) : Int)
    | some .present, some u => if ty.any (valFits σ · u) then 1 else 0
    | _, _ => 0
  | _ => 0

/-- What the version of a row's results holds: along its operands' integers what
the row gives of them. -/
def rowMem (L : Labels) (d : DomKey σ) (q : List PathVal) : Int :=
  rowEnd L (σ.rowType d.row d.tys d.ats) (d.result ((q.take d.ats.length).map subVal)) (q.drop d.ats.length)

theorem rowMem_at (L : Labels) (d : DomKey σ) (zs : List Int) (rest : List PathVal) (h : zs.length = d.ats.length) :
    rowMem L d (zs.map .sub ++ rest) = rowEnd L (σ.rowType d.row d.tys d.ats) (d.result zs) rest := by
  have hl : (zs.map PathVal.sub).length = d.ats.length := by rw [List.length_map, h]
  have hs : (zs.map PathVal.sub).map subVal = zs := by
    rw [List.map_map]
    exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id zs)
  unfold rowMem
  rw [List.take_left' hl, List.drop_left' hl, hs]

/-! ## Relations -/

/-- A reading that also gives each domain predicate its row's value, and the
version of a row's results what the row gives. -/
structure RelReading (E : Env σ) (C : Ctx) (f : RelFrame σ.toRelSetting) (I : Interp) : Prop
    extends Reading E C f I where
  agree : ∀ x a b, f.tyOf x = some a → E.typeName C x = some b → a = b
  doms : ∀ {d k}, E.dom d = .ok k → ∀ zs,
    I.dom k zs = d.holds zs
  app : ∀ {d i v}, E.dom d = .ok i → E.ver (.app i) = .ok v → I.mem v = rowMem E.labels d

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

/-- The rows of a term that is an integer are integers. -/
theorem madeOf_hold (R : Reading E C f I) (hb : C.bound = []) : ∀ (t : Term) (z : Int),
    evalVal σ.toRelSetting f t = some (.int z) → ∀ l ∈ madeOf E t, l.holds I := by
  have two : ∀ {a b : Term} {g : Int → Int → Int} {z : Int},
      (match (evalVal σ.toRelSetting f a).bind Val.asInt, (evalVal σ.toRelSetting f b).bind Val.asInt with
        | some m, some n => some (Val.int (g m n))
        | _, _ => none) = some (.int z) →
      (∃ m, evalVal σ.toRelSetting f a = some (.int m)) ∧ ∃ n, evalVal σ.toRelSetting f b = some (.int n) := by
    intro a b g z h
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
  intro t
  induction t using Term.rec (motive_2 := fun _ => True) with
  | row q tys args _ =>
    intro z hz l hl
    unfold madeOf at hl
    cases ha : findAt Key.same E.keys (.made (.row q tys args)) with
    | none => rw [ha] at hl; cases hl
    | some a =>
      rw [ha] at hl
      rw [List.mem_singleton.1 hl, holds_isOne]
      refine (R.made (a := a) (by unfold Env.key; rw [ha]) (by rw [hb, List.any_eq_false]; intro x _ h; cases h)).2 ?_
      unfold evalInt
      rw [hz]
      rfl
  | add a b iha ihb =>
    intro z hz l hl
    unfold madeOf at hl
    simp only [evalVal] at hz
    obtain ⟨⟨m, hm⟩, n, hn⟩ := two hz
    exact (List.mem_append.1 hl).elim (iha m hm l) (ihb n hn l)
  | sub a b iha ihb =>
    intro z hz l hl
    unfold madeOf at hl
    simp only [evalVal] at hz
    obtain ⟨⟨m, hm⟩, n, hn⟩ := two hz
    exact (List.mem_append.1 hl).elim (iha m hm l) (ihb n hn l)
  | mul a b iha ihb =>
    intro z hz l hl
    unfold madeOf at hl
    simp only [evalVal] at hz
    obtain ⟨⟨m, hm⟩, n, hn⟩ := two hz
    exact (List.mem_append.1 hl).elim (iha m hm l) (ihb n hn l)
  | nil => trivial
  | cons _ _ _ _ => trivial
  | _ =>
    intro z _ l hl
    unfold madeOf at hl
    cases hl

theorem cmp_den (laws : StateLaws σ) (R : Reading E C f I) {op : Cmp} {a b : Term} {x : RelRes}
    (h : relTr E C (.cmp op a b) = .ok x) : RelDen C f I x (.cmp op a b) := by
  unfold relTr at h
  obtain ⟨y, hy, h⟩ := bind_ok h
  obtain ⟨z, hz, h⟩ := bind_ok h
  split at h
  · cases h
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
                  · exact madeOf_hold R (List.isEmpty_iff.1 hb) a m h1 l hl
                  · exact madeOf_hold R (List.isEmpty_iff.1 hb) b n h2 l hl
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

/-- What a row's result, read along its operands' values, says of the row's term. -/
structure RowDen (E : Env σ) (f : RelFrame σ.toRelSetting) (I : Interp) (r : RowRes σ) (t : Term) : Prop where
  type : typeOf σ.toRelSetting f.tyOf t = some r.ty
  mem : ∀ rest, I.mem r.ver (r.path.map (Der.Step.val I.val) ++ rest) =
    rowEnd E.labels (some r.ty) (evalVal σ.toRelSetting f t) rest

theorem RowDen.read (R : Reading E C f I) {r : RowRes σ} {t : Term} (D : RowDen E f I r t) {a : Der.Atom}
    (h : E.readAt C r.ver r.path = .ok a) {u : Val} (hu : evalVal σ.toRelSetting f t = some u) :
    I.val a = valLeaf u := by
  have h1 := D.mem []
  rw [List.append_nil, hu] at h1
  rw [R.read h, h1]
  rfl

theorem RowDen.tag (R : Reading E C f I) {r : RowRes σ} {t : Term} (D : RowDen E f I r t) {a : Der.Atom}
    (h : E.endAt C r.ver r.path .tag = .ok a) {u : Val} (hu : evalVal σ.toRelSetting f t = some u) :
    I.val a = ((valTag u : Nat) : Int) := by
  obtain ⟨n, hn, hr⟩ := endAt_ok h
  have hl := labelAt_spec hn
  rw [R.read hr, List.map_append]
  exact (D.mem [.sel n]).trans (by simp only [rowEnd, hl, hu])

theorem RowDen.present (R : Reading E C f I) {r : RowRes σ} {t : Term} (D : RowDen E f I r t) {a : Der.Atom}
    (h : E.endAt C r.ver r.path .present = .ok a) :
    (isOne a).holds I ↔ ∃ u, evalVal σ.toRelSetting f t = some u ∧ valFits σ r.ty u = true := by
  obtain ⟨n, hn, hr⟩ := endAt_ok h
  have hl := labelAt_spec hn
  have h1 : I.val a = rowEnd E.labels (some r.ty) (evalVal σ.toRelSetting f t) [.sel n] := by
    rw [R.read hr, List.map_append]
    exact D.mem [.sel n]
  rw [holds_isOne, h1]
  cases hu : evalVal σ.toRelSetting f t with
  | none => simp [rowEnd, hl]
  | some u => cases hf : valFits σ r.ty u <;> simp [rowEnd, hl, hf]

/-- An operand that is no row's result has the value its translation says, where
what it needs holds. -/
theorem operandRead_den (laws : StateLaws σ) (R : Reading E C f I) {t : Term} {x : Operand}
    (h : operandRead E C t = .ok x) (hh : ∀ l ∈ x.2.2, l.holds I) :
    evalVal σ.toRelSetting f t = some (operandVal x.2.1 (x.1.eval I.val)) := by
  unfold operandRead at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  have D := termTr_den laws R.needed t r hr
  split at h
  · cases h
  · next ds hd =>
    obtain ⟨e, he, h⟩ := bind_ok h
    have N := D.num R.needed he
    split at h
    · next hsu =>
      cases pure_ok h
      obtain ⟨z, hz⟩ := N.need rfl (Res.ints_of_sure hsu) ds hd hh
      rw [hz]
      exact congrArg (fun z => some (Val.int z)) ((N.val _ hz).2 z rfl).symm
    · split at h
      · next v p ty hs =>
        split at h
        · next n hn =>
          split at h
          · next hty =>
            cases pure_ok h
            have A := D.part hs
            obtain ⟨c, e', w, h1, h2, _⟩ := A.need rfl ds hd hh
            obtain ⟨_, _, h3⟩ := A.read _ _ _ h1
            obtain ⟨h4, _, h5⟩ := h3 w h2
            obtain ⟨b, rfl⟩ := laws.float_values w ty n (h5 hty) hn
            unfold Res.num at he
            rw [hs] at he
            obtain ⟨a, ha, rfl⟩ := map_ok he
            have h6 := h4 []
            rw [List.append_nil] at h6
            have h7 : I.val a = (b : Int) := by
              rw [R.needed.read ha, h6]
              rfl
            rw [A.val, h1, valueOf_of h2]
            show some (Val.other (.float n b)) = some (Val.other (.float n ((Affine.var a).eval I.val).toNat))
            rw [Der.Affine.eval_var, h7, Int.toNat_natCast]
          · cases h
        · cases h
      · cases h

/-- A row's version holds what the row gives, where its operands have values. -/
theorem rowResult_den (R : RelReading E C f I) {q : String} {tys : List String} {args : Terms}
    {x : List Affine × List (Option Nat) × List Lit} {r : RowRes σ} (h : rowResult E C q tys args x = .ok r)
    (hv : evalVals σ.toRelSetting f args = some (List.zipWith operandVal x.2.1 (x.1.map (Affine.eval I.val)))) :
    RowDen E f I r (.row q tys args) := by
  unfold rowResult at h
  split at h
  · next ts ats h1 h2 =>
    split at h
    · next ty hty =>
      split at h
      · next hl =>
        obtain ⟨hlen, hk⟩ := hl
        obtain ⟨i, hi, h⟩ := bind_ok h
        obtain ⟨v, hver, h⟩ := bind_ok h
        cases pure_ok h
        have h4 := vals_ty R.agree args ats _ h2 hv
        refine ⟨by simp only [typeOf, h1, h4]; exact hty, fun rest => ?_⟩
        have hp : (x.1.map Der.Step.sub).map (Der.Step.val I.val) = (x.1.map (Affine.eval I.val)).map PathVal.sub := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun _ _ => rfl
        show I.mem v ((x.1.map Der.Step.sub).map (Der.Step.val I.val) ++ rest) = _
        rw [R.app hi hver, hp, rowMem_at E.labels ⟨q, ts, ats, false⟩ (x.1.map (Affine.eval I.val)) rest
          (by rw [List.length_map]; exact hlen)]
        have he : evalVal σ.toRelSetting f (.row q tys args) =
            DomKey.result ⟨q, ts, ats, false⟩ (x.1.map (Affine.eval I.val)) := by
          simp only [evalVal, h1, h4, hv, DomKey.result]
          rw [hk]
        rw [he]
        exact congrArg (fun ty => rowEnd E.labels ty _ rest) hty
      · cases h
    · cases h
  · cases h

theorem rowOperand_den (R : Reading E C f I) {r : RowRes σ} {t : Term} {ds : List Lit} {x : Operand}
    (h : rowOperand E C r ds = .ok x) (D : (∀ l ∈ ds, l.holds I) → RowDen E f I r t) (hh : ∀ l ∈ x.2.2, l.holds I) :
    evalVal σ.toRelSetting f t = some (operandVal x.2.1 (x.1.eval I.val)) := by
  unfold rowOperand at h
  obtain ⟨p, hp, h⟩ := bind_ok h
  obtain ⟨a, ha, h⟩ := bind_ok h
  split at h
  · next hr =>
    cases pure_ok h
    have D := D fun l hl => hh l (List.mem_append_left _ hl)
    obtain ⟨u, hu, hf⟩ := (D.present R hp).1 (hh _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
    have h3 := D.read R ha hu
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hr
    cases u with
    | int z =>
      rw [hu]
      show _ = some (Val.int ((Affine.var a).eval I.val))
      rw [Der.Affine.eval_var, h3]
      rfl
    | other w => simp [valFits, he] at hf
  · next hr =>
    have hr : σ.range r.ty = none := by simpa using hr
    split at h
    · next n hn =>
      cases pure_ok h
      have D := D fun l hl => hh l (List.mem_append_left _ hl)
      obtain ⟨u, hu, hf⟩ := (D.present R hp).1 (hh _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
      have h3 := D.read R ha hu
      cases u with
      | int z => simp [valFits, hr, hn] at hf
      | other w =>
        cases w with
        | float m b =>
          have hm : m = n := by simpa [valFits, hr, hn] using hf
          subst hm
          rw [hu]
          show _ = some (Val.other (.float m ((Affine.var a).eval I.val).toNat))
          rw [Der.Affine.eval_var, h3]
          show _ = some (Val.other (.float m ((b : Int)).toNat))
          rw [Int.toNat_natCast]
        | _ => simp [valFits, hr, hn] at hf
    · cases h

mutual
/-- An operand has the value its translation says, where what it needs holds. -/
theorem operandTr_den (laws : StateLaws σ) (R : RelReading E C f I) :
    ∀ (t : Term) (x : Operand), operandTr E C t = .ok x → (∀ l ∈ x.2.2, l.holds I) →
      evalVal σ.toRelSetting f t = some (operandVal x.2.1 (x.1.eval I.val))
  | .flt w b, x, h, _ => by
    unfold operandTr at h
    cases h
    simp only [evalVal, operandVal, Der.Affine.eval_ofConst, Int.toNat_natCast]
  | .row q tys args, x, h, hh => by
    unfold operandTr at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨r, hr, h⟩ := bind_ok h
    exact rowOperand_den R.toReading h (fun hd => rowResult_den R hr (rowOperands_den laws R args y hy hd)) hh
  | .lit .., _, h, hh => by unfold operandTr at h; exact operandRead_den laws R.toReading h hh
  | .name _, _, h, hh => by unfold operandTr at h; exact operandRead_den laws R.toReading h hh
  | .entry _, _, h, hh => by unfold operandTr at h; exact operandRead_den laws R.toReading h hh
  | .field .., _, h, hh => by unfold operandTr at h; exact operandRead_den laws R.toReading h hh
  | .payload .., _, h, hh => by unfold operandTr at h; exact operandRead_den laws R.toReading h hh
  | .deref _, _, h, hh => by unfold operandTr at h; exact operandRead_den laws R.toReading h hh
  | .index .., _, h, hh => by unfold operandTr at h; exact operandRead_den laws R.toReading h hh
  | .measure .., _, h, hh => by unfold operandTr at h; exact operandRead_den laws R.toReading h hh
  | .add .., _, h, hh => by unfold operandTr at h; exact operandRead_den laws R.toReading h hh
  | .sub .., _, h, hh => by unfold operandTr at h; exact operandRead_den laws R.toReading h hh
  | .mul .., _, h, hh => by unfold operandTr at h; exact operandRead_den laws R.toReading h hh

theorem rowOperands_den (laws : StateLaws σ) (R : RelReading E C f I) :
    ∀ (ts : Terms) (x : List Affine × List (Option Nat) × List Lit), rowOperands E C ts = .ok x →
      (∀ l ∈ x.2.2, l.holds I) →
      evalVals σ.toRelSetting f ts = some (List.zipWith operandVal x.2.1 (x.1.map (Affine.eval I.val)))
  | .nil, x, h, _ => by
    unfold rowOperands at h
    cases h
    simp only [evalVals, List.zipWith_nil_left]
  | .cons t ts, x, h, hh => by
    unfold rowOperands at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨z, hz, h⟩ := bind_ok h
    cases pure_ok h
    have h1 := operandTr_den laws R t y hy fun l hl => hh l (List.mem_append_left _ hl)
    have h2 := rowOperands_den laws R ts z hz fun l hl => hh l (List.mem_append_right _ hl)
    simp only [evalVals, h1, h2, List.map_cons, List.zipWith_cons_cons]
end

/-- Where its operands have values, a variant atom over a row's result has the
truth value of its literal, and it has one exactly where the row gives a value of
its type. -/
theorem rowIsV_den (laws : StateLaws σ) (R : RelReading E C f I) {q : String} {tys : List String} {args : Terms}
    {neg : Bool} {vn : String} {x : RowTruth} (h : rowIsV E C q tys args neg vn = .ok x)
    (hh : ∀ l ∈ x.seen, l.holds I) :
    (∀ b, evalRel σ.toRelSetting f (.isV (.row q tys args) neg vn) = some b →
      (x.lit.holds I ↔ b = true) ∧ x.present.holds I) ∧
    (x.present.holds I → ∃ b, evalRel σ.toRelSetting f (.isV (.row q tys args) neg vn) = some b) := by
  unfold rowIsV at h
  obtain ⟨y, hy, h⟩ := bind_ok h
  obtain ⟨r, hr, h⟩ := bind_ok h
  split at h
  · next n hi hrg hfl =>
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨p, hp, h⟩ := bind_ok h
    cases pure_ok h
    have D := rowResult_den R hr (rowOperands_den laws R args y hy hh)
    obtain ⟨vs, hvs, hn⟩ := rel_bind_some hi
    have he : evalRel σ.toRelSetting f (.isV (.row q tys args) neg vn) =
        match evalVal σ.toRelSetting f (.row q tys args) with
        | some (.other w) => holdsVariant σ.toRelSetting neg vn (r.ty, w)
        | _ => none := by
      simp only [evalRel, variantOperand, Term.isRow, ↓reduceIte, D.type]
      cases evalVal σ.toRelSetting f (.row q tys args) with
      | none => rfl
      | some u => cases u <;> rfl
    rw [he]
    have hpr := D.present R.toReading hp
    refine ⟨fun b hb => ?_, fun hpp => ?_⟩
    · cases hu : evalVal σ.toRelSetting f (.row q tys args) with
      | none => rw [hu] at hb; cases hb
      | some u =>
        cases u with
        | int z => rw [hu] at hb; cases hb
        | other w =>
          rw [hu] at hb
          simp only [holdsVariant, hvs, hn] at hb
          cases ht : w.tag? with
          | none => simp [ht] at hb
          | some tag =>
            simp only [ht] at hb
            have h5 : I.val a = (tag : Int) := by
              have h6 := D.tag R.toReading ha hu
              rw [h6]
              simp only [valTag, ht, Option.getD_some]
            refine ⟨?_, hpr.2 ⟨_, hu, by simp [valFits, hrg, hfl, ht]⟩⟩
            cases hb
            cases neg <;>
              simp only [Der.variantLit, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Lit.holds,
                Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var, Der.Affine.eval_ofConst, h5,
                beq_iff_eq, bne_iff_ne, ne_eq] <;> omega
    · obtain ⟨u, hu, hf⟩ := hpr.1 hpp
      rw [hu]
      cases u with
      | int z => simp [valFits, hrg, hfl] at hf
      | other w =>
        have ht : w.tag?.isSome = true := by simpa [valFits, hrg, hfl] using hf
        obtain ⟨tag, ht⟩ := Option.isSome_iff_exists.1 ht
        exact ⟨if neg then tag != n else tag == n, by simp only [holdsVariant, hvs, hn, ht]⟩
  · cases h

theorem relTr_isV {t : Term} {neg : Bool} {vn : String} (hk : t.isRow = false) :
    relTr E C (.isV t neg vn) = readIsV E C t neg vn := by
  cases t <;> first | rfl | cases hk

theorem isV_den (laws : StateLaws σ) (R : RelReading E C f I) {t : Term} {neg : Bool} {vn : String} {x : RelRes}
    (h : relTr E C (.isV t neg vn) = .ok x) : RelDen C f I x (.isV t neg vn) := by
  cases hk : t.isRow with
  | true =>
    cases t with
    | row q tys args =>
      unfold relTr at h
      split at h
      · next hn =>
        obtain ⟨y, hy, rfl⟩ := map_ok h
        have D := rowIsV_den laws R hy
        refine ⟨fun hmet b hb => ?_, fun _ ds hds hh => ?_, fun l hl => by cases hl⟩
        · rcases hmet with hmet | ⟨ds, hds, hh⟩
          · rw [hn] at hmet
            cases hmet
          · cases hds
            exact ⟨((D fun l hl => hh l (List.mem_append_left _ hl)).1 b hb).1, fun l hl => by cases hl⟩
        · cases hds
          exact (D fun l hl => hh l (List.mem_append_left _ hl)).2
            (hh _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
      · cases h
    | _ => cases hk
  | false =>
  rw [relTr_isV hk] at h
  have R := R.toReading
  unfold readIsV at h
  obtain ⟨y, hy, h⟩ := bind_ok h
  have D := termTr_den laws R t y hy
  split at h
  · next v p ty hs =>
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
  | .isV t neg vn, x, h => isV_den laws R h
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
