import Whitefoot.StateProof.ReadMap.Steps

/-!
# The form of the clauses a read map rewrites

The rewrite of a clause over values keeps its meaning for a clause of one form (`StatedShaped`):
an entry former encloses a read, no referent selection begins at a bound variable, and
`P unchanged` is of a read of a referent. Formation gives this form (`shaped_of_formed`), and a
capture-avoiding substitution of reads keeps it (`shaped_subst`), whatever the size of the clause
the substitution makes. So each source of a clause a read map rewrites (`MapSource`) has it: a
formed clause, a routed postcondition read through its result (`shaped_atResult`), and a type
invariant with its binder replaced by a root or by a reference parameter's referent
(`shaped_invariant`).
-/

namespace Kernel
namespace ReadMapProof

open RelSubst

/-! ## The form -/

/-- The name a term is, under its entry formers alone. -/
def bareName : Term → Option String
  | .name x => some x
  | .entry t => bareName t
  | _ => none

mutual
/-- Each entry former of the term encloses a read, and no referent selection
begins at one of the bound variables `V`. -/
def Shaped (V : List String) : Term → Prop
  | .lit .. => True
  | .flt .. => True
  | .name _ => True
  | .entry t => t.isRead = true ∧ Shaped V t
  | .field t _ => Shaped V t
  | .payload t _ _ => Shaped V t
  | .deref t => (∀ x, bareName t = some x → x ∉ V) ∧ Shaped V t
  | .index t i => Shaped V t ∧ Shaped V i
  | .measure t _ => Shaped V t
  | .row _ _ args => ShapedTs V args
  | .add a b => Shaped V a ∧ Shaped V b
  | .sub a b => Shaped V a ∧ Shaped V b
  | .mul a b => Shaped V a ∧ Shaped V b

/-- The same of operands. -/
def ShapedTs (V : List String) : Terms → Prop
  | .nil => True
  | .cons t r => Shaped V t ∧ ShapedTs V r
end

/-- The same of a relation, whose `P unchanged` is of a read of a referent. -/
def RelShaped (V : List String) : Rel → Prop
  | .truth1 _ a => RelShaped V a
  | .truth2 _ a b => RelShaped V a ∧ RelShaped V b
  | .cmp _ a b => Shaped V a ∧ Shaped V b
  | .defined _ a b => Shaped V a ∧ Shaped V b
  | .paired a b => Shaped V a ∧ Shaped V b
  | .isV t _ _ => Shaped V t
  | .unchanged t => t.isRead = true ∧ t.selectsReferent = true ∧ Shaped V t
  | .bare t => Shaped V t

/-- The same of the ends of a range clause's ranges, each with the bound
variables before it in scope. -/
def BindersShaped : List String → List Binder → Prop
  | _, [] => True
  | V, b :: bs => (Shaped V b.lo ∧ Shaped V b.hi) ∧ BindersShaped (b.var :: V) bs

/-- The same of a clause. -/
def StatedShaped : Stated → Prop
  | .rel r => RelShaped [] r
  | .range c => BindersShaped [] c.binders ∧ ∀ g ∈ c.guards ++ c.concl, RelShaped (c.binders.map (·.var)) g

/-! ## Formation gives the form -/

theorem isRead_of_root : ∀ (t : Term) (x : String), t.root? = some x → t.isRead = true
  | .name _, _, _ => rfl
  | .entry t, x, h => isRead_of_root t x h
  | .field t _, x, h => isRead_of_root t x h
  | .payload t _ _, x, h => isRead_of_root t x h
  | .deref t, x, h => isRead_of_root t x h
  | .index t _, x, h => isRead_of_root t x h
  | .measure t _, x, h => isRead_of_root t x h
  | .lit .., _, h => by simp [Term.root?] at h
  | .flt .., _, h => by simp [Term.root?] at h
  | .row .., _, h => by simp [Term.root?] at h
  | .add .., _, h => by simp [Term.root?] at h
  | .sub .., _, h => by simp [Term.root?] at h
  | .mul .., _, h => by simp [Term.root?] at h

section Formed

variable {σ : StateSetting}

/-- A term that is a name under entry formers has the name's type. -/
theorem typeOf_bareName (T : String → Option σ.Ty) :
    ∀ (t : Term) (x : String), bareName t = some x → typeOf σ.toRelSetting T t = T x
  | .name y, x, h => by
    have hy : y = x := Option.some.inj h
    rw [← hy]
    simp only [typeOf]
  | .entry t, x, h => by
    simp only [typeOf]
    exact typeOf_bareName T t x h
  | .field .., _, h => by simp [bareName] at h
  | .payload .., _, h => by simp [bareName] at h
  | .deref _, _, h => by simp [bareName] at h
  | .index .., _, h => by simp [bareName] at h
  | .measure .., _, h => by simp [bareName] at h
  | .lit .., _, h => by simp [bareName] at h
  | .flt .., _, h => by simp [bareName] at h
  | .row .., _, h => by simp [bareName] at h
  | .add .., _, h => by simp [bareName] at h
  | .sub .., _, h => by simp [bareName] at h
  | .mul .., _, h => by simp [bareName] at h

mutual
theorem shaped_term (hL : StateLaws σ) {ctx : PlaceCtx σ.toRelSetting} {k : PlaceKind} {V : List String} :
    ∀ t : Term, termFailure σ.toRelSetting ctx k V t = none → Shaped V t
  | .lit .., _ => trivial
  | .flt .., _ => trivial
  | .name _, _ => trivial
  | .entry t, h => by
    cases hk : (k != PlaceKind.postcondition) with
    | true => simp [termFailure, hk] at h
    | false =>
      cases hr : t.root? with
      | none => simp [termFailure, hk, hr] at h
      | some x =>
        cases hw : ctx.written.contains x with
        | false =>
          simp only [termFailure, hk, hr, hw, Bool.false_eq_true, ↓reduceIte] at h
          cases h
        | true =>
          simp only [termFailure, hk, hr, hw, Bool.false_eq_true, ↓reduceIte] at h
          exact ⟨isRead_of_root t x hr, shaped_term hL t h⟩
  | .field t _, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact shaped_term hL t h0
  | .payload t _ _, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact shaped_term hL t h0
  | .deref t, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none =>
      refine ⟨fun x hx hxV => ?_, shaped_term hL t h0⟩
      have hty : typeOf σ.toRelSetting (ctx.rootTy k V) t = some (σ.int 64 true) := by
        rw [typeOf_bareName _ t x hx]
        have hc : V.contains x = true := by simpa using hxV
        simp only [PlaceCtx.rootTy, hc, ↓reduceIte]
      have hrf : (typeOf σ.toRelSetting (ctx.rootTy k V) t).bind σ.toRelSetting.referent = none := by
        rw [hty]
        exact hL.int_no_referent 64 true
      cases h2 : readRootFailure ctx k V t <;> simp [termFailure, h0, h2, hrf, Option.orElse] at h
  | .measure t _, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact shaped_term hL t h0
  | .index t i, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none =>
      cases h1 : termFailure σ.toRelSetting ctx k V i with
      | some e =>
        cases h2 : readRootFailure ctx k V t <;> simp [termFailure, h0, h1, h2, Option.orElse] at h
      | none => exact ⟨shaped_term hL t h0, shaped_term hL i h1⟩
  | .row _ _ args, h => by
    cases h0 : termsFailure σ.toRelSetting ctx k V args with
    | some e => simp [termFailure, h0] at h
    | none => exact shaped_terms hL args h0
  | .add a b, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V a with
    | some e => simp [termFailure, affineFailure, h0] at h
    | none =>
      cases h1 : termFailure σ.toRelSetting ctx k V b with
      | some e => simp [termFailure, affineFailure, h0, h1] at h
      | none => exact ⟨shaped_term hL a h0, shaped_term hL b h1⟩
  | .sub a b, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V a with
    | some e => simp [termFailure, affineFailure, h0] at h
    | none =>
      cases h1 : termFailure σ.toRelSetting ctx k V b with
      | some e => simp [termFailure, affineFailure, h0, h1] at h
      | none => exact ⟨shaped_term hL a h0, shaped_term hL b h1⟩
  | .mul a b, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V a with
    | some e => simp [termFailure, affineFailure, h0] at h
    | none =>
      cases h1 : termFailure σ.toRelSetting ctx k V b with
      | some e => simp [termFailure, affineFailure, h0, h1] at h
      | none => exact ⟨shaped_term hL a h0, shaped_term hL b h1⟩

theorem shaped_terms (hL : StateLaws σ) {ctx : PlaceCtx σ.toRelSetting} {k : PlaceKind} {V : List String} :
    ∀ ts : Terms, termsFailure σ.toRelSetting ctx k V ts = none → ShapedTs V ts
  | .nil, _ => trivial
  | .cons t r, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termsFailure, h0] at h
    | none =>
      have h1 : termsFailure σ.toRelSetting ctx k V r = none := by simpa [termsFailure, h0] using h
      exact ⟨shaped_term hL t h0, shaped_terms hL r h1⟩
end

theorem shaped_rel (hL : StateLaws σ) {ctx : PlaceCtx σ.toRelSetting} {k : PlaceKind} {V : List String} :
    ∀ R : Rel, relFailure σ.toRelSetting ctx k V R = none → RelShaped V R
  | .truth1 q a, h => by
    cases q with
    | bnot =>
      have h' : relFailure σ.toRelSetting ctx k V a = none := by simpa [relFailure] using h
      exact shaped_rel hL a h'
    | band => simp [relFailure] at h
    | bor => simp [relFailure] at h
    | bxor => simp [relFailure] at h
  | .truth2 q a b, h => by
    have hq : (q == .bnot) = false := by
      cases q <;> first | decide | rfl | (simp [relFailure] at h; done)
    cases ha : relFailure σ.toRelSetting ctx k V a with
    | some e => simp [relFailure, hq, ha] at h
    | none =>
      have hb : relFailure σ.toRelSetting ctx k V b = none := by simpa [relFailure, hq, ha] using h
      exact ⟨shaped_rel hL a ha, shaped_rel hL b hb⟩
  | .paired _ _, h => by simp [relFailure] at h
  | .cmp _ a b, h => by
    cases ha : termFailure σ.toRelSetting ctx k V a with
    | some e => simp [relFailure, ha] at h
    | none =>
      cases hb : termFailure σ.toRelSetting ctx k V b with
      | some e => simp [relFailure, ha, hb] at h
      | none => exact ⟨shaped_term hL a ha, shaped_term hL b hb⟩
  | .defined q a b, h => by
    cases hq : σ.toRelSetting.rowQuery q with
    | false => simp [relFailure, hq] at h
    | true =>
      cases ha : termFailure σ.toRelSetting ctx k V a with
      | some e => simp [relFailure, hq, ha] at h
      | none =>
        cases hb : termFailure σ.toRelSetting ctx k V b with
        | some e => simp [relFailure, hq, ha, hb] at h
        | none => exact ⟨shaped_term hL a ha, shaped_term hL b hb⟩
  | .isV t _ _, h => by
    cases ht : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [relFailure, ht] at h
    | none => exact shaped_term hL t ht
  | .unchanged t, h => by
    cases hk : (k != PlaceKind.postcondition) with
    | true => simp [relFailure, hk] at h
    | false =>
      cases hr : t.root? with
      | none => simp [relFailure, hk, hr] at h
      | some x =>
        cases hw : (ctx.written.contains x && t.isRead && t.selectsReferent) with
        | false =>
          simp only [relFailure, hk, hr, hw, Bool.false_eq_true, ↓reduceIte] at h
          cases h
        | true =>
          simp only [relFailure, hk, hr, hw, Bool.false_eq_true, ↓reduceIte] at h
          simp only [Bool.and_eq_true] at hw
          exact ⟨hw.1.2, hw.2, shaped_term hL t h⟩
  | .bare t, h => by
    cases t
    case row q tys args =>
      cases hq : σ.toRelSetting.rowQuery q with
      | false => simp [relFailure, hq] at h
      | true =>
        cases h0 : termsFailure σ.toRelSetting ctx k V args with
        | some e => simp [relFailure, hq, h0] at h
        | none => exact shaped_terms hL args h0
    all_goals (exfalso; simp [relFailure] at h)

theorem shaped_binders (hL : StateLaws σ) {ctx : PlaceCtx σ.toRelSetting} {k : PlaceKind} :
    ∀ (bs : List Binder) (V : List String), rangesFailure σ.toRelSetting ctx k V bs = none → BindersShaped V bs
  | [], _, _ => trivial
  | b :: bs, V, h => by
    cases h1 : termFailure σ.toRelSetting ctx k V b.lo with
    | some e => simp [rangesFailure, h1] at h
    | none =>
      cases h2 : termFailure σ.toRelSetting ctx k V b.hi with
      | some e => simp [rangesFailure, h1, h2] at h
      | none =>
        exact ⟨⟨shaped_term hL b.lo h1, shaped_term hL b.hi h2⟩,
          shaped_binders hL bs (b.var :: V) (by simpa [rangesFailure, h1, h2] using h)⟩

/-- A clause formed at any place has the form. -/
theorem shaped_of_formed (hL : StateLaws σ) {ctx : PlaceCtx σ.toRelSetting} {k : PlaceKind} {s : Stated}
    (h : statedFailure σ.toRelSetting ctx k s = none) : StatedShaped s := by
  cases s with
  | rel r =>
    simp only [statedFailure] at h
    split at h
    · cases h
    · exact shaped_rel hL r h
  | range c =>
    simp only [statedFailure] at h
    split at h
    · cases h
    split at h
    · cases h
    · simp only [rangeFailure] at h
      cases hr : rangesFailure σ.toRelSetting ctx k [] c.binders with
      | some e =>
        exfalso
        simp only [hr] at h
        split at h <;> (try split at h) <;> cases h
      | none =>
        simp only [hr] at h
        cases hf : (c.guards ++ c.concl).findSome?
            (relFailure σ.toRelSetting ctx k (c.binders.map (·.var) ++ [])) with
        | some e =>
          exfalso
          simp only [hf] at h
          split at h <;> (try split at h) <;> cases h
        | none =>
          refine ⟨shaped_binders hL c.binders [] hr, fun g hg => ?_⟩
          have := shaped_rel hL g (findSome_none hf g hg)
          rwa [List.append_nil] at this

end Formed

/-! ## A substitution of reads keeps the form -/

theorem isRead_map {φ : String → Term} :
    ∀ t : Term, t.isRead = true → (∀ y ∈ Frames.occ t, (φ y).isRead = true) → (mapT φ t).isRead = true
  | .name y, _, h => h y (by simp [Frames.occ])
  | .entry t, hr, h => isRead_map t hr h
  | .field t _, hr, h => isRead_map t hr h
  | .payload t _ _, hr, h => isRead_map t hr h
  | .deref t, hr, h => isRead_map t hr h
  | .index t _, hr, h => isRead_map t hr (fun y hy => h y (by simp [Frames.occ, hy]))
  | .measure t _, hr, h => isRead_map t hr h
  | .lit .., hr, _ => by simp [Term.isRead] at hr
  | .flt .., hr, _ => by simp [Term.isRead] at hr
  | .row .., hr, _ => by simp [Term.isRead] at hr
  | .add .., hr, _ => by simp [Term.isRead] at hr
  | .sub .., hr, _ => by simp [Term.isRead] at hr
  | .mul .., hr, _ => by simp [Term.isRead] at hr

theorem selects_map {φ : String → Term} :
    ∀ t : Term, t.selectsReferent = true → (mapT φ t).selectsReferent = true
  | .deref _, _ => rfl
  | .entry t, h => selects_map t h
  | .field t _, h => selects_map t h
  | .payload t _ _, h => selects_map t h
  | .index t _, h => selects_map t h
  | .measure t _, h => selects_map t h
  | .name _, h => by simp [Term.selectsReferent] at h
  | .lit .., h => by simp [Term.selectsReferent] at h
  | .flt .., h => by simp [Term.selectsReferent] at h
  | .row .., h => by simp [Term.selectsReferent] at h
  | .add .., h => by simp [Term.selectsReferent] at h
  | .sub .., h => by simp [Term.selectsReferent] at h
  | .mul .., h => by simp [Term.selectsReferent] at h

theorem bareName_map {φ : String → Term} :
    ∀ (t : Term) (x : String), bareName (mapT φ t) = some x →
      ∃ y ∈ Frames.occ t, bareName t = some y ∧ bareName (φ y) = some x
  | .name y, _, h => ⟨y, by simp [Frames.occ], rfl, h⟩
  | .entry t, x, h => bareName_map t x h
  | .field .., _, h => by simp [mapT, bareName] at h
  | .payload .., _, h => by simp [mapT, bareName] at h
  | .deref _, _, h => by simp [mapT, bareName] at h
  | .index .., _, h => by simp [mapT, bareName] at h
  | .measure .., _, h => by simp [mapT, bareName] at h
  | .lit .., _, h => by simp [mapT, bareName] at h
  | .flt .., _, h => by simp [mapT, bareName] at h
  | .row .., _, h => by simp [mapT, bareName] at h
  | .add .., _, h => by simp [mapT, bareName] at h
  | .sub .., _, h => by simp [mapT, bareName] at h
  | .mul .., _, h => by simp [mapT, bareName] at h

theorem bareName_occ : ∀ (t : Term) (x : String), bareName t = some x → x ∈ Frames.occ t
  | .name y, x, h => by
    have hy : y = x := Option.some.inj h
    simp [Frames.occ, hy]
  | .entry t, x, h => bareName_occ t x h
  | .field .., _, h => by simp [bareName] at h
  | .payload .., _, h => by simp [bareName] at h
  | .deref _, _, h => by simp [bareName] at h
  | .index .., _, h => by simp [bareName] at h
  | .measure .., _, h => by simp [bareName] at h
  | .lit .., _, h => by simp [bareName] at h
  | .flt .., _, h => by simp [bareName] at h
  | .row .., _, h => by simp [bareName] at h
  | .add .., _, h => by simp [bareName] at h
  | .sub .., _, h => by simp [bareName] at h
  | .mul .., _, h => by simp [bareName] at h

/-- The image of a name is a read of the form with the bound variables `V'`,
and is none of these where the name is none of `V`. -/
structure ImgShaped (V V' : List String) (φ : String → Term) (y : String) : Prop where
  read : (φ y).isRead = true
  shaped : Shaped V' (φ y)
  free : y ∉ V → ∀ x, bareName (φ y) = some x → x ∉ V'

mutual
theorem shaped_map {V V' : List String} {φ : String → Term} :
    ∀ t : Term, Shaped V t → (∀ y ∈ Frames.occ t, ImgShaped V V' φ y) → Shaped V' (mapT φ t)
  | .lit .., _, _ => trivial
  | .flt .., _, _ => trivial
  | .name y, _, h => (h y (by simp [Frames.occ])).shaped
  | .entry t, hs, h => ⟨isRead_map t hs.1 (fun y hy => (h y hy).read), shaped_map t hs.2 h⟩
  | .field t _, hs, h => shaped_map t hs h
  | .payload t _ _, hs, h => shaped_map t hs h
  | .deref t, hs, h => by
    refine ⟨fun x hx => ?_, shaped_map t hs.2 h⟩
    obtain ⟨y, hy, hb, hi⟩ := bareName_map t x hx
    exact (h y hy).free (hs.1 y hb) x hi
  | .index t i, hs, h =>
    ⟨shaped_map t hs.1 (fun y hy => h y (by simp [Frames.occ, hy])),
      shaped_map i hs.2 (fun y hy => h y (by simp [Frames.occ, hy]))⟩
  | .measure t _, hs, h => shaped_map t hs h
  | .row _ _ args, hs, h => shapedTs_map args hs h
  | .add a b, hs, h =>
    ⟨shaped_map a hs.1 (fun y hy => h y (by simp [Frames.occ, hy])),
      shaped_map b hs.2 (fun y hy => h y (by simp [Frames.occ, hy]))⟩
  | .sub a b, hs, h =>
    ⟨shaped_map a hs.1 (fun y hy => h y (by simp [Frames.occ, hy])),
      shaped_map b hs.2 (fun y hy => h y (by simp [Frames.occ, hy]))⟩
  | .mul a b, hs, h =>
    ⟨shaped_map a hs.1 (fun y hy => h y (by simp [Frames.occ, hy])),
      shaped_map b hs.2 (fun y hy => h y (by simp [Frames.occ, hy]))⟩

theorem shapedTs_map {V V' : List String} {φ : String → Term} :
    ∀ ts : Terms, ShapedTs V ts → (∀ y ∈ Frames.occs ts, ImgShaped V V' φ y) → ShapedTs V' (mapTs φ ts)
  | .nil, _, _ => trivial
  | .cons t r, hs, h =>
    ⟨shaped_map t hs.1 (fun y hy => h y (by simp [Frames.occs, hy])),
      shapedTs_map r hs.2 (fun y hy => h y (by simp [Frames.occs, hy]))⟩
end

theorem relShaped_map {V V' : List String} {φ : String → Term} :
    ∀ R : Rel, RelShaped V R → (∀ y ∈ relNames R, ImgShaped V V' φ y) → RelShaped V' (mapR φ R)
  | .truth1 _ a, hs, h => relShaped_map a hs h
  | .truth2 _ a b, hs, h =>
    ⟨relShaped_map a hs.1 (fun y hy => h y (by simp [relNames, hy])),
      relShaped_map b hs.2 (fun y hy => h y (by simp [relNames, hy]))⟩
  | .cmp _ a b, hs, h =>
    ⟨shaped_map a hs.1 (fun y hy => h y (by simp [relNames, hy])),
      shaped_map b hs.2 (fun y hy => h y (by simp [relNames, hy]))⟩
  | .defined _ a b, hs, h =>
    ⟨shaped_map a hs.1 (fun y hy => h y (by simp [relNames, hy])),
      shaped_map b hs.2 (fun y hy => h y (by simp [relNames, hy]))⟩
  | .paired a b, hs, h =>
    ⟨shaped_map a hs.1 (fun y hy => h y (by simp [relNames, hy])),
      shaped_map b hs.2 (fun y hy => h y (by simp [relNames, hy]))⟩
  | .isV t _ _, hs, h => shaped_map t hs h
  | .unchanged t, hs, h =>
    ⟨isRead_map t hs.1 (fun y hy => (h y hy).read), selects_map t hs.2.1, shaped_map t hs.2.2 h⟩
  | .bare t, hs, h => shaped_map t hs h

/-- A term of the form that contains none of `V` has the form with the bound
variables `V`. -/
theorem shaped_apart {V : List String} {u : Term} (hs : Shaped [] u) (h : ∀ y ∈ Frames.occ u, y ∉ V) :
    Shaped V u := by
  have := shaped_map (V := []) (V' := V) (φ := Term.name) u hs (fun y hy =>
    ⟨rfl, trivial, fun _ x hx => by
      have hxy : y = x := Option.some.inj hx
      rw [← hxy]
      exact h y hy⟩)
  rwa [mapT_name] at this

/-! ## Renaming a range clause's bound variables -/

/-- Where a range clause's renaming has got to: the bound variables `V` read
so far, each read under a name of `V'`, and every other name read as itself.
A name of `V'` is none to avoid, and one of the clause's names `U` only where
the renaming left it. `used` is what the next fresh name avoids. -/
structure Renamed (avoid U V V' : List String) (ren : List (String × Term)) (used : List String) : Prop where
  into : ∀ y ∈ V, ∃ v, img ren y = .name v ∧ v ∈ V' ∧ (v = y ∨ v ∉ U)
  keep : ∀ y, y ∉ V → img ren y = .name y
  apart : ∀ v ∈ V', v ∉ avoid ∧ (v ∈ V ∨ v ∉ U)
  names : ∀ v ∈ U, v ∈ used
  taken : ∀ v ∈ V', v ∈ used

theorem Renamed.start (avoid U : List String) : Renamed avoid U [] [] [] U :=
  ⟨fun y hy => by simp at hy, fun y _ => img_none rfl, fun v hv => by simp at hv, fun _ h => h,
    fun v hv => by simp at hv⟩

theorem Renamed.congr {avoid U V V' W W' : List String} {ren : List (String × Term)} {used : List String}
    (h : Renamed avoid U V V' ren used) (hV : ∀ x, x ∈ W ↔ x ∈ V) (hV' : ∀ x, x ∈ W' ↔ x ∈ V') :
    Renamed avoid U W W' ren used := by
  refine ⟨fun y hy => ?_, fun y hy => h.keep y (fun hy' => hy ((hV y).2 hy')), fun v hv => ?_, h.names,
    fun v hv => h.taken v ((hV' v).1 hv)⟩
  · obtain ⟨v, h1, h2, h3⟩ := h.into y ((hV y).1 hy)
    exact ⟨v, h1, (hV' v).2 h2, h3⟩
  · obtain ⟨h1, h2⟩ := h.apart v ((hV' v).1 hv)
    exact ⟨h1, h2.imp (hV v).2 id⟩

/-- A name of the clause that is not bound is none of the renamed variables. -/
theorem Renamed.free {avoid U V V' : List String} {ren : List (String × Term)} {used : List String}
    (h : Renamed avoid U V V' ren used) {y : String} (hU : y ∈ U) (hV : y ∉ V) : y ∉ V' := by
  intro hv
  rcases (h.apart y hv).2 with h1 | h1
  · exact hV h1
  · exact h1 hU

/-- The renaming after one more binder, whose name differs from each name an
earlier bound variable is read under. -/
theorem Renamed.step {avoid U V V' : List String} {ren : List (String × Term)} {used : List String}
    (h : Renamed avoid U V V' ren used) (hav : ∀ w ∈ avoid, w ∈ U) {b : Binder} (hb : b.var ∈ U) :
    Renamed avoid U (b.var :: V) (rv avoid used b :: V') (rren ren b.var (rv avoid used b))
        (rv avoid used b :: used) ∧
      ∀ y ∈ V, y ≠ b.var → ∀ w, img ren y = .name w → w ≠ rv avoid used b := by
  have hv : rv avoid used b ∉ avoid ∧ (rv avoid used b = b.var ∨ rv avoid used b ∉ used) := by
    by_cases hc : avoid.contains b.var = true
    · rw [show rv avoid used b = freshName used b.var from ite_eq_left hc]
      have hf := freshName_not_mem used b.var
      exact ⟨fun h1 => hf (h.names _ (hav _ h1)), Or.inr hf⟩
    · rw [show rv avoid used b = b.var from ite_eq_right hc]
      have hc' : avoid.contains b.var = false := by
        cases h1 : avoid.contains b.var with
        | false => rfl
        | true => exact absurd h1 hc
      exact ⟨contains_false hc', Or.inl rfl⟩
  obtain ⟨hvA, hvB⟩ := hv
  refine ⟨⟨fun y hy => ?_, fun y hy => ?_, fun v hv => ?_, fun v hv => List.mem_cons_of_mem _ (h.names v hv),
    fun v hv => ?_⟩, fun y hy hyb w hw => ?_⟩
  · by_cases hyb : y = b.var
    · rw [hyb]
      exact ⟨rv avoid used b, img_rren_self ren b.var _, List.mem_cons_self,
        hvB.imp id (fun h1 h2 => h1 (h.names _ h2))⟩
    · obtain ⟨v, h1, h2, h3⟩ := h.into y ((List.mem_cons.1 hy).resolve_left hyb)
      exact ⟨v, by rw [img_rren_ne ren hyb, h1], List.mem_cons_of_mem _ h2, h3⟩
  · have hyb : y ≠ b.var := fun h1 => hy (by rw [h1]; exact List.mem_cons_self)
    rw [img_rren_ne ren hyb]
    exact h.keep y (fun h1 => hy (List.mem_cons_of_mem _ h1))
  · rcases List.mem_cons.1 hv with h1 | h1
    · rw [h1]
      exact ⟨hvA, hvB.imp (fun h2 => by rw [h2]; exact List.mem_cons_self) (fun h2 h3 => h2 (h.names _ h3))⟩
    · obtain ⟨h2, h3⟩ := h.apart v h1
      exact ⟨h2, h3.imp (List.mem_cons_of_mem _) id⟩
  · rcases List.mem_cons.1 hv with h1 | h1
    · rw [h1]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.taken v h1)
  · obtain ⟨v, h1, h2, h3⟩ := h.into y hy
    have hvw : v = w := by
      rw [h1] at hw
      exact Term.name.inj hw
    subst hvw
    rcases hvB with h4 | h4
    · rw [h4]
      rcases h3 with h5 | h5
      · rw [h5]
        exact hyb
      · exact fun h6 => h5 (by rw [h6]; exact hb)
    · exact fun h6 => h4 (by rw [← h6]; exact h.taken v h2)

/-- Every name is read under a name. -/
theorem Renamed.name {avoid U V V' : List String} {ren : List (String × Term)} {used : List String}
    (h : Renamed avoid U V V' ren used) (y : String) : ∃ v, img ren y = .name v := by
  by_cases hy : y ∈ V
  · obtain ⟨v, h1, -⟩ := h.into y hy
    exact ⟨v, h1⟩
  · exact ⟨y, h.keep y hy⟩

/-! ## A clause a substitution makes -/

/-- Each image is a read of the form. -/
def ReadImages (m : List (String × Term)) : Prop := ∀ p ∈ m, p.2.isRead = true ∧ Shaped [] p.2

theorem img_shaped {avoid U V V' : List String} {ren : List (String × Term)} {used : List String}
    {m : List (String × Term)} (hm : ReadImages m) (hav : avoid = avoidOf m)
    (h : Renamed avoid U V V' ren used) {y : String} (hy : y ∈ U) : ImgShaped V V' (comp m ren) y := by
  subst hav
  by_cases hyV : y ∈ V
  · obtain ⟨v, h1, h2, -⟩ := h.into y hyV
    have hv : comp m ren y = .name v := by
      simp only [comp, h1]
      exact img_none (lookup_none_of (fun hk => (h.apart v h2).1 (List.mem_append.2 (Or.inl hk))))
    refine ⟨by rw [hv]; rfl, by rw [hv]; trivial, fun hn => absurd hyV hn⟩
  · have hc : comp m ren y = img m y := by
      simp only [comp, h.keep y hyV]
      rfl
    cases hl : List.lookup y m with
    | none =>
      have hv : comp m ren y = .name y := hc.trans (img_none hl)
      refine ⟨by rw [hv]; rfl, by rw [hv]; trivial, fun _ x hx => ?_⟩
      rw [hv] at hx
      have hxy : y = x := Option.some.inj hx
      rw [← hxy]
      exact h.free hy hyV
    | some u =>
      have hv : comp m ren y = u := hc.trans (img_some hl)
      obtain ⟨h1, h2⟩ := hm (y, u) (mem_of_lookup hl)
      have hocc : ∀ x ∈ Frames.occ u, x ∉ V' := fun x hx hx' =>
        (h.apart x hx').1 (List.mem_append.2 (Or.inr
          (List.mem_flatMap.2 ⟨(y, u), mem_of_lookup hl, Frames.occ_names hx⟩)))
      refine ⟨by rw [hv]; exact h1, by rw [hv]; exact shaped_apart h2 hocc, fun _ x hx => ?_⟩
      rw [hv] at hx
      exact hocc x (bareName_occ u x hx)

theorem substB_var (m : List (String × Term)) (bs : List Binder) :
    (bs.map (substB m)).map (·.var) = bs.map (·.var) := by
  rw [List.map_map]
  rfl

/-- The renaming of a range clause's binders reads every one of them under a
name of the clause a substitution makes. -/
theorem renamed_binders {avoid : List String} (c : RangeClause) :
    ∀ (bs : List Binder) (V V' : List String) (ren : List (String × Term)) (used : List String),
      (∀ b ∈ bs, b ∈ c.binders) → Renamed avoid (usedOf avoid c) V V' ren used →
      ∃ used', Renamed avoid (usedOf avoid c) (bs.map (·.var) ++ V)
        ((renameBinders avoid ren used bs).1.map (·.var) ++ V') (renameBinders avoid ren used bs).2 used'
  | [], V, V', ren, used, _, h => ⟨used, h⟩
  | b :: bs, V, V', ren, used, hsub, h => by
    obtain ⟨h', -⟩ := h.step (fun w hw => used_avoid hw) (used_var (hsub b List.mem_cons_self))
    obtain ⟨used', h2⟩ := renamed_binders c bs _ _ _ _ (fun b0 hb0 => hsub b0 (List.mem_cons_of_mem _ hb0)) h'
    rw [renameBinders_cons]
    refine ⟨used', h2.congr (fun x => ?_) (fun x => ?_)⟩
    · simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
    · simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)

/-- The binders a substitution makes have the form. -/
theorem binders_subst {m : List (String × Term)} (hm : ReadImages m) (c : RangeClause) :
    ∀ (bs : List Binder) (V V' : List String) (ren : List (String × Term)) (used : List String),
      (∀ b ∈ bs, b ∈ c.binders) → BindersShaped V bs →
      Renamed (avoidOf m) (usedOf (avoidOf m) c) V V' ren used →
      BindersShaped V' ((renameBinders (avoidOf m) ren used bs).1.map (substB m))
  | [], _, _, _, _, _, _, _ => trivial
  | b :: bs, V, V', ren, used, hsub, hs, h => by
    have hbmem : b ∈ c.binders := hsub b List.mem_cons_self
    obtain ⟨h', -⟩ := h.step (fun w hw => used_avoid hw) (used_var hbmem)
    have h1 := binders_subst hm c bs _ _ _ _ (fun b0 hb0 => hsub b0 (List.mem_cons_of_mem _ hb0)) hs.2 h'
    rw [renameBinders_cons]
    refine ⟨⟨?_, ?_⟩, h1⟩
    · show Shaped V' ((b.lo.substMany ren).substMany m)
      rw [subst_subst]
      exact shaped_map b.lo hs.1.1 (fun y hy => img_shaped hm rfl h (used_lo hbmem hy))
    · show Shaped V' ((b.hi.substMany ren).substMany m)
      rw [subst_subst]
      exact shaped_map b.hi hs.1.2 (fun y hy => img_shaped hm rfl h (used_hi hbmem hy))

/-- A clause of the form keeps it under a capture-avoiding substitution of
reads, whatever the size of the clause this makes. -/
theorem shaped_subst {m : List (String × Term)} (hm : ReadImages m) :
    ∀ s : Stated, StatedShaped s → StatedShaped (s.substMany m)
  | .rel r, h => by
    show RelShaped [] (r.substMany m)
    rw [substR_eq_map]
    refine relShaped_map r h (fun y _ => ?_)
    cases hl : List.lookup y m with
    | none =>
      exact ⟨by rw [img_none hl]; rfl, by rw [img_none hl]; trivial, fun _ x _ => by simp⟩
    | some u =>
      obtain ⟨h1, h2⟩ := hm (y, u) (mem_of_lookup hl)
      exact ⟨by rw [img_some hl]; exact h1, by rw [img_some hl]; exact h2, fun _ x _ => by simp⟩
  | .range c, h => by
    show BindersShaped [] (callerClause m c).binders ∧
      ∀ g ∈ (callerClause m c).guards ++ (callerClause m c).concl,
        RelShaped ((callerClause m c).binders.map (·.var)) g
    have h1 := binders_subst hm c c.binders [] [] [] (usedOf (avoidOf m) c) (fun _ hb => hb) h.1 (Renamed.start _ _)
    obtain ⟨used', h2⟩ := renamed_binders c c.binders [] [] [] (usedOf (avoidOf m) c) (fun _ hb => hb)
      (Renamed.start (avoidOf m) _)
    rw [callerClause_binders, callerClause_guards, callerClause_concl, substB_var]
    refine ⟨h1, fun g hg => ?_⟩
    have h3 := h2.congr (W := c.binders.map (·.var))
      (W' := (renameBinders (avoidOf m) [] (usedOf (avoidOf m) c) c.binders).1.map (·.var))
      (fun x => by simp) (fun x => by simp)
    rw [← List.map_append] at hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact relShaped_map g0 (h.2 g0 hg0) (fun y hy => img_shaped hm rfl h3 (used_guard hg0 hy))

/-! ## The sources of a clause a read map rewrites -/

section Sources

variable {σ : StateSetting}

/-- A postcondition formed under its route's binders, read through its
result. -/
theorem shaped_atResult (hL : StateLaws σ) {ctx : PlaceCtx σ.toRelSetting} {e : Ensures} (result : String)
    (h : e.formedForMap σ.toRelSetting ctx = true) : StatedShaped (e.atResult result).1 := by
  cases hr : e.route with
  | none =>
    simp only [Ensures.formedForMap, hr, Option.isNone_iff_eq_none] at h
    simp only [Ensures.atResult, hr]
    exact shaped_of_formed hL h
  | some rt =>
    simp only [Ensures.formedForMap, hr, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    simp only [Ensures.atResult, hr]
    refine shaped_subst (fun p hp => ?_) e.body (shaped_of_formed hL h.2)
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨rfl, trivial⟩

/-- A type invariant's clause with its binder replaced by a root, or by the
referent of a reference parameter, of any size. -/
theorem shaped_invariant (hL : StateLaws σ) {ctx : PlaceCtx σ.toRelSetting} {clause : Stated}
    (h : statedFailure σ.toRelSetting ctx .typeInvariant clause = none) (binder x : String) {value : Term}
    (hv : value = .name x ∨ value = .deref (.name x)) :
    StatedShaped (clause.substMany [(binder, value)]) := by
  refine shaped_subst (fun p hp => ?_) clause (shaped_of_formed hL h)
  have hp' : p = (binder, value) := by simpa using hp
  subst hp'
  rcases hv with rfl | rfl
  · exact ⟨rfl, trivial⟩
  · exact ⟨rfl, fun _ _ => by simp, trivial⟩

end Sources

end ReadMapProof
end Kernel
