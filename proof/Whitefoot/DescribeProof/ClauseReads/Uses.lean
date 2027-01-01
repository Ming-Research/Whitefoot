module

public import Whitefoot.StateProof.ReadMap.Norm
public import Whitefoot.StateProof.ReadMap.Source

/-!
# The roots a formed clause reads (part L8)

Formation admits a clause only where each read in it begins at a root of its
place, and a referent only of a root whose type is a reference's [REL-5]
(`Rooted`, `rooted_of_formed`). A capture-avoiding substitution keeps this
where each image does (`rooted_subst`), as for a type invariant whose binder is
replaced by a parameter or by its referent. So each use the clause makes
(`Stated.readUses`) names such a root (`stated_uses`), which is what the frames
of an entry, a return and a header have entries for.
-/

@[expose] public section


namespace Kernel
namespace ClauseRoots

open RelSubst ReadMapProof

/-! ## Where a clause's reads begin -/

mutual
/-- Each read of the term begins at a bound variable of `V` or at a name of
`A`, and each referent selection on a name at one of `D` that is not bound. -/
def Rooted (A D : String → Prop) (V : List String) : Term → Prop
  | .lit .. => True
  | .flt .. => True
  | .name x => x ∈ V ∨ A x
  | .entry t => Rooted A D V t
  | .field t _ => Rooted A D V t
  | .payload t _ _ => Rooted A D V t
  | .deref t => (∀ x, bareName t = some x → x ∉ V ∧ D x) ∧ Rooted A D V t
  | .index t i => Rooted A D V t ∧ Rooted A D V i
  | .measure t _ => Rooted A D V t
  | .row _ _ args => RootedTs A D V args
  | .add a b => Rooted A D V a ∧ Rooted A D V b
  | .sub a b => Rooted A D V a ∧ Rooted A D V b
  | .mul a b => Rooted A D V a ∧ Rooted A D V b

/-- The same of operands. -/
def RootedTs (A D : String → Prop) (V : List String) : Terms → Prop
  | .nil => True
  | .cons t r => Rooted A D V t ∧ RootedTs A D V r
end

/-- The same of a relation. -/
def RelRooted (A D : String → Prop) (V : List String) : Rel → Prop
  | .truth1 _ a => RelRooted A D V a
  | .truth2 _ a b => RelRooted A D V a ∧ RelRooted A D V b
  | .cmp _ a b => Rooted A D V a ∧ Rooted A D V b
  | .defined _ a b => Rooted A D V a ∧ Rooted A D V b
  | .paired a b => Rooted A D V a ∧ Rooted A D V b
  | .isV t _ _ => Rooted A D V t
  | .unchanged t => Rooted A D V t
  | .bare t => Rooted A D V t

/-- The same of the ends of a range clause's ranges, each with the bound
variables before it in scope. -/
def BindersRooted (A D : String → Prop) : List String → List Binder → Prop
  | _, [] => True
  | V, b :: bs => (Rooted A D V b.lo ∧ Rooted A D V b.hi) ∧ BindersRooted A D (b.var :: V) bs

/-- The same of a clause. -/
def StatedRooted (A D : String → Prop) : Stated → Prop
  | .rel r => RelRooted A D [] r
  | .range c => BindersRooted A D [] c.binders ∧
      ∀ g ∈ c.guards ++ c.concl, RelRooted A D (c.binders.map (·.var)) g

/-! ## Formation gives it -/

section Formed

variable {σ : StateSetting} {A D : String → Prop} {ctx : PlaceCtx σ.toRelSetting} {k : PlaceKind}

private theorem rootTy_free {V : List String} {x : String} (h : x ∉ V) :
    ctx.rootTy k V x = ctx.rootTy k [] x := by
  have hc : V.contains x = false := by simpa using h
  unfold PlaceCtx.rootTy
  rw [hc]
  rfl

private theorem operands_formed {V : List String} {a b : Term}
    (h : affineFailure σ.toRelSetting ctx k V a b (termFailure σ.toRelSetting ctx k V a)
      (termFailure σ.toRelSetting ctx k V b) = none) :
    termFailure σ.toRelSetting ctx k V a = none ∧ termFailure σ.toRelSetting ctx k V b = none := by
  cases ha : termFailure σ.toRelSetting ctx k V a with
  | some e => simp [affineFailure, ha] at h
  | none =>
    cases hb : termFailure σ.toRelSetting ctx k V b with
    | some e => simp [affineFailure, ha, hb] at h
    | none => exact ⟨rfl, rfl⟩

mutual
theorem rooted_term (hL : StateLaws σ)
    (hA : ∀ x ty, ctx.rootTy k [] x = some ty → A x ∧ ((σ.referent ty).isSome = true → D x)) {V : List String} :
    ∀ t : Term, termFailure σ.toRelSetting ctx k V t = none → Rooted A D V t
  | .lit .., _ => trivial
  | .flt .., _ => trivial
  | .name x, h => by
    by_cases hx : x ∈ V
    · exact Or.inl hx
    · cases hr : ctx.rootTy k V x with
      | none => simp [termFailure, hr] at h
      | some ty => exact Or.inr (hA x ty (by rw [← rootTy_free hx, hr])).1
  | .entry t, h => by
    have ht : termFailure σ.toRelSetting ctx k V t = none := by
      simp only [termFailure] at h
      split at h
      · cases h
      · split at h
        · split at h
          · exact h
          · cases h
        · cases h
    exact rooted_term hL hA t ht
  | .field t _, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact rooted_term hL hA t h0
  | .payload t _ _, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact rooted_term hL hA t h0
  | .measure t _, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact rooted_term hL hA t h0
  | .deref t, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none =>
      refine ⟨fun x hx => ?_, rooted_term hL hA t h0⟩
      have hty := typeOf_bareName (σ := σ) (ctx.rootTy k V) t x hx
      cases h1 : (ctx.rootTy k V x).bind σ.referent with
      | none =>
        have h3 : (typeOf σ.toRelSetting (ctx.rootTy k V) t).bind σ.toRelSetting.referent = none := by
          rw [hty]
          exact h1
        cases h2 : readRootFailure ctx k V t <;> simp [termFailure, h0, h2, h3, Option.orElse] at h
      | some rty =>
        obtain ⟨ty, hr, href⟩ := Option.bind_eq_some_iff.mp h1
        have out : x ∉ V := by
          intro hV
          have hc : V.contains x = true := by simpa using hV
          rw [PlaceCtx.rootTy, hc, ite_eq_left rfl] at hr
          cases hr
          rw [hL.int_no_referent] at href
          cases href
        exact ⟨out, (hA x ty (by rw [← rootTy_free out, hr])).2 (by rw [href]; rfl)⟩
  | .index t i, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none =>
      cases h1 : termFailure σ.toRelSetting ctx k V i with
      | some e =>
        cases h2 : readRootFailure ctx k V t <;> simp [termFailure, h0, h1, h2, Option.orElse] at h
      | none => exact ⟨rooted_term hL hA t h0, rooted_term hL hA i h1⟩
  | .row _ _ args, h => by
    cases h0 : termsFailure σ.toRelSetting ctx k V args with
    | some e => simp [termFailure, h0] at h
    | none => exact rooted_terms hL hA args h0
  | .add a b, h => by
    obtain ⟨ha, hb⟩ := operands_formed (by simpa only [termFailure] using h)
    exact ⟨rooted_term hL hA a ha, rooted_term hL hA b hb⟩
  | .sub a b, h => by
    obtain ⟨ha, hb⟩ := operands_formed (by simpa only [termFailure] using h)
    exact ⟨rooted_term hL hA a ha, rooted_term hL hA b hb⟩
  | .mul a b, h => by
    obtain ⟨ha, hb⟩ : termFailure σ.toRelSetting ctx k V a = none ∧ termFailure σ.toRelSetting ctx k V b = none := by
      refine operands_formed ?_
      simp only [termFailure] at h
      split at h
      · cases h
      · assumption
    exact ⟨rooted_term hL hA a ha, rooted_term hL hA b hb⟩

theorem rooted_terms (hL : StateLaws σ)
    (hA : ∀ x ty, ctx.rootTy k [] x = some ty → A x ∧ ((σ.referent ty).isSome = true → D x)) {V : List String} :
    ∀ ts : Terms, termsFailure σ.toRelSetting ctx k V ts = none → RootedTs A D V ts
  | .nil, _ => trivial
  | .cons t r, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termsFailure, h0] at h
    | none =>
      have h1 : termsFailure σ.toRelSetting ctx k V r = none := by simpa [termsFailure, h0] using h
      exact ⟨rooted_term hL hA t h0, rooted_terms hL hA r h1⟩
end

theorem rooted_rel (hL : StateLaws σ)
    (hA : ∀ x ty, ctx.rootTy k [] x = some ty → A x ∧ ((σ.referent ty).isSome = true → D x)) {V : List String} :
    ∀ r : Rel, relFailure σ.toRelSetting ctx k V r = none → RelRooted A D V r
  | .truth1 q a, h => by
    refine rooted_rel hL hA a ?_
    simp only [relFailure] at h
    split at h
    · cases h
    · exact h
  | .truth2 q a b, h => by
    simp only [relFailure] at h
    split at h
    · cases h
    · split at h
      · cases h
      · next ha => exact ⟨rooted_rel hL hA a ha, rooted_rel hL hA b h⟩
  | .cmp _ a b, h => by
    cases ha : termFailure σ.toRelSetting ctx k V a with
    | some e => simp [relFailure, ha] at h
    | none =>
      cases hb : termFailure σ.toRelSetting ctx k V b with
      | some e => simp [relFailure, ha, hb] at h
      | none => exact ⟨rooted_term hL hA a ha, rooted_term hL hA b hb⟩
  | .defined q a b, h => by
    simp only [relFailure] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
      · next ha hb => exact ⟨rooted_term hL hA a ha, rooted_term hL hA b hb⟩
  | .isV t _ _, h => by
    cases ht : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [relFailure, ht] at h
    | none => exact rooted_term hL hA t ht
  | .paired _ _, h => by simp [relFailure] at h
  | .unchanged t, h => by
    have ht : termFailure σ.toRelSetting ctx k V t = none := by
      simp only [relFailure] at h
      split at h
      · cases h
      · split at h
        · split at h
          · exact h
          · cases h
        · cases h
    exact rooted_term hL hA t ht
  | .bare t, h => by
    cases t with
    | row q tys args =>
      cases h0 : termsFailure σ.toRelSetting ctx k V args with
      | some e => cases hq : σ.toRelSetting.rowQuery q <;> simp [relFailure, h0, hq] at h
      | none => exact rooted_terms hL hA args h0
    | _ => simp [relFailure] at h

private theorem rooted_binders (hL : StateLaws σ)
    (hA : ∀ x ty, ctx.rootTy k [] x = some ty → A x ∧ ((σ.referent ty).isSome = true → D x)) :
    ∀ (bs : List Binder) (V : List String), rangesFailure σ.toRelSetting ctx k V bs = none → BindersRooted A D V bs
  | [], _, _ => trivial
  | b :: bs, V, h =>
    let ⟨hlo, hhi, hbs⟩ := rangesFailure_cons h
    ⟨⟨rooted_term hL hA b.lo hlo, rooted_term hL hA b.hi hhi⟩, rooted_binders hL hA bs (b.var :: V) hbs⟩

/-- Each read of a formed clause begins at a root its place admits, and each
referent it reads is of a root of a reference's type. -/
theorem rooted_of_formed (hL : StateLaws σ)
    (hA : ∀ x ty, ctx.rootTy k [] x = some ty → A x ∧ ((σ.referent ty).isSome = true → D x)) {s : Stated}
    (h : statedFailure σ.toRelSetting ctx k s = none) : StatedRooted A D s := by
  cases s with
  | rel r => exact rooted_rel hL hA r (stated_rel_formed h)
  | range c =>
    obtain ⟨hr, hf⟩ := rangeFailure_none (stated_range_formed h)
    refine ⟨rooted_binders hL hA c.binders [] hr, fun g hg => ?_⟩
    have := rooted_rel hL hA g (hf g hg)
    rwa [List.append_nil] at this

/-- The type of a root a place admits is the one a row's root of that name
has, or a named constant's. -/
theorem rootTy_source {x : String} {ty : σ.Ty} (h : ctx.rootTy k [] x = some ty) :
    (x, ty) ∈ k.row.roots.flatMap ctx.ofKind ∨ ∃ c, σ.constant x = some (ty, c) := by
  unfold PlaceCtx.rootTy at h
  simp only [List.contains_nil, Bool.false_eq_true, ite_false] at h
  cases h1 : (k.row.roots.flatMap ctx.ofKind).find? (·.1 == x) with
  | some q =>
    rw [h1] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hq := List.mem_of_find?_eq_some h1
    have hx : q.1 = x := by simpa using List.find?_some h1
    refine Or.inl ?_
    rw [← hx, ← h]
    exact hq
  | none =>
    rw [h1] at h
    simp only [Option.map_none] at h
    cases h2 : (ctx.ofKind .constant).find? (·.1 == x) with
    | none => simp [h2] at h
    | some q =>
      rw [h2] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hq := List.mem_of_find?_eq_some h2
      have hx : q.1 = x := by simpa using List.find?_some h2
      refine Or.inr ?_
      rw [← hx, ← h]
      exact constant_of_ofKind hq
where
  constant_of_ofKind {ctx : PlaceCtx σ.toRelSetting} {q : String × σ.Ty} (hq : q ∈ ctx.ofKind .constant) :
      ∃ c, σ.constant q.1 = some (q.2, c) := by
    simp only [PlaceCtx.ofKind] at hq
    obtain ⟨y, -, hy⟩ := List.mem_filterMap.1 hq
    cases hc : σ.constant y with
    | none => simp [hc] at hy
    | some p =>
      obtain ⟨ty, c⟩ := p
      simp only [hc, Option.map_some, Option.some.injEq] at hy
      subst hy
      exact ⟨c, hc⟩

end Formed

/-! ## A substitution keeps it -/

/-- The image of a name keeps where the reads that contain it begin. -/
structure ImgRooted (A D A' D' : String → Prop) (V V' : List String) (φ : String → Term) (y : String) : Prop where
  rooted : y ∈ V ∨ A y → Rooted A' D' V' (φ y)
  through : y ∉ V → D y → ∀ x, bareName (φ y) = some x → x ∉ V' ∧ D' x

section Mapped

variable {A D A' D' : String → Prop} {V V' : List String} {φ : String → Term}

mutual
theorem rooted_map :
    ∀ t : Term, Rooted A D V t → (∀ y ∈ Frames.occ t, ImgRooted A D A' D' V V' φ y) → Rooted A' D' V' (mapT φ t)
  | .lit .., _, _ => trivial
  | .flt .., _, _ => trivial
  | .name y, hs, h => (h y (by simp [Frames.occ])).rooted hs
  | .entry t, hs, h => rooted_map t hs h
  | .field t _, hs, h => rooted_map t hs h
  | .payload t _ _, hs, h => rooted_map t hs h
  | .deref t, hs, h => by
    refine ⟨fun x hx => ?_, rooted_map t hs.2 h⟩
    obtain ⟨y, hy, hb, hi⟩ := bareName_map t x hx
    exact (h y hy).through (hs.1 y hb).1 (hs.1 y hb).2 x hi
  | .index t i, hs, h =>
    ⟨rooted_map t hs.1 (fun y hy => h y (by simp [Frames.occ, hy])),
      rooted_map i hs.2 (fun y hy => h y (by simp [Frames.occ, hy]))⟩
  | .measure t _, hs, h => rooted_map t hs h
  | .row _ _ args, hs, h => rootedTs_map args hs h
  | .add a b, hs, h =>
    ⟨rooted_map a hs.1 (fun y hy => h y (by simp [Frames.occ, hy])),
      rooted_map b hs.2 (fun y hy => h y (by simp [Frames.occ, hy]))⟩
  | .sub a b, hs, h =>
    ⟨rooted_map a hs.1 (fun y hy => h y (by simp [Frames.occ, hy])),
      rooted_map b hs.2 (fun y hy => h y (by simp [Frames.occ, hy]))⟩
  | .mul a b, hs, h =>
    ⟨rooted_map a hs.1 (fun y hy => h y (by simp [Frames.occ, hy])),
      rooted_map b hs.2 (fun y hy => h y (by simp [Frames.occ, hy]))⟩

theorem rootedTs_map :
    ∀ ts : Terms, RootedTs A D V ts → (∀ y ∈ Frames.occs ts, ImgRooted A D A' D' V V' φ y) →
      RootedTs A' D' V' (mapTs φ ts)
  | .nil, _, _ => trivial
  | .cons t r, hs, h =>
    ⟨rooted_map t hs.1 (fun y hy => h y (by simp [Frames.occs, hy])),
      rootedTs_map r hs.2 (fun y hy => h y (by simp [Frames.occs, hy]))⟩
end

theorem relRooted_map :
    ∀ r : Rel, RelRooted A D V r → (∀ y ∈ relNames r, ImgRooted A D A' D' V V' φ y) → RelRooted A' D' V' (mapR φ r)
  | .truth1 _ a, hs, h => relRooted_map a hs h
  | .truth2 _ a b, hs, h =>
    ⟨relRooted_map a hs.1 (fun y hy => h y (by simp [relNames, hy])),
      relRooted_map b hs.2 (fun y hy => h y (by simp [relNames, hy]))⟩
  | .cmp _ a b, hs, h =>
    ⟨rooted_map a hs.1 (fun y hy => h y (by simp [relNames, hy])),
      rooted_map b hs.2 (fun y hy => h y (by simp [relNames, hy]))⟩
  | .defined _ a b, hs, h =>
    ⟨rooted_map a hs.1 (fun y hy => h y (by simp [relNames, hy])),
      rooted_map b hs.2 (fun y hy => h y (by simp [relNames, hy]))⟩
  | .paired a b, hs, h =>
    ⟨rooted_map a hs.1 (fun y hy => h y (by simp [relNames, hy])),
      rooted_map b hs.2 (fun y hy => h y (by simp [relNames, hy]))⟩
  | .isV t _ _, hs, h => rooted_map t hs h
  | .unchanged t, hs, h => rooted_map t hs h
  | .bare t, hs, h => rooted_map t hs h

end Mapped

/-- A term with no bound variable that contains none of `V` reads as before
with the bound variables `V`. -/
theorem rooted_apart {A D : String → Prop} {V : List String} {u : Term} (hs : Rooted A D [] u)
    (h : ∀ y ∈ Frames.occ u, y ∉ V) : Rooted A D V u := by
  have := rooted_map (V' := V) (A' := A) (D' := D) (φ := Term.name) u hs (fun y hy =>
    ⟨fun ha => Or.inr (ha.resolve_left (by simp)), fun _ hd x hx => by
      have hxy : y = x := Option.some.inj hx
      rw [← hxy]
      exact ⟨h y hy, hd⟩⟩)
  rwa [mapT_name] at this

/-- Each image a substitution gives a name keeps where its reads begin. -/
def Carries (A D A' D' : String → Prop) (m : List (String × Term)) : Prop :=
  ∀ y, (A y → Rooted A' D' [] (img m y)) ∧ (D y → ∀ x, bareName (img m y) = some x → D' x)

section Substituted

variable {A D A' D' : String → Prop} {m : List (String × Term)}

theorem img_rooted (hm : Carries A D A' D' m) {avoid U V V' : List String} {ren : List (String × Term)}
    {used : List String} (hav : avoid = avoidOf m) (h : Renamed avoid U V V' ren used) {y : String} (hy : y ∈ U) :
    ImgRooted A D A' D' V V' (comp m ren) y := by
  subst hav
  by_cases hyV : y ∈ V
  · obtain ⟨v, h1, h2, -⟩ := h.into y hyV
    have hv : comp m ren y = .name v := by
      simp only [comp, h1]
      exact img_none (lookup_none_of (fun hk => (h.apart v h2).1 (List.mem_append.2 (Or.inl hk))))
    exact ⟨fun _ => by rw [hv]; exact Or.inl h2, fun hn => absurd hyV hn⟩
  · have hc : comp m ren y = img m y := by
      simp only [comp, h.keep y hyV]
      rfl
    have hocc : ∀ x ∈ Frames.occ (img m y), x ∉ V' := by
      intro x hx
      cases hl : List.lookup y m with
      | none =>
        rw [img_none hl] at hx
        have hxy : x = y := by simpa [Frames.occ] using hx
        rw [hxy]
        exact h.free hy hyV
      | some u =>
        rw [img_some hl] at hx
        exact fun hx' => (h.apart x hx').1 (List.mem_append.2 (Or.inr
          (List.mem_flatMap.2 ⟨(y, u), mem_of_lookup hl, Frames.occ_names hx⟩)))
    refine ⟨fun ha => ?_, fun _ hd x hx => ?_⟩
    · rw [hc]
      exact rooted_apart ((hm y).1 (ha.resolve_left hyV)) hocc
    · rw [hc] at hx
      exact ⟨hocc x (bareName_occ _ x hx), (hm y).2 hd x hx⟩

private theorem binders_rooted_subst (hm : Carries A D A' D' m) (c : RangeClause) :
    ∀ (bs : List Binder) (V V' : List String) (ren : List (String × Term)) (used : List String),
      (∀ b ∈ bs, b ∈ c.binders) → BindersRooted A D V bs →
      Renamed (avoidOf m) (usedOf (avoidOf m) c) V V' ren used →
      BindersRooted A' D' V' ((renameBinders (avoidOf m) ren used bs).1.map (substB m))
  | [], _, _, _, _, _, _, _ => trivial
  | b :: bs, V, V', ren, used, hsub, hs, h => by
    have hbmem : b ∈ c.binders := hsub b List.mem_cons_self
    obtain ⟨h', -⟩ := h.step (fun w hw => used_avoid hw) (used_var hbmem)
    have h1 := binders_rooted_subst hm c bs _ _ _ _ (fun b0 hb0 => hsub b0 (List.mem_cons_of_mem _ hb0)) hs.2 h'
    rw [renameBinders_cons]
    refine ⟨⟨?_, ?_⟩, h1⟩
    · show Rooted A' D' V' ((b.lo.substMany ren).substMany m)
      rw [subst_subst]
      exact rooted_map b.lo hs.1.1 (fun y hy => img_rooted hm rfl h (used_lo hbmem hy))
    · show Rooted A' D' V' ((b.hi.substMany ren).substMany m)
      rw [subst_subst]
      exact rooted_map b.hi hs.1.2 (fun y hy => img_rooted hm rfl h (used_hi hbmem hy))

/-- A capture-avoiding substitution whose images keep where reads begin keeps
it of a clause. -/
theorem rooted_subst (hm : Carries A D A' D' m) :
    ∀ s : Stated, StatedRooted A D s → StatedRooted A' D' (s.substMany m)
  | .rel r, h => by
    show RelRooted A' D' [] (r.substMany m)
    rw [substR_eq_map]
    refine relRooted_map r h (fun y _ => ⟨fun ha => (hm y).1 (ha.resolve_left (by simp)), fun _ hd x hx => ?_⟩)
    exact ⟨by simp, (hm y).2 hd x hx⟩
  | .range c, h => by
    show BindersRooted A' D' [] (callerClause m c).binders ∧
      ∀ g ∈ (callerClause m c).guards ++ (callerClause m c).concl,
        RelRooted A' D' ((callerClause m c).binders.map (·.var)) g
    have h1 := binders_rooted_subst hm c c.binders [] [] [] (usedOf (avoidOf m) c) (fun _ hb => hb) h.1
      (Renamed.start _ _)
    obtain ⟨used', h2⟩ := renamed_binders c c.binders [] [] [] (usedOf (avoidOf m) c) (fun _ hb => hb)
      (Renamed.start (avoidOf m) _)
    rw [callerClause_binders, callerClause_guards, callerClause_concl, substB_var]
    refine ⟨h1, fun g hg => ?_⟩
    have h3 := h2.congr (W := c.binders.map (·.var))
      (W' := (renameBinders (avoidOf m) [] (usedOf (avoidOf m) c) c.binders).1.map (·.var))
      (fun x => by simp) (fun x => by simp)
    rw [← List.map_append] at hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact relRooted_map g0 (h.2 g0 hg0) (fun y hy => img_rooted hm rfl h3 (used_guard hg0 hy))

end Substituted

/-! ## More names, and the same bound variables -/

section Wider

variable {A D A' D' : String → Prop} {V V' : List String}

theorem rooted_mono (hA : ∀ y, A y → A' y) (hD : ∀ y, D y → D' y) (hV : ∀ y, y ∈ V ↔ y ∈ V') {t : Term}
    (h : Rooted A D V t) : Rooted A' D' V' t := by
  have moved := rooted_map (A' := A') (D' := D') (V' := V') (φ := Term.name) t h (fun y _ =>
    ⟨fun ha => ha.imp (hV y).1 (hA y), fun out hd x hx => by
      have same : y = x := Option.some.inj hx
      rw [← same]
      exact ⟨fun mem => out ((hV y).2 mem), hD y hd⟩⟩)
  rwa [mapT_name] at moved

theorem relRooted_mono (hA : ∀ y, A y → A' y) (hD : ∀ y, D y → D' y) (hV : ∀ y, y ∈ V ↔ y ∈ V') :
    ∀ r : Rel, RelRooted A D V r → RelRooted A' D' V' r
  | .truth1 _ a, h => relRooted_mono hA hD hV a h
  | .truth2 _ a b, h => ⟨relRooted_mono hA hD hV a h.1, relRooted_mono hA hD hV b h.2⟩
  | .cmp _ _ _, h | .defined _ _ _, h | .paired _ _, h => ⟨rooted_mono hA hD hV h.1, rooted_mono hA hD hV h.2⟩
  | .isV _ _ _, h | .unchanged _, h | .bare _, h => rooted_mono hA hD hV h

theorem bindersRooted_mono (hA : ∀ y, A y → A' y) (hD : ∀ y, D y → D' y) :
    ∀ (bs : List Binder) {V V' : List String}, (∀ y, y ∈ V ↔ y ∈ V') → BindersRooted A D V bs →
      BindersRooted A' D' V' bs
  | [], _, _, _, _ => trivial
  | b :: bs, _, _, hV, h =>
    ⟨⟨rooted_mono hA hD hV h.1.1, rooted_mono hA hD hV h.1.2⟩,
      bindersRooted_mono hA hD bs (fun y => by rw [List.mem_cons, List.mem_cons, hV y]) h.2⟩

/-- A clause whose reads begin among some names has them begin among more. -/
theorem statedRooted_mono (hA : ∀ y, A y → A' y) (hD : ∀ y, D y → D' y) :
    ∀ s : Stated, StatedRooted A D s → StatedRooted A' D' s
  | .rel r, h => relRooted_mono hA hD (fun _ => Iff.rfl) r h
  | .range c, h =>
    ⟨bindersRooted_mono hA hD c.binders (fun _ => Iff.rfl) h.1, fun g hg =>
      relRooted_mono hA hD (fun _ => Iff.rfl) g (h.2 g hg)⟩

end Wider

/-! ## The uses such a clause makes -/

section Uses

variable {A D : String → Prop}

/-- A use names a root a clause may read, one it may read through where it
reads what the root names. -/
def RootUse (A D : String → Prop) (u : ReadUse) : Prop :=
  A u.root ∧ (u.selection.isSome = true → D u.root)

private theorem rooted_bare {V : List String} : ∀ (t : Term) (x : String), bareName t = some x → Rooted A D V t →
    x ∈ V ∨ A x
  | .name y, x, h, r => by
    have hy : y = x := Option.some.inj h
    rw [← hy]
    exact r
  | .entry t, x, h, r => rooted_bare t x h r
  | .lit .., _, h, _ | .flt .., _, h, _ | .field .., _, h, _ | .payload .., _, h, _ | .deref _, _, h, _
  | .index .., _, h, _ | .measure .., _, h, _ | .row .., _, h, _ | .add .., _, h, _ | .sub .., _, h, _ | .mul .., _, h, _ => by
    simp [bareName] at h

/-- A use of what a term refers to is of the name the term is, or one the term
itself makes. -/
private theorem deref_origin {bs : List Binder} {whole s : Term} {u : ReadUse}
    (h : u ∈ Term.usesIn bs whole (.deref s)) : (bareName s = some u.root ∧ u.scope = bs ∧ u.term = whole) ∨ u ∈ Term.usesIn bs whole s := by
  cases s with
  | name x =>
    simp only [Term.usesIn, List.mem_singleton] at h
    rw [h]
    exact .inl ⟨rfl, rfl, rfl⟩
  | entry t =>
    cases t with
    | name x =>
      simp only [Term.usesIn, List.mem_singleton] at h
      rw [h]
      exact .inl ⟨rfl, rfl, rfl⟩
    | _ => exact .inr (by simpa only [Term.usesIn] using h)
  | _ => exact .inr (by simpa only [Term.usesIn] using h)


theorem deref_uses {bs : List Binder} {whole s : Term} {u : ReadUse}
    (h : u ∈ Term.usesIn bs whole (.deref s)) : bareName s = some u.root ∨ u ∈ Term.usesIn bs whole s :=
  (deref_origin h).imp And.left id

/-- A selection cannot be shadowed. The use occurs on its own normalized
spine, even when that spine is an index or an operand of another read. -/
def LocatedUse (A D : String → Prop) (u : ReadUse) : Prop :=
  RootUse A D u ∧ (∀ b ∈ u.scope, b.var ≠ u.root) ∧ u ∈ Term.usesIn u.scope u.term u.term

def SpineUse (A D : String → Prop) (bs : List Binder) (whole : Term) (u : ReadUse) : Prop :=
  RootUse A D u ∧ (∀ b ∈ u.scope, b.var ≠ u.root) ∧
    ((u.scope = bs ∧ u.term = whole) ∨ u ∈ Term.usesIn u.scope u.term u.term)

private theorem finish_spine {bs : List Binder} {t : Term} {u : ReadUse}
    (h : SpineUse A D bs t u) (mem : u ∈ Term.usesIn bs t t) : LocatedUse A D u := by
  refine ⟨h.1, h.2.1, h.2.2.elim (fun eq => ?_) id⟩
  rw [eq.1, eq.2]
  exact mem

private theorem inner_spine {bs : List Binder} {t whole : Term} {u : ReadUse}
    (h : SpineUse A D bs t u) (mem : u ∈ Term.usesIn bs t t) : SpineUse A D bs whole u :=
  ⟨h.1, h.2.1, Or.inr (finish_spine h mem).2.2⟩

mutual
private theorem term_uses {V : List String} {bs : List Binder} (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true) :
    ∀ (e : Bool) (t whole : Term), Rooted A D V t → ∀ u ∈ Term.usesIn bs whole (t.normAt e), SpineUse A D bs whole u
  | _, .lit .., _, _, u, hu => by simp [Term.normAt, Term.usesIn] at hu
  | _, .flt .., _, _, u, hu => by simp [Term.normAt, Term.usesIn] at hu
  | e, .name x, whole, h, u, hu => by
    have hu : u ∈ Term.usesIn bs whole (.name x) := by
      cases e <;> simpa only [Term.normAt, Term.usesIn, ite_true, Bool.false_eq_true, ite_false] using hu
    simp only [Term.usesIn] at hu
    split at hu
    · cases hu
    · next free =>
      cases List.mem_singleton.mp hu
      refine ⟨⟨h.resolve_left fun hx => free ((scope x).mp hx), fun s => by cases s⟩,
        ?_, Or.inl ⟨rfl, rfl⟩⟩
      exact fun b hb eq => free (List.any_eq_true.mpr ⟨b, hb, beq_iff_eq.mpr eq⟩)
  | _, .entry t, whole, h, u, hu => term_uses scope true t whole h u hu
  | e, .field t _, whole, h, u, hu =>
    term_uses scope e t whole h u (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .payload t _ _, whole, h, u, hu =>
    term_uses scope e t whole h u (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .measure t _, whole, h, u, hu =>
    term_uses scope e t whole h u (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .deref t, whole, h, u, hu => by
    rcases deref_origin (by simpa only [Term.normAt] using hu) with ⟨hb, atScope, atTerm⟩ | hu
    · rw [bareName_norm] at hb
      obtain ⟨out, through⟩ := h.1 _ hb
      refine ⟨⟨(rooted_bare t _ hb h.2).resolve_left out, fun _ => through⟩,
        ?_, Or.inl ⟨atScope, atTerm⟩⟩
      rw [atScope]
      exact fun b hb eq => out ((scope _).mpr (List.any_eq_true.mpr ⟨b, hb, beq_iff_eq.mpr eq⟩))
    · exact term_uses scope e t whole h.2 u hu
  | e, .index t i, whole, h, u, hu => by
    simp only [Term.normAt, Term.usesIn] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact term_uses scope e t whole h.1 u hu
    · exact inner_spine (term_uses scope false i _ h.2 u hu) hu
  | _, .row _ _ args, _, h, u, hu => by
    have r := terms_uses scope args h u (by simpa only [Term.normAt, Term.usesIn] using hu)
    exact ⟨r.1, r.2.1, .inr r.2.2⟩
  | e, .add a b, _, h, u, hu => by
    simp only [Term.normAt, Term.usesIn] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact inner_spine (term_uses scope e a _ h.1 u hu) hu
    · exact inner_spine (term_uses scope e b _ h.2 u hu) hu
  | e, .sub a b, _, h, u, hu => by
    simp only [Term.normAt, Term.usesIn] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact inner_spine (term_uses scope e a _ h.1 u hu) hu
    · exact inner_spine (term_uses scope e b _ h.2 u hu) hu
  | e, .mul a b, _, h, u, hu => by
    simp only [Term.normAt, Term.usesIn] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact inner_spine (term_uses scope e a _ h.1 u hu) hu
    · exact inner_spine (term_uses scope e b _ h.2 u hu) hu

private theorem terms_uses {V : List String} {bs : List Binder} (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true) :
    ∀ ts : Terms, RootedTs A D V ts → ∀ u ∈ Terms.usesIn bs (Terms.normAt ts), LocatedUse A D u
  | .nil, _, u, hu => by simp [Terms.normAt, Terms.usesIn] at hu
  | .cons t r, h, u, hu => by
    simp only [Terms.normAt, Terms.usesIn] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact finish_spine (term_uses scope false t _ h.1 u hu) hu
    · exact terms_uses scope r h.2 u hu
end

private theorem own_uses {V : List String} {bs : List Binder} (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true)
    (e : Bool) (t : Term) (h : Rooted A D V t) (u : ReadUse)
    (hu : u ∈ Term.usesIn bs (t.normAt e) (t.normAt e)) : LocatedUse A D u :=
  finish_spine (term_uses scope e t _ h u hu) hu

private theorem rel_uses {V : List String} {bs : List Binder} (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true) :
    ∀ r : Rel, RelRooted A D V r → ∀ u ∈ r.readUses bs, LocatedUse A D u
  | .truth1 _ a, h, u, hu => rel_uses scope a h u hu
  | .truth2 _ a b, h, u, hu =>
    (List.mem_append.mp hu).elim (rel_uses scope a h.1 u) (rel_uses scope b h.2 u)
  | .cmp _ a b, h, u, hu | .defined _ a b, h, u, hu | .paired a b, h, u, hu =>
    (List.mem_append.mp hu).elim (own_uses scope false a h.1 u) (own_uses scope false b h.2 u)
  | .isV t _ v, h, u, hu => own_uses scope false (.payload t v "") h u hu
  | .bare t, h, u, hu => own_uses scope false t h u hu
  | .unchanged t, h, u, hu =>
    (List.mem_append.mp hu).elim (own_uses scope false t h u) (own_uses scope true t h u)

private theorem binder_uses :
    ∀ (rest : List Binder) {V : List String} {bs : List Binder}, (∀ x, x ∈ V ↔ bs.any (·.var == x) = true) →
      BindersRooted A D V rest → ∀ u ∈ binderUses bs rest, LocatedUse A D u
  | [], _, _, _, _, u, hu => by simp [binderUses] at hu
  | b :: rest, V, bs, scope, h, u, hu => by
    simp only [binderUses, List.append_assoc] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact own_uses scope false _ h.1.1 u hu
    · rcases List.mem_append.mp hu with hu | hu
      · exact own_uses scope false _ h.1.2 u hu
      · refine binder_uses rest (fun x => ?_) h.2 u hu
        rw [List.mem_cons, scope x, List.any_append, Bool.or_eq_true]
        simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
        exact ⟨fun h => h.elim (fun e => .inr e.symm) .inl, fun h => h.elim .inr (fun e => .inl e.symm)⟩

/-- Each use a clause makes names a root it may read, one it may read through
where it reads what the root names. -/
theorem located_uses {s : Stated} (h : StatedRooted A D s) : ∀ u ∈ s.readUses, LocatedUse A D u := by
  intro u hu
  cases s with
  | rel r => exact rel_uses (V := []) (fun x => by simp) r h u hu
  | range c =>
    rcases List.mem_append.mp hu with hu | hu
    · exact binder_uses _ (V := []) (fun x => by simp) h.1 u hu
    · obtain ⟨r, hr, hu⟩ := List.mem_flatMap.mp hu
      refine rel_uses (fun x => ?_) r (h.2 r hr) u hu
      simp only [List.mem_map, List.any_eq_true, beq_iff_eq]


theorem stated_uses {s : Stated} (h : StatedRooted A D s) : ∀ u ∈ s.readUses, RootUse A D u :=
  fun u hu => (located_uses h u hu).1

/-- The root and the choice of entry store come from this occurrence,
not another selection with the same spelling in the clause. -/
theorem LocatedUse.direct {u : ReadUse} (loc : LocatedUse A D u)
    (direct : u.term.directLength?.isSome = true) :
    ∃ early, u.selection = some early ∧ u.term.directLength? = some (u.root, early) := by
  have mem := loc.2.2
  generalize u.term = t at mem direct ⊢
  unfold Term.directLength? at direct
  split at direct
  · unfold Term.throughParameter? at direct
    split at direct
    · simp only [Term.usesIn, List.mem_singleton] at mem
      exact ⟨false, congrArg ReadUse.selection mem, by rw [mem]; rfl⟩
    · simp only [Term.usesIn, List.mem_singleton] at mem
      exact ⟨true, congrArg ReadUse.selection mem, by rw [mem]; rfl⟩
    · cases direct
  · cases direct

end Uses

end ClauseRoots
end Kernel
