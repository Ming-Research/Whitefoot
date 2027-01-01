module

import all Whitefoot.DescribeProof.ClauseReads.Uses
public import Whitefoot.DescribeProof.ClauseReads.Uses
public import Whitefoot.DescribeProof.ReferentVersions.ResultRegions

/-!
# A name used as a subscript in a clause is an integer's [REL-5]

Formation refuses a subscript whose term is no integer, so a name that is a
whole subscript of a clause is a bound variable or a root of an integer type
(`formed_offsets`). A substitution keeps this where a name it gives for a name
is as good (`substituted_offsets`), as for an invariant whose binder is replaced
by a parameter's referent. In the requirements a parameter's reads are taken
from, such a name is then a parameter or a constant of an integer type
(`requirement_offsets`). Nothing here reads an execution.
-/

@[expose] public section


namespace Kernel.ReferentVersions.ClauseOffsets

open RelSubst ReadMapProof ClauseRoots

variable {I I' : String → Prop} {V V' : List String}

/-! ## The subscripts of a clause -/

mutual
/-- Each name that is a whole subscript in the term is bound in `V` or one of `I`. -/
def Indexed (I : String → Prop) (V : List String) : Term → Prop
  | .lit .. => True
  | .flt .. => True
  | .name _ => True
  | .entry t => Indexed I V t
  | .field t _ => Indexed I V t
  | .payload t _ _ => Indexed I V t
  | .deref t => Indexed I V t
  | .index t i => Indexed I V t ∧ Indexed I V i ∧ ∀ x, i = .name x → x ∈ V ∨ I x
  | .measure t _ => Indexed I V t
  | .row _ _ args => IndexedTs I V args
  | .add a b => Indexed I V a ∧ Indexed I V b
  | .sub a b => Indexed I V a ∧ Indexed I V b
  | .mul a b => Indexed I V a ∧ Indexed I V b

/-- The same of operands. -/
def IndexedTs (I : String → Prop) (V : List String) : Terms → Prop
  | .nil => True
  | .cons t r => Indexed I V t ∧ IndexedTs I V r
end

/-- The same of a relation. -/
def RelIndexed (I : String → Prop) (V : List String) : Rel → Prop
  | .truth1 _ a => RelIndexed I V a
  | .truth2 _ a b => RelIndexed I V a ∧ RelIndexed I V b
  | .cmp _ a b => Indexed I V a ∧ Indexed I V b
  | .defined _ a b => Indexed I V a ∧ Indexed I V b
  | .paired a b => Indexed I V a ∧ Indexed I V b
  | .isV t _ _ => Indexed I V t
  | .unchanged t => Indexed I V t
  | .bare t => Indexed I V t

/-- The same of the ends of ranges, each with the variables before it bound. -/
def BindersIndexed (I : String → Prop) : List String → List Binder → Prop
  | _, [] => True
  | V, b :: bs => (Indexed I V b.lo ∧ Indexed I V b.hi) ∧ BindersIndexed I (b.var :: V) bs

/-- The same of a clause. -/
def StatedIndexed (I : String → Prop) : Stated → Prop
  | .rel r => RelIndexed I [] r
  | .range c => BindersIndexed I [] c.binders ∧
      ∀ g ∈ c.guards ++ c.concl, RelIndexed I (c.binders.map (·.var)) g

/-! ## Formation gives it -/

section Formed

variable {σ : StateSetting} {ctx : PlaceCtx σ.toRelSetting} {k : PlaceKind}

/-- A root of the place whose type is an integer's. -/
def IntegerRoot (ctx : PlaceCtx σ.toRelSetting) (k : PlaceKind) (x : String) : Prop :=
  ∃ ty, ctx.rootTy k [] x = some ty ∧ σ.toRelSetting.isInteger ty = true

private theorem root_unbound {x : String} (h : x ∉ V) : ctx.rootTy k V x = ctx.rootTy k [] x := by
  have hc : V.contains x = false := by simpa using h
  unfold PlaceCtx.rootTy
  rw [hc]
  rfl

private theorem both_formed {a b : Term}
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
private theorem formed_term :
    ∀ t : Term, termFailure σ.toRelSetting ctx k V t = none → Indexed (IntegerRoot ctx k) V t
  | .lit .., _ => trivial
  | .flt .., _ => trivial
  | .name _, _ => trivial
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
    exact formed_term t ht
  | .field t _, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact formed_term t h0
  | .payload t _ _, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact formed_term t h0
  | .measure t _, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact formed_term t h0
  | .deref t, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact formed_term t h0
  | .index t i, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none =>
      cases h1 : termFailure σ.toRelSetting ctx k V i with
      | some e =>
        cases h2 : readRootFailure ctx k V t <;> simp [termFailure, h0, h1, h2, Option.orElse] at h
      | none =>
        refine ⟨formed_term t h0, formed_term i h1, fun x eq => ?_⟩
        by_cases hx : x ∈ V
        · exact Or.inl hx
        have named : typeOf σ.toRelSetting (ctx.rootTy k V) i = ctx.rootTy k V x := by
          rw [eq]
          simp only [typeOf]
        cases h2 : readRootFailure ctx k V t with
        | some e => simp [termFailure, h0, h2, Option.orElse] at h
        | none =>
          cases h3 : (typeOf σ.toRelSetting (ctx.rootTy k V) t).bind σ.toRelSetting.element with
          | none => simp [termFailure, h0, h1, h2, h3, Option.orElse] at h
          | some el =>
            cases h4 : ctx.rootTy k V x with
            | none =>
              rw [h4] at named
              simp [termFailure, h0, h1, h2, h3, named, Option.orElse] at h
            | some ty =>
              rw [h4] at named
              cases h5 : σ.toRelSetting.isInteger ty with
              | true => exact Or.inr ⟨ty, by rw [← root_unbound hx, h4], h5⟩
              | false => simp [termFailure, h0, h1, h2, h3, named, h5, Option.orElse] at h
  | .row _ _ args, h => by
    cases h0 : termsFailure σ.toRelSetting ctx k V args with
    | some e => simp [termFailure, h0] at h
    | none => exact formed_terms args h0
  | .add a b, h => by
    obtain ⟨ha, hb⟩ := both_formed (by simpa only [termFailure] using h)
    exact ⟨formed_term a ha, formed_term b hb⟩
  | .sub a b, h => by
    obtain ⟨ha, hb⟩ := both_formed (by simpa only [termFailure] using h)
    exact ⟨formed_term a ha, formed_term b hb⟩
  | .mul a b, h => by
    obtain ⟨ha, hb⟩ : termFailure σ.toRelSetting ctx k V a = none ∧ termFailure σ.toRelSetting ctx k V b = none := by
      refine both_formed ?_
      simp only [termFailure] at h
      split at h
      · cases h
      · assumption
    exact ⟨formed_term a ha, formed_term b hb⟩

private theorem formed_terms :
    ∀ ts : Terms, termsFailure σ.toRelSetting ctx k V ts = none → IndexedTs (IntegerRoot ctx k) V ts
  | .nil, _ => trivial
  | .cons t r, h => by
    cases h0 : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [termsFailure, h0] at h
    | none =>
      have h1 : termsFailure σ.toRelSetting ctx k V r = none := by simpa [termsFailure, h0] using h
      exact ⟨formed_term t h0, formed_terms r h1⟩
end

private theorem formed_rel :
    ∀ r : Rel, relFailure σ.toRelSetting ctx k V r = none → RelIndexed (IntegerRoot ctx k) V r
  | .truth1 q a, h => by
    refine formed_rel a ?_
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
      · next ha => exact ⟨formed_rel a ha, formed_rel b h⟩
  | .cmp _ a b, h => by
    cases ha : termFailure σ.toRelSetting ctx k V a with
    | some e => simp [relFailure, ha] at h
    | none =>
      cases hb : termFailure σ.toRelSetting ctx k V b with
      | some e => simp [relFailure, ha, hb] at h
      | none => exact ⟨formed_term a ha, formed_term b hb⟩
  | .defined q a b, h => by
    simp only [relFailure] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
      · next ha hb => exact ⟨formed_term a ha, formed_term b hb⟩
  | .isV t _ _, h => by
    cases ht : termFailure σ.toRelSetting ctx k V t with
    | some e => simp [relFailure, ht] at h
    | none => exact formed_term t ht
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
    exact formed_term t ht
  | .bare t, h => by
    cases t with
    | row q tys args =>
      cases h0 : termsFailure σ.toRelSetting ctx k V args with
      | some e => cases hq : σ.toRelSetting.rowQuery q <;> simp [relFailure, h0, hq] at h
      | none => exact formed_terms args h0
    | _ => simp [relFailure] at h

private theorem formed_binders :
    ∀ (bs : List Binder) (V : List String), rangesFailure σ.toRelSetting ctx k V bs = none →
      BindersIndexed (IntegerRoot ctx k) V bs
  | [], _, _ => trivial
  | b :: bs, V, h =>
    let ⟨hlo, hhi, hbs⟩ := rangesFailure_cons h
    ⟨⟨formed_term b.lo hlo, formed_term b.hi hhi⟩, formed_binders bs (b.var :: V) hbs⟩

theorem indexed_of_formed {s : Stated} (h : statedFailure σ.toRelSetting ctx k s = none) :
    StatedIndexed (IntegerRoot ctx k) s := by
  cases s with
  | rel r => exact formed_rel r (stated_rel_formed h)
  | range c =>
    obtain ⟨hr, hf⟩ := rangeFailure_none (stated_range_formed h)
    refine ⟨formed_binders c.binders [] hr, fun g hg => ?_⟩
    have := formed_rel g (hf g hg)
    rwa [List.append_nil] at this

end Formed

/-! ## A substitution keeps it -/

/-- The image of a name has good subscripts, and where it is a name itself it
can stand as a subscript wherever the first one could. -/
def Image (I I' : String → Prop) (V V' : List String) (φ : String → Term) (y : String) : Prop :=
  Indexed I' V' (φ y) ∧ (y ∈ V ∨ I y → ∀ x, φ y = .name x → x ∈ V' ∨ I' x)

section Mapped

variable {φ : String → Term}

mutual
private theorem indexed_map :
    ∀ t : Term, Indexed I V t → (∀ y ∈ Frames.occ t, Image I I' V V' φ y) → Indexed I' V' (mapT φ t)
  | .lit .., _, _ => trivial
  | .flt .., _, _ => trivial
  | .name y, _, h => (h y (by simp [Frames.occ])).1
  | .entry t, hs, h => indexed_map t hs h
  | .field t _, hs, h => indexed_map t hs h
  | .payload t _ _, hs, h => indexed_map t hs h
  | .deref t, hs, h => indexed_map t hs h
  | .index t i, hs, h => by
    refine ⟨indexed_map t hs.1 (fun y hy => h y (by simp [Frames.occ, hy])),
      indexed_map i hs.2.1 (fun y hy => h y (by simp [Frames.occ, hy])), fun x eq => ?_⟩
    cases i with
    | name y => exact (h y (by simp [Frames.occ])).2 (hs.2.2 y rfl) x eq
    | _ => simp [mapT] at eq
  | .measure t _, hs, h => indexed_map t hs h
  | .row _ _ args, hs, h => indexedTs_map args hs h
  | .add a b, hs, h =>
    ⟨indexed_map a hs.1 (fun y hy => h y (by simp [Frames.occ, hy])),
      indexed_map b hs.2 (fun y hy => h y (by simp [Frames.occ, hy]))⟩
  | .sub a b, hs, h =>
    ⟨indexed_map a hs.1 (fun y hy => h y (by simp [Frames.occ, hy])),
      indexed_map b hs.2 (fun y hy => h y (by simp [Frames.occ, hy]))⟩
  | .mul a b, hs, h =>
    ⟨indexed_map a hs.1 (fun y hy => h y (by simp [Frames.occ, hy])),
      indexed_map b hs.2 (fun y hy => h y (by simp [Frames.occ, hy]))⟩

private theorem indexedTs_map :
    ∀ ts : Terms, IndexedTs I V ts → (∀ y ∈ Frames.occs ts, Image I I' V V' φ y) → IndexedTs I' V' (mapTs φ ts)
  | .nil, _, _ => trivial
  | .cons t r, hs, h =>
    ⟨indexed_map t hs.1 (fun y hy => h y (by simp [Frames.occs, hy])),
      indexedTs_map r hs.2 (fun y hy => h y (by simp [Frames.occs, hy]))⟩
end

private theorem relIndexed_map :
    ∀ r : Rel, RelIndexed I V r → (∀ y ∈ relNames r, Image I I' V V' φ y) → RelIndexed I' V' (mapR φ r)
  | .truth1 _ a, hs, h => relIndexed_map a hs h
  | .truth2 _ a b, hs, h =>
    ⟨relIndexed_map a hs.1 (fun y hy => h y (by simp [relNames, hy])),
      relIndexed_map b hs.2 (fun y hy => h y (by simp [relNames, hy]))⟩
  | .cmp _ a b, hs, h =>
    ⟨indexed_map a hs.1 (fun y hy => h y (by simp [relNames, hy])),
      indexed_map b hs.2 (fun y hy => h y (by simp [relNames, hy]))⟩
  | .defined _ a b, hs, h =>
    ⟨indexed_map a hs.1 (fun y hy => h y (by simp [relNames, hy])),
      indexed_map b hs.2 (fun y hy => h y (by simp [relNames, hy]))⟩
  | .paired a b, hs, h =>
    ⟨indexed_map a hs.1 (fun y hy => h y (by simp [relNames, hy])),
      indexed_map b hs.2 (fun y hy => h y (by simp [relNames, hy]))⟩
  | .isV t _ _, hs, h => indexed_map t hs h
  | .unchanged t, hs, h => indexed_map t hs h
  | .bare t, hs, h => indexed_map t hs h

end Mapped

private theorem indexed_bound {t : Term} (h : Indexed I [] t) : Indexed I V t := by
  have moved := indexed_map (I' := I) (V' := V) (φ := Term.name) t h fun y _ =>
    ⟨trivial, fun known x eq => by
      have same : y = x := Term.name.inj eq
      rw [← same]
      exact Or.inr (known.resolve_left List.not_mem_nil)⟩
  rwa [mapT_name] at moved

/-- What a substitution gives for a name has good subscripts, and a name it
gives for one of `I` is one of `I'`. -/
def Moves (I I' : String → Prop) (m : List (String × Term)) : Prop :=
  ∀ y, Indexed I' [] (img m y) ∧ (I y → ∀ x, img m y = .name x → I' x)

section Substituted

variable {m : List (String × Term)}

private theorem img_indexed (hm : Moves I I' m) {avoid U : List String} {ren : List (String × Term)}
    {used : List String} (hav : avoid = avoidOf m) (h : Renamed avoid U V V' ren used) {y : String} :
    Image I I' V V' (comp m ren) y := by
  subst hav
  by_cases hyV : y ∈ V
  · obtain ⟨v, h1, h2, -⟩ := h.into y hyV
    have hv : comp m ren y = .name v := by
      simp only [comp, h1]
      exact img_none (lookup_none_of (fun hk => (h.apart v h2).1 (List.mem_append.2 (Or.inl hk))))
    unfold Image
    rw [hv]
    refine ⟨trivial, fun _ x eq => Or.inl ?_⟩
    rw [← Term.name.inj eq]
    exact h2
  · have hc : comp m ren y = img m y := by
      simp only [comp, h.keep y hyV]
      rfl
    unfold Image
    rw [hc]
    exact ⟨indexed_bound (hm y).1, fun known x eq => Or.inr ((hm y).2 (known.resolve_left hyV) x eq)⟩

private theorem binders_indexed (hm : Moves I I' m) (c : RangeClause) :
    ∀ (bs : List Binder) (V V' : List String) (ren : List (String × Term)) (used : List String),
      (∀ b ∈ bs, b ∈ c.binders) → BindersIndexed I V bs →
      Renamed (avoidOf m) (usedOf (avoidOf m) c) V V' ren used →
      BindersIndexed I' V' ((renameBinders (avoidOf m) ren used bs).1.map (substB m))
  | [], _, _, _, _, _, _, _ => trivial
  | b :: bs, V, V', ren, used, hsub, hs, h => by
    have hbmem : b ∈ c.binders := hsub b List.mem_cons_self
    obtain ⟨h', -⟩ := h.step (fun w hw => used_avoid hw) (used_var hbmem)
    have h1 := binders_indexed hm c bs _ _ _ _ (fun b0 hb0 => hsub b0 (List.mem_cons_of_mem _ hb0)) hs.2 h'
    rw [renameBinders_cons]
    refine ⟨⟨?_, ?_⟩, h1⟩
    · show Indexed I' V' ((b.lo.substMany ren).substMany m)
      rw [subst_subst]
      exact indexed_map b.lo hs.1.1 (fun y _ => img_indexed hm rfl h)
    · show Indexed I' V' ((b.hi.substMany ren).substMany m)
      rw [subst_subst]
      exact indexed_map b.hi hs.1.2 (fun y _ => img_indexed hm rfl h)

theorem indexed_subst (hm : Moves I I' m) : ∀ s : Stated, StatedIndexed I s → StatedIndexed I' (s.substMany m)
  | .rel r, h => by
    show RelIndexed I' [] (r.substMany m)
    rw [substR_eq_map]
    exact relIndexed_map r h fun y _ => ⟨(hm y).1, fun known x eq =>
      Or.inr ((hm y).2 (known.resolve_left List.not_mem_nil) x eq)⟩
  | .range c, h => by
    show BindersIndexed I' [] (callerClause m c).binders ∧
      ∀ g ∈ (callerClause m c).guards ++ (callerClause m c).concl,
        RelIndexed I' ((callerClause m c).binders.map (·.var)) g
    have h1 := binders_indexed hm c c.binders [] [] [] (usedOf (avoidOf m) c) (fun _ hb => hb) h.1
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
    exact relIndexed_map g0 (h.2 g0 hg0) (fun y _ => img_indexed hm rfl h3)

end Substituted

/-! ## The uses a clause makes -/

/-- Each name that is a whole subscript after the first step of the read, and
no variable of its scope, is one of `I`. -/
def OffsetsIn (I : String → Prop) (u : ReadUse) : Prop :=
  ∀ x, Term.name x ∈ pathOffsets u.term → (∀ b ∈ u.scope, b.var ≠ x) → I x

private theorem mem_offsets {t i j : Term} (h : j ∈ pathOffsets (.index t i)) : j ∈ pathOffsets t ∨ j = i := by
  by_cases atRoot : ∃ y, t = .deref y
  · obtain ⟨y, rfl⟩ := atRoot
    simp [pathOffsets] at h
  · have eq : pathOffsets (.index t i) = pathOffsets t ++ [i] := by
      cases t <;> first | rfl | exact (atRoot ⟨_, rfl⟩).elim
    rw [eq] at h
    exact (List.mem_append.mp h).imp id List.mem_singleton.mp

private theorem entry_no_name : ∀ (t : Term) (x : String), t.normAt true ≠ .name x
  | .entry t, x, h => entry_no_name t x (by simpa only [Term.normAt] using h)
  | .name _, _, h => by simp [Term.normAt] at h
  | .lit .., _, h | .flt .., _, h | .field .., _, h | .payload .., _, h | .deref _, _, h | .index .., _, h
  | .measure .., _, h | .row .., _, h | .add .., _, h | .sub .., _, h | .mul .., _, h => by
    simp [Term.normAt] at h

private theorem name_of_norm {i : Term} {x : String} (h : i.normAt false = .name x) : i = .name x := by
  cases i with
  | name y => simpa [Term.normAt] using h
  | entry t => exact (entry_no_name t x (by simpa only [Term.normAt] using h)).elim
  | _ => simp [Term.normAt] at h

/-- Formation's form of a term has the subscripts the term has. -/
private theorem offsets_norm :
    ∀ (t : Term) (e : Bool), Indexed I V t → ∀ x, Term.name x ∈ pathOffsets (t.normAt e) → x ∈ V ∨ I x
  | .lit .., _, _, _, h => by simp [Term.normAt, pathOffsets] at h
  | .flt .., _, _, _, h => by simp [Term.normAt, pathOffsets] at h
  | .name _, e, _, _, h => by cases e <;> simp [Term.normAt, pathOffsets] at h
  | .entry t, _, s, x, h => offsets_norm t true s x (by simpa only [Term.normAt] using h)
  | .field t _, e, s, x, h => offsets_norm t e s x (by simpa only [Term.normAt, pathOffsets] using h)
  | .payload t _ _, e, s, x, h => offsets_norm t e s x (by simpa only [Term.normAt, pathOffsets] using h)
  | .measure t _, e, s, x, h => offsets_norm t e s x (by simpa only [Term.normAt, pathOffsets] using h)
  | .deref _, _, _, _, h => by simp [Term.normAt, pathOffsets] at h
  | .index t i, e, s, x, h => by
    rw [Term.normAt] at h
    rcases mem_offsets h with h | h
    · exact offsets_norm t e s.1 x h
    · exact s.2.2 x (name_of_norm h.symm)
  | .row .., _, _, _, h => by simp [Term.normAt, pathOffsets] at h
  | .add .., _, _, _, h => by simp [Term.normAt, pathOffsets] at h
  | .sub .., _, _, _, h => by simp [Term.normAt, pathOffsets] at h
  | .mul .., _, _, _, h => by simp [Term.normAt, pathOffsets] at h

private theorem deref_from {bs : List Binder} {whole s : Term} {u : ReadUse}
    (h : u ∈ Term.usesIn bs whole (.deref s)) : (u.scope = bs ∧ u.term = whole) ∨ u ∈ Term.usesIn bs whole s := by
  cases s with
  | name x =>
    simp only [Term.usesIn, List.mem_singleton] at h
    rw [h]
    exact .inl ⟨rfl, rfl⟩
  | entry t =>
    cases t with
    | name x =>
      simp only [Term.usesIn, List.mem_singleton] at h
      rw [h]
      exact .inl ⟨rfl, rfl⟩
    | _ => exact .inr (by simpa only [Term.usesIn] using h)
  | _ => exact .inr (by simpa only [Term.usesIn] using h)

section Uses

variable {bs : List Binder}

private theorem whole_offsets (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true) {whole : Term}
    (good : ∀ x, Term.name x ∈ pathOffsets whole → x ∈ V ∨ I x) {u : ReadUse} (at_ : u.scope = bs)
    (term : u.term = whole) : OffsetsIn I u := by
  intro x mem free
  rw [term] at mem
  rw [at_] at free
  refine (good x mem).resolve_left fun bound => ?_
  obtain ⟨b, hb, eq⟩ := List.any_eq_true.mp ((scope x).mp bound)
  exact free b hb (beq_iff_eq.mp eq)

mutual
private theorem term_offsets (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true) :
    ∀ (e : Bool) (t whole : Term), Indexed I V t → (∀ x, Term.name x ∈ pathOffsets whole → x ∈ V ∨ I x) →
      ∀ u ∈ Term.usesIn bs whole (t.normAt e), OffsetsIn I u
  | _, .lit .., _, _, _, u, hu => by simp [Term.normAt, Term.usesIn] at hu
  | _, .flt .., _, _, _, u, hu => by simp [Term.normAt, Term.usesIn] at hu
  | e, .name x, whole, _, good, u, hu => by
    have hu : u ∈ Term.usesIn bs whole (.name x) := by
      cases e <;> simpa only [Term.normAt, Term.usesIn, ite_true, Bool.false_eq_true, ite_false] using hu
    simp only [Term.usesIn] at hu
    split at hu
    · cases hu
    · cases List.mem_singleton.mp hu
      exact whole_offsets scope good rfl rfl
  | _, .entry t, whole, h, good, u, hu =>
    term_offsets scope true t whole h good u (by simpa only [Term.normAt] using hu)
  | e, .field t _, whole, h, good, u, hu =>
    term_offsets scope e t whole h good u (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .payload t _ _, whole, h, good, u, hu =>
    term_offsets scope e t whole h good u (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .measure t _, whole, h, good, u, hu =>
    term_offsets scope e t whole h good u (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .deref t, whole, h, good, u, hu => by
    rcases deref_from (by simpa only [Term.normAt] using hu) with ⟨at_, term⟩ | hu
    · exact whole_offsets scope good at_ term
    · exact term_offsets scope e t whole h good u hu
  | e, .index t i, whole, h, good, u, hu => by
    simp only [Term.normAt, Term.usesIn] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact term_offsets scope e t whole h.1 good u hu
    · exact term_offsets scope false i _ h.2.1 (offsets_norm i false h.2.1) u hu
  | _, .row _ _ args, _, h, _, u, hu =>
    terms_offsets scope args h u (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .add a b, _, h, _, u, hu => by
    simp only [Term.normAt, Term.usesIn] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact term_offsets scope e a _ h.1 (offsets_norm a e h.1) u hu
    · exact term_offsets scope e b _ h.2 (offsets_norm b e h.2) u hu
  | e, .sub a b, _, h, _, u, hu => by
    simp only [Term.normAt, Term.usesIn] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact term_offsets scope e a _ h.1 (offsets_norm a e h.1) u hu
    · exact term_offsets scope e b _ h.2 (offsets_norm b e h.2) u hu
  | e, .mul a b, _, h, _, u, hu => by
    simp only [Term.normAt, Term.usesIn] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact term_offsets scope e a _ h.1 (offsets_norm a e h.1) u hu
    · exact term_offsets scope e b _ h.2 (offsets_norm b e h.2) u hu

private theorem terms_offsets (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true) :
    ∀ ts : Terms, IndexedTs I V ts → ∀ u ∈ Terms.usesIn bs (Terms.normAt ts), OffsetsIn I u
  | .nil, _, u, hu => by simp [Terms.normAt, Terms.usesIn] at hu
  | .cons t r, h, u, hu => by
    simp only [Terms.normAt, Terms.usesIn] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact term_offsets scope false t _ h.1 (offsets_norm t false h.1) u hu
    · exact terms_offsets scope r h.2 u hu
end

private theorem own_offsets (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true) (e : Bool) (t : Term)
    (h : Indexed I V t) (u : ReadUse) (hu : u ∈ Term.usesIn bs (t.normAt e) (t.normAt e)) : OffsetsIn I u :=
  term_offsets scope e t _ h (offsets_norm t e h) u hu

private theorem rel_offsets (scope : ∀ x, x ∈ V ↔ bs.any (·.var == x) = true) :
    ∀ r : Rel, RelIndexed I V r → ∀ u ∈ r.readUses bs, OffsetsIn I u
  | .truth1 _ a, h, u, hu => rel_offsets scope a h u hu
  | .truth2 _ a b, h, u, hu =>
    (List.mem_append.mp hu).elim (rel_offsets scope a h.1 u) (rel_offsets scope b h.2 u)
  | .cmp _ a b, h, u, hu | .defined _ a b, h, u, hu | .paired a b, h, u, hu =>
    (List.mem_append.mp hu).elim (own_offsets scope false a h.1 u) (own_offsets scope false b h.2 u)
  | .isV t _ _, h, u, hu | .bare t, h, u, hu => own_offsets scope false t h u hu
  | .unchanged t, h, u, hu =>
    (List.mem_append.mp hu).elim (own_offsets scope false t h u) (own_offsets scope true t h u)

end Uses

private theorem binder_offsets :
    ∀ (rest : List Binder) {V : List String} {bs : List Binder}, (∀ x, x ∈ V ↔ bs.any (·.var == x) = true) →
      BindersIndexed I V rest → ∀ u ∈ binderUses bs rest, OffsetsIn I u
  | [], _, _, _, _, u, hu => by simp [binderUses] at hu
  | b :: rest, V, bs, scope, h, u, hu => by
    simp only [binderUses, List.append_assoc] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact own_offsets scope false _ h.1.1 u hu
    · rcases List.mem_append.mp hu with hu | hu
      · exact own_offsets scope false _ h.1.2 u hu
      · refine binder_offsets rest (fun x => ?_) h.2 u hu
        rw [List.mem_cons, scope x, List.any_append, Bool.or_eq_true]
        simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
        exact ⟨fun h => h.elim (fun e => .inr e.symm) .inl, fun h => h.elim .inr (fun e => .inl e.symm)⟩

/-- Each use of a clause takes the clause's own subscripts. -/
theorem uses_offsets {s : Stated} (h : StatedIndexed I s) : ∀ u ∈ s.readUses, OffsetsIn I u := by
  intro u hu
  cases s with
  | rel r => exact rel_offsets (V := []) (fun x => by simp) r h u hu
  | range c =>
    rcases List.mem_append.mp hu with hu | hu
    · exact binder_offsets _ (V := []) (fun x => by simp) h.1 u hu
    · obtain ⟨r, hr, hu⟩ := List.mem_flatMap.mp hu
      refine rel_offsets (fun x => ?_) r (h.2 r hr) u hu
      simp only [List.mem_map, List.any_eq_true, beq_iff_eq]

/-! ## The clauses a parameter is read by -/

section Clauses

variable {σ : StateSetting}

/-- A name that is a whole subscript in a formed clause is a root of an integer
type. It holds of a requirement, a postcondition and an invariant alike. -/
theorem formed_offsets {ctx : PlaceCtx σ.toRelSetting} {k : PlaceKind} {s : Stated}
    (h : statedFailure σ.toRelSetting ctx k s = none) : ∀ u ∈ s.readUses, OffsetsIn (IntegerRoot ctx k) u :=
  uses_offsets (indexed_of_formed h)

/-- The same after a substitution, as of a routed postcondition, whose bound
fields are read from the result. -/
theorem substituted_offsets {ctx : PlaceCtx σ.toRelSetting} {k : PlaceKind} {s : Stated} {m : List (String × Term)}
    (h : statedFailure σ.toRelSetting ctx k s = none) (moves : Moves (IntegerRoot ctx k) I' m) :
    ∀ u ∈ (s.substMany m).readUses, OffsetsIn I' u :=
  uses_offsets (indexed_subst moves s (indexed_of_formed h))

/-- A parameter or a named constant of an integer type. -/
def IntegerName (σ : StateSetting) (sig : EntrySig σ) (x : String) : Prop :=
  ∃ ty, σ.toRelSetting.isInteger ty = true ∧ ((∃ r, (x, ty, r) ∈ sig.params) ∨ ∃ k, σ.constant x = some (ty, k))

/-- A name that is a whole subscript in a requirement the signature gives, its
own or one a parameter's type carries, is an integer parameter or constant. The
subscript a range takes first is not among them (`pathOffsets`). -/
theorem requirement_offsets {sig : EntrySig σ} (formed : sig.formed = true) (x : String) :
    ∀ u ∈ (formalReads σ sig x).requirements, OffsetsIn (IntegerName σ sig) u := by
  have hf := formed
  unfold EntrySig.formed at hf
  simp only [Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨clauses, carried⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  rw [formalReads_requirements]
  intro u hu
  obtain ⟨s, hs, hu⟩ := List.mem_flatMap.mp (List.mem_filter.mp hu).1
  rcases List.mem_append.mp hs with own | invariant
  · intro y mem free
    obtain ⟨ty, root, integer⟩ := formed_offsets (Option.isNone_iff_eq_none.mp (clauses s own)) u hu y mem free
    refine ⟨ty, integer, ?_⟩
    rcases rootTy_source root with root | constant
    · obtain ⟨kd, hk, hq⟩ := List.mem_flatMap.1 root
      have hk' : kd = .parameter ∨ kd = .constant ∨ kd = .definition := by
        simpa [PlaceKind.row] using hk
      rcases hk' with rfl | rfl | rfl
      · have hq' : (y, ty) ∈ sig.params.map fun (x, ty, _) => (x, ty) := hq
        obtain ⟨⟨z, t, r⟩, hp, he⟩ := List.mem_map.1 hq'
        cases he
        exact Or.inl ⟨r, hp⟩
      · exact Or.inr (rootTy_source.constant_of_ofKind hq)
      · simp [PlaceCtx.ofKind] at hq
    · exact Or.inr constant
  · obtain ⟨⟨z, c, kind⟩, listed, made⟩ := List.mem_filterMap.mp invariant
    unfold carriedAt at made
    split at made
    · next at_ =>
      cases made
      have at_ : (z == x && kind == PlaceKind.requirement) = true := at_
      obtain ⟨_, same⟩ := Bool.and_eq_true_iff.mp at_
      have same : kind = .requirement := beq_iff_eq.mp same
      rw [same] at listed
      have good := carried (z, c, .requirement) listed
      simp only [bne_self_eq_false, Bool.false_or, List.any_eq_true] at good
      obtain ⟨⟨y, ty, r⟩, _, both⟩ := good
      obtain ⟨_, typed⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨bt, _, clause⟩ := (Option.any_eq_true _ _).mp typed
      refine substituted_offsets (Option.isNone_iff_eq_none.mp clause) (fun v => ?_) u hu
      by_cases bound : v = (σ.carriedClause c).1
      · have image : img [((σ.carriedClause c).1, Term.deref (.name x))] v = .deref (.name x) :=
          img_some (by simp [List.lookup, bound])
        rw [image]
        exact ⟨trivial, fun _ _ eq => by cases eq⟩
      · have image : img [((σ.carriedClause c).1, Term.deref (.name x))] v = .name v := by
          refine img_none ?_
          have other : (v == (σ.carriedClause c).1) = false := by simpa using bound
          simp [List.lookup, other]
        rw [image]
        refine ⟨trivial, fun root w eq => ?_⟩
        rw [← Term.name.inj eq]
        obtain ⟨t, root, integer⟩ := root
        refine ⟨t, integer, Or.inr ?_⟩
        rcases rootTy_source root with root | constant
        · have hq : (v, t) = ((σ.carriedClause c).1, bt) := by simpa [PlaceKind.row, PlaceCtx.ofKind] using root
          exact (bound (congrArg Prod.fst hq)).elim
        · exact constant
    · cases made

end Clauses

end Kernel.ReferentVersions.ClauseOffsets
