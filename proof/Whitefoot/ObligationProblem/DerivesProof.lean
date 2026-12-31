module

public import Whitefoot.ObligationProblem.HeldProof
public import Whitefoot.ObligationProblem.ValuesProof
public import Whitefoot.ObligationProblem.Derives
public import Whitefoot.StateProof.ReadMap
public import Whitefoot.StateProof.ValuesFor

/-!
# The derivation of an obligation in a state is sound

A frame a state describes is one over the stores of an arrival, and the values
`State.valuesFor` makes for the reads of an obligation hold there what the
frame's reads give (`StateProof.PointValues.values_of`). So a clause holds in
the frame where the clause over those values does (`ReadMapProof.means_shaped`,
`ReadMapProof.means_owed`), which `derivesValues_sound` gives.
-/

@[expose] public section


namespace Kernel.ObligationProblem

open StateProof ReadMapProof PointReads

variable {σ : StateSetting}

/-! ## The form of clauses, decided -/

mutual
theorem shaped_of {V : List String} : ∀ t : Term, shapedB V t = true → Shaped V t
  | .lit .., _ => trivial
  | .flt .., _ => trivial
  | .name _, _ => trivial
  | .entry t, h => by
    simp only [shapedB, Bool.and_eq_true] at h
    exact ⟨h.1, shaped_of t h.2⟩
  | .field t _, h => by
    simp only [shapedB] at h
    exact shaped_of t h
  | .payload t _ _, h => by
    simp only [shapedB] at h
    exact shaped_of t h
  | .measure t _, h => by
    simp only [shapedB] at h
    exact shaped_of t h
  | .deref t, h => by
    simp only [shapedB, Bool.and_eq_true] at h
    refine ⟨fun x hx hm => ?_, shaped_of t h.2⟩
    have h1 := h.1
    rw [hx] at h1
    simp [hm] at h1
  | .index t i, h => by
    simp only [shapedB, Bool.and_eq_true] at h
    exact ⟨shaped_of t h.1, shaped_of i h.2⟩
  | .add t i, h => by
    simp only [shapedB, Bool.and_eq_true] at h
    exact ⟨shaped_of t h.1, shaped_of i h.2⟩
  | .sub t i, h => by
    simp only [shapedB, Bool.and_eq_true] at h
    exact ⟨shaped_of t h.1, shaped_of i h.2⟩
  | .mul t i, h => by
    simp only [shapedB, Bool.and_eq_true] at h
    exact ⟨shaped_of t h.1, shaped_of i h.2⟩
  | .row _ _ args, h => by
    simp only [shapedB] at h
    exact shapedTs_of args h

theorem shapedTs_of {V : List String} : ∀ ts : Terms, shapedTsB V ts = true → ShapedTs V ts
  | .nil, _ => trivial
  | .cons t r, h => by
    simp only [shapedTsB, Bool.and_eq_true] at h
    exact ⟨shaped_of t h.1, shapedTs_of r h.2⟩
end

theorem relShaped_of {V : List String} : ∀ r : Rel, relShapedB V r = true → RelShaped V r
  | .truth1 _ a, h => by
    simp only [relShapedB] at h
    exact relShaped_of a h
  | .truth2 _ a b, h => by
    simp only [relShapedB, Bool.and_eq_true] at h
    exact ⟨relShaped_of a h.1, relShaped_of b h.2⟩
  | .cmp _ a b, h => by
    simp only [relShapedB, Bool.and_eq_true] at h
    exact ⟨shaped_of a h.1, shaped_of b h.2⟩
  | .defined _ a b, h => by
    simp only [relShapedB, Bool.and_eq_true] at h
    exact ⟨shaped_of a h.1, shaped_of b h.2⟩
  | .paired a b, h => by
    simp only [relShapedB, Bool.and_eq_true] at h
    exact ⟨shaped_of a h.1, shaped_of b h.2⟩
  | .isV t _ _, h => by
    simp only [relShapedB] at h
    exact shaped_of t h
  | .bare t, h => by
    simp only [relShapedB] at h
    exact shaped_of t h
  | .unchanged t, h => by
    simp only [relShapedB, Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2, shaped_of t h.2⟩

theorem bindersShaped_of : ∀ (bs : List Binder) (V : List String), bindersShapedB V bs = true → BindersShaped V bs
  | [], _, _ => trivial
  | b :: bs, V, h => by
    simp only [bindersShapedB, Bool.and_eq_true] at h
    exact ⟨⟨shaped_of _ h.1.1, shaped_of _ h.1.2⟩, bindersShaped_of bs _ h.2⟩

theorem statedShaped_of {s : Stated} (h : statedShapedB s = true) : StatedShaped s := by
  cases s with
  | rel r => exact relShaped_of r h
  | range c =>
    simp only [statedShapedB, Bool.and_eq_true] at h
    exact ⟨bindersShaped_of _ _ h.1, fun g hg => relShaped_of g (List.all_eq_true.1 h.2 g hg)⟩

/-! ## Reads with values are defined -/

section Defined

variable {τ : RelSetting} {f : RelFrame τ}

theorem isSome_of_value {o : Option (ReadSoFar τ)} {x : Val} (h : relValueOf o = some x) : o.isSome = true := by
  cases o with
  | none => cases h
  | some _ => rfl

theorem readAt_entry (b : Bool) (t : Term) :
    (readAt τ f b (.entry t)).isSome = (readAt τ f true t).isSome := by
  simp only [readAt, Option.isSome_map]

theorem read_of_val : ∀ (t : Term) (x : Val), evalVal τ f t = some x → t.hasStep = true →
    t.endsInMeasure = false → (readAt τ f false t).isSome = true
  | .field t fl, x, h, _, _ => by
    rw [rel_evalVal_field] at h
    exact isSome_of_value h
  | .payload t w fl, x, h, _, _ => by
    rw [rel_evalVal_payload] at h
    exact isSome_of_value h
  | .deref t, x, h, _, _ => by
    rw [rel_evalVal_deref] at h
    exact isSome_of_value h
  | .index t i, x, h, _, _ => by
    rw [rel_evalVal_index] at h
    exact isSome_of_value h
  | .entry (.entry t), x, h, hs, hm => by
    rw [rel_evalVal_entry_entry] at h
    have h1 := read_of_val (.entry t) x h hs hm
    rw [readAt_entry] at h1 ⊢
    rw [readAt_entry]
    exact h1
  | .entry (.field t fl), x, h, _, _ => by
    rw [rel_evalVal_entry_field] at h
    rw [readAt_entry]
    exact isSome_of_value h
  | .entry (.payload t w fl), x, h, _, _ => by
    rw [rel_evalVal_entry_payload] at h
    rw [readAt_entry]
    exact isSome_of_value h
  | .entry (.deref t), x, h, _, _ => by
    rw [rel_evalVal_entry_deref] at h
    rw [readAt_entry]
    exact isSome_of_value h
  | .entry (.index t i), x, h, _, _ => by
    rw [rel_evalVal_entry_index] at h
    rw [readAt_entry]
    exact isSome_of_value h
  | .measure .., _, _, _, hm => by cases hm
  | .entry (.measure ..), _, _, _, hm => by cases hm
  | .lit .., _, _, hs, _ => by cases hs
  | .flt .., _, _, hs, _ => by cases hs
  | .name _, _, _, hs, _ => by cases hs
  | .row .., _, _, hs, _ => by cases hs
  | .add .., _, _, hs, _ => by cases hs
  | .sub .., _, _, hs, _ => by cases hs
  | .mul .., _, _, hs, _ => by cases hs
  | .entry (.lit ..), _, _, hs, _ => by cases hs
  | .entry (.flt ..), _, _, hs, _ => by cases hs
  | .entry (.name _), _, _, hs, _ => by cases hs
  | .entry (.row ..), _, _, hs, _ => by cases hs
  | .entry (.add ..), _, _, hs, _ => by cases hs
  | .entry (.sub ..), _, _, hs, _ => by cases hs
  | .entry (.mul ..), _, _, hs, _ => by cases hs

theorem defined_of_val {t : Term} {x : Val} (h : evalVal τ f t = some x) : t.definedIn τ f = true := by
  unfold Term.definedIn
  cases hs : t.hasStep with
  | false => rfl
  | true =>
    cases hm : t.endsInMeasure with
    | true =>
      show (evalVal τ f t).isSome = true
      rw [h]
      rfl
    | false => exact read_of_val t x h hs hm

/-- A term equal to itself has a value. -/
theorem defined_of_paired {t : Term} (h : evalRel τ f (.paired t t) = some true) : t.definedIn τ f = true := by
  cases ht : evalVal τ f t with
  | some x => exact defined_of_val ht
  | none =>
    simp only [evalRel, ht] at h
    cases h

theorem definedFrom_of {t : Term} : ∀ (bs : List Binder) (f : RelFrame τ),
    eachTuple τ (fun g => t.definedIn τ g = true) f bs → definedFrom τ t f bs
  | [], _, h => h
  | _ :: bs, _, ⟨lo, hi, h1, h2, h3⟩ => ⟨lo, hi, h1, h2, fun z h4 h5 => definedFrom_of bs _ (h3 z h4 h5)⟩

end Defined

/-! ## The values of an obligation's reads -/

theorem entryVersion_ok (laws : StateLaws σ) (st : State σ) : EntryVers st (entryVersion st) := by
  intro r ver h
  unfold entryVersion at h
  dsimp only at h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  obtain rfl := Option.some.inj h
  rw [Bool.and_eq_true] at hc
  refine ⟨rfl, hc.1, fun cur hcur => ?_⟩
  have h1 := hc.2
  rw [hcur] at h1
  dsimp only at h1
  cases ha : st.tyOf (entryVerName r) with
  | none => rw [ha] at h1; cases h1
  | some a =>
    cases hb : st.tyOf cur with
    | none => rw [ha, hb] at h1; cases h1
    | some b =>
      rw [ha, hb] at h1
      rw [laws.same_ty _ _ h1]

theorem constantsKept_of_fold {τ : RelSetting} {f : RelFrame τ} (h : ConstantsInStore τ f) :
    ConstantsKept τ f.entry f.now := fun x ty k hx => (h x ty k hx).1

theorem models_supply {st : State σ} {f : RelFrame σ.toRelSetting} {v : SValuation}
    (batch : List (String × Option Held)) (hfresh : ∀ n ∈ st.nodes, batch.lookup n.name = none)
    (h : ModelsUnder σ st f v) : ModelsUnder σ st f (v.supply batch) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have he := evalAll_supply v st batch hfresh
  refine ⟨h1, h2, ?_, h4, ?_, ?_, ?_⟩
  · rw [he]
    exact h3
  · rw [he]
    exact h5
  · rw [he]
    exact h6
  · intro fact hm ha
    rw [he]
    exact h7 fact hm ha

theorem frameSources_supply {st : State σ} {f : RelFrame σ.toRelSetting} {v : SValuation}
    {us us' : List ReadUse} (batch : List (String × Option Held))
    (hfresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) (hsub : ∀ u ∈ us', u ∈ us)
    (h : FrameSources σ st v f us) : FrameSources σ st (v.supply batch) f us' := by
  have he := evalAll_supply v st batch hfresh
  refine ⟨h.1, fun u hu => ⟨(h.2 u (hsub u hu)).1, fun atEntry hsel r ver hl hr hrt => ?_⟩⟩
  obtain ⟨e, ty, he1, hty, hss⟩ := (h.2 u (hsub u hu)).2 atEntry hsel r ver hl hr hrt
  refine ⟨e, ty, he1, hty, ?_⟩
  unfold SelectedSource at hss ⊢
  obtain ⟨t, hft, hat⟩ := hss
  refine ⟨t, ?_, ?_⟩
  · rw [he]
    exact hft
  · unfold targetAt at hat ⊢
    rw [he]
    exact hat

/-- A read that is available is of a name the frame holds, where the name is
no constant's. -/
theorem root_present {f : RelFrame σ.toRelSetting} (hb : f.bound = []) {u : ReadUse} (h : u.available σ f)
    (hc : σ.constant u.root = none) : ∃ e, f.lookup u.root = some e := by
  unfold ReadUse.available at h
  split at h
  · have h1 := h.1
    unfold readHolds at h1
    cases hl : f.lookup u.root with
    | some e => exact ⟨e, rfl⟩
    | none =>
      have h2 : readAt σ.toRelSetting f false (.name u.root) = none := by
        simp only [readAt, hb, List.lookup_nil, hl, constRead, hc]
      have h3 : evalVal σ.toRelSetting f (.name u.root) = none := by
        simp only [evalVal, hb, List.lookup_nil, hl, constRead, hc, Option.bind_none, Option.map_none]
      rw [h2] at h1
      dsimp only at h1
      rw [h3] at h1
      cases h1
  · obtain ⟨e, _, _, h1, _⟩ := h
    exact ⟨e, h1⟩

/-- What a clause of the form owes and what its checked rewrite does hold
alike in frames that agree at its read uses. -/
theorem means_stated (hL : StateLaws σ) {m : ReadMap} {s body : Stated} {avoid : List String}
    {f g : RelFrame σ.toRelSetting} (hs : StatedShaped s) (hc : s.checkedValues σ m avoid = some body)
    (hag : ReadMapAgrees σ m s f g) : StatedOwed σ.toRelSetting f s ↔ StatedOwed σ.toRelSetting g body := by
  cases s with
  | rel r =>
    obtain ⟨rfl, _⟩ := checkedValues_stable hc
    exact means_shaped hL hs hc hag
  | range c =>
    obtain ⟨rfl, hst⟩ := checkedValues_stable hc
    obtain ⟨hf, hg, hu⟩ := hag
    rw [toValues_range] at hst ⊢
    exact means_owed hL hf hg hs hst (fun u h =>
      ⟨hu u h, fun y hy => List.mem_append.2 (Or.inr (List.mem_filterMap.2 ⟨u, h, hy⟩))⟩)

/-- A clause derived in a state, from premises and clauses that hold with their
reads defined, holds in each frame the state describes in which those do and
each read is available. -/
theorem derivesStated_sound (laws : StateLaws σ) {st : State σ} {hs ps : List Stated} {g : Stated}
    (h : derivesStated st hs ps g = true) {f : RelFrame σ.toRelSetting} {v : SValuation} (hm : ModelsUnder σ st f v)
    (hsrc : FrameSources σ st v f ((hs ++ ps ++ [g]).flatMap Stated.readUses)) (hfold : ConstantsInStore σ.toRelSetting f)
    (hhs : AllOwed f hs) (hps : ∀ p ∈ ps, Holds σ.toRelSetting f p) : StatedOwed σ.toRelSetting f g := by
  unfold derivesStated at h
  dsimp only at h
  generalize hus : (hs ++ ps ++ [g]).flatMap Stated.readUses = us at h hsrc
  generalize hr : st.valuesFor (us.map (·.root)) (entryVersion st) (some us) = q at h
  obtain ⟨t, m⟩ := q
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hw, hconst⟩, hshape⟩, hder⟩ := h
  split at hder
  case h_2 => cases hder
  next hs' ps' g' hhs' hps' hg' =>
  have hev := entryVersion_ok laws st
  -- the stores, the places and the choices as an arrival's
  obtain ⟨entry, now, history, roots, bound⟩ := f
  have hbound : bound = [] := hm.2.1
  subst hbound
  let a : ArrivalAt σ := { store := now, entry, history, place := v.place, took := v.took }
  have hin : ∀ i ∈ m.inputs, st.has i.name = false := by
    have h1 := valuesForExtends σ laws st (us.map (·.root)) (entryVersion st) (some us) hw
      (fun r ver hv => (hev r ver hv).2.1)
    rw [hr] at h1
    exact h1.2.2.2.2
  have hfresh : ∀ n ∈ st.nodes, (m.batch σ (overRoots a roots)).lookup n.name = none := fun n hn =>
    batch_fresh _ hin (has_of_mem hn)
  have hm' := models_supply _ hfresh hm
  have hsrc' := frameSources_supply _ hfresh (fun _ hu => hu) hsrc
  have hown : ∀ x h, (m.batch σ (overRoots a roots)).lookup x = some h →
      (v.supply (m.batch σ (overRoots a roots))).own x = h := fun _ _ hx => supply_own v hx
  generalize hvw : v.supply (m.batch σ (overRoots a roots)) = w at hm' hsrc' hown
  have hplace : w.place = a.place := by
    rw [← hvw]
    rfl
  obtain ⟨⟨G, hwt, hnew⟩, hnames, huses, hagree, htyped⟩ := PointValues.values_of (a := a) (rs := roots) laws hw hev
    (frameOf_of_models hm' hplace hsrc'.1)
    (fun x hx r ver hxr _ => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      refine root_present rfl (hsrc'.2 u hu).1 ?_
      have h1 := List.all_eq_true.1 hconst u hu
      rw [hxr] at h1
      simpa using h1)
    hsrc' (fun _ => constantsKept_of_fold hfold) hr hown
  have hch : w.choosesIn t := by
    intro e he
    rw [G.kept.joins] at he
    exact hm'.1 e he
  have hfacts : FactsHold σ t w entry now history := by
    intro fact hf hc
    rcases hnew fact hf with h1 | ⟨n, hn, ⟨sv, hk⟩, hcn, hsn⟩
    · exact Growing.fact_grow (a := a) w hw hwt G.mem hm'.2.2.2.2.2.2 h1 hc
    · exact Growing.typeFact_true laws hwt a hn hk hcn hsn hc
  have htyped' : ∀ x ∈ mappedTyped st t m us, ∀ n, t.node? x = some n → (∃ sv, n.kind = .val sv) →
      ∃ W, contentValue (evalAll σ w t) x = some W ∧ σ.typed W n.ty = true := by
    intro x hx n hn _
    obtain ⟨hmem, rfl⟩ := node?_mem hn
    have hty := tyOf_of_mem (wf_parts hwt).1 hmem
    have owned : ∀ {W : Owned} {ty : σ.Ty}, typedHeld σ (.owned W) ty = true → σ.typed W ty = true := by
      intro W ty h
      unfold typedHeld at h
      exact (Bool.and_eq_true_iff.1 h).2
    unfold mappedTyped at hx
    obtain ⟨u, hu, hx⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 hx)
    cases hsel : u.selection with
    | none =>
      rw [hsel] at hx
      obtain ⟨hx, hno⟩ := Option.filter_eq_some_iff.1 hx
      rw [hty] at hno
      obtain ⟨r, ver, e, e', _, _, h1, h2, _, _, h3, h4, h5, ⟨e1, h6, h7, h8⟩⟩ := (hnames _ _ hx).value
      rw [h3] at h6
      cases h6
      have hee : e.ty = n.ty := by
        rw [← h5]
        exact Option.some.inj (h7.symm.trans hty)
      have hav := (hsrc'.2 u hu).1
      unfold ReadUse.available at hav
      rw [hsel] at hav
      obtain ⟨W, hW⟩ := hav.2 e h1 (by rw [hee]; simpa using hno)
      rw [hW, hee] at h2
      rw [h4, hW] at h8
      exact ⟨W, Growing.contentValue_of h8, owned h2⟩
    | some b =>
      rw [hsel] at hx
      dsimp only at hx
      split at hx
      · next hc =>
        rw [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
        obtain ⟨W, ty, ⟨⟨n', hn', hnn, hnt, _⟩, hcn⟩, h2⟩ := htyped u hu b _ hsel hx hc.1 hc.2
        have h3 := node?_of_mem (wf_parts hwt).1 hn'
        rw [hnn, hn] at h3
        cases h3
        rw [← hnt] at h2
        exact ⟨W, Growing.contentValue_of hcn, owned h2⟩
      · cases hx
  have hmade : ∀ x ∈ mappedMade m us, ∃ W, contentValue (evalAll σ w t) x = some W := by
    intro x hx
    unfold mappedMade at hx
    obtain ⟨u, hu, hx⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 hx)
    split at hx
    · next hc =>
      rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      obtain ⟨b, hsel⟩ := Option.isSome_iff_exists.1 hc.1
      obtain ⟨⟨e, hl, _, hcn⟩, hag⟩ := huses u hu x hx
      unfold ReadUse.Agrees at hag
      rw [hsel, hx] at hag
      obtain ⟨e0, _, e', _, _, _, hl', hs⟩ := hag
      rw [hl] at hl'
      cases hl'
      unfold ReadUse.selectionAgrees at hs
      split at hs
      · cases hs
      · obtain ⟨_, _, _, W, _, hW, _⟩ := hs
        rw [hW] at hcn
        exact ⟨W, Growing.contentValue_of hcn⟩
      · have h1 := hs.2.2.2.1
        rw [hc.2] at h1
        cases h1
    · cases hx
  have hsub : ∀ s ∈ hs ++ ps ++ [g], s.readUses ⊆ us := by
    intro s hs u hu
    rw [← hus]
    exact List.mem_flatMap.2 ⟨s, hs, hu⟩
  have hform : ∀ s ∈ hs ++ ps ++ [g], StatedShaped s := fun s hs => statedShaped_of (List.all_eq_true.1 hshape s hs)
  have hgm : g ∈ hs ++ ps ++ [g] := List.mem_append_right _ (List.mem_singleton.2 rfl)
  refine (means_stated laws (hform g hgm) hg' (hagree g g' [] (hsub g hgm) hg')).2
    (derivesValues_sound laws hder hwt hch hfacts (constantsInStore_stores hfold rfl rfl) htyped' hmade (fun p' hp' => ?_)
      fun s' hs1 => ?_)
  · obtain ⟨p, hp, hpp⟩ := mapM_mem hps' p' hp'
    have hpm : p ∈ hs ++ ps ++ [g] := List.mem_append_left _ (List.mem_append_right _ hp)
    exact (means_shaped laws (hform p hpm) hpp (hagree p p' [] (hsub p hpm) hpp)).1 (hps p hp)
  · obtain ⟨s, hs, hss⟩ := mapM_mem hhs' s' hs1
    have hsm : s ∈ _ ++ ps ++ [g] := List.mem_append_left _ (List.mem_append_left _ hs)
    exact (means_stated laws (hform s hsm) hss (hagree s s' [] (hsub s hsm) hss)).1 (hhs s hs)

/-- A referent a frame holds is defined there. -/
theorem definedIn_held {τ : RelSetting} {f : RelFrame τ} {t : Term} (hs : t.hasStep = true) (hm : t.endsInMeasure = false)
    (h : readHolds τ f t = true) : t.definedIn τ f = true := by
  have hr : (readAt τ f false t).isSome = true := by
    cases hra : readAt τ f false t with
    | some _ => rfl
    | none =>
      unfold readHolds at h
      rw [hra] at h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
      have h1 := read_of_val t x hx hs hm
      rw [hra] at h1
      exact h1
  unfold Term.definedIn
  rw [hs, hm]
  exact hr

/-- A range's referent is one of the reads of roots its definedness makes. -/
theorem rangeReferent_held {st : State σ} {t : Term} (h : rangeReferent st t = true) :
    t.hasStep = true ∧ t.endsInMeasure = false ∧ t ∈ rootReadsOf [] t.reads := by
  unfold rangeReferent at h
  dsimp only at h
  split at h
  · next x =>
    refine ⟨rfl, rfl, List.mem_filter.2 ⟨?_, rfl⟩⟩
    exact List.mem_append_right (Term.formedReads (.name x)) (List.mem_singleton.2 rfl)
  · next x =>
    refine ⟨rfl, rfl, List.mem_filter.2 ⟨?_, rfl⟩⟩
    exact List.mem_append_right (Term.formedReads (.entry (.name x))) (List.mem_singleton.2 rfl)
  · cases h

/-! ## Clauses with what is known of reads through a reference parameter -/

/-- `derivesStated_sound` where each read of the clauses beside the premises is
sourced. -/
theorem derivesFrom_sound (laws : StateLaws σ) {st : State σ} {us : List ReadUse} {ps hs : List Stated}
    {g : Stated} (h : derivesFrom st us ps hs g = true) {f : RelFrame σ.toRelSetting} {v : SValuation}
    (hm : ModelsUnder σ st f v) (hsrc : FrameSources σ st v f us) (hfold : ConstantsInStore σ.toRelSetting f)
    (hpu : ∀ u ∈ ps.flatMap Stated.readUses, u ∈ us) (hgu : ∀ u ∈ g.readUses, FrameSources σ st v f [u])
    (hps : ∀ p ∈ ps, Holds σ.toRelSetting f p) (hhs : AllOwed f hs) : StatedOwed σ.toRelSetting f g := by
  unfold derivesFrom at h
  rw [Bool.and_eq_true] at h
  refine derivesStated_sound laws h.2 hm ⟨hsrc.1, fun u hu => ?_⟩ hfold hhs hps
  obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hu
  rcases List.mem_append.1 hs with hs | hs
  · rcases List.mem_append.1 hs with hs | hs
    · exact (sourced_ok laws hm hsrc (List.all_eq_true.1 h.1 u (List.mem_flatMap.2 ⟨s, hs, hu⟩))).2 u
        (List.mem_singleton.2 rfl)
    · exact hsrc.2 u (hpu u (List.mem_flatMap.2 ⟨s, hs, hu⟩))
  · rw [List.mem_singleton.1 hs] at hu
    exact (hgu u hu).2 u (List.mem_singleton.2 rfl)

theorem asks_sound (laws : StateLaws σ) {st : State σ} {us : List ReadUse} {ps : List Stated}
    {f : RelFrame σ.toRelSetting} {v : SValuation} (hm : ModelsUnder σ st f v) (hsrc : FrameSources σ st v f us)
    (hfold : ConstantsInStore σ.toRelSetting f) (hpu : ∀ u ∈ ps.flatMap Stated.readUses, u ∈ us)
    (hps : ∀ p ∈ ps, Holds σ.toRelSetting f p) : AskSound f (asks st us ps) := by
  intro hs s hhs h
  unfold asks at h
  rw [Bool.and_eq_true] at h
  exact derivesFrom_sound laws h.2 hm hsrc hfold hpu
    (fun u hu => sourced_ok laws hm hsrc (List.all_eq_true.1 h.1 u hu)) hps hhs

theorem derivesHeld_sound (laws : StateLaws σ) {st : State σ} {ps : List Stated} {g : Stated}
    (h : derivesHeld st ps g = true) {f : RelFrame σ.toRelSetting} {v : SValuation} (hm : ModelsUnder σ st f v)
    (hsrc : FrameSources σ st v f ((ps ++ [g]).flatMap Stated.readUses)) (hfold : ConstantsInStore σ.toRelSetting f)
    (hps : ∀ p ∈ ps, Holds σ.toRelSetting f p) : StatedOwed σ.toRelSetting f g := by
  unfold derivesHeld at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact derivesStated_sound laws h hm hsrc hfold (fun _ h => by cases h) hps
  · dsimp only at h
    rw [Bool.and_eq_true] at h
    have hpu : ∀ u ∈ ps.flatMap Stated.readUses, u ∈ (ps ++ [g]).flatMap Stated.readUses := by
      intro u hu
      rw [List.flatMap_append]
      exact List.mem_append_left _ hu
    have hask := asks_sound laws hm hsrc hfold hpu hps
    refine derivesFrom_sound laws h.2 hm hsrc hfold hpu (fun u hu => ⟨hsrc.1, fun u' hu' => ?_⟩) hps
      (heldIn_owed laws hm hsrc (fun hs hh ks s hk => hask _ s (hh.append hk)) _ [] fun _ h => by cases h)
    rw [List.mem_singleton.1 hu']
    exact hsrc.2 u (List.mem_flatMap.2 ⟨g, List.mem_append_right _ (List.mem_singleton.2 rfl), hu⟩)

/-! ## Range clauses where their reads are defined -/

theorem distinctTerms_mem {t : Term} {ts : List Term} (h : t ∈ distinctTerms ts) : t ∈ ts := by
  have fold : ∀ (ts acc : List Term), t ∈ ts.foldl (fun ts t => if ts.any (·.beq t) then ts else ts ++ [t]) acc →
      t ∈ acc ∨ t ∈ ts := by
    intro ts
    induction ts with
    | nil => exact fun acc h => .inl h
    | cons u ts ih =>
      intro acc h
      rw [List.foldl_cons] at h
      rcases ih _ h with h | h
      · split at h
        · exact .inl h
        · rcases List.mem_append.1 h with h | h
          · exact .inl h
          · exact .inr (List.mem_singleton.1 h ▸ List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem _ h)
  exact (fold ts [] h).elim (fun h => by cases h) id

/-- A subscript that selects an element lies inside the length. -/
theorem stepIndex_inside (laws : StateLaws σ) {c : Cursor} {ty : σ.Ty} {e : Bool} {z : Int}
    (h : (stepIndex σ.toRelSetting z (c, ty, e)).isSome = true) :
    ∃ n, c.measure σ.toRelSetting ty "len" = some n ∧ 0 ≤ z ∧ z < n := by
  cases c with
  | through s h' =>
    simp only [stepIndex] at h
    split at h
    · next el p he hd =>
      split at h
      · next hc =>
        rw [Bool.and_eq_true, decide_eq_true_eq] at hc
        cases h' with
        | owned _ => cases hd
        | ref _ _ => cases hd
        | range b es ks =>
          have hd' : (es[z.toNat]?).map (Sum.inl (β := Nat)) = some (.inl p) := hd
          obtain ⟨q, hq, _⟩ := Option.map_eq_some_iff.1 hd'
          obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.1 hq
          exact ⟨es.length, rfl, hc.1, by omega⟩
      · cases h
    · cases h
  | _ =>
    simp only [stepIndex] at h
    split at h
    · next el w he hv =>
      split at h
      · next k hk =>
        obtain ⟨n, hn, h0, h1⟩ := slot_within laws he hk
        refine ⟨n, ?_, h0, h1⟩
        simp only [Cursor.measure, hv, Option.bind_some]
        exact hn
      · cases h
    · cases h

/-- What a defined read says of its last step holds. -/
theorem definedGuards_true (laws : StateLaws σ) {f : RelFrame σ.toRelSetting} {t : Term}
    (h : t.definedIn σ.toRelSetting f = true) : ∀ r ∈ definedGuards t, evalRel σ.toRelSetting f r = some true := by
  cases t with
  | index t i =>
    have hr : (readAt σ.toRelSetting f false (.index t i)).isSome = true := h
    cases hi : (evalVal σ.toRelSetting f i).bind Val.asInt with
    | none =>
      rw [rel_readAt_index_none _ _ hi] at hr
      cases hr
    | some z =>
      rw [rel_readAt_index_some _ _ hi] at hr
      cases ht : readAt σ.toRelSetting f false t with
      | none =>
        rw [ht] at hr
        cases hr
      | some c =>
        obtain ⟨c, ty, e⟩ := c
        rw [ht, Option.bind_some] at hr
        obtain ⟨n, hn, h0, h1⟩ := stepIndex_inside laws hr
        have hz : evalVal σ.toRelSetting f i = some (.int z) := by
          obtain ⟨x, hx, hxz⟩ := rel_bind_some hi
          cases x with
          | int y =>
            cases hxz
            exact hx
          | other _ => cases hxz
        have hl : evalVal σ.toRelSetting f (.measure t "len") = some (.int n) := by
          simp only [evalVal, ht, hn, Option.map_some]
        intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · simp [evalRel, evalVal, hz, Cmp.eval, h0]
        · rw [List.mem_singleton.1 hr]
          simp [evalRel, hz, hl, Cmp.eval, h1]
  | payload t vn fl =>
    have hr : (readAt σ.toRelSetting f false (.payload t vn fl)).isSome = true := h
    rw [rel_readAt_payload] at hr
    cases ht : readAt σ.toRelSetting f false t with
    | none =>
      rw [ht] at hr
      cases hr
    | some c =>
      obtain ⟨c, ty, e⟩ := c
      rw [ht, Option.bind_some] at hr
      have hrow : t.isRow = false := by
        cases t with
        | row _ _ _ => simp [readAt] at ht
        | _ => rfl
      intro r hmem
      rw [List.mem_singleton.1 hmem, RelSubst.evalRel_isV _ t false vn hrow, ht, Option.bind_some]
      simp only [stepPayload] at hr
      split at hr
      · next vs w hvs hv =>
        split at hr
        · next n tag i ty' hn htag hf =>
          split at hr
          · next hc => simp only [RelSubst.isVOf, hvs, hv, hn, htag, Bool.false_eq_true, ↓reduceIte, hc]
          · cases hr
        · cases hr
      · cases hr
  | _ => exact fun r hr => by cases hr

theorem eachTuple_forall {τ : RelSetting} {α : Type} {P : α → RelFrame τ → Prop} {bs : List Binder} {f : RelFrame τ} :
    ∀ (xs : List α), xs ≠ [] → (∀ x ∈ xs, eachTuple τ (P x) f bs) → eachTuple τ (fun g => ∀ x ∈ xs, P x g) f bs
  | [], hne, _ => absurd rfl hne
  | [x], _, h => eachTuple_mono (fun g hg y hy => by rw [List.mem_singleton.1 hy]; exact hg) _ _
      (h x List.mem_cons_self)
  | x :: y :: ys, _, h => eachTuple_mono (fun g hg z hz => (List.mem_cons.1 hz).elim (fun he => by rw [he]; exact hg.1)
      (hg.2 z)) _ _ (eachTuple_and _ _ (h x List.mem_cons_self)
        (eachTuple_forall (y :: ys) (fun h => by cases h) fun z hz => h z (List.mem_cons_of_mem _ hz)))

/-- A range clause each of whose conclusions is derived where its reads are defined
holds. -/
theorem derivesWhereRead_sound (laws : StateLaws σ) {st : State σ} {ps : List Stated} {c : RangeClause}
    (h : derivesWhereRead st ps c = true) {f : RelFrame σ.toRelSetting} {v : SValuation} (hm : ModelsUnder σ st f v)
    (hsrc : FrameSources σ st v f ((ps ++ [Stated.range c]).flatMap Stated.readUses)) (hfold : ConstantsInStore σ.toRelSetting f)
    (hps : ∀ p ∈ ps, Holds σ.toRelSetting f p) : Holds σ.toRelSetting f (.range c) := by
  unfold derivesWhereRead at h
  dsimp only at h
  generalize hus : (ps ++ [Stated.range c]).flatMap Stated.readUses = us at h hsrc
  rw [Bool.and_eq_true] at h
  have hne : c.concl ≠ [] := fun he => by
    rw [he] at h
    cases h.1
  have hpu : ∀ u ∈ ps.flatMap Stated.readUses, u ∈ us := fun u hu => by
    rw [← hus, List.flatMap_append]
    exact List.mem_append_left _ hu
  have hask := asks_sound laws hm hsrc hfold hpu hps
  refine (holdsFrom_each c.binders f).2 (eachTuple_forall c.concl hne fun r hr => ?_)
  have h1 := List.all_eq_true.1 h.2 r hr
  rw [Bool.and_eq_true] at h1
  have owed : ReadMapProof.Owed σ.toRelSetting f (whereRead st us (asks st us ps) c r) := by
    refine derivesHeld_sound laws h1.2 hm ⟨hsrc.1, fun u hu => ?_⟩ hfold hps
    rw [List.flatMap_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hsrc.2 u (hpu u hu)
    · rw [List.flatMap_singleton] at hu
      exact (sourced_ok laws hm hsrc (List.all_eq_true.1 h1.1 u hu)).2 u (List.mem_singleton.2 rfl)
  have ends : eachTuple σ.toRelSetting (fun _ => True) f c.binders := eachTuple_mono (fun _ _ => trivial) _ _ owed
  let ts := distinctTerms (c.guards.flatMap Rel.reads ++ r.reads)
  let gs := c.guards ++ ts.flatMap definedGuards
  have facts := heldFacts_each laws hm hsrc hask (gs := gs) ends
    (distinctTerms ((c.guards.flatMap (Rel.readUses c.binders) ++ r.readUses c.binders).map (·.term)))
  refine eachTuple_mono (fun g hg hdef hguards => ?_) _ _ (eachTuple_and _ _ facts owed)
  have hgs : ∀ x ∈ gs, evalRel σ.toRelSetting g x = some true := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact hguards x hx
    · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
      exact definedGuards_true laws (hdef t (distinctTerms_mem ht)) x hx
  exact hg.2 r (List.mem_singleton.2 rfl) fun x hx => (List.mem_append.1 hx).elim (hgs x) (hg.1 hgs x)

theorem derivesHolds_sound (laws : StateLaws σ) {st : State σ} {ps : List Stated} {g : Stated}
    (h : derivesHolds st ps g = true) {f : RelFrame σ.toRelSetting} {v : SValuation} (hm : ModelsUnder σ st f v)
    (hsrc : FrameSources σ st v f ((ps ++ [g]).flatMap Stated.readUses)) (hfold : ConstantsInStore σ.toRelSetting f)
    (hps : ∀ p ∈ ps, Holds σ.toRelSetting f p) : Holds σ.toRelSetting f g := by
  cases g with
  | rel r => exact (derivesHeld_sound laws h hm hsrc hfold hps).holds
  | range c =>
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact (derivesHeld_sound laws h hm hsrc hfold hps).holds
    · exact derivesWhereRead_sound laws h hm hsrc hfold hps

/-- **The one derivation of an obligation in a state is sound.** -/
theorem derives_sound (laws : StateLaws σ) : DerivesSound σ derives := by
  intro st o f v h hm hheld hsrc hfold
  have sources : ∀ {us : List ReadUse}, (∀ u ∈ us, u ∈ o.readUses) → FrameSources σ st v f us :=
    fun hsub => ⟨hsrc.1, fun u hu => hsrc.2 u (hsub u hu)⟩
  cases o with
  | holds p i s cert =>
    refine derivesHolds_sound laws h hm (sources fun u hu => ?_) hfold fun _ h => by cases h
    obtain ⟨s', hs, hu⟩ := List.mem_flatMap.1 hu
    rw [List.mem_singleton.1 hs] at hu
    exact hu
  | routed i w s =>
    refine derivesHolds_sound laws h hm (sources fun u hu => ?_) hfold fun _ h => by cases h
    obtain ⟨s', hs, hu⟩ := List.mem_flatMap.1 hu
    rw [List.mem_singleton.1 hs] at hu
    exact hu
  | entails ps g =>
    intro hps
    refine derivesHolds_sound laws h hm (sources fun u hu => ?_) hfold hps
    rw [List.flatMap_append, List.mem_append] at hu
    refine List.mem_append.2 (hu.imp id fun hu => ?_)
    simpa using hu
  | defined p i t =>
    show t.definedIn σ.toRelSetting f = true
    have h1 : (!t.hasStep || rangeReferent st t || derivesStated st [] [] (.rel (.paired t t)) ||
        heldValue st (t.readUses []) (asks st (t.readUses []) []) [] [] t) = true := h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · exact RelSubst.definedIn_noStep f t (by simpa using h1)
    · obtain ⟨h2, h3, h4⟩ := rangeReferent_held h1
      exact definedIn_held h2 h3 (List.all_eq_true.1 hheld t h4)
    · refine defined_of_paired
        (derivesStated_sound laws h1 hm (sources fun u hu => ?_) hfold (fun _ h => by cases h) fun _ h => by cases h).holds
      obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hu
      rw [List.mem_singleton.1 hs] at hu
      exact (List.mem_append.1 (show u ∈ t.readUses [] ++ t.readUses [] from hu)).elim id id
    · have hs := sources (us := t.readUses []) fun u hu => hu
      obtain ⟨x, hx⟩ := heldValue_val laws hm hs
        (asks_sound laws hm hs hfold (fun u hu => by cases hu) fun p hp => by cases hp) (bs := []) (gs := []) trivial h1
        fun _ hx => by cases hx
      exact defined_of_val hx
  | scopedDefined p i bs t =>
    have uses : ∀ u ∈ (Stated.range { name := "", binders := bs, guards := [], concl := [.paired t t] }).readUses,
        u ∈ (Obligation.scopedDefined p i bs t).readUses := by
      intro u hu
      rcases List.mem_append.1 (show u ∈ binderUses [] bs ++
        ([] ++ [Rel.paired t t]).flatMap (Rel.readUses bs) from hu) with hu | hu
      · exact List.mem_append_left _ hu
      · obtain ⟨r, hr, hu⟩ := List.mem_flatMap.1 hu
        rw [List.mem_singleton.1 hr] at hu
        exact List.mem_append_right _
          ((List.mem_append.1 (show u ∈ t.readUses bs ++ t.readUses bs from hu)).elim id id)
    rcases Bool.or_eq_true_iff.1 (show (derivesHeld st [] _ || _) = true from h) with h | h
    · have h1 := derivesHeld_sound laws h hm (sources fun u hu => ?_) hfold fun _ h => by cases h
      · refine definedFrom_of bs f (eachTuple_mono (fun g hg => ?_) bs f h1)
        exact defined_of_paired (hg _ (List.mem_singleton.2 rfl) fun _ h => by cases h)
      · obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hu
        rw [List.mem_singleton.1 hs] at hu
        exact uses u hu
    · have hs := sources uses
      have hask := asks_sound laws hm hs hfold (ps := []) (fun u hu => by cases hu) fun p hp => by cases hp
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      refine definedFrom_of bs f (eachTuple_mono (fun g hg => ?_) bs f
        (heldValue_val laws hm hs hask (gs := []) (rangesValued_each hask bs [] trivial h1) h2))
      obtain ⟨x, hx⟩ := hg fun _ h => by cases h
      exact defined_of_val hx

end Kernel.ObligationProblem

namespace Kernel

/-- What the one derivation derives of an obligation in a state holds in every
frame the state describes at which `DerivesSound` asks it, in every setting
that meets `StateLaws`. -/
def StateDerivationSound : Prop :=
  ∀ σ : StateSetting, StateLaws σ → DerivesSound σ ObligationProblem.derives

theorem stateDerivationSound : StateDerivationSound := fun _ laws => ObligationProblem.derives_sound laws

/-- A clause the one derivation derives over a state's own values, from
premises over them and clauses that hold with their reads defined, where the
names `typed` hold values of their types and the names `made` some, holds under
every valuation under which the state's facts and those hold. -/
def ValueDerivationSound : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (typed made : List String) (ps held : List Stated) (goal : Stated) (v : SValuation)
    (entry now : Store) (hist : σ.History),
    StateLaws σ → ObligationProblem.derivesValues st typed ps goal held made = true → st.WellFormed = true →
      v.choosesIn st → FactsHold σ st v entry now hist →
      ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) →
      (∀ x ∈ typed, ∀ n, st.node? x = some n → (∃ sv, n.kind = .val sv) →
        ∃ w, contentValue (evalAll σ v st) x = some w ∧ σ.typed w n.ty = true) →
      (∀ x ∈ made, ∃ w, contentValue (evalAll σ v st) x = some w) →
      (∀ p ∈ ps, Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) p) →
      (∀ s ∈ held, ObligationProblem.StatedOwed σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) s) →
      Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) goal

theorem valueDerivationSound : ValueDerivationSound :=
  fun _ _ _ _ _ _ _ _ _ _ _ laws h hw hch hf hc ht hmade hps hheld =>
    (ObligationProblem.derivesValues_sound laws h hw hch hf hc ht hmade hps hheld).holds

end Kernel
