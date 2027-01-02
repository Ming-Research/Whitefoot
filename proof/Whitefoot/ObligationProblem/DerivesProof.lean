module

public import Whitefoot.StateProof.CheckedSources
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

theorem countedSources_supply {st : State σ} {f : RelFrame σ.toRelSetting} {v : SValuation}
    {us us' : List ReadUse} (batch : List (String × Option Held))
    (hfresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) (hsub : ∀ u ∈ us', u ∈ us)
    (h : CountedSources σ st v f us) : CountedSources σ st (v.supply batch) f us' := by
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
theorem root_present {f : RelFrame σ.toRelSetting} (hb : f.bound = []) {u : ReadUse}
    (h : u.available σ f ∨ u.Counted σ f) (hc : σ.constant u.root = none) : ∃ e, f.lookup u.root = some e := by
  rcases h with h | ⟨⟨_, e, _, _, _, _, _, _, found, _⟩, _⟩
  case inr => exact ⟨e, found⟩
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

private theorem input_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, ∃ y, f x = some y
  | [], _, _, _, h => by cases h
  | a :: xs, _, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, hy, _⟩ := Option.bind_eq_some_iff.1 h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, hb⟩
    · exact input_some hy x hx

private def TypedNames (t : State σ) (v : SValuation) (xs : List String) : Prop :=
  ∀ x ∈ xs, ∀ n, t.node? x = some n → (∃ sv, n.kind = .val sv) →
    ∃ w, contentValue (evalAll σ v t) x = some w ∧ σ.typed w n.ty = true

private theorem compared_has {st : State σ} {v : SValuation} {f : RelFrame σ.toRelSetting}
    (hm : ModelsUnder σ st f v) {x : String} (hx : x ∈ st.facts.flatMap comparedNames) :
    Has (frameOf σ st (evalAll σ v st) f.entry f.now f.history) x := by
  obtain ⟨fact, mem, hx⟩ := List.mem_flatMap.1 hx
  unfold comparedNames at hx
  split at hx
  · next op a b hc hr hs =>
    have yes := (hm.2.2.2.2.2.2 fact mem (by rw [hc]; rfl)).1 (by unfold Fact.Selected; rw [hr]; trivial)
    rw [hs] at yes
    unfold Holds at yes
    simp only [evalRel] at yes
    split at yes
    · next u w ha hb =>
      exact (List.mem_append.1 hx).elim (val_has a _ ha x) (val_has b _ hb x)
    · next u w ha hb =>
      exact (List.mem_append.1 hx).elim (val_has a _ ha x) (val_has b _ hb x)
    · cases yes
  · cases hx

private theorem observedRoots_sound (laws : StateLaws σ) {st out : State σ} {v : SValuation}
    {f : RelFrame σ.toRelSetting} (hm : ModelsUnder σ st f v) (hw : st.WellFormed = true)
    (later : out.WellFormed = true) (sub : ∀ n ∈ st.nodes, n ∈ out.nodes) :
    TypedNames out v (observedRoots st) := by
  intro x hx n hn _
  unfold observedRoots at hx
  obtain ⟨seen, use⟩ := List.mem_filter.1 hx
  have has := compared_has hm (List.mem_eraseDups.1 seen)
  split at use
  · next name ver ty node =>
    obtain ⟨mem, eq⟩ := node?_mem node
    change name = x at eq
    subst name
    have old := node?_of_mem (wf_parts later).1 (sub _ mem)
    change out.node? x = _ at old
    rw [hn] at old
    cases old
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at use
    obtain ⟨⟨⟨nc, nd⟩, tyok⟩, bound⟩ := use
    obtain ⟨t, ht, same⟩ := (Option.any_eq_true _ _).1 tyok
    have eq := laws.same_ty _ _ same
    subst t
    obtain ⟨e, _, root⟩ := List.any_eq_true.1 bound
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at root
    unfold State.rootVer at root
    obtain ⟨entry, w, found, held⟩ := has nc rfl
    rw [frame_lookup _ _ _ _ (wf_parts hw).1, node] at found
    simp only [Option.bind_some, frameEntry, frameHeld] at found
    have content : contentIn (evalAll σ v st) x = some (.owned w) := by
      cases h : contentIn (evalAll σ v st) x with
      | none => simp [h, nd] at found
      | some a =>
        simp only [h, Option.map_some, Option.some.injEq] at found
        subst entry
        exact congrArg some held
    have hv : contentIn (evalAll σ v st) ver = some (.owned w) :=
      Growing.val_content hw mem (sv := .read ver []) rfl content
    obtain ⟨r, member, named⟩ := hm.2.2.2.2.1 _ _ _ _ root.1 root.2 hv
    obtain ⟨_, _, h₁, h₂, h₃, h₄⟩ := hm.2.2.1 r member
    rw [named, root.1] at h₁
    cases h₁
    rw [root.2] at h₂
    cases h₂
    rw [hv] at h₃
    rw [ht] at h₄
    have typed := hm.2.2.2.1 r member
    rw [← Option.some.inj h₃, ← Option.some.inj h₄] at typed
    refine ⟨w, ?_, (Bool.and_eq_true_iff.1 typed).2⟩
    rw [Growing.contentValue_cases v hw later sub (y := x) (.inl (has_of_mem mem))]
    exact Growing.contentValue_of content
  · cases use

private theorem typedOperands_sound {t : State σ} {v : SValuation} (hw : t.WellFormed = true) :
    ∀ (ns : List (SNode σ)), ns ⊆ t.nodes → ∀ {xs}, TypedNames t v xs → TypedNames t v (typedOperands ns xs)
  | [], _, _, h => h
  | n :: ns, sub, xs, h => by
    have hn := sub List.mem_cons_self
    have ih := fun {ys} (hy : TypedNames t v ys) =>
      typedOperands_sound hw ns (fun _ hm => sub (List.mem_cons_of_mem _ hm)) hy
    rw [typedOperands]
    split
    · next r args hk =>
      apply ih
      split
      · next hx =>
        obtain ⟨w, hw', _⟩ := h n.name (by simpa using hx) n (node?_of_mem (wf_parts hw).1 hn) ⟨_, hk⟩
        have hc := Growing.val_content hw hn hk (Growing.contentValue_some hw')
        unfold nodeContent at hc
        rw [hk] at hc
        obtain ⟨_, he, _⟩ := Option.map_eq_some_iff.1 hc
        obtain ⟨_, ha, _⟩ := Option.bind_eq_some_iff.1 he
        intro x hmem m hm hv
        rcases List.mem_append.1 (List.mem_eraseDups.1 hmem) with hi | hi
        · obtain ⟨u, hu⟩ := input_some ha x hi
          obtain ⟨hc', ty, ht, ht'⟩ := operandValue_some hu
          have ht0 : t.tyOf x = some m.ty := by unfold State.tyOf; rw [hm]; rfl
          rw [ht0] at ht
          cases ht
          exact ⟨u, hc', ht'⟩
        · exact h x hi m hm hv
      · exact h
    · exact ih h

theorem checked_owed {f : RelFrame σ.toRelSetting} {bs : List ContractMeasures.Binding}
    (ok : ContractMeasures.Agrees f bs) (body : Stated) :
    StatedOwed σ.toRelSetting f (ContractMeasures.stated bs body) ↔ StatedOwed σ.toRelSetting f body := by
  cases body with
  | rel r => exact ContractMeasures.stated_holds ok (.rel r)
  | range c => exact ContractMeasures.clause_owed ok c

/-- The same occurrence evidence serves both directions. It transports
the assumptions into the derived problem and its conclusion back out. -/
theorem checkedValues_sound (laws : StateLaws σ) {st : State σ} {typed made : List String}
    {ps held : List Stated} {goal : Stated} {bs : List ContractMeasures.Binding}
    (h : derivesValues st typed (ps.map (ContractMeasures.stated bs)) (ContractMeasures.stated bs goal)
      (held.map (ContractMeasures.stated bs)) (made ++ ContractMeasures.suppliedNames st bs) = true) {v : SValuation}
    {entry now : Store} {hist : σ.History} (hw : st.WellFormed = true) (hch : v.choosesIn st)
    (hf : FactsHold σ st v entry now hist)
    (hc : ConstantsInStore σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist))
    (ht : ∀ x ∈ typed, ∀ n, st.node? x = some n → (∃ sv, n.kind = .val sv) →
      ∃ w, contentValue (evalAll σ v st) x = some w ∧ σ.typed w n.ty = true)
    (hmade : ∀ x ∈ made, ∃ w, contentValue (evalAll σ v st) x = some w)
    (ok : ∀ b ∈ bs, ContractMeasures.Realized st v (frameOf σ st (evalAll σ v st) entry now hist) b)
    (hps : ∀ p ∈ ps, Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) p)
    (hheld : ∀ s ∈ held, StatedOwed σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) s) :
    StatedOwed σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now hist) goal := by
  obtain ⟨same, supplied⟩ := ContractMeasures.realized_list hw ok
  refine (checked_owed same goal).1 (derivesValues_sound laws h hw hch hf hc ht ?_ ?_ ?_)
  · intro x hx
    exact (List.mem_append.1 hx).elim (hmade x) (supplied x)
  · intro p hp
    obtain ⟨body, mem, rfl⟩ := List.mem_map.1 hp
    exact (ContractMeasures.stated_holds same body).2 (hps body mem)
  · intro s hs
    obtain ⟨body, mem, rfl⟩ := List.mem_map.1 hs
    exact (checked_owed same body).2 (hheld body mem)

/-- The original map names an existing node for every typed input.
In particular a fresh private node cannot acquire an old typing claim. -/
private theorem mappedTyped_read {st t : State σ} {m : ReadMap} {us : List ReadUse}
    {x : String} (mem : x ∈ mappedTyped st t m us) :
    ∃ u ∈ us, u.mapped m = some x := by
  obtain ⟨u, used, found⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 mem)
  refine ⟨u, used, ?_⟩
  cases time : u.selection with
  | none =>
    rw [time] at found
    unfold ReadUse.mapped
    rw [time]
    exact (Option.filter_eq_some_iff.1 found).1
  | some b =>
    rw [time] at found
    dsimp only at found
    split at found
    · exact found
    · cases found

/-- A clause derived in a state, from premises and clauses that hold with their
reads defined, holds in each frame the state describes in which those do and
each read is available or a count. -/
theorem derivesAsking_sound (laws : StateLaws σ) {st : State σ} {hs ps : List Stated} {g : Stated}
    {asked : List ReadUse} (h : derivesAsking st hs ps g asked = true) {f : RelFrame σ.toRelSetting} {v : SValuation} (hm : ModelsUnder σ st f v)
    (hsrc : CountedSources σ st v f ((hs ++ ps ++ [g]).flatMap Stated.readUses)) (hfold : ConstantsInStore σ.toRelSetting f)
    (cover : PointValues.RequestCover (σ := σ) f ((hs ++ ps ++ [g]).flatMap Stated.readUses) asked)
    (hhs : AllOwed f hs) (hps : ∀ p ∈ ps, Holds σ.toRelSetting f p) : StatedOwed σ.toRelSetting f g := by
  unfold derivesAsking readable at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hw, hconst⟩, hshape⟩, h⟩ := h
  obtain ⟨c, hc, hder⟩ : ∃ c, prepareWith st hs ps g asked = some c ∧
      derivesValues c.state c.typed c.prems c.goal c.held c.made = true := by
    cases found : prepareWith st hs ps g asked with
    | none => rw [found] at h; cases h
    | some c => rw [found] at h; exact ⟨c, rfl, h⟩
  unfold prepareWith at hc
  dsimp only at hc
  generalize hus : (hs ++ ps ++ [g]).flatMap Stated.readUses = us at hc hconst hsrc cover
  generalize hr : st.valuesFor (us.map (·.root)) (entryVersion st) (some asked) (parts := true) = q at hc
  obtain ⟨t, raw⟩ := q
  let m : ReadMap := { raw with requests := some us }
  dsimp only at hc
  split at hc
  case h_2 => cases hc
  next hs' ps' g' hhs' hps' hg' =>
  have hev := entryVersion_ok laws st
  -- the stores, the places and the choices as an arrival's
  obtain ⟨entry, now, history, roots, bound⟩ := f
  have hbound : bound = [] := hm.2.1
  subst hbound
  let a : ArrivalAt σ := { store := now, entry, history, place := v.place, took := v.took }
  have hin : ∀ i ∈ m.inputs, st.has i.name = false := by
    have h1 := StateProof.Extend.valuesFor_inv laws (StateProof.Extend.wellFormed_iff.1 hw) (us.map (·.root)) (entryVersion st)
      (some asked) true
    rw [hr] at h1
    exact h1.new
  have hfresh : ∀ n ∈ st.nodes, (m.batch σ (overRoots a roots)).lookup n.name = none := fun n hn =>
    batch_fresh _ hin (has_of_mem hn)
  have hm' := models_supply _ hfresh hm
  have hsrc' := countedSources_supply _ hfresh (fun _ hu => hu) hsrc
  have hown : ∀ x h, (m.batch σ (overRoots a roots)).lookup x = some h →
      (v.supply (m.batch σ (overRoots a roots))).own x = h := fun _ _ hx => supply_own v hx
  generalize hvw : v.supply (m.batch σ (overRoots a roots)) = w at hm' hsrc' hown
  have hplace : w.place = a.place := by
    rw [← hvw]
    rfl
  have frame := frameOf_of_models (a := a) (rs := roots) hm' hplace hsrc'.1
  have present : ∀ x ∈ us.map (·.root), ∀ r ver, st.names.lookup x = some r → st.rootVer r = some ver →
      ∃ e, (overRoots a roots).lookup x = some e := by
    intro x hx r ver hxr _
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    refine root_present rfl (hsrc'.2 u hu).1 ?_
    have h1 := List.all_eq_true.1 hconst u hu
    rw [hxr] at h1
    simpa using h1
  obtain ⟨⟨G, hwt, hnew⟩, hnames, huses, hagree, htyped⟩ :=
    PointValues.values_of_requests (m := m) laws hw hev frame present hsrc' (fun _ => constantsKept_of_fold hfold) cover hr rfl hown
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
      have hav : u.available σ ⟨entry, now, history, roots, []⟩ := by
        rcases (hsrc'.2 u hu).1 with av | ⟨⟨_, _, _, _, _, _, sel, _⟩, _⟩
        · exact av
        · rw [hsel] at sel
          cases sel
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
        obtain ⟨W, ty, ⟨⟨n', hn', hnn, hnt, _⟩, hcn⟩, h2⟩ := htyped u hu b _ hsel hx hc.1 (.inl hc.2)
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
      obtain ⟨b, hsel⟩ := Option.isSome_iff_exists.1 hc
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
      · have hr := hs.2.2
        split at hr
        · rw [hr.2] at hcn
          exact ⟨_, Growing.contentValue_of hcn⟩
        · obtain ⟨_, _, _, _, ps, hW, _⟩ := hr
          rw [hW] at hcn
          exact ⟨_, Growing.contentValue_of hcn⟩
    · cases hx
  have hsub : ∀ s ∈ hs ++ ps ++ [g], s.readUses ⊆ us := by
    intro s hs u hu
    rw [← hus]
    exact List.mem_flatMap.2 ⟨s, hs, hu⟩
  have hform : ∀ s ∈ hs ++ ps ++ [g], StatedShaped s := fun s hs => statedShaped_of (List.all_eq_true.1 hshape s hs)
  have hgm : g ∈ hs ++ ps ++ [g] := List.mem_append_right _ (List.mem_singleton.2 rfl)
  generalize preparedEq : pointMeasures st t m us = result at hc
  obtain ⟨out, bs⟩ := result
  dsimp only at hc
  split at hc
  case isFalse => cases hc
  next later =>
  cases hc
  dsimp only at hder
  have prepared : ContractMeasures.Prepared t m (entryVersion st) us (out, bs) := by
    rw [← preparedEq]
    exact ContractMeasures.prepare_spec laws t m (entryVersion st) us
  have grow : Grow t out := prepared.1
  obtain ⟨choices, facts, kept⟩ := prepared.keeps (a := a) hwt later hch hfacts
  have bindings := ContractMeasures.point_bindings (m := m) laws hw hev frame present hsrc'
    (fun _ => constantsKept_of_fold hfold) cover hr rfl hown hm'.1 prepared later
  have typedOut : ∀ x ∈ mappedTyped st t m us, ∀ n, out.node? x = some n → (∃ sv, n.kind = .val sv) →
      ∃ W, contentValue (evalAll σ w out) x = some W ∧ σ.typed W n.ty = true := by
    intro x hx n hn kind
    obtain ⟨u, used, mapped⟩ := mappedTyped_read hx
    obtain ⟨_, _, _, content⟩ := (huses u used x mapped).1
    obtain ⟨node, mem, same⟩ := node_of_content content
    have has : t.has x = true := same ▸ has_of_mem mem
    rw [grow.node? later has] at hn
    obtain ⟨W, got, fits⟩ := htyped' x hx n hn kind
    exact ⟨W, kept x W got, fits⟩
  have allTyped : TypedNames out w (mappedTyped st t m us ++ observedRoots st) := by
    intro x hx
    exact (List.mem_append.1 hx).elim (typedOut x)
      (observedRoots_sound laws hm' hw later (fun n hn => grow.mem n (G.mem n hn)) x)
  have madeOut : ∀ x ∈ mappedMade m us, ∃ W, contentValue (evalAll σ w out) x = some W := by
    intro x hx
    obtain ⟨W, got⟩ := hmade x hx
    exact ⟨W, kept x W got⟩
  have finalMap : ∀ s body : Stated, s ∈ hs ++ ps ++ [g] → s.checkedValues σ m [] = some body →
      ReadMapAgrees σ m s (overRoots a roots) (frameOf σ out (evalAll σ w out) entry now history) := by
    intro s body mem checked
    have agree := hagree s body [] (hsub s mem) checked
    refine ⟨rfl, rfl, fun u hu => ContractMeasures.agreement_after hwt later grow (agree.2.2 u hu) ?_⟩
    exact fun y hy => (huses u (hsub s mem hu) y hy).1
  refine (means_stated laws (hform g hgm) hg' (finalMap g g' hgm hg')).2
    (checkedValues_sound laws hder later choices facts (constantsInStore_stores hfold rfl rfl)
      (typedOperands_sound later out.nodes (fun _ h => h) allTyped) madeOut bindings (fun p' hp' => ?_) fun s' hs1 => ?_)
  · obtain ⟨p, hp, hpp⟩ := mapM_mem hps' p' hp'
    have hpm : p ∈ hs ++ ps ++ [g] := List.mem_append_left _ (List.mem_append_right _ hp)
    exact (means_shaped laws (hform p hpm) hpp (finalMap p p' hpm hpp)).1 (hps p hp)
  · obtain ⟨s, hs, hss⟩ := mapM_mem hhs' s' hs1
    have hsm : s ∈ _ ++ ps ++ [g] := List.mem_append_left _ (List.mem_append_left _ hs)
    exact (means_stated laws (hform s hsm) hss (finalMap s s' hsm hss)).1 (hhs s hs)

theorem derivesStated_sound (laws : StateLaws σ) {st : State σ} {hs ps : List Stated} {g : Stated}
    (h : derivesStated st hs ps g = true) {f : RelFrame σ.toRelSetting} {v : SValuation} (hm : ModelsUnder σ st f v)
    (hsrc : CountedSources σ st v f ((hs ++ ps ++ [g]).flatMap Stated.readUses)) (hfold : ConstantsInStore σ.toRelSetting f)
    (hhs : AllOwed f hs) (hps : ∀ p ∈ ps, Holds σ.toRelSetting f p) : StatedOwed σ.toRelSetting f g := by
  exact derivesAsking_sound laws h hm hsrc hfold (PointValues.RequestCover.refl _ _) hhs hps

/-- An available read through a reference has that reference, valid, in the frame. -/
theorem available_selected {f : RelFrame σ.toRelSetting} {bs : List Binder} {x : String} {a : Bool} {w : Term}
    (h : (⟨bs, x, w, some a⟩ : ReadUse).available σ f) :
    ∃ (e : RootEntry σ.toRelSetting) (ty : σ.Ty), f.lookup x = some e ∧ σ.refValid f.history e.root = true ∧
      σ.referent e.ty = some ty ∧ ∀ w, e.held ≠ .owned w := by
  unfold ReadUse.available at h
  obtain ⟨e, ty, _, h1, h2, h3, _, h5, _⟩ := h
  refine ⟨e, ty, h1, h2, h3, fun w hw => ?_⟩
  rw [hw] at h5
  exact h5

/-- A referent selection through a valid reference is defined where no binder
has the reference's name. -/
theorem definedIn_selected {τ : RelSetting} {f : RelFrame τ} {x : String} {a : Bool} {e : RootEntry τ} {ty : τ.Ty}
    (free : List.lookup x f.bound = none) (h1 : f.lookup x = some e) (h2 : τ.refValid f.history e.root = true)
    (h3 : τ.referent e.ty = some ty) (h5 : ∀ w, e.held ≠ .owned w) :
    (Term.deref (if a then .entry (.name x) else .name x)).definedIn τ f = true := by
  have hn : ∀ b, readAt τ f b (.name x) = some (.held e.root e.held, e.ty, false) := by
    intro b
    simp only [readAt, free, h1]
  have place : ∀ s, ∃ c, relDerefAt s e.held = some c := by
    intro s
    cases hh : e.held with
    | owned w => exact absurd hh (h5 w)
    | ref p ks => exact ⟨_, rfl⟩
    | range b es ks => exact ⟨_, rfl⟩
  cases a with
  | false =>
    show (readAt τ f false (.deref (.name x))).isSome = true
    obtain ⟨c, hc⟩ := place (if false || false then f.entry else f.now)
    rw [rel_readAt_deref, hn, Option.bind_some, rel_stepDeref_valid h3 h2, hc]
    rfl
  | true =>
    show (readAt τ f false (.deref (.entry (.name x)))).isSome = true
    obtain ⟨c, hc⟩ := place (if false || true then f.entry else f.now)
    rw [rel_readAt_deref, rel_readAt_entry, hn, Option.map_some, Option.bind_some]
    show (stepDeref τ f false (.held e.root e.held, e.ty, true)).isSome = true
    rw [rel_stepDeref_valid h3 h2, hc]
    rfl

/-- The same under binders whose ends have values: binding them changes neither
the reference nor the history it is valid in. -/
theorem definedFrom_selected {τ : RelSetting} {c : RangeClause} {x : String} {a : Bool} {e : RootEntry τ} {ty : τ.Ty}
    (h3 : τ.referent e.ty = some ty) (h5 : ∀ w, e.held ≠ .owned w) :
    ∀ (bs : List Binder) (f : RelFrame τ), holdsFrom τ c f bs → (∀ b ∈ bs, b.var ≠ x) →
      List.lookup x f.bound = none → f.lookup x = some e → τ.refValid f.history e.root = true →
      definedFrom τ (.deref (if a then .entry (.name x) else .name x)) f bs
  | [], _, _, _, free, h1, h2 => definedIn_selected free h1 h2 h3 h5
  | b :: bs, f, ⟨lo, hi, hlo, hhi, each⟩, apart, free, h1, h2 =>
    ⟨lo, hi, hlo, hhi, fun z above below =>
      definedFrom_selected h3 h5 bs (f.bind b.var z) (each z above below)
        (fun b' h => apart b' (List.mem_cons_of_mem _ h))
        (by
          have ne : (x == b.var) = false := by simpa using (apart b List.mem_cons_self).symm
          show List.lookup x ((b.var, z) :: f.bound) = none
          rw [List.lookup_cons, ne]
          exact free) h1 h2⟩

theorem rangeReferent_shape {st : State σ} {t : Term} (h : rangeReferent st t = true) :
    ∃ (x : String) (a : Bool), t = .deref (if a then .entry (.name x) else .name x) := by
  unfold rangeReferent at h
  dsimp only at h
  split at h
  · exact ⟨_, false, rfl⟩
  · exact ⟨_, true, rfl⟩
  · cases h

/-! ## Clauses with what is known of reads through a reference parameter -/

section Paths

variable {f : RelFrame σ.toRelSetting} {st : State σ} {v : SValuation} {us : List ReadUse}

private theorem position_available (hw : st.WellFormed = true) (hm : ModelsUnder σ st f v)
    (src : CountedSources σ st v f us) {u : ReadUse} (source : positionSource st us u = true) :
    u.selection = none ∧ u.available σ f := by
  rw [positionSource, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true] at source
  obtain ⟨sel, original | added⟩ := source
  · obtain ⟨w, mem, h⟩ := List.any_eq_true.1 original
    obtain ⟨same, plain⟩ := Bool.and_eq_true_iff.1 h
    have available : w.available σ f := by
      rcases (src.2 w mem).1 with available | ⟨⟨_, _, _, _, _, _, counted, _⟩, _⟩
      · exact available
      · rw [Option.isNone_iff_eq_none.1 plain] at counted
        cases counted
    unfold ReadUse.available at available ⊢
    rw [Option.isNone_iff_eq_none.1 plain, beq_iff_eq.1 same] at available
    exact ⟨sel, by rw [sel]; exact available⟩
  · refine ⟨sel, ?_⟩
    obtain ⟨ver, hv, found⟩ := (Option.any_eq_true _ _).1 added
    obtain ⟨root, name, version⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨n, mem, prop⟩ := List.any_eq_true.1 found
    obtain ⟨plain, kind⟩ := Bool.and_eq_true_iff.1 prop
    have read : n.kind = .val (.read ver []) := by
      split at kind
      · rw [← beq_iff_eq.1 kind]
        assumption
      · cases kind
    obtain ⟨fact, inside, props⟩ := List.any_eq_true.1 plain
    simp only [Bool.and_eq_true, Fact.plain, List.isEmpty_iff] at props
    have active : v.holds fact.cond = true := by rw [props.1.2.1]; rfl
    have present := (hm.2.2.2.2.2.2 fact inside active).2.1 (beq_iff_eq.1 props.1.1)
      n.name (List.contains_iff_mem.1 props.2) (isVal_of_node (wf_parts hw).1 mem read)
    obtain ⟨h, held⟩ := Option.isSome_iff_exists.1 present
    have eq := fold_content v st.tyOf st.nodes (wf_parts hw).1 (wf_parts hw).2.1 n mem
    change contentIn (evalAll σ v st) n.name = evalNode σ v (evalAll σ v st) st.tyOf n at eq
    rw [held, evalNode, read] at eq
    have content := (Option.filter_eq_some_iff.1 eq.symm).1
    rw [nodeContent, read] at content
    change contentIn (evalAll σ v st) ver = some h at content
    obtain ⟨e, entry, named⟩ := hm.2.2.2.2.1 u.root root ver h name version content
    have lookup : ∃ e, f.lookup u.root = some e := by
      cases hx : f.lookup u.root with
      | some e => exact ⟨e, rfl⟩
      | none =>
        unfold RelFrame.lookup at hx
        have := List.find?_eq_none.1 hx e entry
        simp [named] at this
    obtain ⟨e', lookup⟩ := lookup
    unfold ReadUse.available
    simp only [sel]
    refine ⟨by simp [readHolds, readAt, hm.2.1, lookup], ?_⟩
    intro item hit noRef
    have typed := hm.2.2.2.1 item (List.mem_of_find?_eq_some hit)
    cases hh : item.held with
    | owned w => exact ⟨w, rfl⟩
    | _ => simp [typedHeld, hh, noRef] at typed

private theorem same_index {i j : Term}
    (eq : evalRel σ.toRelSetting f (.cmp .eq i j) = some true) :
    Frozen.posE (σ := σ) f i = Frozen.posE (σ := σ) f j := by
  unfold Frozen.posE evalInt
  rw [evalRel] at eq
  split at eq
  · rename_i x y first second
    have same : x = y := by simpa [Cmp.eval] using eq
    rw [first, second, same]
  · rename_i _ _ first second
    rw [first, second]
    rfl
  · cases eq

private theorem same_path (a b : Term) {r : Rel} (made : pathCondition a b = some r)
    (yes : evalRel σ.toRelSetting f r = some true) :
    a.observation (Frozen.posE (σ := σ) f) = b.observation (Frozen.posE (σ := σ) f) := by
  cases a <;> cases b <;> simp only [pathCondition, reduceCtorEq] at made
  case deref.deref => rfl
  case index.index t i u j =>
    obtain ⟨q, built, rfl⟩ := Option.map_eq_some_iff.1 made
    rw [evalRel] at yes
    split at yes
    · rename_i _ _ first second
      simp only [Option.some.injEq, Bool.and_eq_true] at yes
      rw [yes.1] at first
      rw [yes.2] at second
      simp only [Term.observation, same_path t u built first, same_index second]
    · cases yes
  all_goals
    split at made
    · rename_i eq
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      try obtain ⟨rfl, rfl⟩ := eq
      try subst_vars
      simp only [Term.observation, same_path _ _ made yes]
    · cases made
termination_by sizeOf a

private theorem one_witness (xs : List (ReadUse × Rel)) {r : Rel} (made : onePath xs = some r)
    (yes : evalRel σ.toRelSetting f r = some true) :
    ∃ w q, (w, q) ∈ xs ∧ evalRel σ.toRelSetting f q = some true := by
  induction xs generalizing r with
  | nil => cases made
  | cons x xs ih =>
    obtain ⟨w, q⟩ := x
    rw [onePath] at made
    cases tail : onePath xs with
    | none =>
      simp only [tail, Option.some.injEq] at made
      subst r
      exact ⟨w, q, List.mem_cons_self, yes⟩
    | some p =>
      simp only [tail, Option.some.injEq] at made
      subst r
      rw [evalRel] at yes
      split at yes
      · rename_i _ _ left right
        simp only [Option.some.injEq, Bool.or_eq_true] at yes
        rcases yes with h | h
        · exact ⟨w, q, List.mem_cons_self, left.trans (congrArg some h)⟩
        · obtain ⟨u, t, mem, true_⟩ := ih tail (right.trans (congrArg some h))
          exact ⟨u, t, List.mem_cons_of_mem _ mem, true_⟩
      · cases yes

private theorem choice_info {u w : ReadUse} {q : Rel} (mem : (w, q) ∈ pathChoices st u) :
    u.scope = [] ∧ u.selection = some false ∧ w.root = u.root ∧ w.selection = some false ∧
    w.scope = [] ∧ w.term.belowSlot = true ∧ u.term.belowSlot = true ∧ pathCondition u.term w.term = some q := by
  unfold pathChoices at mem
  split at mem
  · rename_i source
    obtain ⟨candidate, _, built⟩ := List.mem_filterMap.1 mem
    simp only [guard, Option.bind_eq_bind] at built
    split at built
    · rename_i check
      simp only [Option.pure_def, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at built
      obtain ⟨_, condition, rfl, rfl⟩ := built
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at source check
      exact ⟨source.1.1, source.1.2, check.1.1.1, check.1.1.2, check.1.2, check.2, source.2, condition⟩
    · cases built
  · cases mem

/-- Replacing a read never changes the root, store, or need for a slot. -/
private theorem request_shape {u w : ReadUse} (mem : w ∈ pathRequests st us u) :
    w.root = u.root ∧ w.selection = u.selection ∧
      ((∃ t, w.term = .measure (.deref t) "len") ↔ ∃ t, u.term = .measure (.deref t) "len") := by
  unfold pathRequests at mem
  dsimp only at mem
  split at mem
  · split at mem
    · obtain ⟨⟨a, q⟩, inside, rfl⟩ := List.mem_map.1 mem
      obtain ⟨_, sel, root, other, _, slot, slot', _⟩ := choice_info inside
      refine ⟨root, other.trans sel.symm, ?_, ?_⟩
      · rintro ⟨t, eq⟩
        rw [eq] at slot
        cases slot
      · rintro ⟨t, eq⟩
        rw [eq] at slot'
        cases slot'
    · rw [List.mem_singleton.1 mem]
      exact ⟨rfl, rfl, Iff.rfl⟩
  · rw [List.mem_singleton.1 mem]
    exact ⟨rfl, rfl, Iff.rfl⟩

private theorem request_witness (laws : StateLaws σ) (hw : st.WellFormed = true)
    (hm : ModelsUnder σ st f v) (src : CountedSources σ st v f us) (fold : ConstantsInStore σ.toRelSetting f)
    (u : ReadUse) :
    ∃ w ∈ pathRequests st us u, u = w ∨ (u.scope = [] ∧ w.scope = [] ∧
      u.term.observation (Frozen.posE (σ := σ) f) = w.term.observation (Frozen.posE (σ := σ) f)) := by
  unfold pathRequests
  dsimp only
  split
  · rename_i r made
    split
    · rename_i test
      obtain ⟨ready, proved⟩ := Bool.and_eq_true_iff.1 test
      have yes : evalRel σ.toRelSetting f r = some true := by
        refine derivesStated_sound laws proved hm ⟨src.1, ?_⟩ fold (fun _ h => nomatch h) (fun _ h => nomatch h)
        intro a ha
        have mem : a ∈ r.readUses [] := by simpa [Stated.readUses] using ha
        obtain ⟨sel, avail⟩ := position_available hw hm src (List.all_eq_true.1 ready a mem)
        exact ⟨.inl avail, fun _ h => by rw [sel] at h; cases h⟩
      obtain ⟨w, q, mem, holds⟩ := one_witness _ made yes
      obtain ⟨scope, _, _, _, other, _, _, condition⟩ := choice_info mem
      exact ⟨w, List.mem_map.2 ⟨(w, q), mem, rfl⟩, .inr ⟨scope, other, same_path _ _ condition holds⟩⟩
    · exact ⟨u, List.mem_cons_self, .inl rfl⟩
  · exact ⟨u, List.mem_cons_self, .inl rfl⟩

private theorem selection_cover (laws : StateLaws σ) (hw : st.WellFormed = true)
    (hm : ModelsUnder σ st f v) (src : CountedSources σ st v f us) (fold : ConstantsInStore σ.toRelSetting f) :
    PointValues.RequestCover (σ := σ) f us (us.flatMap (pathRequests st us)) := by
  have forward : ∀ x b u, u ∈ reqs us x b → ∀ w ∈ pathRequests st us u,
      w ∈ reqs (us.flatMap (pathRequests st us)) x b := by
    intro x b u hu w hw
    obtain ⟨mem, root, sel⟩ := mem_reqs.1 hu
    obtain ⟨h1, h2, _⟩ := request_shape hw
    exact mem_reqs.2 ⟨List.mem_flatMap.2 ⟨u, mem, hw⟩, h1.trans root, h2.trans sel⟩
  constructor
  · intro x b
    constructor
    · intro empty
      apply List.eq_nil_iff_forall_not_mem.2
      intro w h
      obtain ⟨mem, root, sel⟩ := mem_reqs.1 h
      obtain ⟨u, hu, hw⟩ := List.mem_flatMap.1 mem
      obtain ⟨r, a, _⟩ := request_shape hw
      have h := mem_reqs.2 ⟨hu, r.symm.trans root, a.symm.trans sel⟩
      rw [empty] at h
      cases h
    · intro empty
      apply List.eq_nil_iff_forall_not_mem.2
      intro u hu
      obtain ⟨w, mem, _⟩ := request_witness laws hw hm src fold u
      have h := forward x b u hu w mem
      rw [empty] at h
      cases h
  · intro x b all u hu
    obtain ⟨w, mem, _⟩ := request_witness laws hw hm src fold u
    exact (request_shape mem).2.2.mp (all w (forward x b u hu w mem))
  · intro x b all w hw
    obtain ⟨mem, root, sel⟩ := mem_reqs.1 hw
    obtain ⟨u, hu, made⟩ := List.mem_flatMap.1 mem
    obtain ⟨r, a, len⟩ := request_shape made
    exact len.mpr (all u (mem_reqs.2 ⟨hu, r.symm.trans root, a.symm.trans sel⟩))
  · intro x u hu
    obtain ⟨w, mem, same⟩ := request_witness laws hw hm src fold u
    exact ⟨w, forward x false u hu w mem, same⟩

end Paths

private theorem derivesSelected_sound (laws : StateLaws σ) {st : State σ} {hs ps : List Stated} {g : Stated}
    (h : derivesSelected st hs ps g = true) {f : RelFrame σ.toRelSetting} {v : SValuation}
    (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f ((hs ++ ps ++ [g]).flatMap Stated.readUses))
    (hfold : ConstantsInStore σ.toRelSetting f) (hhs : AllOwed f hs)
    (hps : ∀ p ∈ ps, Holds σ.toRelSetting f p) : StatedOwed σ.toRelSetting f g := by
  unfold derivesSelected at h
  dsimp only at h
  obtain ⟨ready, derived⟩ := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2
  have cover := selection_cover laws (Bool.and_eq_true_iff.1 ready).2 hm hsrc hfold
  exact derivesAsking_sound laws derived hm hsrc hfold cover hhs hps

/-- `derivesStated_sound` where each read of the clauses beside the premises is
sourced and keeps to what the premises and the clause read (`UseKept`). -/
theorem derivesFrom_sound (laws : StateLaws σ) {st : State σ} {us : List ReadUse} {ps hs : List Stated}
    {g : Stated} (h : derivesFrom st us ps hs g = true) {f : RelFrame σ.toRelSetting} {v : SValuation}
    (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us) (hfold : ConstantsInStore σ.toRelSetting f)
    (hpu : ∀ u ∈ ps.flatMap Stated.readUses, u ∈ us) (hgu : ∀ u ∈ g.readUses, CountedSources σ st v f [u])
    (hps : ∀ p ∈ ps, Holds σ.toRelSetting f p) (hhs : AllKnown (Backed f us) f hs) : StatedOwed σ.toRelSetting f g := by
  unfold derivesFrom at h
  rw [Bool.and_eq_true] at h
  suffices all : CountedSources σ st v f ((hs ++ ps ++ [g]).flatMap Stated.readUses) by
    rcases Bool.or_eq_true_iff.1 h.2 with direct | selected
    · exact derivesStated_sound laws direct hm all hfold (fun s hs => (hhs s hs).1) hps
    · exact derivesSelected_sound laws selected hm all hfold (fun s hs => (hhs s hs).1) hps
  refine ⟨hsrc.1, fun u hu => ?_⟩
  obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hu
  rcases List.mem_append.1 hs with hs | hs
  · rcases List.mem_append.1 hs with hs | hs
    · exact (sourced_counted laws hm hsrc (List.all_eq_true.1 h.1 u (List.mem_flatMap.2 ⟨s, hs, hu⟩))
        ((hhs s hs).2 u hu)).2 u (List.mem_singleton.2 rfl)
    · exact hsrc.2 u (hpu u (List.mem_flatMap.2 ⟨s, hs, hu⟩))
  · rw [List.mem_singleton.1 hs] at hu
    exact (hgu u hu).2 u (List.mem_singleton.2 rfl)

theorem asks_sound (laws : StateLaws σ) {st : State σ} {us : List ReadUse} {ps : List Stated}
    {f : RelFrame σ.toRelSetting} {v : SValuation} (hm : ModelsUnder σ st f v) (hsrc : CountedSources σ st v f us)
    (hfold : ConstantsInStore σ.toRelSetting f) (hpu : ∀ u ∈ ps.flatMap Stated.readUses, u ∈ us)
    (hps : ∀ p ∈ ps, Holds σ.toRelSetting f p) : AskSound (Backed f us) f (asks st us ps) := by
  intro hs s hhs hk h
  unfold asks at h
  rw [Bool.and_eq_true] at h
  exact derivesFrom_sound laws h.2 hm hsrc hfold hpu
    (fun u hu => sourced_counted laws hm hsrc (List.all_eq_true.1 h.1 u hu) (hk u hu)) hps hhs

theorem derivesHeld_sound (laws : StateLaws σ) {st : State σ} {ps : List Stated} {g : Stated}
    (h : derivesHeld st ps g = true) {f : RelFrame σ.toRelSetting} {v : SValuation} (hm : ModelsUnder σ st f v)
    (hsrc : CountedSources σ st v f ((ps ++ [g]).flatMap Stated.readUses)) (hfold : ConstantsInStore σ.toRelSetting f)
    (hps : ∀ p ∈ ps, Holds σ.toRelSetting f p) : StatedOwed σ.toRelSetting f g := by
  unfold derivesHeld at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact derivesStated_sound laws h hm hsrc hfold (fun _ h => by cases h) hps
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact derivesSelected_sound laws h hm hsrc hfold (fun _ h => nomatch h) hps
  · dsimp only at h
    rw [Bool.and_eq_true] at h
    have hpu : ∀ u ∈ ps.flatMap Stated.readUses, u ∈ (ps ++ [g]).flatMap Stated.readUses := by
      intro u hu
      rw [List.flatMap_append]
      exact List.mem_append_left _ hu
    have hask := asks_sound laws hm hsrc hfold hpu hps
    refine derivesFrom_sound laws h.2 hm hsrc hfold hpu (fun u hu => ⟨hsrc.1, fun u' hu' => ?_⟩) hps
      (heldIn_known laws hm hsrc (fun hs hh ks s hk => hask _ s (hh.append hk)) _ []
        (fun s hs u hu => sources_kept hsrc u (List.mem_flatMap.2 ⟨s, hs, hu⟩)) fun _ h => by cases h)
    rw [List.mem_singleton.1 hu']
    exact hsrc.2 u (List.mem_flatMap.2 ⟨g, List.mem_append_right _ (List.mem_singleton.2 rfl), hu⟩)

/-! ## Range clauses where their reads are defined -/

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

/-- What a range clause whose reads have sources reads is kept. -/
theorem clause_kept {st : State σ} {c : RangeClause} {f : RelFrame σ.toRelSetting} {v : SValuation} {us : List ReadUse}
    (hsrc : CountedSources σ st v f us) (sub : ∀ u ∈ (Stated.range c).readUses, u ∈ us) :
    ScopeKept (Backed f us) c.binders c.guards ∧ ∀ r ∈ c.concl, RelKept (Backed f us) r :=
  StatedKept.scope fun u hu => sources_kept hsrc u (sub u hu)

/-- A range clause each of whose conclusions is derived where its reads are defined
holds. -/
theorem derivesWhereRead_sound (laws : StateLaws σ) {st : State σ} {ps : List Stated} {c : RangeClause}
    (h : derivesWhereRead st ps c = true) {f : RelFrame σ.toRelSetting} {v : SValuation} (hm : ModelsUnder σ st f v)
    (hsrc : CountedSources σ st v f ((ps ++ [Stated.range c]).flatMap Stated.readUses)) (hfold : ConstantsInStore σ.toRelSetting f)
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
  obtain ⟨⟨binders, guards⟩, concl⟩ := clause_kept (c := c) hsrc fun u hu => by
    rw [← hus]
    exact List.mem_flatMap.2 ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), hu⟩
  refine (holdsFrom_each c.binders f).2 (eachTuple_forall c.concl hne fun r hr => ?_)
  have h1 := List.all_eq_true.1 h.2 r hr
  rw [Bool.and_eq_true] at h1
  let ts := distinctTerms (c.guards.flatMap Rel.reads ++ r.reads)
  let gs := c.guards ++ ts.flatMap definedGuards
  let rs := distinctTerms ((c.guards.flatMap (Rel.readUses c.binders) ++ r.readUses c.binders).map (·.term))
  have kts : ∀ t ∈ ts, ∀ x ∈ definedGuards t, RelKept (Backed f us) x := by
    intro t ht x hx
    have part : readsPart t = true := by
      cases t <;> first | rfl | cases hx
    have mine : ∃ q, RelKept (Backed f us) q ∧ t ∈ q.reads := by
      rcases List.mem_append.1 (distinctTerms_mem ht) with ht | ht
      · obtain ⟨q, hq, ht⟩ := List.mem_flatMap.1 ht
        exact ⟨q, guards q hq, ht⟩
      · exact ⟨r, concl r hr, ht⟩
    obtain ⟨q, hq, ht⟩ := mine
    exact definedGuards_kept (hq.parts part ht) x hx
  have kgs : ∀ x ∈ gs, RelKept (Backed f us) x := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact guards x hx
    · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
      exact kts t ht x hx
  have krs : ∀ t ∈ rs, TermKept (Backed f us) t := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (distinctTerms_mem ht)
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨q, hq, hu⟩ := List.mem_flatMap.1 hu
      exact ((guards q hq).terms u hu).uses
    · exact ((concl r hr).terms u hu).uses
  have whole : StatedKept (Backed f us) (.range (whereRead st us (asks st us ps) c r)) := by
    refine rangeRels_kept (bs := c.binders) (gs := gs ++ rs.flatMap (heldFacts st us (asks st us ps) c.binders gs))
      (rs := [r])
      ⟨binders, fun x hx => ?_⟩ fun x hx => ?_
    · rcases List.mem_append.1 hx with hx | hx
      · exact kgs x hx
      · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
        exact heldFacts_kept (krs t ht) x hx
    · rw [List.mem_singleton.1 hx]
      exact concl r hr
  have owed : ReadMapProof.Owed σ.toRelSetting f (whereRead st us (asks st us ps) c r) := by
    refine derivesHeld_sound laws h1.2 hm ⟨hsrc.1, fun u hu => ?_⟩ hfold hps
    rw [List.flatMap_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hsrc.2 u (hpu u hu)
    · rw [List.flatMap_singleton] at hu
      exact (sourced_counted laws hm hsrc (List.all_eq_true.1 h1.1 u hu) (whole u hu)).2 u (List.mem_singleton.2 rfl)
  have ends : eachTuple σ.toRelSetting (fun _ => True) f c.binders := eachTuple_mono (fun _ _ => trivial) _ _ owed
  have facts := heldFacts_each laws hm hsrc hask (gs := gs) ⟨binders, kgs⟩ ends rs krs
  refine eachTuple_mono (fun g hg hdef hguards => ?_) _ _ (eachTuple_and _ _ facts owed)
  have hgs : ∀ x ∈ gs, evalRel σ.toRelSetting g x = some true := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact hguards x hx
    · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
      exact definedGuards_true laws (hdef t (distinctTerms_mem ht)) x hx
  exact hg.2 r (List.mem_singleton.2 rfl) fun x hx => (List.mem_append.1 hx).elim (hgs x) (hg.1 hgs x)

theorem derivesHolds_sound (laws : StateLaws σ) {st : State σ} {ps : List Stated} {g : Stated}
    (h : derivesHolds st ps g = true) {f : RelFrame σ.toRelSetting} {v : SValuation} (hm : ModelsUnder σ st f v)
    (hsrc : CountedSources σ st v f ((ps ++ [g]).flatMap Stated.readUses)) (hfold : ConstantsInStore σ.toRelSetting f)
    (hps : ∀ p ∈ ps, Holds σ.toRelSetting f p) : Holds σ.toRelSetting f g := by
  cases g with
  | rel r => exact (derivesHeld_sound laws h hm hsrc hfold hps).holds
  | range c =>
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact (derivesHeld_sound laws h hm hsrc hfold hps).holds
    · exact derivesWhereRead_sound laws h hm hsrc hfold hps

/-- **The one derivation of an obligation in a state is sound**, a count the
frame retains read without the elements it counts. -/
theorem derives_counted_sound (laws : StateLaws σ) : DerivesCountedSound σ derives := by
  intro st o f v h hm hsrc hfold
  have sources : ∀ {us : List ReadUse}, (∀ u ∈ us, u ∈ o.readUses) → CountedSources σ st v f us :=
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
    · obtain ⟨x, a, rfl⟩ := rangeReferent_shape h1
      have use : (⟨[], x, .deref (if a then .entry (.name x) else .name x), some a⟩ : ReadUse) ∈
          Obligation.readUses (.defined p i (.deref (if a then .entry (.name x) else .name x))) := by
        cases a <;> exact List.mem_singleton.2 rfl
      rcases (hsrc.2 _ use).1 with av | ⟨⟨_, _, _, _, _, _, _, direct, _⟩, _⟩
      · obtain ⟨e, ty, h1, h2, h3, h5⟩ := available_selected av
        exact definedIn_selected (by rw [hm.2.1]; rfl) h1 h2 h3 h5
      · have none_ : (none : Option (String × Bool)) = some _ := direct
        cases none_
    · refine defined_of_paired
        (derivesStated_sound laws h1 hm (sources fun u hu => ?_) hfold (fun _ h => by cases h) fun _ h => by cases h).holds
      obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hu
      rw [List.mem_singleton.1 hs] at hu
      exact (List.mem_append.1 (show u ∈ t.readUses [] ++ t.readUses [] from hu)).elim id id
    · have hs := sources (us := t.readUses []) fun u hu => hu
      have kept : TermKept (Backed f (t.readUses [])) t := termKept_of (sources_kept hs)
      obtain ⟨x, hx⟩ := heldValue_val laws hm hs
        (asks_sound laws hm hs hfold (fun u hu => by cases hu) fun p hp => by cases hp) (bs := []) (gs := [])
        ⟨(fun _ h => by cases h), fun _ h => by cases h⟩ trivial kept h1 fun _ hx => by cases hx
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
    rcases Bool.or_eq_true_iff.1 (show (derivesHeld st [] (definedQuestion st bs t) || _) = true from h) with h0 | h
    · unfold definedQuestion at h0
      split at h0
      next chosen =>
        obtain ⟨apart, ref⟩ := Bool.and_eq_true_iff.1 chosen
        have held := (derivesHeld_sound laws h0 hm (sources fun u hu => by
          obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hu
          rw [List.mem_singleton.1 hs] at hu
          refine List.mem_append_left _ ?_
          simpa [Stated.readUses] using hu) hfold fun _ h => by cases h).holds
        obtain ⟨x, a, rfl⟩ := rangeReferent_shape ref
        have use : (⟨bs, x, .deref (if a then .entry (.name x) else .name x), some a⟩ : ReadUse) ∈
            Obligation.readUses (.scopedDefined p i bs (.deref (if a then .entry (.name x) else .name x))) := by
          cases a <;> exact List.mem_append_right _ (List.mem_singleton.2 rfl)
        have names : ∀ b ∈ bs, b.var ≠ x := by
          cases a <;> simpa [Term.throughParameter?] using apart
        rcases (hsrc.2 _ use).1 with av | ⟨⟨_, _, _, _, _, _, _, direct, _⟩, _⟩
        · obtain ⟨e, ty, h1, h2, h3, h5⟩ := available_selected av
          exact definedFrom_selected h3 h5 bs f held names (by rw [hm.2.1]; rfl) h1 h2
        · have none_ : (none : Option (String × Bool)) = some _ := direct
          cases none_
      next =>
        have h1 := derivesHeld_sound laws h0 hm (sources fun u hu => ?_) hfold fun _ h => by cases h
        · refine definedFrom_of bs f (eachTuple_mono (fun g hg => ?_) bs f h1)
          exact defined_of_paired (hg _ (List.mem_singleton.2 rfl) fun _ h => by cases h)
        · obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 hu
          rw [List.mem_singleton.1 hs] at hu
          exact uses u hu
    · have hs := sources uses
      have hask := asks_sound laws hm hs hfold (ps := []) (fun u hu => by cases hu) fun p hp => by cases hp
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨scope, concl⟩ := clause_kept hs fun _ h => h
      have value := termKept_of (t := t) (bs := bs) fun u hu =>
        concl (.paired t t) (List.mem_singleton.2 rfl) bs u (List.mem_append_left _ hu)
      refine definedFrom_of bs f (eachTuple_mono (fun g hg => ?_) bs f
        (heldValue_val laws hm hs hask (gs := []) scope (rangesValued_each hask bs [] scope.binders trivial h1)
          value h2))
      obtain ⟨x, hx⟩ := hg fun _ h => by cases h
      exact defined_of_val hx

theorem derives_sound (laws : StateLaws σ) : DerivesSound σ derives := (derives_counted_sound laws).sound

end Kernel.ObligationProblem

namespace Kernel

/-- What the one derivation derives of an obligation in a state holds in every
frame the state describes at which `DerivesSound` asks it, in every setting
that meets `StateLaws`. -/
def StateDerivationSound : Prop :=
  ∀ σ : StateSetting, StateLaws σ → DerivesSound σ ObligationProblem.derives

theorem stateDerivationSound : StateDerivationSound := fun _ laws => ObligationProblem.derives_sound laws

/-- The same at an exit, where a contract may read the length of a range
argument whose elements the stores no longer hold: no element is asked for, of
the obligation's own reads or of the questions the derivation adds to them. -/
def ExitDerivationSound : Prop :=
  ∀ σ : StateSetting, StateLaws σ → DerivesCountedSound σ ObligationProblem.derives

theorem exitDerivationSound : ExitDerivationSound := fun _ laws => ObligationProblem.derives_counted_sound laws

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
