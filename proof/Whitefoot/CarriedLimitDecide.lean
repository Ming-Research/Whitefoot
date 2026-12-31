module

public import Whitefoot.CarriedLimitLink

/-!
# The decision of the limit on carried invariants

`pairC` finds a declared invariant over its allowance exactly when the rule
does (`pair_spec`), so `carryLimitC` accepts exactly the types within the
limit and otherwise reports the item the rule names (`decide_spec`).
-/

@[expose] public section


namespace Kernel

namespace CarryLimit

open Carry

theorem bind_val {α β : Type} (x : Counted α) (f : α → Counted β) :
    (x >>= f).val = (f x.val).val := rfl

theorem pure_val {α : Type} (a : α) : (pure a : Counted α).val = a := rfl

theorem restrictC_val {Ty : Type} (g : CarryGraph Ty) (keep : List (Nat × Nat)) :
    (restrictC g keep).val = restrict g fun v r => keep.contains (v, r) := rfl

theorem liftC_val {Ty : Type} (hs : List (Hit Ty)) : (liftC hs).val = hs.map Hit.lifted := by
  unfold liftC
  rw [flatMapC_val]
  show hs.flatMap (fun h => [h.lifted]) = _
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [List.flatMap_cons, ih]
    rfl

theorem levels_nil {Ty : Type} {g : CarryGraph Ty} : ∀ n, levels g n [] = []
  | 0 => rfl
  | n + 1 => by
    rw [levels_succ]
    exact levels_nil n

theorem nodup_map_on {α β : Type} {f : α → β} {l : List α} (hn : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  show List.Pairwise (· ≠ ·) _
  rw [List.pairwise_map]
  exact pairwise_imp_mem (fun a ha b hb hne he => hne (h a ha b hb he)) hn

variable {base : RelSetting} {inp : CarryInputs base} {T : base.Ty} {g : CarryGraph base.Ty}

theorem mem_pairsOf {v : Nat} {d : GDecl} :
    (v, d) ∈ pairsOf g ↔ v ≠ 0 ∧ ∃ n, g.nodes[v]? = some n ∧ d ∈ n.decls := by
  unfold pairsOf
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hd⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hl
    rw [mapFrom_get, Array.getElem?_toList, Nat.zero_add] at hk
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hk
    by_cases h0 : k = 0
    · subst h0
      exact absurd hd List.not_mem_nil
    · have : (k == 0) = false := by simp [h0]
      rw [this] at hd
      obtain ⟨e, he, heq⟩ := List.mem_map.1 hd
      cases heq
      exact ⟨h0, n, hn, he⟩
  · rintro ⟨h0, n, hn, hd⟩
    refine ⟨n.decls.map fun d => (v, d), ?_, List.mem_map.2 ⟨d, hd, rfl⟩⟩
    refine List.mem_iff_getElem?.2 ⟨v, ?_⟩
    rw [mapFrom_get, Array.getElem?_toList, Nat.zero_add, hn]
    have : (v == 0) = false := by simp [h0]
    show some (if (v == 0) = true then _ else _) = _
    rw [this] <;> rfl

/-- The root's invariants of one declaration. -/
def ofPair (g : CarryGraph base.Ty) (v r : Nat) : List (Hit base.Ty) :=
  (rootHits g).filter fun h => h.node == v && h.rank == r

theorem paths_eq (hsame : ∀ a b, base.sameTy a b = true ↔ a = b) (R : Represents base inp T g)
    (hle : g.size ≤ inp.instances.length) {v : Nat} {n : GNode base.Ty}
    (hn : g.nodes[v]? = some n) (h0 : v ≠ 0) (r : Nat) :
    (ofPair g v r).map Hit.lifted = carriedPaths base inp T n.ty r := by
  unfold carriedPaths ofPair
  rw [← root_carried hsame R hle, List.filter_map]
  congr 1
  refine filter_congr_mem ?_
  intro h hh
  obtain ⟨m, hm, ho, -, hz, -⟩ := hit_facts R.sound R.pos hh
  have he : (h.node == v) = (!h.rpath.reverse.isEmpty && base.sameTy h.owner n.ty) := by
    by_cases hv : h.node = v
    · have h1 : h.rpath ≠ [] := fun h => h0 (hv ▸ hz.1 h)
      have h2 : base.sameTy h.owner n.ty = true := by
        rw [hv, hn] at hm
        cases hm
        exact (hsame _ _).2 ho
      simp [hv, h1, h2]
    · have h2 : base.sameTy h.owner n.ty = false := by
        cases hs : base.sameTy h.owner n.ty with
        | false => rfl
        | true => exact absurd (ty_inj R hm hn (ho.symm.trans ((hsame _ _).1 hs))) hv
      simp [hv, h2]
  show _ = (!h.rpath.reverse.isEmpty && (base.sameTy h.owner n.ty && h.rank == r))
  rw [he, Bool.and_assoc]

theorem over_iff (hsame : ∀ a b, base.sameTy a b = true ↔ a = b) (R : Represents base inp T g)
    (hle : g.size ≤ inp.instances.length) {v : Nat} {n : GNode base.Ty}
    (hn : g.nodes[v]? = some n) (h0 : v ≠ 0) (d : GDecl) (r : Nat) :
    OverCarryLimit base inp T n.ty r ↔
      carryFactor * (waysC g v d).val < (ofPair g v r).length := by
  have hw := ways_spec R hn d
  have hl : (carriedPaths base inp T n.ty r).length = (ofPair g v r).length := by
    rw [← paths_eq hsame R hle hn h0 r, List.length_map]
  constructor
  · rintro ⟨m, hm, hlt⟩
    rw [ways_unique hm hw, hl] at hlt
    exact hlt
  · intro h
    exact ⟨_, hw, by rw [hl]; exact h⟩

theorem contains_one (v r a b : Nat) : [(v, r)].contains (a, b) = (a == v && b == r) := by
  rw [Bool.eq_iff_iff]
  simp [Prod.ext_iff]

theorem rootHits_nodup (hsame : ∀ a b, base.sameTy a b = true ↔ a = b)
    (hcl : Closed base inp) (hT : T ∈ inp.instances) (R : Represents base inp T g)
    (hle : g.size ≤ inp.instances.length) : ((rootHits g).map Hit.lifted).Nodup := by
  rw [root_carried hsame R hle]
  exact (carriedEnumerates base inp T hcl hT).2

/-- The decision for one declared invariant. -/
theorem pair_spec (R : Represents base inp T g) (hnd : (rootHits g).Nodup) (v : Nat) (d : GDecl) :
    ((pairC g v d).val = [] ∧
        ¬ carryFactor * (waysC g v d).val < (ofPair g v d.rank).length) ∨
      ∃ hs, (pairC g v d).val =
          [{ node := v, rank := d.rank, ways := (waysC g v d).val, hits := hs }] ∧
        carryFactor * (waysC g v d).val < (ofPair g v d.rank).length ∧
        OverSpec (carryFactor * (waysC g v d).val) (ofPair g v d.rank) (some hs) := by
  have hroot : rootHits (restrict g fun a b => [(v, d.rank)].contains (a, b)) =
      ofPair g v d.rank := by
    rw [rootHits_restrict]
    refine filter_congr_mem ?_
    intro h _
    exact contains_one v d.rank h.node h.rank
  have h := root_over (restrict_sound R.sound fun a b => [(v, d.rank)].contains (a, b))
    (by rw [restrict_size]; exact R.pos)
    (by rw [hroot]; exact List.Pairwise.sublist List.filter_sublist hnd)
    (carryFactor * (waysC g v d).val)
  rw [hroot] at h
  have hval : ∀ r, (overC (restrict g fun a b => [(v, d.rank)].contains (a, b))
      (carryFactor * (waysC g v d).val)
      (restrict g fun a b => [(v, d.rank)].contains (a, b)).size []
      (startC (restrict g fun a b => [(v, d.rank)].contains (a, b))).val).val = r →
      (pairC g v d).val = match r with
        | none => []
        | some hs => [{ node := v, rank := d.rank, ways := (waysC g v d).val, hits := hs }] := by
    intro r hr
    unfold pairC
    simp only [bind_val, pure_val, restrictC_val]
    rw [hr]
    cases r <;> rfl
  rw [hval _ rfl]
  have hiff := h.iff
  generalize (overC _ _ _ _ _).val = r at h hiff ⊢
  cases r with
  | none =>
    refine Or.inl ⟨rfl, ?_⟩
    have := hiff.1 rfl
    omega
  | some hs =>
    refine Or.inr ⟨hs, rfl, ?_, h⟩
    rcases Nat.lt_or_ge (carryFactor * (waysC g v d).val) (ofPair g v d.rank).length with hl | hl
    · exact hl
    · exact absurd (hiff.2 hl) (by simp)

/-- The declared invariants over their allowance. -/
def overs (g : CarryGraph base.Ty) : List (Excess base.Ty) :=
  (flatMapC .pathCells (fun q => pairC g q.1 q.2) (pairsOf g)).val

theorem mem_overs (R : Represents base inp T g) (hnd : (rootHits g).Nodup)
    {x : Excess base.Ty} (hx : x ∈ overs g) :
    ∃ d, (x.node, d) ∈ pairsOf g ∧ x.rank = d.rank ∧ x.ways = (waysC g x.node d).val ∧
      carryFactor * x.ways < (ofPair g x.node x.rank).length ∧
      OverSpec (carryFactor * x.ways) (ofPair g x.node x.rank) (some x.hits) := by
  unfold overs at hx
  rw [flatMapC_val] at hx
  obtain ⟨⟨v, d⟩, hq, hx⟩ := List.mem_flatMap.1 hx
  dsimp only at hx
  rcases pair_spec R hnd v d with ⟨h, -⟩ | ⟨hs, h, h1, h2⟩
  · rw [h] at hx
    exact absurd hx List.not_mem_nil
  · rw [h] at hx
    rw [List.mem_singleton.1 hx]
    exact ⟨d, hq, rfl, rfl, h1, h2⟩

theorem overs_mem (R : Represents base inp T g) (hnd : (rootHits g).Nodup) {v : Nat} {d : GDecl}
    (hq : (v, d) ∈ pairsOf g)
    (h : carryFactor * (waysC g v d).val < (ofPair g v d.rank).length) :
    ∃ x ∈ overs g, x.node = v ∧ x.rank = d.rank := by
  rcases pair_spec R hnd v d with ⟨-, h'⟩ | ⟨hs, hv, -⟩
  · exact absurd h h'
  · refine ⟨{ node := v, rank := d.rank, ways := (waysC g v d).val, hits := hs }, ?_, rfl, rfl⟩
    unfold overs
    rw [flatMapC_val]
    refine List.mem_flatMap.2 ⟨(v, d), hq, ?_⟩
    show _ ∈ (pairC g v d).val
    rw [hv]
    exact List.mem_singleton.2 rfl

/-- Whether an item's invariant is one of those over their allowance. -/
def keepOf (xs : List (Excess base.Ty)) (v r : Nat) : Bool :=
  (xs.map fun x => (x.node, x.rank)).contains (v, r)

theorem keep_iff {xs : List (Excess base.Ty)} {v r : Nat} :
    keepOf xs v r = true ↔ ∃ x ∈ xs, x.node = v ∧ x.rank = r := by
  unfold keepOf
  rw [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx, congrArg Prod.fst he, congrArg Prod.snd he⟩
  · rintro ⟨x, hx, rfl, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem keep_over (hsame : ∀ a b, base.sameTy a b = true ↔ a = b) (R : Represents base inp T g)
    (hle : g.size ≤ inp.instances.length) (hnd : (rootHits g).Nodup) {h : Hit base.Ty}
    (hh : h ∈ rootHits g) :
    keepOf (overs g) h.node h.rank = true ↔
      h.rpath ≠ [] ∧ OverCarryLimit base inp T h.owner h.rank := by
  obtain ⟨n, hn, ho, ⟨d, hd, hr⟩, hz, -⟩ := hit_facts R.sound R.pos hh
  rw [keep_iff, ho]
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    obtain ⟨e, hq, he, hw, hlt, -⟩ := mem_overs R hnd hx
    rw [h1] at hq hw hlt
    have h0 := (mem_pairsOf.1 hq).1
    refine ⟨fun h => h0 (hz.1 h), (over_iff hsame R hle hn h0 e h.rank).2 ?_⟩
    rw [← hw, ← h2]
    exact hlt
  · rintro ⟨h1, h2⟩
    have h0 : h.node ≠ 0 := fun h => h1 (hz.2 h)
    obtain ⟨x, hx, hxn, hxr⟩ := overs_mem R hnd (mem_pairsOf.2 ⟨h0, n, hn, hd⟩)
      (by rw [hr]; exact (over_iff hsame R hle hn h0 d h.rank).1 h2)
    exact ⟨x, hx, hxn, hxr.trans hr⟩

theorem first_spec (R : Represents base inp T g) (xs : List (Excess base.Ty)) :
    (firstC g xs).val = (rootHits g).find? fun h => keepOf xs h.node h.rank := by
  have hs := restrict_sound R.sound (keepOf xs)
  have h0 : 0 < (restrict g (keepOf xs)).size := by rw [restrict_size]; exact R.pos
  have hval : ∀ ps, (startC (restrict g (keepOf xs))).val = ps → (firstC g xs).val =
      (match ps with
      | [] => (pure none : Counted (Option (Hit base.Ty)))
      | p :: _ => completeC (restrict g (keepOf xs)) p.1 p.2).val := by
    intro ps hps
    have hps' : (startC (restrict g fun v r =>
      (xs.map fun x => (x.node, x.rank)).contains (v, r))).val = ps := hps
    unfold firstC
    simp only [bind_val, restrictC_val]
    rw [hps']
    cases ps <;> rfl
  rw [← List.head?_filter, ← rootHits_restrict]
  rcases start_spec hs h0 with ⟨h, -⟩ | ⟨m, h, hn⟩
  · rw [hval _ h, ← start_levels hs h0, h, levels_nil]
    rfl
  · rw [hval _ h]
    exact root_compl hs h0 h hn

theorem report_spec {xs : List (Excess base.Ty)} {h : Hit base.Ty}
    (hk : keepOf xs h.node h.rank = true) :
    ∃ x ∈ xs, x.node = h.node ∧ x.rank = h.rank ∧ (reportC xs h).val =
      some { item := h.lifted, ways := x.ways, paths := x.hits.map Hit.lifted } := by
  unfold reportC
  simp only [bind_val]
  cases hf : xs.find? fun x : Excess base.Ty => x.node == h.node && x.rank == h.rank with
  | none =>
    obtain ⟨x, hx, h1, h2⟩ := keep_iff.1 hk
    have := List.find?_eq_none.1 hf x hx
    simp [h1, h2] at this
  | some x =>
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    refine ⟨x, List.mem_of_find?_eq_some hf, hp.1, hp.2, ?_⟩
    show some ({ item := h.lifted, ways := x.ways, paths := (liftC x.hits).val } :
      Refusal base.Ty) = _
    rw [liftC_val]

/-- What a refusal says of a type. -/
structure Refuses (base : RelSetting) (inp : CarryInputs base) (T : base.Ty)
    (r : Refusal base.Ty) : Prop where
  item : CarryExcess base inp T r.item
  ways : Ways base inp T r.item.owner r.ways
  count : r.paths.length = carryFactor * r.ways + 1
  once : r.paths.Nodup
  sub : ∀ c ∈ r.paths, c ∈ carriedPaths base inp T r.item.owner r.item.rank

theorem decide_spec (hsame : ∀ a b, base.sameTy a b = true ↔ a = b)
    (hcl : Closed base inp) (hT : T ∈ inp.instances) (R : Represents base inp T g)
    (hle : g.size ≤ inp.instances.length) :
    ((carryLimitC g).val = none ∧ WithinCarryLimit base inp T) ∨
      ∃ r, (carryLimitC g).val = some r ∧ Refuses base inp T r := by
  have hndl := rootHits_nodup hsame hcl hT R hle
  have hnd := nodup_of_map hndl
  have hroot := root_carried hsame R hle
  have hval : ∀ o, (firstC g (overs g)).val = o → (carryLimitC g).val = (match o with
      | none => (pure none : Counted (Option (Refusal base.Ty)))
      | some h => reportC (overs g) h).val := by
    intro o ho
    have ho' : (firstC g (flatMapC .pathCells (fun q => pairC g q.1 q.2) (pairsOf g)).val).val =
      o := ho
    unfold carryLimitC
    simp only [bind_val]
    rw [ho']
    cases o <;> rfl
  rw [hval _ (first_spec R (overs g))]
  cases hf : (rootHits g).find? fun h => keepOf (overs g) h.node h.rank with
  | none =>
    refine Or.inl ⟨rfl, ?_⟩
    intro t r hover
    obtain ⟨w, hw, hlt⟩ := hover
    obtain ⟨c, hc⟩ : ∃ c, c ∈ carriedPaths base inp T t r := by
      cases hl : carriedPaths base inp T t r with
      | nil =>
        rw [hl] at hlt
        exact absurd hlt (Nat.not_lt_zero _)
      | cons c cs => exact ⟨c, List.mem_cons.2 (Or.inl rfl)⟩
    obtain ⟨hc, hp⟩ := List.mem_filter.1 hc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    rw [← hroot] at hc
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hc
    have ho : h.owner = t := (hsame _ _).1 hp2
    have hr : h.rank = r := hp3
    have hne : h.rpath ≠ [] := by
      intro he
      have : h.lifted.path = [] := by
        show h.rpath.reverse = []
        rw [he]
        rfl
      rw [this] at hp1
      cases hp1
    have := (keep_over hsame R hle hnd hh).2 ⟨hne, by rw [ho, hr]; exact ⟨w, hw, hlt⟩⟩
    exact absurd this (List.find?_eq_none.1 hf h hh)
  | some h =>
    obtain ⟨hk, before, after, hsplit, hbefore⟩ := List.find?_eq_some_iff_append.1 hf
    have hh : h ∈ rootHits g := by
      rw [hsplit]
      exact List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))
    obtain ⟨hne, hover⟩ := (keep_over hsame R hle hnd hh).1 hk
    obtain ⟨x, hx, hxn, hxr, hrep⟩ := report_spec hk
    obtain ⟨d, hq, hdr, hw, hlt, hspec⟩ := mem_overs R hnd hx
    obtain ⟨n, hn, ho, -⟩ := hit_facts R.sound R.pos hh
    rw [hxn] at hq hw hspec
    rw [hxr] at hspec
    have h0 := (mem_pairsOf.1 hq).1
    obtain ⟨hs1, hs2, hs3⟩ := hspec
    refine Or.inr ⟨_, hrep, ?_⟩
    refine ⟨⟨before.map Hit.lifted, after.map Hit.lifted, ?_, ?_, hover, ?_⟩, ?_, ?_, ?_, ?_⟩
    · show _ = _ ++ h.lifted :: _
      rw [← hroot, hsplit, List.map_append, List.map_cons]
    · show h.rpath.reverse ≠ []
      simpa using hne
    · intro b hb hbp hbo
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      have hbr : b' ∈ rootHits g := by
        rw [hsplit]
        exact List.mem_append.2 (Or.inl hb')
      have h1 := hbefore b' hb'
      have hbn : b'.rpath ≠ [] := by
        intro he
        apply hbp
        show b'.rpath.reverse = []
        rw [he]
        rfl
      rw [(keep_over hsame R hle hnd hbr).2 ⟨hbn, hbo⟩] at h1
      cases h1
    · show Ways base inp T h.owner x.ways
      rw [ho, hw]
      exact ways_spec R hn d
    · show (x.hits.map Hit.lifted).length = _
      rw [List.length_map]
      exact hs1
    · refine nodup_map_on hs2 ?_
      intro a ha b hb he
      exact nodup_map_inj hndl (List.mem_filter.1 (hs3 a ha)).1 (List.mem_filter.1 (hs3 b hb)).1 he
    · intro c hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      show _ ∈ carriedPaths base inp T h.owner h.rank
      rw [ho, ← paths_eq hsame R hle hn h0 h.rank]
      exact List.mem_map.2 ⟨a, hs3 a ha, rfl⟩

end CarryLimit

end Kernel
