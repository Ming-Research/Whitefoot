module

public import Whitefoot.CarriedLimitCosts
public import Whitefoot.CarriedLimitCompletion
public import Whitefoot.CarriedLimitFork

/-!
# The proofs of the limit on carried invariants

Each theorem proves the statement of `CarriedStatements.lean` of its name. The pieces are `CarriedLimitGraph` (what the graph
represents), `CarriedLimitSearch` and `CarriedLimitPaths` (the search and the
pruned levels), `CarriedLimitLink` (the graph's paths are INV-2's),
`CarriedLimitDecide`, `CarriedLimitCompletion`, `CarriedLimitCosts` and
`CarriedLimitFork`.
-/

@[expose] public section


namespace Kernel

namespace CarryLimit

open Carry

theorem same_iff {base : RelSetting} {inp : CarryInputs base} (h : SameTypes base)
    (hcl : Closed base inp) : ∀ a b, base.sameTy a b = true ↔ a = b :=
  fun a b => ⟨h a b, fun he => by rw [he]; exact hcl.2 b⟩

theorem filter_length_split {α : Type} (p : α → Bool) : ∀ l : List α,
    l.length = (l.filter p).length + (l.filter fun a => !p a).length
  | [] => rfl
  | a :: l => by
    have ih := filter_length_split p l
    cases hp : p a <;> simp [hp] <;> omega

/-- A list whose elements each belong to one of some classes, none of which
has more than `m` of them. -/
theorem classes_len {α β : Type} {m : Nat} (rel : β → α → Bool) : ∀ (P : List β) (l : List α),
    (∀ a ∈ l, ∃ p ∈ P, rel p a = true) → (∀ p ∈ P, (l.filter (rel p)).length ≤ m) →
      l.length ≤ P.length * m
  | [], l, h, _ => by
    cases l with
    | nil => exact Nat.zero_le _
    | cons a l =>
      obtain ⟨p, hp, -⟩ := h a (List.mem_cons.2 (Or.inl rfl))
      exact absurd hp List.not_mem_nil
  | p :: P, l, h, hm => by
    have h1 := filter_length_split (rel p) l
    have h2 := hm p (List.mem_cons.2 (Or.inl rfl))
    have h3 := classes_len rel P (l.filter fun a => !rel p a) (by
      intro a ha
      obtain ⟨ha, hr⟩ := List.mem_filter.1 ha
      obtain ⟨q, hq, hqa⟩ := h a ha
      rcases List.mem_cons.1 hq with hq | hq
      · rw [hq] at hqa
        rw [hqa] at hr
        cases hr
      · exact ⟨q, hq, hqa⟩) (by
      intro q hq
      refine Nat.le_trans ?_ (hm q (List.mem_cons.2 (Or.inr hq)))
      exact (List.filter_sublist.filter _).length_le)
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem sum_subset {α : Type} (f : α → Nat) : ∀ {l m : List α}, l.Nodup → (∀ a ∈ l, a ∈ m) →
    (l.map f).sum ≤ (m.map f).sum
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, hn, hs => by
    have hn' := List.nodup_cons.1 hn
    obtain ⟨m1, m2, rfl⟩ := List.append_of_mem (hs a (List.mem_cons.2 (Or.inl rfl)))
    have ih := sum_subset f (l := l) (m := m1 ++ m2) hn'.2 (by
      intro b hb
      have hne : b ≠ a := fun h => hn'.1 (h ▸ hb)
      rcases List.mem_append.1 (hs b (List.mem_cons.2 (Or.inr hb))) with h | h
      · exact List.mem_append.2 (Or.inl h)
      · rcases List.mem_cons.1 h with h | h
        · exact absurd h hne
        · exact List.mem_append.2 (Or.inr h))
    rw [List.map_append, List.sum_append] at ih
    rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons]
    omega

variable {base : RelSetting} {inp : CarryInputs base} {T : base.Ty} {g : CarryGraph base.Ty}

/-- A type within the limit carries no more on nonempty paths than its steps
and declared invariants allow. -/
theorem below_le (hsame : ∀ a b, base.sameTy a b = true ↔ a = b) (R : Represents base inp T g)
    (hle : g.size ≤ inp.instances.length) (hw : WithinCarryLimit base inp T) :
    carriedBelow base inp T ≤ carryFactor * g.stepCount * g.declCount := by
  have heq : carriedBelow base inp T = ((rootHits g).filter fun h => !h.rpath.isEmpty).length := by
    unfold carriedBelow
    rw [← root_carried hsame R hle, List.filter_map, List.length_map]
    refine congrArg List.length (filter_congr_mem fun h _ => ?_)
    show (!h.rpath.reverse.isEmpty) = _
    cases h.rpath <;> simp
  rw [heq]
  refine Nat.le_trans (classes_len (m := carryFactor * g.stepCount)
    (fun (q : Nat × GDecl) (h : Hit base.Ty) => h.node == q.1 && h.rank == q.2.rank)
    (pairsOf g) _ ?_ ?_) ?_
  · intro h hh
    obtain ⟨hh, hp⟩ := List.mem_filter.1 hh
    obtain ⟨m, hm, -, ⟨c, hc, hr⟩, hz, -⟩ := hit_facts R.sound R.pos hh
    refine ⟨(h.node, c), mem_pairsOf.2 ⟨fun h0 => ?_, m, hm, hc⟩, by simp [hr]⟩
    rw [hz.2 h0] at hp
    cases hp
  · rintro ⟨v, c⟩ hq
    obtain ⟨h0, m, hm, -⟩ := mem_pairsOf.1 hq
    refine Nat.le_trans (List.filter_sublist.filter _).length_le ?_
    have hn := mt (over_iff hsame R hle hm h0 c c.rank).2 (hw m.ty c.rank)
    have h1 : (waysC g v c).val ≤ g.stepCount := ways_le _
    have h2 := Nat.mul_le_mul_left carryFactor h1
    show (ofPair g v c.rank).length ≤ _
    omega
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ pairs_len

theorem instances_steps (R : Represents base inp T g) (hcl : Closed base inp)
    (hT : T ∈ inp.instances) :
    g.stepCount ≤ (inp.instances.map fun U => (inp.steps U).length).sum ∧
      g.declCount ≤ (inp.instances.map fun U => (inp.declares U).length).sum := by
  have hall : ∀ U V, PartLeads base inp U V → U ∈ inp.instances → V ∈ inp.instances := by
    intro U V h
    induction h with
    | refl => exact id
    | step hs _ ih => exact fun hU => ih (hcl.1 _ hU _ hs)
  have hin : ∀ U ∈ g.nodes.toList.map GNode.ty, U ∈ inp.instances :=
    fun U hU => hall T U ((R.nodes U).1 hU) hT
  constructor
  · refine Nat.le_trans (Nat.le_of_eq ?_) (sum_subset _ R.distinct hin)
    unfold CarryGraph.stepCount
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun n hn => ?_)
    have := congrArg List.length (R.steps n hn)
    rw [List.length_map, List.length_zipIdx] at this
    exact this
  · refine Nat.le_trans (Nat.le_of_eq ?_) (sum_subset _ R.distinct hin)
    unfold CarryGraph.declCount
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun n hn => ?_)
    show n.decls.length = (inp.declares n.ty).length
    rw [R.decls n hn, declsOf_length]

end CarryLimit

open CarryLimit

/-- A repeated type is one the path leaves, so it has a step to a type on the
path or to the step's own, which is the repeated type. -/
theorem repeatedPartsAreNominal : RepeatedPartsAreNominal := by
  intro base inp inv ty hsame hsteps T p tys U k s u hp hk hu hs
  have hsu : s.ty = u := hsame _ _ hs
  have hnext : ∃ v ∈ inp.steps u, v.ty ∈ tys := by
    rcases path_next hp u hu with rfl | h
    · exact ⟨s, List.mem_of_getElem? hk, by rw [hsu]; exact hu⟩
    · exact h
  obtain ⟨v, hv, hvt⟩ := hnext
  have hm : ty v.ty ∈ (stepsOf inv (ty u)).map PartStep.ty := by
    rw [← hsteps u]
    exact List.mem_map.2 ⟨v, hv, rfl⟩
  obtain ⟨w, hw, hwt⟩ := List.mem_map.1 hm
  rw [hsu]
  rcases stepsOf_shape hw with h | ⟨b, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨b, w.ty, h, v.ty, hvt, hwt.symm⟩

theorem carryGraphRepresents : CarryGraphRepresents := by
  intro base inp T hs hcl hT
  have R := (graph_facts (same_iff hs hcl) hcl hT).1
  exact ⟨R, fun v n d hn => ways_spec R hn d⟩

theorem completionExact : CompletionExact := by
  intro base inp T hs hcl hT p hp
  exact completion_exact (same_iff hs hcl) (graph_facts (same_iff hs hcl) hcl hT).1 hp

theorem prunedListSame : PrunedListSame := by
  intro base inp T hs hcl hT
  obtain ⟨R, hle, -⟩ := graph_facts (same_iff hs hcl) hcl hT
  show (liftC (levelsC _ _ _).val).val = _
  rw [liftC_val, ← root_carried (same_iff hs hcl) R hle, ← start_levels R.sound R.pos]
  rfl

theorem carryLimitDecides : CarryLimitDecides := by
  intro base inp T hs hcl hT
  obtain ⟨R, hle, -⟩ := graph_facts (same_iff hs hcl) hcl hT
  have hval : (decideCarryLimit inp T).val = (carryLimitC (carryGraph inp T)).val := rfl
  rw [hval]
  rcases decide_spec (same_iff hs hcl) hcl hT R hle with ⟨h, hw⟩ | ⟨r, h, hr⟩
  · rw [h]
    exact ⟨⟨fun _ => hw, fun _ => rfl⟩, fun r hr => by cases hr⟩
  · rw [h]
    refine ⟨⟨fun he => by (cases he), fun hw => ?_⟩, ?_⟩
    · obtain ⟨_, _, _, _, hover, _⟩ := hr.item
      exact absurd hover (hw _ _)
    · intro r' hr'
      cases hr'
      exact ⟨hr.item, hr.ways, hr.count, hr.once, hr.sub⟩

theorem carryWorkBounded : CarryWorkBounded := by
  intro base inp T hs hcl hT n e d hn he hd k
  have hsame := same_iff hs hcl
  obtain ⟨R, hle, hbuild⟩ := graph_facts hsame hcl hT
  have hz : Sized (carryGraph inp T) n e d := ⟨hn.symm, by omega, by omega⟩
  have hnd := nodup_of_map (rootHits_nodup hsame hcl hT R hle)
  have hlen : (rootHits (carryGraph inp T)).length = (carried base inp T).length := by
    rw [← root_carried hsame R hle, List.length_map]
  have hlist := list_costs R.sound R.pos hz
  rw [hlen] at hlist
  rw [← hn, ← he, ← hd] at hbuild
  have hdec := decide_costs R hnd hz
  refine ⟨hbuild k, hdec k, (Costs.bind hbuild hdec) k, hlist k, fun hw => ?_⟩
  refine Nat.le_trans (hlist k) (listBound_mono ?_)
  have h1 := below_le hsame R hle hw
  have h2 := filter_length_split (fun c : Lifted base.Ty => !c.path.isEmpty) (carried base inp T)
  have h3 : ((carried base inp T).filter fun c => !!c.path.isEmpty).length ≤ d := by
    rw [← root_carried hsame R hle, List.filter_map, List.length_map]
    have hsub : ∀ h ∈ (rootHits (carryGraph inp T)).filter
        ((fun c : Lifted base.Ty => !!c.path.isEmpty) ∘ Hit.lifted),
        h.lifted ∈ liftedAt base inp { path := [], tys := [T], last := T } := by
      intro h hh
      obtain ⟨hh, hp⟩ := List.mem_filter.1 hh
      have hp' : (!!h.lifted.path.isEmpty) = true := hp
      rw [Bool.not_not, List.isEmpty_iff] at hp'
      have hc : h.lifted ∈ carried base inp T := by
        rw [← root_carried hsame R hle]
        exact List.mem_map.2 ⟨h, hh, rfl⟩
      have hc := (Carry.mem_carried.1 hc).1
      generalize h.lifted = c at hc hp'
      cases hc with
      | @lifted p tys U j i hr hj hb =>
        dsimp only at hp'
        subst hp'
        obtain ⟨-, rfl⟩ := Carry.reach_nil hr rfl
        exact Carry.mem_liftedAt.2 ⟨j, i, hj, hb, rfl⟩
    classical
    have hle' := List.Nodup.length_le_of_subset
      (nodup_map_on (f := Hit.lifted) (hnd.sublist List.filter_sublist)
        fun a ha b hb hab => nodup_map_inj (rootHits_nodup hsame hcl hT R hle)
          (List.mem_filter.1 ha).1 (List.mem_filter.1 hb).1 hab)
      (l₂ := liftedAt base inp { path := [], tys := [T], last := T }) (by
        intro c hc
        obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hc
        exact hsub h hh)
    rw [List.length_map] at hle'
    refine Nat.le_trans hle' (Nat.le_trans (List.length_filterMap_le _ _) ?_)
    rw [List.length_zipIdx]
    show (inp.declares T).length ≤ d
    obtain ⟨m, hm, ht⟩ := Option.map_eq_some_iff.1 R.root
    have h4 := declsAt_le (g := carryGraph inp T) 0
    rw [declsAt_some hm, R.decls m (node_mem hm), declsOf_length, ht] at h4
    omega
  have h4 : carriedBelow base inp T =
      ((carried base inp T).filter fun c => !c.path.isEmpty).length := rfl
  rw [← he, ← hd] at h1
  omega

theorem carryLimitTotal : CarryLimitTotal := by
  intro base inp hs hcl
  have hsame := same_iff hs hcl
  have hone : ∀ T ∈ inp.instances, WithinCarryLimit base inp T → carriedBelow base inp T ≤
      carryFactor * (carryGraph inp T).stepCount * (carryGraph inp T).declCount := by
    intro T hT hw
    obtain ⟨R, hle, -⟩ := graph_facts hsame hcl hT
    exact below_le hsame R hle hw
  refine ⟨hone, ?_⟩
  intro at_ positions steps decls hat hpos hsteps hdecls
  have heach : ∀ T ∈ at_, carriedBelow base inp T ≤ carryFactor * steps * decls := by
    intro T hT
    obtain ⟨hin, hw⟩ := hat T hT
    obtain ⟨h1, h2⟩ := instances_steps (graph_facts hsame hcl hin).1 hcl hin
    exact Nat.le_trans (hone T hin hw) (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.le_trans h1 hsteps)) (Nat.le_trans h2 hdecls))
  have hsum : ∀ l : List base.Ty, (∀ T ∈ l, carriedBelow base inp T ≤ carryFactor * steps * decls) →
      (l.map (carriedBelow base inp)).sum ≤ l.length * (carryFactor * steps * decls) := by
    intro l
    induction l with
    | nil => exact fun _ => Nat.zero_le _
    | cons a l ih =>
      intro h
      have h1 := h a (List.mem_cons.2 (Or.inl rfl))
      have h2 := ih fun T hT => h T (List.mem_cons.2 (Or.inr hT))
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  exact Nat.le_trans (hsum at_ heach) (Nat.mul_le_mul_right _ hpos)

theorem forkCarries : ForkCarries := by
  intro base inp f b n hs hcl hT hf hn
  exact ⟨fork_paths (same_iff hs hcl) hcl hf hT hn, fork_ways hf⟩

end Kernel
