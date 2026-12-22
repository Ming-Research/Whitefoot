import Whitefoot.CarriedLimitPaths
import Whitefoot.CarriedLimitGraph

/-!
# The graph's paths are INV-2's

The invariants the levels of a type's graph give are `carried`'s, in its
order (`root_carried`). Leaving declarations out of a graph leaves their
invariants out and changes nothing else (`rootHits_restrict`), and the table
of the graph without subscript costs counts the ways of the rule
(`ways_spec`).
-/

namespace Kernel

namespace CarryLimit

open Carry

theorem mapFrom_get {α β : Type} (f : Nat → α → β) : ∀ (l : List α) (i k : Nat),
    (mapFrom f i l)[k]? = (l[k]?).map (f (i + k))
  | [], _, _ => by simp [mapFrom]
  | a :: l, i, 0 => by simp [mapFrom]
  | a :: l, i, k + 1 => by
    show (f i a :: mapFrom f (i + 1) l)[k + 1]? = _
    rw [List.getElem?_cons_succ, List.getElem?_cons_succ, mapFrom_get f l (i + 1) k,
      show i + (k + 1) = i + 1 + k by omega]

theorem mapFrom_length {α β : Type} (f : Nat → α → β) : ∀ (l : List α) (i : Nat),
    (mapFrom f i l).length = l.length
  | [], _ => rfl
  | a :: l, i => by
    show (mapFrom f (i + 1) l).length + 1 = l.length + 1
    rw [mapFrom_length f l (i + 1)]

theorem filter_filterMap_of {α β : Type} {f : α → Option β} {p : α → Bool} {q : β → Bool}
    (h : ∀ a b, f a = some b → q b = p a) :
    ∀ l : List α, (l.filter p).filterMap f = (l.filterMap f).filter q
  | [] => rfl
  | a :: l => by
    have ih := filter_filterMap_of h l
    cases hf : f a with
    | none => cases hp : p a <;> simp [List.filter_cons, List.filterMap_cons, hf, hp, ih]
    | some b =>
      have hq := h a b hf
      cases hp : p a <;> rw [hp] at hq <;>
        simp [List.filter_cons, List.filterMap_cons, hf, hp, hq, ih]

/-! ## Nodes -/

section Nodes

variable {Ty : Type} {g : CarryGraph Ty}

theorem node_mem {v : Nat} {n : GNode Ty} (h : g.nodes[v]? = some n) : n ∈ g.nodes.toList := by
  refine mem_of_getElem? _ v _ ?_
  rw [Array.getElem?_toList]
  exact h

theorem mem_node {n : GNode Ty} (h : n ∈ g.nodes.toList) : ∃ v : Nat, g.nodes[v]? = some n := by
  obtain ⟨v, hv⟩ := List.mem_iff_getElem?.1 h
  rw [Array.getElem?_toList] at hv
  exact ⟨v, hv⟩

theorem node_lt {v : Nat} {n : GNode Ty} (h : g.nodes[v]? = some n) : v < g.size :=
  (Array.getElem?_eq_some_iff.1 h).1

theorem node_at {v : Nat} (h : v < g.size) : ∃ n, g.nodes[v]? = some n :=
  ⟨g.nodes[v]'h, Array.getElem?_eq_some_iff.2 ⟨h, rfl⟩⟩

theorem stepsAt_some {v : Nat} {n : GNode Ty} (h : g.nodes[v]? = some n) :
    g.stepsAt v = n.steps := by
  unfold CarryGraph.stepsAt
  rw [h]

theorem declsAt_some {v : Nat} {n : GNode Ty} (h : g.nodes[v]? = some n) :
    g.declsAt v = n.decls := by
  unfold CarryGraph.declsAt
  rw [h]

theorem mem_stepsAt {v : Nat} {s : GStep Ty} (h : s ∈ g.stepsAt v) :
    ∃ n, g.nodes[v]? = some n ∧ s ∈ n.steps := by
  unfold CarryGraph.stepsAt at h
  cases hn : g.nodes[v]? with
  | none =>
    rw [hn] at h
    exact absurd h List.not_mem_nil
  | some n =>
    rw [hn] at h
    exact ⟨n, rfl, h⟩

/-! ## Leaving declarations out -/

theorem restrict_node (keep : Nat → Nat → Bool) (v : Nat) :
    (restrict g keep).nodes[v]? = (g.nodes[v]?).map fun n =>
      { n with decls := n.decls.filter fun d => keep v d.rank } := by
  show (mapFrom _ 0 g.nodes.toList).toArray[v]? = _
  rw [List.getElem?_toArray, mapFrom_get, Array.getElem?_toList, Nat.zero_add]

theorem restrict_size (keep : Nat → Nat → Bool) : (restrict g keep).size = g.size := by
  show (mapFrom _ 0 g.nodes.toList).toArray.size = g.nodes.size
  rw [List.size_toArray, mapFrom_length, Array.length_toList]

theorem restrict_steps (keep : Nat → Nat → Bool) (v : Nat) :
    (restrict g keep).stepsAt v = g.stepsAt v := by
  unfold CarryGraph.stepsAt
  rw [restrict_node]
  cases g.nodes[v]? <;> rfl

theorem restrict_sound (hg : Sound g) (keep : Nat → Nat → Bool) : Sound (restrict g keep) where
  targets := by
    intro v s hs
    rw [restrict_steps] at hs
    rw [restrict_size]
    exact hg.targets v s hs
  costs := by
    intro v s hs
    rw [restrict_steps] at hs
    exact hg.costs v s hs
  placed := by
    intro v
    rw [restrict_steps]
    exact hg.placed v

theorem restrict_hits (keep : Nat → Nat → Bool) (p : Prefix Ty) :
    hitsOf (restrict g keep) p = (hitsOf g p).filter fun h => keep h.node h.rank := by
  unfold hitsOf
  rw [restrict_node]
  cases g.nodes[p.last]? with
  | none => rfl
  | some n =>
    refine filter_filterMap_of ?_ n.decls
    intro d h hd
    by_cases hc : d.need ≤ p.left
    · rw [ite_eq_left hc] at hd
      cases hd
      rfl
    · rw [ite_eq_right hc] at hd
      cases hd

theorem allHits_restrict (keep : Nat → Nat → Bool) : ∀ (n : Nat) (ps : List (Prefix Ty)),
    allHits (restrict g keep) n ps = (allHits g n ps).filter fun h => keep h.node h.rank
  | 0, _ => rfl
  | n + 1, ps => by
    have h1 : allKids (restrict g keep) = allKids g := by
      funext p
      unfold allKids
      rw [restrict_steps]
    have h2 : hitsOf (restrict g keep) =
        fun p => (hitsOf g p).filter fun h => keep h.node h.rank := by
      funext p
      exact restrict_hits keep p
    show ps.flatMap (hitsOf (restrict g keep)) ++
        allHits (restrict g keep) n (ps.flatMap (allKids (restrict g keep))) =
      (ps.flatMap (hitsOf g) ++ allHits g n (ps.flatMap (allKids g))).filter _
    rw [List.filter_append, filter_of_flatMap, h1, h2, allHits_restrict keep n]

theorem rootHits_restrict (keep : Nat → Nat → Bool) :
    rootHits (restrict g keep) = (rootHits g).filter fun h => keep h.node h.rank := by
  unfold rootHits
  rw [restrict_size]
  exact allHits_restrict keep _ _

theorem hits_from (hg : Sound g) {h : Hit Ty} : ∀ (n : Nat) (ps : List (Prefix Ty)),
    (∀ p ∈ ps, Fine g.size p) → h ∈ allHits g n ps → ∃ p, Fine g.size p ∧ h ∈ hitsOf g p
  | 0, _, _, hh => absurd hh List.not_mem_nil
  | n + 1, ps, hps, hh => by
    rcases List.mem_append.1 hh with hh | hh
    · obtain ⟨p, hp, hh⟩ := List.mem_flatMap.1 hh
      exact ⟨p, hps p hp, hh⟩
    · refine hits_from hg n _ ?_ hh
      intro q hq
      obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
      exact allKids_fine hg (hps p hp) hq

/-- What an invariant of the root's says of itself. -/
theorem hit_facts (hg : Sound g) (h0 : 0 < g.size) {h : Hit Ty} (hh : h ∈ rootHits g) :
    ∃ n, g.nodes[h.node]? = some n ∧ h.owner = n.ty ∧ (∃ d ∈ n.decls, d.rank = h.rank) ∧
      (h.rpath = [] ↔ h.node = 0) ∧ h.rpath.length ≤ g.size := by
  obtain ⟨p, hp, hh⟩ := hits_from hg g.size [rootPrefix Ty] (by
    intro p hp
    rw [List.mem_singleton.1 hp]
    exact root_fine h0) hh
  obtain ⟨n, hn, d, hd, -, rfl⟩ := mem_hitsOf.1 hh
  refine ⟨n, hn, rfl, ⟨d, hd, rfl⟩, ?_, ?_⟩
  · show p.rpath = [] ↔ p.last = 0
    rcases hp.root with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · refine ⟨fun h => absurd h h1, fun h => ?_⟩
      rw [← h] at h2
      exact absurd h2 hp.last_new
  · show p.rpath.length ≤ g.size
    have := hp.clean.length
    have := hp.len
    rw [List.length_cons] at *
    omega

end Nodes

/-! ## The graph of a type -/

variable {base : RelSetting} {inp : CarryInputs base} {T : base.Ty} {g : CarryGraph base.Ty}

theorem ty_inj (R : Represents base inp T g) {u v : Nat} {n m : GNode base.Ty}
    (hu : g.nodes[u]? = some n) (hv : g.nodes[v]? = some m) (h : n.ty = m.ty) : u = v := by
  refine nodup_index R.distinct (a := n.ty) ?_ ?_
  · rw [List.getElem?_map, Array.getElem?_toList, hu]
    rfl
  · rw [List.getElem?_map, Array.getElem?_toList, hv, h]
    rfl

theorem target_node (R : Represents base inp T g) {v : Nat} {n : GNode base.Ty}
    (hn : g.nodes[v]? = some n) {s : GStep base.Ty} (hs : s ∈ n.steps) :
    ∃ m, g.nodes[s.to]? = some m ∧ m.ty = s.step.ty :=
  Option.map_eq_some_iff.1 (R.targets n (node_mem hn) s hs)

theorem steps_fwd (R : Represents base inp T g) {v : Nat} {n : GNode base.Ty}
    (hn : g.nodes[v]? = some n) {s : GStep base.Ty} (hs : s ∈ n.steps) :
    (inp.steps n.ty)[s.place]? = some s.step := by
  have hmem : (s.step, s.place) ∈ (inp.steps n.ty).zipIdx := by
    rw [← R.steps n (node_mem hn)]
    exact List.mem_map.2 ⟨s, hs, rfl⟩
  have := ((mem_zipIdx_iff _ 0 _ _).1 hmem).2
  rwa [Nat.sub_zero] at this

theorem steps_bwd (R : Represents base inp T g) {v : Nat} {n : GNode base.Ty}
    (hn : g.nodes[v]? = some n) {k : Nat} {s : PartStep base.Ty}
    (hs : (inp.steps n.ty)[k]? = some s) : ∃ gs ∈ n.steps, gs.step = s ∧ gs.place = k := by
  have hmem : (s, k) ∈ (inp.steps n.ty).zipIdx :=
    (mem_zipIdx_iff _ 0 _ _).2 ⟨Nat.zero_le _, by rw [Nat.sub_zero]; exact hs⟩
  rw [← R.steps n (node_mem hn)] at hmem
  obtain ⟨gs, hgs, he⟩ := List.mem_map.1 hmem
  exact ⟨gs, hgs, congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem Represents.sound (R : Represents base inp T g) : Sound g where
  targets := by
    intro v s hs
    obtain ⟨n, hn, hs⟩ := mem_stepsAt hs
    obtain ⟨m, hm, -⟩ := target_node R hn hs
    exact node_lt hm
  costs := by
    intro v s hs
    obtain ⟨n, hn, hs⟩ := mem_stepsAt hs
    exact R.costs n (node_mem hn) s hs
  placed := by
    intro v
    cases hn : g.nodes[v]? with
    | none =>
      unfold CarryGraph.stepsAt
      rw [hn]
      exact List.Pairwise.nil
    | some n =>
      rw [stepsAt_some hn]
      have := zipIdx_pairwise (inp.steps n.ty) 0
      rw [← R.steps n (node_mem hn), List.pairwise_map] at this
      exact this

theorem Represents.pos (R : Represents base inp T g) : 0 < g.size := by
  obtain ⟨n, hn, -⟩ := Option.map_eq_some_iff.1 R.root
  exact node_lt hn

/-- The type of a node, and `T` where there is none. -/
def tyOf (T : base.Ty) (g : CarryGraph base.Ty) (v : Nat) : base.Ty :=
  match g.nodes[v]? with
  | some n => n.ty
  | none => T

theorem tyOf_some {v : Nat} {n : GNode base.Ty} (h : g.nodes[v]? = some n) :
    tyOf T g v = n.ty := by
  unfold tyOf
  rw [h]

/-- A prefix as a path of `carried`. -/
def toPath (T : base.Ty) (g : CarryGraph base.Ty) (p : Prefix base.Ty) : CarryPath base.Ty where
  path := p.rpath.reverse
  tys := (p.last :: p.before).reverse.map (tyOf T g)
  last := tyOf T g p.last

theorem carryPath_ext {Ty : Type} {a b : CarryPath Ty} (h1 : a.path = b.path)
    (h2 : a.tys = b.tys) (h3 : a.last = b.last) : a = b := by
  cases a
  cases b
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  rfl

theorem subscripts_reverse {Ty : Type} (p : List (Nat × PartStep Ty)) :
    subscriptsOf p.reverse = subscriptsOf p := by
  unfold subscriptsOf
  rw [List.filter_reverse, List.length_reverse]

theorem toPath_take {p : Prefix base.Ty} {s : GStep base.Ty} (hs : tyOf T g s.to = s.step.ty) :
    toPath T g (p.take s) =
      { path := (toPath T g p).path ++ [(s.place, s.step)],
        tys := (toPath T g p).tys ++ [s.step.ty], last := s.step.ty } := by
  refine carryPath_ext ?_ ?_ hs
  · show ((s.place, s.step) :: p.rpath).reverse = p.rpath.reverse ++ _
    rw [List.reverse_cons]
  · show (s.to :: (p.last :: p.before)).reverse.map (tyOf T g) = _
    rw [List.reverse_cons, List.map_append]
    show _ ++ [tyOf T g s.to] = _
    rw [hs] <;> rfl

/-- A step is taken in the graph exactly where INV-2 takes it. -/
theorem step_link (hsame : ∀ a b, base.sameTy a b = true ↔ a = b) (R : Represents base inp T g)
    {p : Prefix base.Ty} (hp : Fine g.size p) {n : GNode base.Ty}
    (hn : g.nodes[p.last]? = some n) {s : GStep base.Ty} (hs : s ∈ n.steps) :
    (if s.cost ≤ p.left ∧ s.to ∉ p.last :: p.before then some (p.take s) else none).map
      (toPath T g) = stepOf base (toPath T g p) (s.step, s.place) := by
  have hcost := R.costs n (node_mem hn) s hs
  obtain ⟨m, hm, hmt⟩ := target_node R hn hs
  have ht : tyOf T g s.to = s.step.ty := by rw [tyOf_some hm, hmt]
  have hcap := hp.cap
  have hsub : subscriptsOf (toPath T g p).path = subscriptsOf p.rpath := subscripts_reverse _
  by_cases h : s.cost ≤ p.left ∧ s.to ∉ p.last :: p.before
  · rw [ite_eq_left h]
    symm
    show stepOf base (toPath T g p) (s.step, s.place) = some (toPath T g (p.take s))
    refine stepOf_eq_some.2 ⟨?_, ?_, toPath_take ht⟩
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      rw [List.mem_reverse] at hv
      cases hst : base.sameTy s.step.ty (tyOf T g v) with
      | false => rfl
      | true =>
        obtain ⟨nv, hnv⟩ := node_at (hp.clean.2 v hv)
        have he := (hsame _ _).1 hst
        rw [tyOf_some hnv, ← hmt] at he
        rw [← ty_inj R hm hnv he] at hv
        exact absurd hv h.2
    · rintro ⟨hi, h2⟩
      rw [hsub] at h2
      rw [hi] at hcost
      have h1 : s.cost = 1 := hcost
      have := h.1
      omega
  · rw [ite_eq_right h]
    show none = _
    cases hst : stepOf base (toPath T g p) (s.step, s.place) with
    | none => rfl
    | some b =>
      obtain ⟨h1, h2, -⟩ := stepOf_eq_some.1 hst
      refine absurd ⟨?_, ?_⟩ h
      · cases hi : s.step.isIndex with
        | false =>
          rw [hi] at hcost
          have h1 : s.cost = 0 := hcost
          omega
        | true =>
          rw [hi] at hcost
          have h1 : s.cost = 1 := hcost
          rw [hsub] at h2
          have h3 : ¬ 2 ≤ subscriptsOf p.rpath := fun h => h2 ⟨hi, h⟩
          omega
      · intro hm
        have := h1 (tyOf T g s.to) (List.mem_map.2 ⟨s.to, List.mem_reverse.2 hm, rfl⟩)
        rw [ht, (hsame _ _).2 rfl] at this
        cases this

theorem level_link (hsame : ∀ a b, base.sameTy a b = true ↔ a = b) (R : Represents base inp T g)
    {ps : List (Prefix base.Ty)} (hps : ∀ p ∈ ps, Fine g.size p) :
    (ps.flatMap (allKids g)).map (toPath T g) = nextLevel base inp (ps.map (toPath T g)) := by
  rw [map_flatMap, nextLevel_eq, flatMap_of_map]
  refine flatMap_congr_mem ?_
  intro p hp
  obtain ⟨n, hn⟩ := node_at (hps p hp).last_lt
  show ((g.stepsAt p.last).filterMap _).map _ =
    (inp.steps (tyOf T g p.last)).zipIdx.filterMap (stepOf base (toPath T g p))
  rw [stepsAt_some hn, map_of_filterMap, tyOf_some hn, ← R.steps n (node_mem hn),
    filterMap_of_map]
  exact filterMap_congr_mem fun s hs => step_link hsame R (hps p hp) hn hs

theorem hits_link (R : Represents base inp T g) {p : Prefix base.Ty} (hp : Fine g.size p) :
    (hitsOf g p).map Hit.lifted = liftedAt base inp (toPath T g p) := by
  obtain ⟨n, hn⟩ := node_at hp.last_lt
  have hcap := hp.cap
  have hsub : subscriptsOf (toPath T g p).path = subscriptsOf p.rpath := subscripts_reverse _
  have hh : hitsOf g p = n.decls.filterMap fun d => if d.need ≤ p.left then
      some { rpath := p.rpath, node := p.last, owner := n.ty, rank := d.rank, inv := d.inv }
      else none := by
    unfold hitsOf
    rw [hn]
  rw [hh, liftedAt_eq, map_of_filterMap]
  show _ = (inp.declares (tyOf T g p.last)).zipIdx.filterMap (liftOf base (toPath T g p))
  rw [tyOf_some hn, R.decls n (node_mem hn)]
  unfold declsOf
  rw [filterMap_of_map]
  refine filterMap_congr_mem ?_
  rintro ⟨i, k⟩ -
  show Option.map Hit.lifted (if i.ownBinders ≤ p.left then
    some { rpath := p.rpath, node := p.last, owner := n.ty, rank := k, inv := i } else none) = _
  by_cases h : i.ownBinders ≤ p.left
  · rw [ite_eq_left h]
    symm
    refine liftOf_eq_some.2 ⟨by rw [hsub]; omega, ?_⟩
    show ({ path := p.rpath.reverse, owner := n.ty, rank := k, inv := i } : Lifted base.Ty) =
      { path := p.rpath.reverse, owner := tyOf T g p.last, rank := k, inv := i }
    rw [tyOf_some hn]
  · rw [ite_eq_right h]
    cases hl : liftOf base (toPath T g p) (i, k) with
    | none => rfl
    | some c =>
      have := (liftOf_eq_some.1 hl).1
      rw [hsub] at this
      omega

theorem levels_link (hsame : ∀ a b, base.sameTy a b = true ↔ a = b)
    (R : Represents base inp T g) : ∀ (n : Nat) (ps : List (Prefix base.Ty)),
      (∀ p ∈ ps, Fine g.size p) → (allHits g n ps).map Hit.lifted =
        (reachLevels base inp n (ps.map (toPath T g))).flatMap (liftedAt base inp)
  | 0, _, _ => rfl
  | n + 1, ps, hps => by
    show (ps.flatMap (hitsOf g) ++ allHits g n (ps.flatMap (allKids g))).map _ =
      (ps.map (toPath T g) ++ reachLevels base inp n
        (nextLevel base inp (ps.map (toPath T g)))).flatMap _
    have hh : ps.flatMap (fun p => (hitsOf g p).map Hit.lifted) =
        ps.flatMap fun p => liftedAt base inp (toPath T g p) :=
      flatMap_congr_mem fun p hp => hits_link R (hps p hp)
    rw [List.map_append, List.flatMap_append, map_flatMap, flatMap_of_map, hh,
      levels_link hsame R n, level_link hsame R hps]
    intro q hq
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
    exact allKids_fine R.sound (hps p hp) hq

/-- The invariants the graph gives the root are INV-2's carried set. -/
theorem root_carried (hsame : ∀ a b, base.sameTy a b = true ↔ a = b)
    (R : Represents base inp T g) (hle : g.size ≤ inp.instances.length) :
    (rootHits g).map Hit.lifted = carried base inp T := by
  have hfine : ∀ p ∈ [rootPrefix base.Ty], Fine g.size p := by
    intro p hp
    rw [List.mem_singleton.1 hp]
    exact root_fine R.pos
  have hlong := allHits_long R.sound g.size (inp.instances.length + 1 - g.size) 1
    [rootPrefix base.Ty] (fun p hp => ⟨hfine p hp, by rw [List.mem_singleton.1 hp]; rfl⟩)
    (by omega)
  rw [show g.size + (inp.instances.length + 1 - g.size) = inp.instances.length + 1 by omega]
    at hlong
  have hroot : toPath T g (rootPrefix base.Ty) = { path := [], tys := [T], last := T } := by
    obtain ⟨n, hn, ht⟩ := Option.map_eq_some_iff.1 R.root
    have h0 : tyOf T g 0 = T := by rw [tyOf_some hn, ht]
    refine carryPath_ext rfl ?_ h0
    show [tyOf T g 0] = [T]
    rw [h0]
  unfold rootHits
  rw [← hlong, levels_link hsame R _ _ hfine]
  show (reachLevels base inp _ [toPath T g (rootPrefix base.Ty)]).flatMap _ = _
  rw [hroot]
  rfl

/-! ## Ways -/

section Plain

variable {v : Nat} {d : GDecl}

theorem plain_node (u : Nat) :
    (plainGraph g v d).nodes[u]? = (g.nodes[u]?).map fun n => { n with
      steps := n.steps.map fun s => { s with cost := 0 }
      decls := if u == v then [{ d with need := 0 }] else [] } := by
  show (mapFrom _ 0 g.nodes.toList).toArray[u]? = _
  rw [List.getElem?_toArray, mapFrom_get, Array.getElem?_toList, Nat.zero_add]

theorem plain_size : (plainGraph g v d).size = g.size := by
  show (mapFrom _ 0 g.nodes.toList).toArray.size = g.nodes.size
  rw [List.size_toArray, mapFrom_length, Array.length_toList]

theorem mem_plain {u : Nat} {n : GNode base.Ty} (hn : g.nodes[u]? = some n)
    {s : GStep base.Ty} :
    s ∈ (plainGraph g v d).stepsAt u ↔ ∃ s' ∈ n.steps, { s' with cost := 0 } = s := by
  unfold CarryGraph.stepsAt
  rw [plain_node, hn]
  exact List.mem_map

theorem plain_targets (R : Represents base inp T g) : Targets (plainGraph g v d) := by
  intro u s hs
  rw [plain_size]
  cases hn : g.nodes[u]? with
  | none =>
    unfold CarryGraph.stepsAt at hs
    rw [plain_node, hn] at hs
    exact absurd hs List.not_mem_nil
  | some n =>
    obtain ⟨s', hs', rfl⟩ := (mem_plain hn).1 hs
    obtain ⟨m, hm, -⟩ := target_node R hn hs'
    exact node_lt hm

theorem walk_leads (R : Represents base inp T g) {nv : GNode base.Ty}
    (hv : g.nodes[v]? = some nv) {u c k : Nat} (h : Walk (plainGraph g v d) [] u c k) :
    ∀ nu, g.nodes[u]? = some nu → PartLeads base inp nu.ty nv.ty := by
  induction h with
  | @hit u c e _ hd _ =>
    intro nu hu
    unfold CarryGraph.declsAt at hd
    rw [plain_node, hu] at hd
    by_cases huv : u = v
    · subst huv
      rw [hu] at hv
      cases hv
      exact .refl _
    · have : (u == v) = false := by simp [huv]
      simp [this] at hd
  | @step u c k s _ hs _ _ ih =>
    intro nu hu
    obtain ⟨s', hs', rfl⟩ := (mem_plain hu).1 hs
    obtain ⟨m, hm, hmt⟩ := target_node R hu hs'
    refine .step (mem_of_getElem? _ _ _ (steps_fwd R hu hs')) ?_
    rw [← hmt]
    exact ih m hm

theorem leads_walk (R : Represents base inp T g) {nv : GNode base.Ty}
    (hv : g.nodes[v]? = some nv) {x y : base.Ty} (h : PartLeads base inp x y) :
    y = nv.ty → ∀ (u : Nat) (nu : GNode base.Ty), g.nodes[u]? = some nu → nu.ty = x →
      ∃ k, Walk (plainGraph g v d) [] u 0 k := by
  induction h with
  | refl =>
    intro hy u nu hu hx
    have huv := ty_inj R hu hv (hx.trans hy)
    subst huv
    refine ⟨0, .hit (d := { d with need := 0 }) List.not_mem_nil ?_ (Nat.le_refl 0)⟩
    unfold CarryGraph.declsAt
    rw [plain_node, hu]
    simp
  | @step x y s hs _ ih =>
    intro hy u nu hu hx
    subst hx
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hs
    obtain ⟨gs, hgs, hst, -⟩ := steps_bwd R hu hj
    obtain ⟨m, hm, hmt⟩ := target_node R hu hgs
    obtain ⟨k, hk⟩ := ih hy gs.to m hm (by rw [hmt, hst])
    exact ⟨k + 1, .step (s := { gs with cost := 0 }) List.not_mem_nil
      ((mem_plain hu).2 ⟨gs, hgs, rfl⟩) (Nat.le_refl 0) hk⟩

theorem way_cell (R : Represents base inp T g) {nv : GNode base.Ty}
    (hv : g.nodes[v]? = some nv) {u : Nat} {nu : GNode base.Ty} (hu : g.nodes[u]? = some nu) :
    (cell (searchTable (plainGraph g v d) []) u 0).isSome = true ↔
      PartLeads base inp nu.ty nv.ty := by
  rw [search_some (plain_targets R) ⟨List.nodup_nil, by simp⟩ (by rw [plain_size]; exact node_lt hu)
    (Nat.zero_le 2)]
  constructor
  · rintro ⟨k, hk⟩
    exact walk_leads R hv hk nu hu
  · intro h
    exact leads_walk R hv h rfl u nu hu rfl

/-- The count of ways is the rule's. -/
theorem ways_spec (R : Represents base inp T g) {nv : GNode base.Ty}
    (hv : g.nodes[v]? = some nv) (d : GDecl) :
    Ways base inp T nv.ty (waysC g v d).val := by
  refine ⟨wayList g (searchTable (plainGraph g v d) []), ?_, ?_, rfl⟩
  · refine pairwise_flatMap_of (R := fun a b : GNode base.Ty => a.ty ≠ b.ty) ?_ ?_
      (List.pairwise_map.1 R.distinct)
    · intro n hn
      obtain ⟨u, hu⟩ := mem_node hn
      have hp := R.sound.placed u
      rw [stepsAt_some hu] at hp
      rw [List.pairwise_map]
      refine pairwise_imp_mem ?_ (hp.sublist List.filter_sublist)
      intro a _ b _ hab he
      have : a.place = b.place := congrArg Prod.snd he
      omega
    · intro a _ b _ hab x hx y hy he
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨s', -, rfl⟩ := List.mem_map.1 hy
      exact hab (congrArg Prod.fst he)
  · rintro ⟨U, k⟩
    constructor
    · intro h
      obtain ⟨n, hn, h⟩ := List.mem_flatMap.1 h
      obtain ⟨s, hs, he⟩ := List.mem_map.1 h
      obtain ⟨hs, hc⟩ := List.mem_filter.1 hs
      cases he
      obtain ⟨u, hu⟩ := mem_node hn
      obtain ⟨m, hm, hmt⟩ := target_node R hu hs
      refine ⟨(R.nodes _).1 (List.mem_map.2 ⟨n, hn, rfl⟩), s.step, steps_fwd R hu hs, ?_⟩
      rw [← hmt]
      exact (way_cell R hv hm).1 hc
    · rintro ⟨hU, s, hs, hl⟩
      obtain ⟨n, hn, hnt⟩ := List.mem_map.1 ((R.nodes _).2 hU)
      dsimp only at hnt hs
      subst hnt
      obtain ⟨u, hu⟩ := mem_node hn
      obtain ⟨gs, hgs, hst, hpl⟩ := steps_bwd R hu hs
      obtain ⟨m, hm, hmt⟩ := target_node R hu hgs
      refine List.mem_flatMap.2 ⟨n, hn, List.mem_map.2 ⟨gs, List.mem_filter.2 ⟨hgs, ?_⟩, ?_⟩⟩
      · refine (way_cell R hv hm).2 ?_
        rw [hmt, hst]
        exact hl
      · rw [hpl]

end Plain

theorem ways_unique {t : base.Ty} {n m : Nat} (h : Ways base inp T t n)
    (h' : Ways base inp T t m) : n = m := by
  classical
  obtain ⟨l, h1, h2, rfl⟩ := h
  obtain ⟨l', h1', h2', rfl⟩ := h'
  exact Nat.le_antisymm
    (List.Nodup.length_le_of_subset h1 fun w hw => (h2' w).2 ((h2 w).1 hw))
    (List.Nodup.length_le_of_subset h1' fun w hw => (h2 w).2 ((h2' w).1 hw))

end CarryLimit

end Kernel
