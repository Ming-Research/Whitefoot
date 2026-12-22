import Whitefoot.CarriedLimitSearch

/-!
# The pruned paths of the limit on carried invariants

`levelsC` keeps the prefixes that can still reach a declared invariant and
gives the invariants of all of them (`levels_eq`), `completeC` gives the first
of those from a prefix (`compl_head`), and `overC` decides whether they are
more than a number (`over_spec`).
-/

namespace Kernel

namespace CarryLimit

open Carry

theorem flatMapC_val {α β : Type} (k : Counter) (f : α → Counted (List β)) :
    ∀ l : List α, (flatMapC k f l).val = l.flatMap fun a => (f a).val
  | [] => rfl
  | a :: l => by
    show (f a).val ++ (flatMapC k f l).val = _
    rw [flatMapC_val k f l, List.flatMap_cons]

variable {Ty : Type} {g : CarryGraph Ty}

/-- What the paths read of a graph: steps lead to its nodes, a subscript
alone costs one, and a node's steps are in the order of their places. -/
structure Sound (g : CarryGraph Ty) : Prop where
  targets : Targets g
  costs : ∀ v, ∀ s ∈ g.stepsAt v, s.cost = if s.step.isIndex then 1 else 0
  placed : ∀ v, (g.stepsAt v).Pairwise fun a b => a.place < b.place

/-- A prefix as the walk from the root builds it. -/
structure Fine (n : Nat) (p : Prefix Ty) : Prop where
  clean : Clean n (p.last :: p.before)
  cap : p.left + subscriptsOf p.rpath = 2
  len : p.before.length = p.rpath.length
  root : (p.rpath = [] ∧ p.last = 0) ∨ (p.rpath ≠ [] ∧ 0 ∈ p.before)

theorem Fine.last_lt {n : Nat} {p : Prefix Ty} (h : Fine n p) : p.last < n :=
  h.clean.2 _ (List.mem_cons.2 (Or.inl rfl))

theorem Fine.last_new {n : Nat} {p : Prefix Ty} (h : Fine n p) : p.last ∉ p.before :=
  (List.nodup_cons.1 h.clean.1).1

theorem Fine.left_le {n : Nat} {p : Prefix Ty} (h : Fine n p) : p.left ≤ 2 := by
  have := h.cap
  omega

theorem Fine.before {n : Nat} {p : Prefix Ty} (h : Fine n p) : Clean n p.before :=
  ⟨(List.nodup_cons.1 h.clean.1).2, fun x hx => h.clean.2 x (List.mem_cons.2 (Or.inr hx))⟩

theorem root_fine {n : Nat} (hn : 0 < n) : Fine n (rootPrefix Ty) where
  clean := ⟨by simp [rootPrefix], by intro x hx; simp [rootPrefix] at hx; omega⟩
  cap := rfl
  len := rfl
  root := Or.inl ⟨rfl, rfl⟩

theorem Fine.take (hg : Sound g) {p : Prefix Ty} (h : Fine g.size p) {s : GStep Ty}
    (hs : s ∈ g.stepsAt p.last) (hc : s.cost ≤ p.left) (hn : s.to ∉ p.last :: p.before) :
    Fine g.size (p.take s) where
  clean := h.clean.cons (hg.targets _ s hs) hn
  cap := by
    have h1 := subscriptsOf_append [(s.place, s.step)] p.rpath
    have h2 := subscriptsOf_single s.place s.step
    have h3 := hg.costs _ s hs
    have h4 := h.cap
    show p.left - s.cost + subscriptsOf ((s.place, s.step) :: p.rpath) = 2
    rw [show (s.place, s.step) :: p.rpath = [(s.place, s.step)] ++ p.rpath from rfl, h1, h2, ← h3]
    omega
  len := by
    show (p.last :: p.before).length = ((s.place, s.step) :: p.rpath).length
    rw [List.length_cons, List.length_cons, h.len]
  root := by
    refine Or.inr ⟨by simp [Prefix.take], ?_⟩
    show 0 ∈ p.last :: p.before
    rcases h.root with ⟨-, h0⟩ | ⟨-, h0⟩
    · exact List.mem_cons.2 (Or.inl h0.symm)
    · exact List.mem_cons.2 (Or.inr h0)

/-- A prefix that can still reach a declared invariant. -/
def Alive (g : CarryGraph Ty) (p : Prefix Ty) : Prop := ∃ n, Walk g p.before p.last p.left n

/-- A prefix with its distance from the nearest invariant it can reach. -/
def Near (g : CarryGraph Ty) (q : Nat × Prefix Ty) : Prop :=
  Fine g.size q.2 ∧ MinWalk g q.2.before q.2.last q.2.left q.1

/-! ## The children of a prefix -/

/-- The paths one step longer that can still reach an invariant. -/
def kids (g : CarryGraph Ty) (p : Prefix Ty) : List (Nat × Prefix Ty) := (kidsC g p).val

/-- Every path one step longer. -/
def allKids (g : CarryGraph Ty) (p : Prefix Ty) : List (Prefix Ty) :=
  (g.stepsAt p.last).filterMap fun s =>
    if s.cost ≤ p.left ∧ s.to ∉ p.last :: p.before then some (p.take s) else none

theorem child_eq_some (hg : Sound g) {p : Prefix Ty} (hp : Fine g.size p) {s : GStep Ty}
    (hs : s ∈ g.stepsAt p.last) {q : Nat × Prefix Ty} :
    childOf (searchTable g (p.last :: p.before)) p s = some q ↔
      s.cost ≤ p.left ∧ q.2 = p.take s ∧
        MinWalk g (p.last :: p.before) s.to (p.left - s.cost) q.1 := by
  have hle := hp.left_le
  have hspec := fun n => search_spec (n := n) (c := p.left - s.cost) hg.targets hp.clean
    (hg.targets _ s hs) (by omega)
  unfold childOf
  by_cases hc : s.cost ≤ p.left
  · rw [ite_eq_left hc]
    constructor
    · intro h
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨hc, rfl, (hspec m).1 hm⟩
    · rintro ⟨-, h2, h3⟩
      rw [(hspec q.1).2 h3]
      show some (q.1, p.take s) = some q
      rw [← h2]
  · rw [ite_eq_right hc]
    constructor
    · intro h
      cases h
    · rintro ⟨h, -⟩
      exact absurd h hc

theorem mem_kids (hg : Sound g) {p : Prefix Ty} (hp : Fine g.size p) {q : Nat × Prefix Ty} :
    q ∈ kids g p ↔ ∃ s ∈ g.stepsAt p.last, s.cost ≤ p.left ∧ q.2 = p.take s ∧
      MinWalk g (p.last :: p.before) s.to (p.left - s.cost) q.1 := by
  show q ∈ (g.stepsAt p.last).filterMap _ ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, (child_eq_some hg hp hs).1 h⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, (child_eq_some hg hp hs).2 h⟩

theorem kids_near (hg : Sound g) {p : Prefix Ty} (hp : Fine g.size p) {q : Nat × Prefix Ty}
    (hq : q ∈ kids g p) : Near g q := by
  obtain ⟨m, q⟩ := q
  obtain ⟨s, hs, hc, h2, hm⟩ := (mem_kids hg hp).1 hq
  dsimp only at h2 hm
  subst h2
  exact ⟨hp.take hg hs hc hm.1.not_mem, hm⟩

/-- A child's walk, with the step to it, is a walk of the prefix. -/
theorem kid_walk (hg : Sound g) {p : Prefix Ty} (hp : Fine g.size p) {q : Nat × Prefix Ty}
    (hq : q ∈ kids g p) : Walk g p.before p.last p.left (q.1 + 1) := by
  obtain ⟨s, hs, hc, -, hm⟩ := (mem_kids hg hp).1 hq
  exact .step hp.last_new hs hc (hm.1.mono_block fun x hx => List.mem_cons.2 (Or.inr hx))

/-- A child is kept exactly when it can still reach an invariant. -/
theorem kids_alive (hg : Sound g) {p : Prefix Ty} (hp : Fine g.size p) (alive : Prefix Ty → Bool)
    (halive : ∀ p, alive p = true ↔ Alive g p) :
    (kids g p).map (·.2) = (allKids g p).filter alive := by
  show ((g.stepsAt p.last).filterMap _).map _ = _
  refine filterMap_filter_of ?_
  intro s hs
  show (childOf (searchTable g (p.last :: p.before)) p s).map (·.2) = _
  cases h : childOf (searchTable g (p.last :: p.before)) p s with
  | some q =>
    obtain ⟨hc, h2, hm⟩ := (child_eq_some hg hp hs).1 h
    rw [ite_eq_left ⟨hc, hm.1.not_mem⟩]
    have : alive (p.take s) = true := (halive _).2 ⟨q.1, hm.1⟩
    show some q.2 = if alive (p.take s) = true then some (p.take s) else none
    rw [ite_eq_left this, h2]
  | none =>
    show none = _
    by_cases hc : s.cost ≤ p.left ∧ s.to ∉ p.last :: p.before
    · rw [ite_eq_left hc]
      show none = if alive (p.take s) = true then some (p.take s) else none
      rw [ite_eq_right]
      intro ha
      obtain ⟨n, hn⟩ := (halive _).1 ha
      obtain ⟨m, -, hm⟩ := exists_min n hn
      have := (child_eq_some hg hp hs (q := (m, p.take s))).2 ⟨hc.1, rfl, hm⟩
      rw [h] at this
      cases this
    · rw [ite_eq_right hc]
      rfl

theorem mem_allKids {p q : Prefix Ty} : q ∈ allKids g p ↔
    ∃ s ∈ g.stepsAt p.last, (s.cost ≤ p.left ∧ s.to ∉ p.last :: p.before) ∧ q = p.take s := by
  unfold allKids
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    by_cases hc : s.cost ≤ p.left ∧ s.to ∉ p.last :: p.before
    · rw [ite_eq_left hc] at h
      cases h
      exact ⟨s, hs, hc, rfl⟩
    · rw [ite_eq_right hc] at h
      cases h
  · rintro ⟨s, hs, hc, rfl⟩
    exact ⟨s, hs, ite_eq_left hc⟩

theorem allKids_fine (hg : Sound g) {p q : Prefix Ty} (hp : Fine g.size p) (hq : q ∈ allKids g p) :
    Fine g.size q := by
  obtain ⟨s, hs, ⟨hc, hn⟩, rfl⟩ := mem_allKids.1 hq
  exact hp.take hg hs hc hn

theorem kid_alive {p q : Prefix Ty} (hp : Fine g.size p) (hq : q ∈ allKids g p)
    (ha : Alive g q) : Alive g p := by
  obtain ⟨s, hs, ⟨hc, -⟩, rfl⟩ := mem_allKids.1 hq
  obtain ⟨n, hn⟩ := ha
  exact ⟨n + 1, .step hp.last_new hs hc
    (Walk.mono_block (fun x hx => List.mem_cons.2 (Or.inr hx)) hn)⟩

/-! ## The invariants of a prefix -/

theorem mem_hitsOf {p : Prefix Ty} {h : Hit Ty} : h ∈ hitsOf g p ↔
    ∃ n, g.nodes[p.last]? = some n ∧ ∃ d ∈ n.decls, d.need ≤ p.left ∧
      h = { rpath := p.rpath, node := p.last, owner := n.ty, rank := d.rank, inv := d.inv } := by
  unfold hitsOf
  cases hn : g.nodes[p.last]? with
  | none => simp
  | some n =>
    show h ∈ n.decls.filterMap _ ↔ _
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨d, hd, h⟩
      by_cases hc : d.need ≤ p.left
      · rw [ite_eq_left hc] at h
        cases h
        exact ⟨n, rfl, d, hd, hc, rfl⟩
      · rw [ite_eq_right hc] at h
        cases h
    · rintro ⟨n', hn', d, hd, hc, rfl⟩
      cases hn'
      exact ⟨d, hd, ite_eq_left hc⟩

theorem hits_walk {n : Nat} {p : Prefix Ty} (hp : Fine n p) {h : Hit Ty} (hh : h ∈ hitsOf g p) :
    Walk g p.before p.last p.left 0 := by
  obtain ⟨n, hn, d, hd, hc, -⟩ := mem_hitsOf.1 hh
  refine .hit hp.last_new (d := d) ?_ hc
  unfold CarryGraph.declsAt
  rw [hn]
  exact hd

theorem walk_hits {p : Prefix Ty} (hw : Walk g p.before p.last p.left 0) :
    ∃ h, h ∈ hitsOf g p := by
  cases hw with
  | @hit _ _ d _ hd hc =>
    unfold CarryGraph.declsAt at hd
    cases hn : g.nodes[p.last]? with
    | none => rw [hn] at hd; simp at hd
    | some n =>
      rw [hn] at hd
      exact ⟨_, mem_hitsOf.2 ⟨n, hn, d, hd, hc, rfl⟩⟩

theorem hits_rpath {p : Prefix Ty} {h : Hit Ty} (hh : h ∈ hitsOf g p) : h.rpath = p.rpath := by
  obtain ⟨n, -, d, -, -, rfl⟩ := mem_hitsOf.1 hh
  rfl

/-! ## Levels -/

/-- The invariants on every path of `n` lengths from a level on. -/
def allHits (g : CarryGraph Ty) : Nat → List (Prefix Ty) → List (Hit Ty)
  | 0, _ => []
  | n + 1, ps => ps.flatMap (hitsOf g) ++ allHits g n (ps.flatMap (allKids g))

/-- The invariants `levelsC` gives. -/
def levels (g : CarryGraph Ty) (n : Nat) (qs : List (Nat × Prefix Ty)) : List (Hit Ty) :=
  (levelsC g n qs).val

theorem levels_succ (n : Nat) (qs : List (Nat × Prefix Ty)) :
    levels g (n + 1) qs =
      qs.flatMap (fun q => hitsOf g q.2) ++ levels g n (qs.flatMap fun q => kids g q.2) := by
  show (flatMapC _ _ qs).val ++ (levelsC g n (flatMapC _ _ qs).val).val = _
  rw [flatMapC_val, flatMapC_val]
  rfl

/-- Dropping the prefixes that can reach no invariant loses none. -/
theorem levels_eq (hg : Sound g) (alive : Prefix Ty → Bool)
    (halive : ∀ p, alive p = true ↔ Alive g p) :
    ∀ (n : Nat) (qs : List (Nat × Prefix Ty)) (ps : List (Prefix Ty)),
      (∀ p ∈ ps, Fine g.size p) → qs.map (·.2) = ps.filter alive →
      levels g n qs = allHits g n ps
  | 0, _, _, _, _ => rfl
  | n + 1, qs, ps, hps, hq => by
    have hdead : ∀ p ∈ ps, alive p = false → ¬ Alive g p := by
      intro p _ hp ha
      rw [(halive p).2 ha] at hp
      cases hp
    have h1 : qs.flatMap (fun q => hitsOf g q.2) = ps.flatMap (hitsOf g) := by
      rw [← flatMap_of_map (fun q : Nat × Prefix Ty => q.2) (hitsOf g), hq]
      refine flatMap_filter_of ?_
      intro p hp hpa
      refine List.eq_nil_iff_forall_not_mem.2 ?_
      intro h hh
      exact hdead p hp hpa ⟨0, hits_walk (hps p hp) hh⟩
    have h2 : (qs.flatMap fun q => kids g q.2).map (·.2) =
        (ps.flatMap (allKids g)).filter alive := by
      rw [map_flatMap, ← flatMap_of_map (fun q : Nat × Prefix Ty => q.2)
        (fun p => (kids g p).map (·.2)), hq, filter_of_flatMap]
      rw [← flatMap_filter_of (p := alive) (f := fun p => (allKids g p).filter alive)]
      · refine flatMap_congr_mem ?_
        intro p hp
        exact kids_alive hg (hps p (List.mem_filter.1 hp).1) alive halive
      · intro p hp hpa
        refine List.filter_eq_nil_iff.2 ?_
        intro q hqk hqa
        exact hdead p hp hpa (kid_alive (hps p hp) hqk ((halive q).1 hqa))
    rw [levels_succ, h1, levels_eq hg alive halive n _ _ ?_ h2]
    · rfl
    · intro q hq
      obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.1 hq
      exact allKids_fine hg (hps p hp) hqp

theorem allHits_nil : ∀ n, allHits g n [] = []
  | 0 => rfl
  | n + 1 => allHits_nil n

/-- Levels longer than the graph has nodes are empty. -/
theorem allHits_long (hg : Sound g) : ∀ (n k d : Nat) (ps : List (Prefix Ty)),
    (∀ p ∈ ps, Fine g.size p ∧ p.before.length + 1 = d) → g.size < d + n →
    allHits g (n + k) ps = allHits g n ps
  | 0, k, d, ps, hps, hd => by
    have : ps = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 ?_
      intro p hp
      obtain ⟨hf, hl⟩ := hps p hp
      have := hf.clean.length
      rw [List.length_cons] at this
      omega
    rw [this, allHits_nil, allHits_nil]
  | n + 1, k, d, ps, hps, hd => by
    rw [Nat.add_right_comm n 1 k]
    show _ ++ allHits g (n + k) _ = _ ++ allHits g n _
    rw [allHits_long hg n k (d + 1) _ _ (by omega)]
    intro q hq
    obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.1 hq
    obtain ⟨hf, hl⟩ := hps p hp
    refine ⟨allKids_fine hg hf hqp, ?_⟩
    obtain ⟨s, -, -, rfl⟩ := mem_allKids.1 hqp
    show (p.last :: p.before).length + 1 = d + 1
    rw [List.length_cons, hl]

/-- The start of the pruned levels: the root's empty path, or nothing where
it reaches no invariant. -/
theorem start_spec (hg : Sound g) (h0 : 0 < g.size) :
    ((startC g).val = [] ∧ ¬ Alive g (rootPrefix Ty)) ∨
      ∃ m, (startC g).val = [(m, rootPrefix Ty)] ∧ Near g (m, rootPrefix Ty) := by
  have hB : Clean g.size [] := ⟨by simp, by simp⟩
  have hspec := fun n => search_spec (n := n) hg.targets hB h0 (Nat.le_refl 2)
  have hval : (startC g).val = match cell (searchTable g []) 0 2 with
    | some m => [(m, rootPrefix Ty)]
    | none => [] := rfl
  rw [hval]
  cases hc : cell (searchTable g []) 0 2 with
  | none =>
    refine Or.inl ⟨rfl, ?_⟩
    rintro ⟨n, hn⟩
    obtain ⟨m, -, hm⟩ := exists_min n hn
    rw [(hspec m).2 hm] at hc
    cases hc
  | some m => exact Or.inr ⟨m, rfl, root_fine h0, (hspec m).1 hc⟩

/-- Every carried invariant of a graph's root. -/
def rootHits (g : CarryGraph Ty) : List (Hit Ty) := allHits g g.size [rootPrefix Ty]

theorem start_levels (hg : Sound g) (h0 : 0 < g.size) :
    levels g g.size (startC g).val = rootHits g := by
  classical
  refine levels_eq hg (fun p => decide (Alive g p)) (fun p => by simp) _ _ [rootPrefix Ty] ?_ ?_
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact root_fine h0
  · rcases start_spec hg h0 with ⟨h, ha⟩ | ⟨m, h, hn⟩
    · rw [h]
      simp [ha]
    · have ha : Alive g (rootPrefix Ty) := ⟨m, hn.2.1⟩
      rw [h]
      simp [ha]

/-! ## Completions -/

/-- `completeC` with a table of its own at each step. -/
def compl (g : CarryGraph Ty) : Nat → Prefix Ty → Option (Hit Ty)
  | 0, p => (hitsOf g p).head?
  | m + 1, p => ((kids g p).find? fun q => q.1 == m).bind fun q => compl g m q.2

/-- One table serves every step of a completion. -/
theorem follow_eq (hg : Sound g) {B : List Nat} (hB : Clean g.size B) :
    ∀ (m : Nat) (p : Prefix Ty) (Y : List Nat), Near g (m, p) → p.before = Y ++ B →
      MinWalk g B p.last p.left m →
      (∀ x ∈ Y, ∀ c' ≤ p.left, ∀ n ≤ m, ¬ Walk g B x c' n) →
      (followC g (searchTable g B) m p).val = compl g m p
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, p, Y, hp, hY, hm, hfar => by
    have hf : Fine g.size p := hp.1
    have hle := hf.left_le
    have hown : MinWalk g p.before p.last p.left (m + 1) := hp.2
    have hsame : ∀ s ∈ g.stepsAt p.last, s.cost ≤ p.left →
        (MinWalk g B s.to (p.left - s.cost) m ↔
          MinWalk g (p.last :: p.before) s.to (p.left - s.cost) m) := by
      intro s hs hc
      have hback : ∀ n, Walk g (p.last :: p.before) s.to (p.left - s.cost) n →
          Walk g B s.to (p.left - s.cost) n := by
        intro n hn
        refine hn.mono_block fun x hx => List.mem_cons.2 (Or.inr ?_)
        rw [hY]
        exact List.mem_append.2 (Or.inr hx)
      constructor
      · intro h
        refine ⟨?_, fun n hn hw => h.2 n hn (hback n hw)⟩
        rw [hY]
        refine avoid_all (Y := p.last :: Y) h.1 ?_
        intro x hx c' hc' n hn hw
        have hc'' : c' ≤ p.left := Nat.le_trans hc' (Nat.sub_le _ _)
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hm.2 n (by omega) (hw.mono_cap hc'')
        · exact hfar x hx c' hc'' n (by omega) hw
      · intro h
        exact ⟨hback m h.1, fun n hn hw => hm.2 (n + 1) (by omega) (.step hm.1.not_mem hs hc hw)⟩
    have hfind : (kids g p).find? (fun q => q.1 == m) =
        ((g.stepsAt p.last).find? fun s => decide (s.cost ≤ p.left) &&
          cell (searchTable g B) s.to (p.left - s.cost) == some m).bind
            (childOf (searchTable g (p.last :: p.before)) p) := by
      refine find_filterMap_of ?_
      intro s hs
      have hspec := search_spec (n := m) (c := p.left - s.cost) hg.targets hB
        (hg.targets _ s hs) (by omega)
      constructor
      · intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        exact ⟨(m, p.take s), (child_eq_some hg hf hs).2
          ⟨h.1, rfl, (hsame s hs h.1).1 (hspec.1 h.2)⟩, by simp⟩
      · rintro ⟨q, hq, hqm⟩
        rw [beq_iff_eq] at hqm
        obtain ⟨hc, -, hmin⟩ := (child_eq_some hg hf hs).1 hq
        rw [hqm] at hmin
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨hc, hspec.2 ((hsame s hs hc).2 hmin)⟩
    show (Counted.val (match (g.stepsAt p.last).find? fun s => decide (s.cost ≤ p.left) &&
        cell (searchTable g B) s.to (p.left - s.cost) == some m with
      | none => pure none
      | some s => followC g (searchTable g B) m (p.take s))) = _
    show _ = ((kids g p).find? fun q => q.1 == m).bind fun q => compl g m q.2
    rw [hfind]
    cases hs : (g.stepsAt p.last).find? fun s => decide (s.cost ≤ p.left) &&
        cell (searchTable g B) s.to (p.left - s.cost) == some m with
    | none => rfl
    | some s =>
      have hmem := List.mem_of_find?_eq_some hs
      have hprop := List.find?_some hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hprop
      have hmB := (search_spec hg.targets hB (hg.targets _ s hmem) (by omega)).1 hprop.2
      have hmo := (hsame s hmem hprop.1).1 hmB
      have hchild := (child_eq_some hg hf hmem (q := (m, p.take s))).2 ⟨hprop.1, rfl, hmo⟩
      show (followC g (searchTable g B) m (p.take s)).val =
        ((childOf (searchTable g (p.last :: p.before)) p s).bind fun q => compl g m q.2)
      rw [hchild]
      show _ = compl g m (p.take s)
      refine follow_eq hg hB m (p.take s) (p.last :: Y)
        ⟨hf.take hg hmem hprop.1 hmo.1.not_mem, hmo⟩ ?_ hmB ?_
      · show p.last :: p.before = p.last :: Y ++ B
        rw [hY]
        rfl
      · intro x hx c' hc' n hn hw
        have hc'' : c' ≤ p.left := Nat.le_trans hc' (Nat.sub_le _ _)
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hm.2 n (by omega) (hw.mono_cap hc'')
        · exact hfar x hx c' hc'' n (by omega) hw

theorem complete_eq (hg : Sound g) {q : Nat × Prefix Ty} (hq : Near g q) :
    (completeC g q.1 q.2).val = compl g q.1 q.2 :=
  follow_eq hg hq.1.before q.1 q.2 [] hq rfl hq.2 (by simp)

/-- A child one nearer exists below each prefix that is not at an
invariant. -/
theorem kid_nearer (hg : Sound g) {m : Nat} {p : Prefix Ty} (hp : Near g (m + 1, p)) :
    ∃ q ∈ kids g p, q.1 = m := by
  obtain ⟨s, hs, hc, hm⟩ := min_child hp.2
  exact ⟨(m, p.take s), (mem_kids hg hp.1).2 ⟨s, hs, hc, rfl, hm⟩, rfl⟩

/-- A completion is an invariant on a path that extends the prefix, and one
of those the levels from the prefix give. -/
theorem compl_spec (hg : Sound g) : ∀ (m : Nat) (p : Prefix Ty), Near g (m, p) →
    ∃ h, compl g m p = some h ∧ (∃ e, h.rpath = e ++ p.rpath) ∧
      ∀ n, m < n → ∀ qs : List (Nat × Prefix Ty), (m, p) ∈ qs → h ∈ levels g n qs
  | 0, p, hp => by
    obtain ⟨h', hh'⟩ := walk_hits hp.2.1
    cases hhs : hitsOf g p with
    | nil => rw [hhs] at hh'; simp at hh'
    | cons h hs =>
      have hmem : h ∈ hitsOf g p := by rw [hhs]; exact List.mem_cons.2 (Or.inl rfl)
      refine ⟨h, ?_, ⟨[], hits_rpath hmem⟩, ?_⟩
      · show (hitsOf g p).head? = some h
        rw [hhs]
        rfl
      · intro n hn qs hqs
        obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [levels_succ]
        exact List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨(0, p), hqs, hmem⟩))
  | m + 1, p, hp => by
    obtain ⟨q', hq', hqm'⟩ := kid_nearer hg hp
    cases hfind : (kids g p).find? fun q => q.1 == m with
    | none =>
      have := List.find?_eq_none.1 hfind q' hq'
      simp [hqm'] at this
    | some q =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hqm := List.find?_some hfind
      rw [beq_iff_eq] at hqm
      obtain ⟨j, q⟩ := q
      dsimp only at hqm
      subst hqm
      obtain ⟨h, hh, ⟨e, he⟩, hin⟩ := compl_spec hg j q (kids_near hg hp.1 hmem)
      obtain ⟨s, -, -, hqs, -⟩ := (mem_kids hg hp.1).1 hmem
      dsimp only at hqs
      refine ⟨h, ?_, ⟨e ++ [(s.place, s.step)], ?_⟩, ?_⟩
      · show ((kids g p).find? fun q => q.1 == j).bind _ = _
        rw [hfind]
        exact hh
      · rw [he, hqs, List.append_assoc]
        rfl
      · intro n hn qs hqs'
        obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [levels_succ]
        exact List.mem_append.2 (Or.inr (hin n (by omega) _
          (List.mem_flatMap.2 ⟨(j + 1, p), hqs', hmem⟩)))

/-- The first invariant the levels from some prefixes on give is the
completion of the first of the nearest prefixes. -/
theorem compl_head (hg : Sound g) : ∀ (m n : Nat) (qs : List (Nat × Prefix Ty)), m < n →
    (∀ q ∈ qs, Near g q ∧ m ≤ q.1) → (∃ q ∈ qs, q.1 = m) →
    (levels g n qs).head? = (qs.find? fun q => q.1 == m).bind fun q => compl g m q.2
  | m, 0, _, h, _, _ => absurd h (Nat.not_lt_zero m)
  | 0, n + 1, qs, _, hqs, hex => by
    rw [levels_succ]
    refine head_flatMap_of _ ?_ ?_ ?_
    · intro q hq hq0
      refine List.eq_nil_iff_forall_not_mem.2 ?_
      intro h hh
      have := (hqs q hq).1.2.le (hits_walk (hqs q hq).1.1 hh)
      have h0 : q.1 = 0 := by omega
      rw [h0] at hq0
      cases hq0
    · intro q hq hq0
      rw [beq_iff_eq] at hq0
      have hw := (hqs q hq).1.2.1
      rw [hq0] at hw
      obtain ⟨h, hh⟩ := walk_hits hw
      exact List.ne_nil_of_mem hh
    · obtain ⟨q, hq, hq0⟩ := hex
      exact ⟨q, hq, by rw [hq0]; rfl⟩
  | m + 1, n + 1, qs, hn, hqs, hex => by
    have hnohits : qs.flatMap (fun q => hitsOf g q.2) = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 ?_
      intro h hh
      obtain ⟨q, hq, hh⟩ := List.mem_flatMap.1 hh
      have h1 := (hqs q hq).1.2.le (hits_walk (hqs q hq).1.1 hh)
      have h2 := (hqs q hq).2
      omega
    have hnext : ∀ q ∈ qs, ∀ q' ∈ kids g q.2, q.1 ≤ q'.1 + 1 := by
      intro q hq q' hq'
      exact (hqs q hq).1.2.le (kid_walk hg (hqs q hq).1.1 hq')
    have hone : ∀ q ∈ qs, q.1 = m + 1 → ∃ q' ∈ kids g q.2, q'.1 = m := by
      intro q hq hqm
      have hnear := (hqs q hq).1
      obtain ⟨j, q⟩ := q
      dsimp only at hqm
      subst hqm
      exact kid_nearer hg hnear
    rw [levels_succ, hnohits, List.nil_append, compl_head hg m n _ (by omega)]
    · rw [find_flatMap_of (r := fun q : Nat × Prefix Ty => q.1 == m + 1), Option.bind_assoc]
      · rfl
      · intro q hq hqm q' hq'
        have h1 := hnext q hq q' hq'
        have h2 := (hqs q hq).2
        have h3 : q.1 ≠ m + 1 := by
          intro h
          rw [h] at hqm
          simp at hqm
        have h4 : q'.1 ≠ m := by omega
        simp [h4]
      · intro q hq hqm
        rw [beq_iff_eq] at hqm
        obtain ⟨q', hq', h⟩ := hone q hq hqm
        exact ⟨q', hq', by simp [h]⟩
    · intro q' hq'
      obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.1 hq'
      have h1 := hnext q hq q' hq'
      have h2 := (hqs q hq).2
      exact ⟨kids_near hg (hqs q hq).1.1 hq', by omega⟩
    · obtain ⟨q, hq, hqm⟩ := hex
      obtain ⟨q', hq', h⟩ := hone q hq hqm
      exact ⟨q', List.mem_flatMap.2 ⟨q, hq, hq'⟩, h⟩

/-- The completion of the root is the first of its invariants. -/
theorem root_compl (hg : Sound g) (h0 : 0 < g.size) {m : Nat}
    (hs : (startC g).val = [(m, rootPrefix Ty)]) (hn : Near g (m, rootPrefix Ty)) :
    (completeC g m (rootPrefix Ty)).val = (rootHits g).head? := by
  have hlt := min_lt hg.targets m hn.1.before hn.1.last_lt hn.2
  rw [complete_eq hg hn, ← start_levels hg h0, hs,
    compl_head hg m g.size [(m, rootPrefix Ty)] (by omega)]
  · simp
  · intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact ⟨hn, Nat.le_refl _⟩
  · exact ⟨_, List.mem_singleton.2 rfl, rfl⟩

/-! ## Counting -/

/-- A level: prefixes of one length, no two the same. -/
structure Level (g : CarryGraph Ty) (d : Nat) (qs : List (Nat × Prefix Ty)) : Prop where
  near : ∀ q ∈ qs, Near g q
  len : ∀ q ∈ qs, q.2.before.length + 1 = d
  apart : qs.Pairwise fun a b => a.2.rpath ≠ b.2.rpath

theorem level_next (hg : Sound g) {d : Nat} {qs : List (Nat × Prefix Ty)} (h : Level g d qs) :
    Level g (d + 1) (qs.flatMap fun q => kids g q.2) where
  near := by
    intro q' hq'
    obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.1 hq'
    exact kids_near hg (h.near q hq).1 hq'
  len := by
    intro q' hq'
    obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.1 hq'
    obtain ⟨s, -, -, h2, -⟩ := (mem_kids hg (h.near q hq).1).1 hq'
    rw [h2]
    show (q.2.last :: q.2.before).length + 1 = d + 1
    rw [List.length_cons, h.len q hq]
  apart := by
    refine pairwise_flatMap_of ?_ ?_ h.apart
    · intro q hq
      have hf := (h.near q hq).1
      show ((g.stepsAt q.2.last).filterMap _).Pairwise _
      refine pairwise_filterMap_of (R := fun a b : GStep Ty => a.place < b.place ∧
        (a ∈ g.stepsAt q.2.last ∧ b ∈ g.stepsAt q.2.last)) ?_ ?_
      · rintro a b x y ⟨hab, ha, hb⟩ hx hy he
        rw [((child_eq_some hg hf ha).1 hx).2.1, ((child_eq_some hg hf hb).1 hy).2.1] at he
        simp only [Prefix.take, List.cons.injEq, Prod.mk.injEq] at he
        omega
      · exact pairwise_imp_mem (fun a ha b hb h => ⟨h, ha, hb⟩) (hg.placed _)
    · intro a ha a' ha' haa' b hb b' hb' he
      obtain ⟨s, -, -, h2, -⟩ := (mem_kids hg (h.near a ha).1).1 hb
      obtain ⟨s', -, -, h2', -⟩ := (mem_kids hg (h.near a' ha').1).1 hb'
      rw [h2, h2'] at he
      simp only [Prefix.take, List.cons.injEq] at he
      exact haa' he.2

theorem level_empty {d : Nat} {qs : List (Nat × Prefix Ty)} (h : Level g d qs) (hd : g.size < d) :
    qs = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 ?_
  intro q hq
  have h1 := (h.near q hq).1.clean.length
  have h2 := h.len q hq
  rw [List.length_cons] at h1
  omega

/-- Completions of a level's prefixes: one each, no two the same, among the
invariants the levels from it give. -/
theorem level_completions (hg : Sound g) {d n : Nat} {qs : List (Nat × Prefix Ty)}
    (h : Level g d qs) (hn : g.size < d + n) (rs : List (Nat × Prefix Ty)) (hrs : rs.Sublist qs) :
    (rs.flatMap fun q => (completeC g q.1 q.2).val.toList).length = rs.length ∧
      (rs.flatMap fun q => (completeC g q.1 q.2).val.toList).Nodup ∧
      ∀ x ∈ rs.flatMap fun q => (completeC g q.1 q.2).val.toList, x ∈ levels g n qs := by
  have hmem : ∀ q ∈ rs, q ∈ qs := fun q hq => hrs.subset hq
  have hone : ∀ q ∈ rs, ∃ x, (completeC g q.1 q.2).val = some x ∧
      (∃ e, x.rpath = e ++ q.2.rpath) ∧ x ∈ levels g n qs := by
    intro q hq
    have hnear := h.near q (hmem q hq)
    obtain ⟨x, hx, he, hin⟩ := compl_spec hg q.1 q.2 hnear
    refine ⟨x, (complete_eq hg hnear).trans hx, he, hin n ?_ qs (hmem q hq)⟩
    have h1 := min_lt hg.targets q.1 hnear.1.before hnear.1.last_lt hnear.2
    have h2 := h.len q (hmem q hq)
    omega
  refine ⟨?_, ?_, ?_⟩
  · clear hrs hmem
    induction rs with
    | nil => rfl
    | cons q rs ih =>
      obtain ⟨x, hx, -⟩ := hone q (List.mem_cons.2 (Or.inl rfl))
      rw [List.flatMap_cons, List.length_append, ih fun q hq => hone q (List.mem_cons.2 (Or.inr hq)),
        hx, List.length_cons]
      show 1 + _ = _
      omega
  · refine pairwise_flatMap_of (R := fun a b : Nat × Prefix Ty => a.2.rpath ≠ b.2.rpath) ?_ ?_
      (h.apart.sublist hrs)
    · intro q _
      cases (completeC g q.1 q.2).val <;> simp
    · intro a ha b hb hab x hx y hy hxy
      obtain ⟨x', hx', ⟨e, he⟩, -⟩ := hone a ha
      obtain ⟨y', hy', ⟨e', he'⟩, -⟩ := hone b hb
      rw [hx'] at hx
      rw [hy'] at hy
      simp only [Option.toList_some, List.mem_singleton] at hx hy
      subst hx hy hxy
      rw [he] at he'
      refine hab (List.append_inj_right' he' ?_)
      have h1 := (h.near a (hmem a ha)).1.len
      have h2 := (h.near b (hmem b hb)).1.len
      have h3 := h.len a (hmem a ha)
      have h4 := h.len b (hmem b hb)
      omega
  · intro x hx
    obtain ⟨q, hq, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨x', hx', -, hin⟩ := hone q hq
    rw [hx'] at hx
    simp only [Option.toList_some, List.mem_singleton] at hx
    subst hx
    exact hin

/-- A level has no more prefixes than the levels from it give invariants. -/
theorem level_le (hg : Sound g) {d n : Nat} {qs : List (Nat × Prefix Ty)}
    (h : Level g d qs) (hn : g.size < d + n) : qs.length ≤ (levels g n qs).length := by
  classical
  obtain ⟨h1, h2, h3⟩ := level_completions hg h hn qs (List.Sublist.refl _)
  rw [← h1]
  exact List.Nodup.length_le_of_subset h2 fun x hx => h3 x hx

/-- What `overC` returns: nothing where there are at most `a` items, and
`a + 1` of them otherwise. -/
def OverSpec (a : Nat) (all : List (Hit Ty)) : Option (List (Hit Ty)) → Prop
  | none => all.length ≤ a
  | some ws => ws.length = a + 1 ∧ ws.Nodup ∧ ∀ h ∈ ws, h ∈ all

theorem witness_spec (hg : Sound g) {a d n : Nat} {found : List (Hit Ty)}
    {qs : List (Nat × Prefix Ty)} (h : Level g d qs) (hn : g.size < d + n)
    (hnd : (found ++ levels g n qs).Nodup) (hlt : a < found.length + qs.length) :
    OverSpec a (found ++ levels g n qs) (some (witnessC g a found qs).val) := by
  obtain ⟨h1, h2, h3⟩ := level_completions hg h hn (qs.take (a + 1 - found.length))
    (List.take_sublist _ _)
  have hval : (witnessC g a found qs).val = found.take (a + 1) ++
      (qs.take (a + 1 - found.length)).flatMap fun q => (completeC g q.1 q.2).val.toList := by
    show found.take (a + 1) ++ (flatMapC _ _ _).val = _
    rw [flatMapC_val]
    rfl
  have hnd' : List.Pairwise (· ≠ ·) (found ++ levels g n qs) := hnd
  rw [List.pairwise_append] at hnd'
  rw [hval]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, h1, List.length_take, List.length_take]
    omega
  · show List.Pairwise (· ≠ ·) _
    rw [List.pairwise_append]
    exact ⟨hnd'.1.sublist (List.take_sublist _ _), h2,
      fun x hx y hy => hnd'.2.2 x (List.mem_of_mem_take hx) y (h3 y hy)⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append.2 (Or.inl (List.mem_of_mem_take hx))
    · exact List.mem_append.2 (Or.inr (h3 x hx))

theorem over_spec (hg : Sound g) (a : Nat) : ∀ (n d : Nat) (found : List (Hit Ty))
    (qs : List (Nat × Prefix Ty)), Level g d qs → g.size < d + n →
    (found ++ levels g n qs).Nodup →
    OverSpec a (found ++ levels g n qs) (overC g a n found qs).val
  | 0, d, found, qs, h, hn, hnd => by
    have hval : (overC g a 0 found qs).val =
        (if a < found.length + qs.length then (do
          let ws ← witnessC g a found qs
          pure (some ws)) else pure none : Counted (Option (List (Hit Ty)))).val := rfl
    rw [hval]
    by_cases hlt : a < found.length + qs.length
    · rw [ite_eq_left hlt]
      exact witness_spec hg h hn hnd hlt
    · rw [ite_eq_right hlt]
      show (found ++ []).length ≤ a
      rw [List.append_nil]
      omega
  | n + 1, d, found, qs, h, hn, hnd => by
    have hval : (overC g a (n + 1) found qs).val =
        (if a < found.length + qs.length then (do
          let ws ← witnessC g a found qs
          pure (some ws)) else (do
          let hs ← flatMapC .pathCells (fun p => hitsC g p.2) qs
          let qs' ← flatMapC .pathCells (fun p => kidsC g p.2) qs
          let _ ← tick .pathCells found.length
          overC g a n (found ++ hs) qs') : Counted (Option (List (Hit Ty)))).val := rfl
    rw [hval]
    by_cases hlt : a < found.length + qs.length
    · rw [ite_eq_left hlt]
      exact witness_spec hg h hn hnd hlt
    · rw [ite_eq_right hlt]
      show OverSpec a _ (overC g a n (found ++ (flatMapC _ _ qs).val) (flatMapC _ _ qs).val).val
      rw [flatMapC_val, flatMapC_val]
      rw [levels_succ, ← List.append_assoc] at hnd ⊢
      exact over_spec hg a n (d + 1) _ _ (level_next hg h) (by omega) hnd

theorem OverSpec.iff {a : Nat} {all : List (Hit Ty)} {r : Option (List (Hit Ty))}
    (h : OverSpec a all r) : (r = none ↔ all.length ≤ a) := by
  classical
  cases r with
  | none => exact ⟨fun _ => h, fun _ => rfl⟩
  | some ws =>
    constructor
    · intro he
      cases he
    · intro hle
      obtain ⟨h1, h2, h3⟩ := h
      have := List.Nodup.length_le_of_subset h2 fun x hx => h3 x hx
      omega

theorem start_level (hg : Sound g) (h0 : 0 < g.size) : Level g 1 (startC g).val := by
  rcases start_spec hg h0 with ⟨h, -⟩ | ⟨m, h, hn⟩
  · rw [h]
    exact ⟨by simp, by simp, List.Pairwise.nil⟩
  · rw [h]
    refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
    · intro q hq
      rw [List.mem_singleton] at hq
      subst hq
      exact hn
    · intro q hq
      rw [List.mem_singleton] at hq
      subst hq
      rfl

/-- `overC` from the root decides whether the root carries more than `a`
invariants. -/
theorem root_over (hg : Sound g) (h0 : 0 < g.size) (hnd : (rootHits g).Nodup) (a : Nat) :
    OverSpec a (rootHits g) (overC g a g.size [] (startC g).val).val := by
  have h := over_spec hg a g.size 1 [] (startC g).val (start_level hg h0) (by omega)
    (by rw [List.nil_append, start_levels hg h0]; exact hnd)
  rwa [List.nil_append, start_levels hg h0] at h

end CarryLimit

end Kernel
