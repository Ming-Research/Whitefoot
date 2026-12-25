import Whitefoot.CarriedLimit
import Whitefoot.CarriedProofs

/-!
# The search behind the limit on carried invariants

What `searchTable` finds, and that a path finished by shortest walks is one
INV-2 allows.

A `Walk` goes from a node to a declared invariant that fits, off the nodes of
a prefix; it may return to a node of its own. A shortest one does not: from
the first node on, whatever a shortest walk visits is nearer than that node
(`avoid_all`), and more subscripts left never lengthen a shortest walk
(`Walk.mono_cap`). So the steps `followC` takes on the one table of a prefix
are those the table of each longer prefix would give (`follow_eq`).
-/

namespace Kernel

namespace CarryLimit

open Carry

/-! ## Lists -/

theorem nodup_index {α : Type} : ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} {a : α},
    l[i]? = some a → l[j]? = some a → i = j
  | [], _, i, _, _, h, _ => by simp at h
  | b :: l, hn, i, j, a, hi, hj => by
    have hn' := List.nodup_cons.1 hn
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        rw [List.getElem?_cons_succ] at hj
        subst hi
        exact absurd (List.mem_of_getElem? hj) hn'.1
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        exact absurd (List.mem_of_getElem? hi) hn'.1
      | succ j =>
        rw [List.getElem?_cons_succ] at hj
        rw [nodup_index hn'.2 hi hj]

/-- A map that keeps a list free of repetitions is injective on it. -/
theorem nodup_map_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, h, _, _ => by simp at h
  | c :: l, hn, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with ha' | ha'
    · rcases List.mem_cons.1 hb with hb' | hb'
      · rw [ha', hb']
      · exact absurd (List.mem_map.2 ⟨b, hb', by rw [← hab, ha']⟩) hn.1
    · rcases List.mem_cons.1 hb with hb' | hb'
      · exact absurd (List.mem_map.2 ⟨a, ha', by rw [hab, hb']⟩) hn.1
      · exact nodup_map_inj hn.2 ha' hb' hab

theorem nodup_of_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => by simp
  | c :: l, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.nodup_cons]
    exact ⟨fun h => hn.1 (List.mem_map.2 ⟨c, h, rfl⟩), nodup_of_map hn.2⟩

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (List.mem_cons.2 (Or.inl rfl)),
      filterMap_congr_mem fun b hb => h b (List.mem_cons.2 (Or.inr hb))]

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons.2 (Or.inl rfl)),
      flatMap_congr_mem fun b hb => h b (List.mem_cons.2 (Or.inr hb))]

theorem flatMap_of_map {α β γ : Type} (f : α → β) (h : β → List γ) :
    ∀ l : List α, (l.map f).flatMap h = l.flatMap fun a => h (f a)
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, flatMap_of_map f h l]

theorem filterMap_of_map {α β γ : Type} (f : α → β) (h : β → Option γ) :
    ∀ l : List α, (l.map f).filterMap h = l.filterMap fun a => h (f a)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, filterMap_of_map f h l]

theorem map_of_filterMap {α β γ : Type} (f : β → γ) (h : α → Option β) :
    ∀ l : List α, (l.filterMap h).map f = l.filterMap fun a => (h a).map f
  | [] => rfl
  | a :: l => by
    rw [List.filterMap_cons, List.filterMap_cons]
    cases h a with
    | none => exact map_of_filterMap f h l
    | some b =>
      show f b :: (l.filterMap h).map f = f b :: _
      rw [map_of_filterMap f h l]

theorem filter_of_flatMap {α β : Type} (p : β → Bool) (f : α → List β) :
    ∀ l : List α, (l.flatMap f).filter p = l.flatMap fun a => (f a).filter p
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, filter_of_flatMap p f l]

/-- Elements that give nothing may be left out of a `flatMap`. -/
theorem flatMap_filter_of {α β : Type} {p : α → Bool} {f : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, p a = false → f a = []) → (l.filter p).flatMap f = l.flatMap f
  | [], _ => rfl
  | a :: l, h => by
    have ih := flatMap_filter_of (l := l) fun b hb => h b (List.mem_cons.2 (Or.inr hb))
    cases hp : p a with
    | true => rw [List.filter_cons, ite_eq_left hp, List.flatMap_cons, List.flatMap_cons, ih]
    | false =>
      rw [List.filter_cons, ite_eq_right (by simp [hp]), List.flatMap_cons,
        h a (List.mem_cons.2 (Or.inl rfl)) hp, ih, List.nil_append]

/-- A `filterMap` whose results, mapped, are those of another that pass a
test. -/
theorem filterMap_filter_of {α β γ : Type} {f : α → Option β} {h : α → Option γ} {φ : β → γ}
    {p : γ → Bool} : ∀ {l : List α},
    (∀ a ∈ l, (f a).map φ = (h a).bind fun b => if p b = true then some b else none) →
      (l.filterMap f).map φ = (l.filterMap h).filter p
  | [], _ => rfl
  | a :: l, hh => by
    have ih := filterMap_filter_of (l := l) fun b hb => hh b (List.mem_cons.2 (Or.inr hb))
    have ha := hh a (List.mem_cons.2 (Or.inl rfl))
    rw [List.filterMap_cons, List.filterMap_cons]
    cases hha : h a with
    | none =>
      rw [hha] at ha
      cases hfa : f a with
      | none => exact ih
      | some b => rw [hfa] at ha; cases ha
    | some c =>
      rw [hha] at ha
      by_cases hc : p c = true
      · cases hfa : f a with
        | none =>
          rw [hfa] at ha
          simp [hc] at ha
        | some b =>
          rw [hfa] at ha
          simp only [Option.map_some, Option.bind_some, hc, ite_true, Option.some.injEq] at ha
          show φ b :: (l.filterMap f).map φ = (c :: l.filterMap h).filter p
          rw [List.filter_cons, ite_eq_left hc, ha, ih]
      · cases hfa : f a with
        | none =>
          show (l.filterMap f).map φ = (c :: l.filterMap h).filter p
          rw [List.filter_cons, ite_eq_right hc, ih]
        | some b =>
          rw [hfa] at ha
          simp [hc] at ha

/-- The first element a `filterMap` gives that passes a test, found among the
list's own elements. -/
theorem find_filterMap_of {α β : Type} {f : α → Option β} {r : β → Bool} {q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, q a = true ↔ ∃ b, f a = some b ∧ r b = true) →
      (l.filterMap f).find? r = (l.find? q).bind f
  | [], _ => rfl
  | a :: l, h => by
    have ih := find_filterMap_of (l := l) fun b hb => h b (List.mem_cons.2 (Or.inr hb))
    have ha := h a (List.mem_cons.2 (Or.inl rfl))
    rw [List.filterMap_cons, List.find?_cons]
    cases hq : q a with
    | true =>
      obtain ⟨b, hb, hr⟩ := ha.1 hq
      rw [hb]
      show (b :: l.filterMap f).find? r = f a
      rw [List.find?_cons, hr, hb]
    | false =>
      cases hf : f a with
      | none => exact ih
      | some b =>
        have hr : r b = false := by
          cases hr : r b with
          | false => rfl
          | true => rw [ha.2 ⟨b, hf, hr⟩] at hq; cases hq
        show (b :: l.filterMap f).find? r = (l.find? q).bind f
        rw [List.find?_cons, hr]
        exact ih

/-- The first element of a `flatMap` that passes a test, where exactly the
elements that pass another give one. -/
theorem find_flatMap_of {α β : Type} {f : α → List β} {r : α → Bool} {s : β → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, r a = false → ∀ b ∈ f a, s b = false) →
      (∀ a ∈ l, r a = true → ∃ b ∈ f a, s b = true) →
      (l.flatMap f).find? s = (l.find? r).bind fun a => (f a).find? s
  | [], _, _ => rfl
  | a :: l, h0, h1 => by
    have ih := find_flatMap_of (l := l) (fun b hb => h0 b (List.mem_cons.2 (Or.inr hb)))
      fun b hb => h1 b (List.mem_cons.2 (Or.inr hb))
    rw [List.flatMap_cons, List.find?_append, List.find?_cons, ih]
    cases hr : r a with
    | true =>
      obtain ⟨b, hb, hs⟩ := h1 a (List.mem_cons.2 (Or.inl rfl)) hr
      show ((f a).find? s).or _ = (f a).find? s
      cases hf : (f a).find? s with
      | none => exact absurd hs (List.find?_eq_none.1 hf b hb)
      | some c => rfl
    | false =>
      have hf : (f a).find? s = none := by
        rw [List.find?_eq_none]
        intro b hb
        rw [h0 a (List.mem_cons.2 (Or.inl rfl)) hr b hb]
        exact Bool.false_ne_true
      rw [hf]
      rfl

/-- The first element of a `flatMap`, where exactly the elements that pass a
test give any. -/
theorem head_flatMap_of {α β : Type} {f : α → List β} {r : α → Bool} (tail : List β) :
    ∀ {l : List α}, (∀ a ∈ l, r a = false → f a = []) → (∀ a ∈ l, r a = true → f a ≠ []) →
      (∃ a ∈ l, r a = true) →
      (l.flatMap f ++ tail).head? = (l.find? r).bind fun a => (f a).head?
  | [], _, _, h => by
    obtain ⟨a, ha, -⟩ := h
    simp at ha
  | a :: l, h0, h1, h => by
    rw [List.flatMap_cons, List.find?_cons]
    cases hr : r a with
    | true =>
      show _ = (f a).head?
      cases hf : f a with
      | nil => exact absurd hf (h1 a (List.mem_cons.2 (Or.inl rfl)) hr)
      | cons b bs => rfl
    | false =>
      rw [h0 a (List.mem_cons.2 (Or.inl rfl)) hr, List.nil_append]
      refine head_flatMap_of tail (fun b hb => h0 b (List.mem_cons.2 (Or.inr hb)))
        (fun b hb => h1 b (List.mem_cons.2 (Or.inr hb))) ?_
      obtain ⟨b, hb, hrb⟩ := h
      rcases List.mem_cons.1 hb with rfl | hb
      · rw [hr] at hrb; cases hrb
      · exact ⟨b, hb, hrb⟩

/-! ## Walks -/

section Walks

variable {Ty : Type} {g : CarryGraph Ty}

/-- A walk from a node to a declared invariant that fits the subscripts left,
off the nodes of `B`, with its length. -/
inductive Walk (g : CarryGraph Ty) (B : List Nat) : Nat → Nat → Nat → Prop
  | hit {v c : Nat} {d : GDecl} : v ∉ B → d ∈ g.declsAt v → d.need ≤ c → Walk g B v c 0
  | step {v c n : Nat} {s : GStep Ty} : v ∉ B → s ∈ g.stepsAt v → s.cost ≤ c →
      Walk g B s.to (c - s.cost) n → Walk g B v c (n + 1)

/-- With more subscripts left the same walk is one. -/
theorem Walk.mono_cap {B : List Nat} {v c n : Nat} (h : Walk g B v c n) :
    ∀ {c' : Nat}, c ≤ c' → Walk g B v c' n := by
  induction h with
  | hit hv hd hn => exact fun hc => .hit hv hd (Nat.le_trans hn hc)
  | step hv hs hc _ ih =>
    exact fun h => .step hv hs (Nat.le_trans hc h) (ih (Nat.sub_le_sub_right h _))

/-- Off more nodes, a walk is one off fewer. -/
theorem Walk.mono_block {B B' : List Nat} {v c n : Nat} (hB : ∀ x ∈ B', x ∈ B)
    (h : Walk g B v c n) : Walk g B' v c n := by
  induction h with
  | hit hv hd hn => exact .hit (fun hx => hv (hB _ hx)) hd hn
  | step hv hs hc _ ih => exact .step (fun hx => hv (hB _ hx)) hs hc ih

theorem Walk.not_mem {B : List Nat} {v c n : Nat} (h : Walk g B v c n) : v ∉ B := by
  cases h <;> assumption

/-- A walk is off every node that has no walk as short with as few
subscripts. -/
theorem avoid_all {B Y : List Nat} {w c n : Nat} (h : Walk g B w c n) :
    (∀ x ∈ Y, ∀ c' ≤ c, ∀ m ≤ n, ¬ Walk g B x c' m) → Walk g (Y ++ B) w c n := by
  induction h with
  | @hit v c d hv hd hn =>
    intro hY
    refine .hit ?_ hd hn
    intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hY v hx c (Nat.le_refl _) 0 (Nat.le_refl _) (.hit hv hd hn)
    · exact hv hx
  | @step v c n s hv hs hc hw ih =>
    intro hY
    refine .step ?_ hs hc (ih fun x hx c' hc' m hm =>
      hY x hx c' (Nat.le_trans hc' (Nat.sub_le _ _)) m (Nat.le_succ_of_le hm))
    intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hY v hx c (Nat.le_refl _) (n + 1) (Nat.le_refl _) (.step hv hs hc hw)
    · exact hv hx

/-- `n` is the length of a shortest walk. -/
def MinWalk (g : CarryGraph Ty) (B : List Nat) (v c n : Nat) : Prop :=
  Walk g B v c n ∧ ∀ m, m < n → ¬ Walk g B v c m

theorem exists_min {B : List Nat} {v c : Nat} :
    ∀ n, Walk g B v c n → ∃ m, m ≤ n ∧ MinWalk g B v c m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases hm : ∃ m, m < n ∧ Walk g B v c m
    · obtain ⟨m, hlt, hw⟩ := hm
      obtain ⟨k, hk, hkm⟩ := ih m hlt hw
      exact ⟨k, by omega, hkm⟩
    · exact ⟨n, Nat.le_refl _, h, fun m hlt hw => hm ⟨m, hlt, hw⟩⟩

theorem MinWalk.le {B : List Nat} {v c n m : Nat} (h : MinWalk g B v c n) (hw : Walk g B v c m) :
    n ≤ m := by
  rcases Nat.lt_or_ge m n with hlt | hge
  · exact absurd hw (h.2 m hlt)
  · exact hge

theorem MinWalk.unique {B : List Nat} {v c n m : Nat} (h : MinWalk g B v c n)
    (h' : MinWalk g B v c m) : n = m :=
  Nat.le_antisymm (h.le h'.1) (h'.le h.1)

/-- From a shortest walk's first node, some step leads to a node whose
shortest walk off that first node too is one shorter. -/
theorem min_child {B : List Nat} {v c n : Nat} (h : MinWalk g B v c (n + 1)) :
    ∃ s ∈ g.stepsAt v, s.cost ≤ c ∧ MinWalk g (v :: B) s.to (c - s.cost) n := by
  obtain ⟨hw, hmin⟩ := h
  cases hw with
  | @step _ _ _ s hv hs hc hw' =>
    refine ⟨s, hs, hc, ?_, ?_⟩
    · refine avoid_all (Y := [v]) hw' ?_
      intro x hx c' hc' m hm hxw
      rw [List.mem_singleton] at hx
      subst hx
      exact hmin m (by omega) (hxw.mono_cap (Nat.le_trans hc' (Nat.sub_le _ _)))
    · intro m hm hwm
      exact hmin (m + 1) (by omega)
        (.step hv hs hc (hwm.mono_block fun x hx => List.mem_cons.2 (Or.inr hx)))

/-- Nodes of a graph of `n` nodes, each once. -/
def Clean (n : Nat) (B : List Nat) : Prop := B.Nodup ∧ ∀ x ∈ B, x < n

theorem Clean.length {n : Nat} {B : List Nat} (h : Clean n B) : B.length ≤ n := by
  have := List.Nodup.length_le_of_subset h.1 (l₂ := List.range n)
    fun x hx => List.mem_range.2 (h.2 x hx)
  rwa [List.length_range] at this

theorem Clean.cons {n v : Nat} {B : List Nat} (h : Clean n B) (hv : v < n) (hB : v ∉ B) :
    Clean n (v :: B) := by
  refine ⟨List.nodup_cons.2 ⟨hB, h.1⟩, ?_⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hv
  · exact h.2 x hx

/-- Every step leads to a node of the graph. -/
def Targets (g : CarryGraph Ty) : Prop := ∀ v, ∀ s ∈ g.stepsAt v, s.to < g.size

/-- A shortest walk visits different nodes, none of them of the prefix. -/
theorem min_lt (hg : Targets g) : ∀ (n : Nat) {B : List Nat} {v c : Nat}, Clean g.size B →
    v < g.size → MinWalk g B v c n → n + B.length < g.size
  | 0, B, v, c, hB, hv, h => by
    have := (hB.cons hv h.1.not_mem).length
    rw [List.length_cons] at this
    omega
  | n + 1, B, v, c, hB, hv, h => by
    obtain ⟨s, hs, -, hm⟩ := min_child h
    have := min_lt hg n (hB.cons hv h.1.not_mem) (hg v s hs) hm
    rw [List.length_cons] at this
    omega

/-! ## The table -/

theorem getD_ofFn {α : Type} {n i : Nat} (f : Fin n → α) (d : α) (h : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [h]

theorem open_node {n v : Nat} {B : List Nat} (hv : v < n) :
    (openNodes n B).getD v false = !B.contains v := by
  unfold openNodes
  rw [getD_ofFn _ _ hv]

theorem start_cell {opens : Array Bool} {v c : Nat} (hv : v < g.size) (hc : c ≤ 2) :
    cell (startTable g opens) v c =
      if (opens.getD v false && (g.declsAt v).any fun d => decide (d.need ≤ c)) = true
      then some 0 else none := by
  have h1 : (3 * v + c) / 3 = v := by omega
  have h2 : (3 * v + c) % 3 = c := by omega
  have h3 : 3 * v + c < 3 * g.size := by omega
  unfold cell startTable
  rw [getD_ofFn _ _ h3]
  simp only [h1, h2]

theorem relax_cell {opens : Array Bool} {k : Nat} {t : Table} {v c : Nat} (hv : v < g.size)
    (hc : c ≤ 2) :
    cell (relax g opens k t) v c =
      match cell t v c with
      | some n => some n
      | none =>
        if (opens.getD v false && (g.stepsAt v).any fun s =>
            decide (s.cost ≤ c) && (cell t s.to (c - s.cost)).isSome) = true
        then some (k + 1) else none := by
  have h1 : (3 * v + c) / 3 = v := by omega
  have h2 : (3 * v + c) % 3 = c := by omega
  have h3 : 3 * v + c < 3 * g.size := by omega
  conv => lhs; unfold cell relax
  rw [getD_ofFn _ _ h3]
  simp only [h1, h2]
  cases cell t v c <;> rfl

/-- The table holds the shortest walks of length at most `k`. -/
def Finds (g : CarryGraph Ty) (B : List Nat) (k : Nat) (t : Table) : Prop :=
  ∀ v, v < g.size → ∀ c, c ≤ 2 → ∀ n, cell t v c = some n ↔ MinWalk g B v c n ∧ n ≤ k

theorem start_finds (B : List Nat) : Finds g B 0 (startTable g (openNodes g.size B)) := by
  intro v hv c hc n
  rw [start_cell hv hc, open_node hv]
  by_cases h : (!B.contains v && (g.declsAt v).any fun d => decide (d.need ≤ c)) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨hB, d, hd, hn⟩ := h
    have hvB : v ∉ B := by
      intro hx
      rw [List.contains_iff_mem.2 hx] at hB
      cases hB
    constructor
    · intro he
      cases he
      exact ⟨⟨.hit hvB hd hn, fun m hm => absurd hm (Nat.not_lt_zero m)⟩, Nat.le_refl _⟩
    · rintro ⟨-, h0⟩
      rw [Nat.le_zero.1 h0]
  · rw [ite_eq_right h]
    constructor
    · intro he
      cases he
    · rintro ⟨⟨hw, -⟩, h0⟩
      cases Nat.le_zero.1 h0
      cases hw with
      | @hit _ _ d hv' hd hn =>
        refine absurd ?_ h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq]
        refine ⟨?_, d, hd, hn⟩
        cases hB : B.contains v with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.1 hB) hv'

theorem relax_finds (hg : Targets g) {B : List Nat} {k : Nat} {t : Table} (ht : Finds g B k t) :
    Finds g B (k + 1) (relax g (openNodes g.size B) k t) := by
  intro v hv c hc n
  rw [relax_cell hv hc, open_node hv]
  cases hcell : cell t v c with
  | some m =>
    obtain ⟨hm, hk⟩ := (ht v hv c hc m).1 hcell
    show some m = some n ↔ _
    constructor
    · intro he
      cases he
      exact ⟨hm, by omega⟩
    · rintro ⟨hn, -⟩
      rw [hm.unique hn]
  | none =>
    have hnone : ∀ j, MinWalk g B v c j → ¬ j ≤ k := by
      intro j hj hjk
      rw [(ht v hv c hc j).2 ⟨hj, hjk⟩] at hcell
      cases hcell
    show (if _ then some (k + 1) else none) = some n ↔ _
    by_cases h : (!B.contains v && (g.stepsAt v).any fun s =>
        decide (s.cost ≤ c) && (cell t s.to (c - s.cost)).isSome) = true
    · rw [ite_eq_left h]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨hB, s, hs, hsc, hsome⟩ := h
      have hvB : v ∉ B := by
        intro hx
        rw [List.contains_iff_mem.2 hx] at hB
        cases hB
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨hjm, hjk⟩ := (ht s.to (hg v s hs) (c - s.cost) (by omega) j).1 hj
      obtain ⟨m, hm, hmin⟩ := exists_min (j + 1) (.step hvB hs hsc hjm.1)
      have hmk := hnone m hmin
      have hm1 : m = k + 1 := by omega
      subst hm1
      constructor
      · intro he
        cases he
        exact ⟨hmin, Nat.le_refl _⟩
      · rintro ⟨hn, -⟩
        rw [hmin.unique hn]
    · rw [ite_eq_right h]
      constructor
      · intro he
        cases he
      · rintro ⟨hn, hle⟩
        have hnk := hnone n hn
        have hn1 : n = k + 1 := by omega
        subst hn1
        refine absurd ?_ h
        cases hn.1 with
        | @step _ _ _ s hv' hs hsc hw =>
          obtain ⟨m, hm, hmin⟩ := exists_min k hw
          have hsome := (ht s.to (hg v s hs) (c - s.cost) (by omega) m).2 ⟨hmin, hm⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq]
          refine ⟨?_, s, hs, hsc, by rw [hsome]; rfl⟩
          cases hB : B.contains v with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.1 hB) hv'

theorem rounds_find (hg : Targets g) {B : List Nat} : ∀ (n k : Nat) (t : Table), Finds g B k t →
    Finds g B (k + n) (relaxRounds g (openNodes g.size B) n k t)
  | 0, _, _, ht => ht
  | n + 1, k, t, ht => by
    have := rounds_find hg n (k + 1) _ (relax_finds hg ht)
    rw [Nat.add_assoc, Nat.add_comm 1 n] at this
    exact this

/-- The table of a prefix holds exactly the lengths of the shortest walks off
its nodes. -/
theorem search_spec (hg : Targets g) {B : List Nat} (hB : Clean g.size B) {v c n : Nat}
    (hv : v < g.size) (hc : c ≤ 2) :
    cell (searchTable g B) v c = some n ↔ MinWalk g B v c n := by
  have h := rounds_find hg (g.size - B.length) 0 _ (start_finds (g := g) B) v hv c hc n
  unfold searchTable
  rw [h]
  constructor
  · exact fun h => h.1
  · intro hm
    have := min_lt hg n hB hv hm
    exact ⟨hm, by omega⟩

theorem search_some (hg : Targets g) {B : List Nat} (hB : Clean g.size B) {v c : Nat}
    (hv : v < g.size) (hc : c ≤ 2) :
    (cell (searchTable g B) v c).isSome = true ↔ ∃ n, Walk g B v c n := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h
    exact ⟨n, ((search_spec hg hB hv hc).1 hn).1⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, -, hm⟩ := exists_min n hn
    rw [(search_spec hg hB hv hc).2 hm]
    rfl

end Walks

end CarryLimit

end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

section
namespace Kernel.CarryLimit
open Carry
theorem filter_congr_mem {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.filter p = l.filter q := by
  intros; apply List.filter_congr <;> assumption
end Kernel.CarryLimit
end
