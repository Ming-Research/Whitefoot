import Whitefoot.CarriedStatements
import Whitefoot.CarriedNames
import Whitefoot.RelProofs

/-!
# The proofs of part L11

Each theorem proves the statement of `CarriedStatements.lean` of its name,
with exactly that statement as its type, as `theorems.txt` lists it. The
helpers are in namespace `Kernel.Carry`.

The carried set is built a level at a time: level `d` of `reachLevels` holds
exactly the paths of length `d` that `PathReaches` lets a type reach with at
most two subscripts (`mem_reachLevels`), in the order of their steps' places
(`reachLevels_ordered`), so `carried` holds exactly INV-2's invariants on
paths no longer than the program's instances (`mem_carried`) in the carried
set's order. A path on which no type repeats is no longer than the program's
instances, so the bound cuts no path (`carries_length`).

A path is fixed by its steps' places (`reach_det`), so an invariant carried
on a path extending the path of a stored part is the part's own invariant
lifted from below it (`reach_split`, `holdsAt_split`). The walk visits each
tuple at which the read of a carried invariant's part is defined
(`tuples_complete`): a subscript defined at a read selects a slot that holds
a part, or an offset of a range reference's referent (`index_present`); the
reads it makes in the frames of a tuple's earlier subscripts are those of the
whole tuple's frame, since the later names are fresh (`readAt_bindAll`).
-/

namespace Kernel

namespace Carry

/-! ## Lists -/

/-- A map after a `flatMap` is the `flatMap` of the maps. -/
theorem map_flatMap {α β γ : Type} (f : β → γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).map f = l.flatMap fun a => (g a).map f
  | [] => rfl
  | a :: l => by
    show (g a ++ l.flatMap g).map f = (g a).map f ++ l.flatMap fun a => (g a).map f
    rw [List.map_append, map_flatMap f g l]

/-- An element a list gives at an index is a member of it. -/
theorem mem_of_getElem? {α : Type} : ∀ (l : List α) (k : Nat) (a : α), l[k]? = some a → a ∈ l
  | [], _, _, h => by simp at h
  | b :: l, 0, a, h => by
    simp at h
    subst h
    exact List.mem_cons.2 (Or.inl rfl)
  | b :: l, k + 1, a, h => by
    rw [List.getElem?_cons_succ] at h
    exact List.mem_cons.2 (Or.inr (mem_of_getElem? l k a h))

/-- The members of `zipIdx` from `n` pair each element with its index plus
`n`. -/
theorem mem_zipIdx_iff {α : Type} : ∀ (l : List α) (n : Nat) (a : α) (k : Nat),
    (a, k) ∈ l.zipIdx n ↔ n ≤ k ∧ l[k - n]? = some a
  | [], n, a, k => by simp
  | b :: l, n, a, k => by
    rw [List.zipIdx_cons, List.mem_cons, mem_zipIdx_iff l (n + 1) a k]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · cases h
        simp
      · refine ⟨by omega, ?_⟩
        have hk : k - n = k - (n + 1) + 1 := by omega
        rw [hk, List.getElem?_cons_succ]
        exact h2
    · rintro ⟨h1, h2⟩
      by_cases hk : k = n
      · subst hk
        left
        simp at h2
        subst h2
        rfl
      · right
        refine ⟨by omega, ?_⟩
        have hk' : k - n = k - (n + 1) + 1 := by omega
        rw [hk', List.getElem?_cons_succ] at h2
        exact h2

theorem zipIdx_ge {α : Type} : ∀ (l : List α) (n : Nat) (p : α × Nat), p ∈ l.zipIdx n → n ≤ p.2
  | [], _, _, h => by simp at h
  | a :: l, n, p, h => by
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl n
    · exact Nat.le_of_succ_le (zipIdx_ge l (n + 1) p h)

/-- `zipIdx` numbers its pairs in increasing order. -/
theorem zipIdx_pairwise {α : Type} :
    ∀ (l : List α) (n : Nat), (l.zipIdx n).Pairwise fun p q => p.2 < q.2
  | [], _ => by simp
  | a :: l, n => by
    rw [List.zipIdx_cons, List.pairwise_cons]
    exact ⟨fun q hq => zipIdx_ge l (n + 1) q hq, zipIdx_pairwise l (n + 1)⟩

theorem pairwise_imp_mem {α : Type} {R S : α → α → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, R a b → S a b) → l.Pairwise R → l.Pairwise S
  | [], _, _ => List.Pairwise.nil
  | a :: l, h, hp => by
    rw [List.pairwise_cons] at hp ⊢
    exact ⟨fun b hb => h a (List.mem_cons.2 (Or.inl rfl)) b (List.mem_cons.2 (Or.inr hb)) (hp.1 b hb),
      pairwise_imp_mem
        (fun a ha b hb => h a (List.mem_cons.2 (Or.inr ha)) b (List.mem_cons.2 (Or.inr hb))) hp.2⟩

theorem pairwise_filterMap_of {α β : Type} {f : α → Option β} {R : α → α → Prop}
    {S : β → β → Prop} (h : ∀ a a' b b', R a a' → f a = some b → f a' = some b' → S b b') :
    ∀ {l : List α}, l.Pairwise R → (l.filterMap f).Pairwise S
  | [], _ => List.Pairwise.nil
  | a :: l, hp => by
    rw [List.pairwise_cons] at hp
    have ih := pairwise_filterMap_of h hp.2
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons, hfa]
      exact ih
    | some b =>
      simp only [List.filterMap_cons, hfa]
      refine List.Pairwise.cons ?_ ih
      intro b' hb'
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.1 hb'
      exact h a a' b b' (hp.1 a' ha') hfa hfa'

theorem pairwise_flatMap_of {α β : Type} {f : α → List β} {R : α → α → Prop}
    {S : β → β → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).Pairwise S) →
      (∀ a ∈ l, ∀ a' ∈ l, R a a' → ∀ b ∈ f a, ∀ b' ∈ f a', S b b') →
      l.Pairwise R → (l.flatMap f).Pairwise S
  | [], _, _, _ => List.Pairwise.nil
  | a :: l, hin, hacross, hp => by
    rw [List.pairwise_cons] at hp
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hin a (List.mem_cons.2 (Or.inl rfl)),
      pairwise_flatMap_of (fun a' ha' => hin a' (List.mem_cons.2 (Or.inr ha')))
        (fun a₁ h₁ a₂ h₂ => hacross a₁ (List.mem_cons.2 (Or.inr h₁)) a₂ (List.mem_cons.2 (Or.inr h₂)))
        hp.2, ?_⟩
    intro b hb b' hb'
    obtain ⟨a', ha', hb''⟩ := List.mem_flatMap.1 hb'
    exact hacross a (List.mem_cons.2 (Or.inl rfl)) a' (List.mem_cons.2 (Or.inr ha')) (hp.1 a' ha')
      b hb b' hb''

/-! ## The order of places -/

theorem lex_irrefl : ∀ (l : List Nat), ¬ List.Lex (· < ·) l l
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | cons h => exact lex_irrefl l h
    | rel h => exact Nat.lt_irrefl a h

theorem lex_snoc : ∀ (l : List Nat) {k₁ k₂ : Nat}, k₁ < k₂ →
    List.Lex (· < ·) (l ++ [k₁]) (l ++ [k₂])
  | [], _, _, h => List.Lex.rel h
  | _ :: l, _, _, h => List.Lex.cons (lex_snoc l h)

theorem lex_append_of_length : ∀ {l₁ l₂ : List Nat}, List.Lex (· < ·) l₁ l₂ →
    l₁.length = l₂.length → ∀ m₁ m₂ : List Nat, List.Lex (· < ·) (l₁ ++ m₁) (l₂ ++ m₂)
  | _, _, .nil, h, _, _ => by simp at h
  | _, _, .cons hl, h, m₁, m₂ => List.Lex.cons (lex_append_of_length hl (by simpa using h) m₁ m₂)
  | _, _, .rel hr, _, _, _ => List.Lex.rel hr

theorem carriedBefore_irrefl {Ty : Type} (a : Lifted Ty) : ¬ carriedBefore a a := by
  rintro (h | ⟨-, h | ⟨-, h⟩⟩)
  · exact Nat.lt_irrefl _ h
  · exact lex_irrefl _ h
  · exact Nat.lt_irrefl _ h

/-! ## Subscripts on a path -/

theorem subscriptsOf_append {Ty : Type} (p q : List (Nat × PartStep Ty)) :
    subscriptsOf (p ++ q) = subscriptsOf p + subscriptsOf q := by
  simp [subscriptsOf, List.filter_append]

theorem subscriptsOf_single {Ty : Type} (k : Nat) (s : PartStep Ty) :
    subscriptsOf [(k, s)] = if s.isIndex then 1 else 0 := by
  cases s <;> simp [subscriptsOf, PartStep.isIndex]

/-! ## One level of paths -/

variable {base : RelSetting} {inp : CarryInputs base} {T : base.Ty}

/-- The step `nextLevel` takes from a path, as a function of its own. -/
def stepOf (base : RelSetting) (r : CarryPath base.Ty) :
    PartStep base.Ty × Nat → Option (CarryPath base.Ty) :=
  fun (s, k) =>
    if r.tys.any (fun u => base.sameTy s.ty u) then none
    else if s.isIndex && decide (2 ≤ subscriptsOf r.path) then none
    else some ({ path := r.path ++ [(k, s)], tys := r.tys ++ [s.ty], last := s.ty } : CarryPath base.Ty)

theorem nextLevel_eq (rs : List (CarryPath base.Ty)) :
    nextLevel base inp rs = rs.flatMap fun r => (inp.steps r.last).zipIdx.filterMap (stepOf base r) :=
  rfl

theorem stepOf_eq_some {r b : CarryPath base.Ty} {s : PartStep base.Ty} {k : Nat} :
    stepOf base r (s, k) = some b ↔
      (∀ u ∈ r.tys, base.sameTy s.ty u = false) ∧ ¬ (s.isIndex = true ∧ 2 ≤ subscriptsOf r.path) ∧
        b = { path := r.path ++ [(k, s)], tys := r.tys ++ [s.ty], last := s.ty } := by
  simp only [stepOf]
  by_cases h1 : r.tys.any (fun u => base.sameTy s.ty u) = true
  · rw [ite_eq_left h1]
    constructor
    · intro h
      cases h
    · rintro ⟨hall, -⟩
      obtain ⟨u, hu, hs⟩ := List.any_eq_true.1 h1
      rw [hall u hu] at hs
      cases hs
  · rw [ite_eq_right h1]
    by_cases h2 : (s.isIndex && decide (2 ≤ subscriptsOf r.path)) = true
    · rw [ite_eq_left h2]
      constructor
      · intro h
        cases h
      · rintro ⟨-, hn, -⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        exact absurd h2 hn
    · rw [ite_eq_right h2]
      constructor
      · intro h
        cases h
        refine ⟨?_, ?_, rfl⟩
        · intro u hu
          cases hs : base.sameTy s.ty u
          · rfl
          · exact absurd (List.any_eq_true.2 ⟨u, hu, hs⟩) h1
        · rintro ⟨ha, hb⟩
          exact h2 (by simp [ha, hb])
      · rintro ⟨-, -, rfl⟩
        rfl

theorem mem_nextLevel {rs : List (CarryPath base.Ty)} {r' : CarryPath base.Ty} :
    r' ∈ nextLevel base inp rs ↔ ∃ r ∈ rs, ∃ k s, (inp.steps r.last)[k]? = some s ∧
      (∀ u ∈ r.tys, base.sameTy s.ty u = false) ∧ ¬ (s.isIndex = true ∧ 2 ≤ subscriptsOf r.path) ∧
      r' = { path := r.path ++ [(k, s)], tys := r.tys ++ [s.ty], last := s.ty } := by
  rw [nextLevel_eq]
  simp only [List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, ⟨s, k⟩, hsk, h⟩
    obtain ⟨hty, hidx, rfl⟩ := stepOf_eq_some.1 h
    exact ⟨r, hr, k, s, by simpa using ((mem_zipIdx_iff _ 0 s k).1 hsk).2, hty, hidx, rfl⟩
  · rintro ⟨r, hr, k, s, hk, hty, hidx, rfl⟩
    exact ⟨r, hr, (s, k), (mem_zipIdx_iff _ 0 s k).2 ⟨Nat.zero_le _, by simpa using hk⟩,
      stepOf_eq_some.2 ⟨hty, hidx, rfl⟩⟩

/-- What level `d` of the paths from `T` holds: each path of length `d` that
INV-2 lets `T` reach, with at most two subscripts. -/
abbrev LevelOf (base : RelSetting) (inp : CarryInputs base) (T : base.Ty) (d : Nat)
    (r : CarryPath base.Ty) : Prop :=
  PathReaches base inp T r.path r.tys r.last ∧ r.path.length = d ∧ subscriptsOf r.path ≤ 2

theorem nextLevel_level {d : Nat} {rs : List (CarryPath base.Ty)}
    (hrs : ∀ r, r ∈ rs ↔ LevelOf base inp T d r) :
    ∀ r', r' ∈ nextLevel base inp rs ↔ LevelOf base inp T (d + 1) r' := by
  intro r'
  rw [mem_nextLevel]
  constructor
  · rintro ⟨r, hr, k, s, hk, hty, hidx, rfl⟩
    obtain ⟨hreach, hlen, hsub⟩ := (hrs r).1 hr
    refine ⟨PathReaches.step hreach hk hty, by simp [hlen], ?_⟩
    have h1 := subscriptsOf_append r.path [(k, s)]
    have h2 := subscriptsOf_single k s
    show subscriptsOf (r.path ++ [(k, s)]) ≤ 2
    cases hs : s.isIndex
    · simp [hs] at h2
      omega
    · have : ¬ 2 ≤ subscriptsOf r.path := fun h => hidx ⟨hs, h⟩
      simp [hs] at h2
      omega
  · intro h
    obtain ⟨path, tys, last⟩ := r'
    obtain ⟨hreach, hlen, hsub⟩ := h
    dsimp only at hreach hlen hsub
    cases hreach with
    | root => simp at hlen
    | @step p tys0 U k s hp hk hty =>
      have h1 := subscriptsOf_append p [(k, s)]
      refine ⟨{ path := p, tys := tys0, last := U }, (hrs _).2 ⟨hp, ?_, ?_⟩, k, s, hk, hty, ?_, rfl⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        show p.length = d
        omega
      · show subscriptsOf p ≤ 2
        omega
      · show ¬ (s.isIndex = true ∧ 2 ≤ subscriptsOf p)
        rintro ⟨hi, h2⟩
        have h3 := subscriptsOf_single k s
        simp [hi] at h3
        omega

/-- The paths of `n` levels from level `d`: exactly those of a length from
`d` below `d + n`. -/
theorem mem_reachLevels : ∀ (n d : Nat) (rs : List (CarryPath base.Ty)),
    (∀ r, r ∈ rs ↔ LevelOf base inp T d r) →
    ∀ r, r ∈ reachLevels base inp n rs ↔
      PathReaches base inp T r.path r.tys r.last ∧ d ≤ r.path.length ∧ r.path.length < d + n ∧
        subscriptsOf r.path ≤ 2
  | 0, d, rs, _, r => by
    constructor
    · intro h
      simp [reachLevels] at h
    · rintro ⟨-, h1, h2, -⟩
      omega
  | n + 1, d, rs, hrs, r => by
    simp only [reachLevels, List.mem_append]
    rw [hrs r, mem_reachLevels n (d + 1) _ (nextLevel_level hrs) r]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, by omega, by omega, h3⟩
      · exact ⟨h1, by omega, by omega, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases hd : r.path.length = d
      · exact Or.inl ⟨h1, hd, h4⟩
      · exact Or.inr ⟨h1, by omega, by omega, h4⟩

/-- The invariants `liftedAt` lifts to one path, as a function of its own. -/
def liftOf (base : RelSetting) (r : CarryPath base.Ty) :
    TypeInvariant × Nat → Option (Lifted base.Ty) :=
  fun (i, k) =>
    if i.ownBinders + subscriptsOf r.path ≤ 2 then
      some ({ path := r.path, owner := r.last, rank := k, inv := i } : Lifted base.Ty)
    else none

theorem liftedAt_eq (r : CarryPath base.Ty) :
    liftedAt base inp r = (inp.declares r.last).zipIdx.filterMap (liftOf base r) :=
  rfl

theorem liftOf_eq_some {r : CarryPath base.Ty} {i : TypeInvariant} {k : Nat} {c : Lifted base.Ty} :
    liftOf base r (i, k) = some c ↔
      i.ownBinders + subscriptsOf r.path ≤ 2 ∧
        c = { path := r.path, owner := r.last, rank := k, inv := i } := by
  simp only [liftOf]
  by_cases h : i.ownBinders + subscriptsOf r.path ≤ 2
  · rw [ite_eq_left h]
    constructor
    · intro he
      cases he
      exact ⟨h, rfl⟩
    · rintro ⟨-, rfl⟩
      rfl
  · rw [ite_eq_right h]
    constructor
    · intro he
      cases he
    · rintro ⟨h', -⟩
      exact absurd h' h

theorem mem_liftedAt {r : CarryPath base.Ty} {c : Lifted base.Ty} :
    c ∈ liftedAt base inp r ↔ ∃ k i, (inp.declares r.last)[k]? = some i ∧
      i.ownBinders + subscriptsOf r.path ≤ 2 ∧
      c = { path := r.path, owner := r.last, rank := k, inv := i } := by
  rw [liftedAt_eq, List.mem_filterMap]
  constructor
  · rintro ⟨⟨i, k⟩, hik, h⟩
    obtain ⟨hb, rfl⟩ := liftOf_eq_some.1 h
    exact ⟨k, i, by simpa using ((mem_zipIdx_iff _ 0 i k).1 hik).2, hb, rfl⟩
  · rintro ⟨k, i, hk, hb, rfl⟩
    exact ⟨(i, k), (mem_zipIdx_iff _ 0 i k).2 ⟨Nat.zero_le _, by simpa using hk⟩,
      liftOf_eq_some.2 ⟨hb, rfl⟩⟩

/-- The first level: the type itself. -/
theorem root_level (T : base.Ty) :
    ∀ r, r ∈ [({ path := [], tys := [T], last := T } : CarryPath base.Ty)] ↔
      LevelOf base inp T 0 r := by
  intro r
  obtain ⟨path, tys, last⟩ := r
  constructor
  · intro h
    rw [List.mem_singleton] at h
    cases h
    exact ⟨PathReaches.root, rfl, by simp [subscriptsOf]⟩
  · rintro ⟨h, hl, -⟩
    dsimp only at h hl
    cases h with
    | root => exact List.mem_singleton.2 rfl
    | step => simp at hl

/-- The computed list holds exactly INV-2's invariants on paths no longer
than the program's instances. -/
theorem mem_carried {c : Lifted base.Ty} :
    c ∈ carried base inp T ↔ Carries base inp T c ∧ c.path.length ≤ inp.instances.length := by
  simp only [carried, List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hc⟩
    obtain ⟨hreach, -, hlen, -⟩ := (mem_reachLevels _ 0 _ (root_level T) r).1 hr
    obtain ⟨k, i, hk, hb, rfl⟩ := mem_liftedAt.1 hc
    refine ⟨Carries.lifted hreach hk hb, ?_⟩
    show r.path.length ≤ inp.instances.length
    omega
  · rintro ⟨hc, hlen⟩
    cases hc with
    | @lifted p tys U k i hreach hk hb =>
      refine ⟨{ path := p, tys := tys, last := U },
        (mem_reachLevels _ 0 _ (root_level T) _).2 ⟨hreach, Nat.zero_le _, ?_, ?_⟩,
        mem_liftedAt.2 ⟨k, i, hk, hb, rfl⟩⟩
      · show p.length < 0 + (inp.instances.length + 1)
        dsimp only at hlen
        omega
      · show subscriptsOf p ≤ 2
        omega

/-! ## The order -/

theorem nextLevel_ordered {d : Nat} {rs : List (CarryPath base.Ty)}
    (hlen : ∀ r ∈ rs, r.path.length = d)
    (hord : rs.Pairwise fun a b => a.path.map (·.1) < b.path.map (·.1)) :
    (∀ r ∈ nextLevel base inp rs, r.path.length = d + 1) ∧
      (nextLevel base inp rs).Pairwise fun a b => a.path.map (·.1) < b.path.map (·.1) := by
  constructor
  · intro r' hr'
    obtain ⟨r, hr, k, s, -, -, -, rfl⟩ := mem_nextLevel.1 hr'
    simp [hlen r hr]
  · rw [nextLevel_eq]
    apply pairwise_flatMap_of _ _ hord
    · intro r _
      apply pairwise_filterMap_of _ (zipIdx_pairwise _ 0)
      rintro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ b₁ b₂ hk h₁ h₂
      obtain ⟨-, -, rfl⟩ := stepOf_eq_some.1 h₁
      obtain ⟨-, -, rfl⟩ := stepOf_eq_some.1 h₂
      show List.Lex (· < ·) ((r.path ++ [(k₁, s₁)]).map (·.1)) ((r.path ++ [(k₂, s₂)]).map (·.1))
      simp only [List.map_append, List.map_cons, List.map_nil]
      exact lex_snoc _ hk
    · intro a ha a' ha' haa' b hb b' hb'
      obtain ⟨⟨s, k⟩, -, h⟩ := List.mem_filterMap.1 hb
      obtain ⟨⟨s', k'⟩, -, h'⟩ := List.mem_filterMap.1 hb'
      obtain ⟨-, -, rfl⟩ := stepOf_eq_some.1 h
      obtain ⟨-, -, rfl⟩ := stepOf_eq_some.1 h'
      show List.Lex (· < ·) ((a.path ++ [(k, s)]).map (·.1)) ((a'.path ++ [(k', s')]).map (·.1))
      simp only [List.map_append, List.map_cons, List.map_nil]
      exact lex_append_of_length haa' (by simp [hlen a ha, hlen a' ha']) _ _

/-- The paths of the levels from level `d`, a shorter path first and paths of
one length in the order of their steps' places. -/
theorem reachLevels_ordered : ∀ (n d : Nat) (rs : List (CarryPath base.Ty)),
    (∀ r ∈ rs, r.path.length = d) → rs.Pairwise (fun a b => a.path.map (·.1) < b.path.map (·.1)) →
    (∀ r ∈ reachLevels base inp n rs, d ≤ r.path.length) ∧
      (reachLevels base inp n rs).Pairwise fun a b => a.path.length < b.path.length ∨
        (a.path.length = b.path.length ∧ a.path.map (·.1) < b.path.map (·.1))
  | 0, _, _, _, _ => by simp [reachLevels]
  | n + 1, d, rs, hlen, hord => by
    obtain ⟨hlen', hord'⟩ := nextLevel_ordered (inp := inp) hlen hord
    obtain ⟨hge, hp⟩ := reachLevels_ordered n (d + 1) _ hlen' hord'
    simp only [reachLevels]
    refine ⟨?_, ?_⟩
    · intro r hr
      rcases List.mem_append.1 hr with h | h
      · exact Nat.le_of_eq (hlen r h).symm
      · exact Nat.le_of_succ_le (hge r h)
    · rw [List.pairwise_append]
      refine ⟨pairwise_imp_mem (fun a ha b hb h => Or.inr ⟨by rw [hlen a ha, hlen b hb], h⟩) hord,
        hp, ?_⟩
      intro a ha b hb
      have := hge b hb
      have := hlen a ha
      exact Or.inl (by omega)

/-! ## Paths on which no type repeats -/

/-- Along a path from an instance of a closed program, every type is an
instance and no type repeats. -/
theorem reach_facts (hcl : Closed base inp) (hT : T ∈ inp.instances) :
    ∀ {p : List (Nat × PartStep base.Ty)} {tys : List base.Ty} {U : base.Ty},
      PathReaches base inp T p tys U →
      (∀ u ∈ tys, u ∈ inp.instances) ∧ tys.Nodup ∧ tys.length = p.length + 1 ∧ U ∈ inp.instances := by
  intro p tys U h
  induction h with
  | root => exact ⟨by simp [hT], by simp, rfl, hT⟩
  | @step p tys U k s hp hk hty ih =>
    obtain ⟨hsub, hnd, hlen, hU⟩ := ih
    have hs : s ∈ inp.steps U := mem_of_getElem? _ _ _ hk
    have hsty : s.ty ∈ inp.instances := hcl.1 U hU s hs
    refine ⟨?_, ?_, by simp [hlen], hsty⟩
    · intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · exact hsub u hu
      · rw [List.mem_singleton] at hu
        rw [hu]
        exact hsty
    · show List.Pairwise (· ≠ ·) (tys ++ [s.ty])
      rw [List.pairwise_append]
      refine ⟨hnd, by simp, ?_⟩
      intro a ha b hb heq
      rw [List.mem_singleton] at hb
      subst hb
      have := hty a ha
      rw [heq, hcl.2] at this
      cases this

/-- In a closed program, an invariant an instance carries lies on a path no
longer than the program's instances. -/
theorem carries_length (hcl : Closed base inp) (hT : T ∈ inp.instances) {c : Lifted base.Ty}
    (h : Carries base inp T c) : c.path.length ≤ inp.instances.length := by
  classical
  cases h with
  | @lifted p tys U k i hreach _ _ =>
    obtain ⟨hsub, hnd, hlen, -⟩ := reach_facts hcl hT hreach
    have := List.Nodup.length_le_of_subset hnd (fun u hu => hsub u hu)
    show p.length ≤ inp.instances.length
    omega

/-! ## Paths that `PathReaches` lets a type reach, split -/

theorem snoc_inj {α : Type} : ∀ {l m : List α} {a b : α}, l ++ [a] = m ++ [b] → l = m ∧ a = b
  | [], [], _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, _, _, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := snoc_inj h.2
    exact ⟨by rw [h.1, h1], h2⟩

theorem nil_or_snoc {α : Type} : ∀ (l : List α), l = [] ∨ ∃ q b, l = q ++ [b]
  | [] => .inl rfl
  | a :: l => by
    rcases nil_or_snoc l with h | ⟨q, b, h⟩
    · exact .inr ⟨[], a, by simp [h]⟩
    · exact .inr ⟨a :: q, b, by simp [h]⟩

theorem prefix_snoc {α : Type} {l m : List α} {a : α} (h : l <+: m ++ [a]) :
    l = m ++ [a] ∨ l <+: m := by
  obtain ⟨u, hu⟩ := h
  rcases nil_or_snoc u with rfl | ⟨u', b, rfl⟩
  · left
    simpa using hu
  · right
    rw [← List.append_assoc] at hu
    exact ⟨u', (snoc_inj hu).1⟩

theorem reach_nil {p : List (Nat × PartStep base.Ty)} {tys : List base.Ty} {U : base.Ty}
    (h : PathReaches base inp T p tys U) (hp : p = []) : tys = [T] ∧ U = T := by
  cases h with
  | root => exact ⟨rfl, rfl⟩
  | step => simp at hp

/-- A path is fixed by the places of its steps. -/
theorem reach_det : ∀ {p : List (Nat × PartStep base.Ty)} {tys : List base.Ty} {U : base.Ty},
    PathReaches base inp T p tys U →
    ∀ {p' : List (Nat × PartStep base.Ty)} {tys' : List base.Ty} {U' : base.Ty},
      PathReaches base inp T p' tys' U' → p.map (·.1) = p'.map (·.1) →
      p = p' ∧ tys = tys' ∧ U = U' := by
  intro p tys U h
  induction h with
  | root =>
    intro p' tys' U' h' hm
    have hp' : p' = [] := by
      cases p' with
      | nil => rfl
      | cons _ _ => simp at hm
    obtain ⟨h1, h2⟩ := reach_nil h' hp'
    exact ⟨hp'.symm, h1.symm, h2.symm⟩
  | @step p0 tys0 U0 k s hp0 hk hty ih =>
    intro p' tys' U' h' hm
    cases h' with
    | root => simp at hm
    | @step p1 tys1 U1 k1 s1 hp1 hk1 hty1 =>
      simp only [List.map_append, List.map_cons, List.map_nil] at hm
      obtain ⟨hpm, hkk⟩ := snoc_inj hm
      obtain ⟨rfl, rfl, rfl⟩ := ih hp1 hpm
      subst hkk
      rw [hk] at hk1
      cases hk1
      exact ⟨rfl, rfl, rfl⟩

/-- A path whose places extend those of another path from the same type
extends that path, by a path the part it reaches lets that part reach. -/
theorem reach_split {p : List (Nat × PartStep base.Ty)} {tys : List base.Ty} {U : base.Ty}
    (hp : PathReaches base inp T p tys U) :
    ∀ {q : List (Nat × PartStep base.Ty)} {tq : List base.Ty} {V : base.Ty},
      PathReaches base inp T q tq V → (p.map (·.1)).IsPrefix (q.map (·.1)) →
      ∃ r tr, q = p ++ r ∧ PathReaches base inp U r tr V ∧ ∀ u ∈ tr, u ∈ tq := by
  intro q tq V hq
  induction hq with
  | root =>
    intro hpre
    have hp0 : p = [] := by
      obtain ⟨w, hw⟩ := hpre
      cases p with
      | nil => rfl
      | cons _ _ => simp at hw
    subst hp0
    obtain ⟨rfl, rfl⟩ := reach_nil hp rfl
    exact ⟨[], _, rfl, PathReaches.root, fun u hu => hu⟩
  | @step q0 tq0 V0 k s hq0 hk hty ih =>
    intro hpre
    simp only [List.map_append, List.map_cons, List.map_nil] at hpre
    rcases prefix_snoc hpre with heq | hpre'
    · obtain ⟨rfl, rfl, rfl⟩ := reach_det hp (PathReaches.step hq0 hk hty)
        (by simp only [List.map_append, List.map_cons, List.map_nil]; exact heq)
      refine ⟨[], [s.ty], by simp, PathReaches.root, ?_⟩
      intro u hu
      rw [List.mem_singleton] at hu
      subst hu
      exact List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))
    · obtain ⟨r, tr, hq0eq, hr, htr⟩ := ih hpre'
      refine ⟨r ++ [(k, s)], tr ++ [s.ty], by rw [hq0eq, List.append_assoc],
        PathReaches.step hr hk (fun u hu => hty u (htr u hu)), ?_⟩
      intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · exact List.mem_append.2 (Or.inl (htr u hu))
      · exact List.mem_append.2 (Or.inr hu)

/-- An invariant a type carries on a path whose places extend those of a path
`p` the type reaches lies on `p` extended by a path from the part `p`
reaches. -/
theorem carries_split {c : Lifted base.Ty} (hc : Carries base inp T c)
    {p : List (Nat × PartStep base.Ty)} {tys : List base.Ty} {U : base.Ty}
    (hp : PathReaches base inp T p tys U) (hpl : (p.map (·.1)).IsPrefix c.places) :
    ∃ r, c.path = p ++ r ∧ (∃ tr, PathReaches base inp U r tr c.owner) ∧
      (inp.declares c.owner)[c.rank]? = some c.inv ∧ c.inv.ownBinders + subscriptsOf c.path ≤ 2 := by
  cases hc with
  | @lifted q tq V k i hq hk hb =>
    obtain ⟨r, tr, hqe, hr, -⟩ := reach_split hp hq hpl
    exact ⟨r, hqe, ⟨tr, hr⟩, hk, hb⟩

/-! ## The walk -/

section Walk

variable {σ : RelSetting} {present : σ.Ty → Owned → List Int}

theorem tuples_nil (g : RelFrame σ) (p : Term) (ns : List String) :
    tuplesAlong σ present g p ns [] = [[]] := by
  first | rfl | simp [tuplesAlong]

theorem tuples_field (g : RelFrame σ) (p : Term) (ns : List String) (fl : String) (ty : σ.Ty)
    (rest : List (PartStep σ.Ty)) :
    tuplesAlong σ present g p ns (.field fl ty :: rest) =
      tuplesAlong σ present g (.field p fl) ns rest := by
  first | rfl | simp [tuplesAlong]

theorem tuples_payload (g : RelFrame σ) (p : Term) (ns : List String) (v fl : String) (ty : σ.Ty)
    (rest : List (PartStep σ.Ty)) :
    tuplesAlong σ present g p ns (.payload v fl ty :: rest) =
      if Term.definedIn σ g (.payload p v fl) then tuplesAlong σ present g (.payload p v fl) ns rest
      else [] := by
  first | rfl | simp only [tuplesAlong]

theorem tuples_index_nil (g : RelFrame σ) (p : Term) (ty : σ.Ty) (rest : List (PartStep σ.Ty)) :
    tuplesAlong σ present g p [] (.index ty :: rest) = [] := by
  first | rfl | simp [tuplesAlong]

theorem tuples_index_none {g : RelFrame σ} {p : Term} {x : String} {ns : List String} {ty : σ.Ty}
    {rest : List (PartStep σ.Ty)} (h : readAt σ g false p = none) :
    tuplesAlong σ present g p (x :: ns) (.index ty :: rest) = [] := by
  simp only [tuplesAlong, h]

theorem tuples_index_some {g : RelFrame σ} {p : Term} {x : String} {ns : List String} {ty : σ.Ty}
    {rest : List (PartStep σ.Ty)} {cur : Cursor} {ty' : σ.Ty} {e : Bool}
    (h : readAt σ g false p = some (cur, ty', e)) :
    tuplesAlong σ present g p (x :: ns) (.index ty :: rest) =
      (subscriptsAt σ present cur ty').flatMap fun z =>
        (tuplesAlong σ present (g.bind x z) (.index p (.name x)) ns rest).map (z :: ·) := by
  simp only [tuplesAlong, h]

/-- Every tuple the walk visits has one value for each subscript. -/
theorem tuples_length : ∀ (steps : List (PartStep σ.Ty)) (g : RelFrame σ) (p : Term)
    (ns : List String) (s : List Int), s ∈ tuplesAlong σ present g p ns steps → s.length = idx steps
  | [], g, p, ns, s, h => by
    rw [tuples_nil, List.mem_singleton] at h
    subst h
    rfl
  | .field fl ty :: rest, g, p, ns, s, h => by
    rw [tuples_field] at h
    rw [idx_field]
    exact tuples_length rest g _ ns s h
  | .payload v fl ty :: rest, g, p, ns, s, h => by
    rw [tuples_payload] at h
    rw [idx_payload]
    by_cases hd : Term.definedIn σ g (.payload p v fl) = true
    · rw [ite_eq_left hd] at h
      exact tuples_length rest g _ ns s h
    · rw [ite_eq_right hd] at h
      simp at h
  | .index ty :: rest, g, p, [], s, h => by
    rw [tuples_index_nil] at h
    simp at h
  | .index ty :: rest, g, p, x :: ns, s, h => by
    cases hr : readAt σ g false p with
    | none =>
      rw [tuples_index_none hr] at h
      simp at h
    | some rd =>
      obtain ⟨cur, ty', e⟩ := rd
      rw [tuples_index_some hr] at h
      obtain ⟨z, -, hz⟩ := List.mem_flatMap.1 h
      obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hz
      rw [idx_index]
      exact congrArg (· + 1) (tuples_length rest _ _ ns s' hs')

theorem isSome_bind {α β : Type} {x : Option α} {g : α → Option β} (h : (x.bind g).isSome = true) :
    x.isSome = true := by
  cases x with
  | none => simp at h
  | some _ => rfl

/-- Where a read along a path is defined, so is the read it starts at. -/
theorem readAt_prefix (G : RelFrame σ) : ∀ (steps : List (PartStep σ.Ty)) (q : Term)
    (ns : List String), (readAt σ G false (pathTerm q ns steps)).isSome = true →
      (readAt σ G false q).isSome = true
  | [], _, _, h => h
  | .field fl _ :: rest, q, ns, h => by
    have h' := readAt_prefix G rest (.field q fl) ns h
    rw [rel_readAt_field] at h'
    exact isSome_bind h'
  | .payload v fl _ :: rest, q, ns, h => by
    have h' := readAt_prefix G rest (.payload q v fl) ns h
    rw [rel_readAt_payload] at h'
    exact isSome_bind h'
  | .index _ :: rest, q, x :: ns, h => by
    have h' := readAt_prefix G rest (.index q (.name x)) ns h
    cases hz : (evalVal σ G (.name x)).bind Val.asInt with
    | none =>
      rw [rel_readAt_index_none σ G hz] at h'
      simp at h'
    | some z =>
      rw [rel_readAt_index_some σ G hz] at h'
      exact isSome_bind h'
  | .index _ :: rest, q, [], h => readAt_prefix G rest q [] h

theorem get?_snoc_isSome {s : Store} {pl : Place} {w : Owned} {k : Nat}
    (hg : s.get? pl = some (.owned w)) (h : (s.get? ⟨pl.root, pl.path ++ [k]⟩).isSome = true) :
    (w.at? [k]).isSome = true := by
  obtain ⟨r, path⟩ := pl
  obtain ⟨v0, h0, hv⟩ := rel_get?_owned hg
  cases hw : w.at? [k] with
  | some _ => rfl
  | none =>
    have hn : v0.at? (path ++ [k]) = none := by
      rw [rel_at?_append, hv]
      exact hw
    have hgn : s.get? ⟨r, path ++ [k]⟩ = none := by
      cases hpk : path ++ [k] with
      | nil => simp at hpk
      | cons i rest =>
        rw [hpk] at hn
        simp [Store.get?, h0, hn]
    simp [hgn] at h

/-- Where a cursor that holds a value has a part, the value has it. -/
theorem part_at {c c' : Cursor} {w : Owned} {k : Nat} (hv : c.value? = some w)
    (hp : c.part k = some c') : (w.at? [k]).isSome = true := by
  cases c with
  | held rt hd =>
    cases hd with
    | owned v =>
      have hvw : v = w := Option.some.inj hv
      subst hvw
      cases hk : v.at? [k] with
      | none =>
        have : (Cursor.held rt (.owned v)).part k = none := by simp [Cursor.part, hk]
        rw [this] at hp
        cases hp
      | some _ => rfl
    | ref q => simp [Cursor.value?] at hv
    | range b es => simp [Cursor.value?] at hv
  | value v =>
    have hvw : v = w := Option.some.inj hv
    subst hvw
    cases hk : v.at? [k] with
    | none =>
      have : (Cursor.value v).part k = none := by simp [Cursor.part, hk]
      rw [this] at hp
      cases hp
    | some _ => rfl
  | place s pl =>
    have hg : s.get? pl = some (.owned w) := by
      cases hg : s.get? pl with
      | none => simp [Cursor.value?, hg] at hv
      | some hd =>
        cases hd with
        | owned v =>
          simp [Cursor.value?, hg] at hv
          rw [hv]
        | ref q => simp [Cursor.value?, hg] at hv
        | range b es => simp [Cursor.value?, hg] at hv
    have hsome : (s.get? ⟨pl.root, pl.path ++ [k]⟩).isSome = true := by
      cases hq : (s.get? ⟨pl.root, pl.path ++ [k]⟩).isSome with
      | false => simp [Cursor.part, hq] at hp
      | true => rfl
    exact get?_snoc_isSome hg hsome
  | through s hd => simp [Cursor.value?] at hv

theorem subscriptsAt_value {c : Cursor} {w : Owned} (ty : σ.Ty) (hc : ∀ s hd, c ≠ .through s hd)
    (hv : c.value? = some w) : subscriptsAt σ present c ty = present ty w := by
  cases c with
  | through s hd => exact absurd rfl (hc s hd)
  | held rt hd =>
    first
    | (simp only [subscriptsAt, hv]; done)
    | (show (match (Cursor.held rt hd).value? with | some w => present ty w | none => []) = _
       simp only [hv])
  | value v =>
    first
    | (simp only [subscriptsAt, hv]; done)
    | (show (match (Cursor.value v).value? with | some w => present ty w | none => []) = _
       simp only [hv])
  | place s pl =>
    first
    | (simp only [subscriptsAt, hv]; done)
    | (show (match (Cursor.place s pl).value? with | some w => present ty w | none => []) = _
       simp only [hv])

/-- A subscript defined at a read is among the subscripts the walk visits
there: a slot that holds a part of the value, or an offset of a range
reference's referent. -/
theorem index_present
    (hsl : ∀ ty w z k, σ.slot ty w z = some k → (w.at? [k]).isSome = true → z ∈ present ty w)
    {z : Int} {c : Cursor} {ty : σ.Ty} {e : Bool} {r : ReadSoFar σ}
    (h : stepIndex σ z (c, ty, e) = some r) : z ∈ subscriptsAt σ present c ty := by
  by_cases hth : ∃ s hd, c = .through s hd
  · obtain ⟨s, hd, rfl⟩ := hth
    cases hel : σ.element ty with
    | none => simp [stepIndex, hel] at h
    | some ty' =>
      cases hx : derefStep hd (.index z.toNat) with
      | none => simp [stepIndex, hel, hx] at h
      | some xv =>
        cases xv with
        | inr k => simp [stepIndex, hel, hx] at h
        | inl pl =>
          have hz : 0 ≤ z := by
            by_cases hz : 0 ≤ z
            · exact hz
            · simp [stepIndex, hel, hx, hz] at h
          cases hd with
          | owned v => simp [derefStep] at hx
          | ref q => simp [derefStep] at hx
          | range b es =>
            have hlt : z.toNat < es.length := by
              cases hg : es[z.toNat]? with
              | none => simp [derefStep, hg] at hx
              | some q => exact (List.getElem?_eq_some_iff.1 hg).1
            show z ∈ (List.range es.length).map Int.ofNat
            exact List.mem_map.2 ⟨z.toNat, List.mem_range.2 hlt, Int.toNat_of_nonneg hz⟩
  · have hc : ∀ s hd, c ≠ .through s hd := fun s hd h' => hth ⟨s, hd, h'⟩
    rw [rel_stepIndex_value ty e hc] at h
    cases hel : σ.element ty with
    | none => simp [relIndexValue, hel] at h
    | some ty' =>
      cases hv : c.value? with
      | none => simp [relIndexValue, hel, hv] at h
      | some w =>
        cases hs : σ.slot ty w z with
        | none => simp [relIndexValue, hel, hv, hs] at h
        | some k =>
          cases hp : c.part k with
          | none => simp [relIndexValue, hel, hv, hs, hp] at h
          | some c' =>
            rw [subscriptsAt_value ty hc hv]
            exact hsl ty w z k hs (part_at hv hp)

/-- A tuple at which the read of the part is defined is one the walk visits. -/
theorem tuples_complete
    (hsl : ∀ ty w z k, σ.slot ty w z = some k → (w.at? [k]).isSome = true → z ∈ present ty w) :
    ∀ (steps : List (PartStep σ.Ty)) (g : RelFrame σ) (p : Term) (ns : List String)
      (subs : List Int), ns.length = idx steps → subs.length = idx steps → ns.Nodup →
      (∀ x ∈ ns, x ∉ Frames.occ p) →
      (steps ≠ [] → (readAt σ (g.bindAll (ns.zip subs)) false (pathTerm p ns steps)).isSome = true) →
      subs ∈ tuplesAlong σ present g p ns steps
  | [], g, p, ns, subs, _, hs, _, _, _ => by
    cases subs with
    | nil =>
      rw [tuples_nil]
      exact List.mem_singleton.2 rfl
    | cons _ _ => simp [idx] at hs
  | .field fl ty :: rest, g, p, ns, subs, hn, hs, hnd, hfr, hd => by
    rw [tuples_field]
    exact tuples_complete hsl rest g (.field p fl) ns subs hn hs hnd hfr
      (fun _ => hd (List.cons_ne_nil _ _))
  | .payload v fl ty :: rest, g, p, ns, subs, hn, hs, hnd, hfr, hd => by
    have hq := readAt_prefix (g.bindAll (ns.zip subs)) rest (.payload p v fl) ns
      (hd (List.cons_ne_nil _ _))
    rw [readAt_bindAll (.payload p v fl) false (ns.zip subs) g
      (fun q hq => hfr q.1 (fst_mem_of_mem_zip hq))] at hq
    have hdef : Term.definedIn σ g (.payload p v fl) = true := by
      first
      | exact hq
      | simp [Term.definedIn, Term.hasStep, Term.endsInMeasure, hq]
    rw [tuples_payload, ite_eq_left hdef]
    exact tuples_complete hsl rest g (.payload p v fl) ns subs hn hs hnd hfr
      (fun _ => hd (List.cons_ne_nil _ _))
  | .index ty :: rest, g, p, [], subs, hn, _, _, _, _ => by
    rw [idx_index] at hn
    simp at hn
  | .index ty :: rest, g, p, x :: ns, [], _, hs, _, _, _ => by
    rw [idx_index] at hs
    simp at hs
  | .index ty :: rest, g, p, x :: ns, z :: subs, hn, hs, hnd, hfr, hd => by
    have hn' : ns.length = idx rest := by
      rw [idx_index, List.length_cons] at hn
      omega
    have hs' : subs.length = idx rest := by
      rw [idx_index, List.length_cons] at hs
      omega
    have hxns : x ∉ ns := (List.nodup_cons.1 hnd).1
    have hnd' : ns.Nodup := (List.nodup_cons.1 hnd).2
    have hxp : x ∉ Frames.occ p := hfr x (List.mem_cons.2 (Or.inl rfl))
    have hfr' : ∀ y ∈ ns, y ∉ Frames.occ (.index p (.name x)) := by
      intro y hy hocc
      have h' : y ∈ Frames.occ p ∨ y = x := by simpa [Frames.occ] using hocc
      rcases h' with h' | h'
      · exact hfr y (List.mem_cons.2 (Or.inr hy)) h'
      · subst h'
        exact hxns hy
    have hq := readAt_prefix ((g.bind x z).bindAll (ns.zip subs)) rest (.index p (.name x)) ns
      (hd (List.cons_ne_nil _ _))
    rw [readAt_bindAll (.index p (.name x)) false (ns.zip subs) (g.bind x z)
        (fun q hq => hfr' q.1 (fst_mem_of_mem_zip hq)),
      rel_readAt_index_some σ (g.bind x z) (Frames.evalVal_bind_name g x z),
      Frames.readAt_bind g x z p false hxp] at hq
    cases hr : readAt σ g false p with
    | none =>
      rw [hr] at hq
      simp at hq
    | some rd =>
      obtain ⟨cur, ty', e⟩ := rd
      rw [hr] at hq
      have hq' : (stepIndex σ z (cur, ty', e)).isSome = true := hq
      cases hst : stepIndex σ z (cur, ty', e) with
      | none =>
        rw [hst] at hq'
        simp at hq'
      | some rs =>
        rw [tuples_index_some hr]
        exact List.mem_flatMap.2 ⟨z, index_present hsl hst, List.mem_map.2 ⟨subs,
          tuples_complete hsl rest (g.bind x z) (.index p (.name x)) ns subs hn' hs' hnd' hfr'
            (fun _ => hd (List.cons_ne_nil _ _)), rfl⟩⟩

/-! ## A carried instance below a stored part -/

/-- The instance of a carried invariant on the path `p ++ r` at the tuple
`s ++ subs''` is the instance of the invariant lifted to `r` over the read of
the part `p` reaches at `s`, at `subs''`. -/
theorem holdsAt_split (f : RelFrame σ) (t : Term) (c c'' : Lifted σ.Ty)
    (p r : List (Nat × PartStep σ.Ty)) (s subs'' : List Int)
    (hpath : c.path = p ++ r) (hpath'' : c''.path = r) (hinv : c''.inv = c.inv)
    (hs : s.length = subscriptsOf p)
    (H : Lifted.holdsAt σ (f.bindAll ((pathNames t p).zip s)) (pathTerm t (pathNames t p) (p.map (·.2)))
      c'' subs'') :
    Lifted.holdsAt σ f t c (s ++ subs'') := by
  have hlenp : (pathNames t p).length = s.length := by
    rw [hs]
    exact subscriptNames_length _ _
  have hidx : (pathNames t p).length = idx (p.map (·.2)) := by
    rw [idx_map]
    exact subscriptNames_length _ _
  have hnames : c.names t =
      pathNames t p ++ c''.names (pathTerm t (pathNames t p) (p.map (·.2))) := by
    show subscriptNames t.names (subscriptsOf c.path) =
      subscriptNames t.names (subscriptsOf p) ++
        subscriptNames (pathTerm t (pathNames t p) (p.map (·.2))).names (subscriptsOf c''.path)
    rw [hpath, hpath'', subscriptsOf_append]
    exact subscriptNames_extend (fun x => mem_pathTerm_names hidx x)
  have hterm : c.partTerm t = c''.partTerm (pathTerm t (pathNames t p) (p.map (·.2))) := by
    show pathTerm t (c.names t) (c.path.map (·.2)) =
      pathTerm (pathTerm t (pathNames t p) (p.map (·.2))) (c''.names _) (c''.path.map (·.2))
    rw [hnames, hpath, hpath'', List.map_append, pathTerm_append _ _ _ _ _ hidx]
  have hstated : c.stated t = c''.stated (pathTerm t (pathNames t p) (p.map (·.2))) := by
    show c.inv.stated.substMany [(c.inv.binder, c.partTerm t)] =
      c''.inv.stated.substMany [(c''.inv.binder, c''.partTerm _)]
    rw [hterm, hinv]
  have hframe : f.bindAll ((c.names t).zip (s ++ subs'')) =
      (f.bindAll ((pathNames t p).zip s)).bindAll
        ((c''.names (pathTerm t (pathNames t p) (p.map (·.2)))).zip subs'') := by
    rw [hnames, List.zip_append hlenp, bindAll_append]
  simp only [Lifted.holdsAt] at H ⊢
  rw [hframe, hterm, hstated]
  intro hg
  exact H fun hne => hg fun hnil => hne (by
    rw [hpath'']
    rw [hpath] at hnil
    cases r with
    | nil => rfl
    | cons _ _ => simp at hnil)

end Walk

end Carry

/-- The computed list is in the carried set's order. -/
theorem carriedOrdered : CarriedOrdered := by
  intro base inp T
  obtain ⟨-, hp⟩ := Carry.reachLevels_ordered (inp := inp) (inp.instances.length + 1) 0
    [({ path := [], tys := [T], last := T } : CarryPath base.Ty)] (by simp) (by simp)
  simp only [carried]
  apply Carry.pairwise_flatMap_of _ _ hp
  · intro r _
    rw [Carry.liftedAt_eq]
    apply Carry.pairwise_filterMap_of _ (Carry.zipIdx_pairwise _ 0)
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ c₁ c₂ hk h₁ h₂
    obtain ⟨-, rfl⟩ := Carry.liftOf_eq_some.1 h₁
    obtain ⟨-, rfl⟩ := Carry.liftOf_eq_some.1 h₂
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, hk⟩⟩
  · intro r _ r' _ hrr' c hc c' hc'
    obtain ⟨k, i, -, -, rfl⟩ := Carry.mem_liftedAt.1 hc
    obtain ⟨k', i', -, -, rfl⟩ := Carry.mem_liftedAt.1 hc'
    rcases hrr' with h | ⟨h₁, h₂⟩
    · exact Or.inl h
    · exact Or.inr ⟨h₁, Or.inl h₂⟩

/-- Over a closed program, the computed list is exactly INV-2's carried set,
each member once. -/
theorem carriedEnumerates : CarriedEnumerates := by
  intro base inp T hcl hT
  refine ⟨fun c => ⟨fun h => (Carry.mem_carried.1 h).1,
    fun h => Carry.mem_carried.2 ⟨h, Carry.carries_length hcl hT h⟩⟩, ?_⟩
  exact Carry.pairwise_imp_mem (fun a _ b _ h he => by subst he; exact Carry.carriedBefore_irrefl a h)
    (carriedOrdered base inp T)

/-- Where `present` lists exactly the subscripts whose slot holds a part, a
carried invariant holds over a read at every tuple of its subscripts' values
exactly when it holds at the tuples the walk visits: each tuple the walk
visits has one value per subscript, and at a tuple where the read of the part
is defined each subscript selects a slot that holds a part or an offset of a
range reference's referent, which the walk visits; elsewhere the instance
holds as it stands. -/
theorem liftMeansParts : LiftMeansParts := by
  intro base inp f t T c hsp _hc _hread
  have hsl : ∀ ty w z k, inp.setting.slot ty w z = some k → (w.at? [k]).isSome = true →
      z ∈ inp.present ty w :=
    fun ty w z k h1 h2 => (hsp ty w z).2 ⟨k, h1, h2⟩
  have hn : (c.names t).length = Carry.idx c.steps := by
    rw [show c.steps = c.path.map (·.2) from rfl, Carry.idx_map]
    exact Carry.subscriptNames_length _ _
  constructor
  · intro hall s hs
    exact hall s ((Carry.tuples_length (σ := inp.setting) (present := inp.present) c.steps f t
      (c.names t) s hs).trans (Carry.idx_map c.path))
  · intro hwalk subs hsubs
    by_cases hmem : subs ∈ presentTuples inp.setting inp.present f t c
    · exact hwalk subs hmem
    · simp only [Lifted.holdsAt]
      intro hdef
      exfalso
      apply hmem
      have hlen : subs.length = Carry.idx c.steps := hsubs.trans (Carry.idx_map c.path).symm
      by_cases hnil : c.path = []
      · have hst : c.steps = [] := by simp [Lifted.steps, hnil]
        have hs0 : subs = [] := by
          rw [hst] at hlen
          exact List.eq_nil_of_length_eq_zero hlen
        subst hs0
        show [] ∈ tuplesAlong inp.setting inp.present f t (c.names t) (c.path.map (·.2))
        rw [hnil]
        exact List.mem_singleton.2 rfl
      · have hst : c.steps ≠ [] := fun h => hnil (by simpa [Lifted.steps] using h)
        exact Carry.tuples_complete (σ := inp.setting) (present := inp.present) hsl c.steps f t
          (c.names t) subs hn hlen (Carry.subscriptNames_nodup _ _)
          (fun x hx hocc => Carry.subscriptNames_fresh hx (Frames.occ_names hocc))
          (fun _ => (Carry.definedIn_pathTerm (σ := inp.setting) (f.bindAll ((c.names t).zip subs)) t
            hst hn).symm.trans (hdef hnil))

/-- A value holds every invariant its type carries when the part stored at a
path holds every invariant the part's type carries and every other carried
instance holds: an instance at or below the stored part, on a path extending
the part's and at a tuple extending the part's, is the instance of the
invariant lifted from the part's type over the read of the part. -/
theorem storedPartKeepsCarried : StoredPartKeepsCarried := by
  intro base inp f t T U p tys s hreach hs _hdef hpart hrest c hc subs hsubs
  by_cases hpre : (p.map (·.1)).IsPrefix c.places ∧ s.IsPrefix subs
  · obtain ⟨hpl, subs'', hsub⟩ := hpre
    subst hsub
    obtain ⟨hcar, hclen⟩ := Carry.mem_carried.1 hc
    obtain ⟨r, hpath, ⟨tr, hr⟩, hk, hb⟩ := Carry.carries_split hcar hreach hpl
    have hc'' : ({ path := r, owner := c.owner, rank := c.rank, inv := c.inv } : Lifted base.Ty) ∈
        carried base inp U := by
      refine Carry.mem_carried.2 ⟨Carries.lifted hr hk ?_, ?_⟩
      · rw [hpath, Carry.subscriptsOf_append] at hb
        omega
      · show r.length ≤ inp.instances.length
        rw [hpath, List.length_append] at hclen
        omega
    have hlen'' : subs''.length = subscriptsOf r := by
      have h1 : c.subscripts = subscriptsOf p + subscriptsOf r := by
        show subscriptsOf c.path = _
        rw [hpath, Carry.subscriptsOf_append]
      have h2 : (s ++ subs'').length = subscriptsOf p + subscriptsOf r := hsubs.trans h1
      rw [List.length_append, hs] at h2
      omega
    exact Carry.holdsAt_split (σ := inp.setting) f t c
      ({ path := r, owner := c.owner, rank := c.rank, inv := c.inv } : Lifted base.Ty) p r s subs''
      hpath rfl rfl hs (hpart _ hc'' subs'' hlen'')
  · exact hrest c hc subs hsubs hpre

/-- The steps `stepsOf` gives an L3 type have the types its Parts cell gives,
in order: a struct's fields and an enum's payload fields read at the type's
arguments, the element, the content `inner`, and a map's entry `Option<V>`. -/
theorem stepsOfAreOwnedParts : StepsOfAreOwnedParts := by
  intro inv t
  cases t
  case named d ts cs =>
    simp only [stepsOf, ownedStepTys]
    cases (rowOf inv (Ty.named d ts cs)).parts <;> simp only [partsStepTys, declFieldTys] <;>
      (try cases inv.declOf (Ty.named d ts cs)) <;>
      simp [Decl.allFields, Carry.map_flatMap, PartStep.ty, Function.comp_def]
  all_goals rfl

end Kernel
