import Whitefoot.CarriedStatements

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
