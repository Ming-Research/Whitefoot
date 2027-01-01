module

public import Whitefoot.OwnProofs.Store
public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.OwnProofs.HolderFits
public import Whitefoot.OwnProofs.Runs

/-!
# Part L4, block B (#815): the overlap judgment is sound

The proofs of `OverlapSound`, `SameOrDisjointSound`, `CoverSound`,
`ContentWriteKeepsValidity` and `WindowPartsSound`, each a theorem of
namespace `Kernel` whose type is the statement. They are facts of the judgment and
of concretization at one machine, and read no other block's statement.
`OverlapSound` reads lawful subscript cells from `RealizesProgram`
(`LawfulCells`), the state's answers from `ProvesHolds`, the references the
frame holds from `heldWellFormed`, and places whose subscripts and ranges are
within `len` through storage of window shape (`boundsHold`, `shapedAlong`).
The two judgment statements are proved by walking the two step lists as
`judgeSteps` does beside the selections `concretize` makes: below a run of
identical steps the two selections are one; a transparent pair of subscripts
leaves one place or two that do not overlap; a separating pair selects places
no two of which overlap, and places below places that do not overlap do not
overlap either.
`research/investigations/spec-redesign/LEAN-L4.md` gives the blocks and what
each may take as a premise.
-/

@[expose] public section


namespace Kernel

section
variable {Ty : Type} [DecidableEq Ty]

/-! ## The judgment of a place against itself -/

/-- A step is identical to itself. -/
theorem stepJudge_self (tc : TypeCells Ty) (pr : Query Ty → Bool) (base : RPlace Ty) (a : StepR Ty) :
    stepJudge tc pr base a a = .identical := by
  simp [stepJudge]

/-- Two equal step lists are one place. -/
theorem judgeSteps_self (tc : TypeCells Ty) (pr : Query Ty → Bool) :
    ∀ (base : RPlace Ty) (s : List (StepR Ty)), judgeSteps tc pr base s s true = .same
  | _, [] => by simp [judgeSteps]
  | base, a :: as => by
    simp only [judgeSteps, stepJudge_self]
    exact judgeSteps_self tc pr _ as

/-- A place is one place with itself. -/
theorem judge_self (tc : TypeCells Ty) (pr : Query Ty → Bool) (p : RPlace Ty) : judge tc pr p p = .same := by
  simp [judge, judgeSteps_self]

/-- Two lists one of which is a prefix of the other agree up to the shorter
length. -/
theorem take_min_of_prefix {α : Type} {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    l₁.take (min l₁.length l₂.length) = l₂.take (min l₁.length l₂.length) := by
  rw [Nat.min_eq_left h.length_le, List.take_of_length_le (Nat.le_refl _)]
  exact List.prefix_iff_eq_take.mp h

/-- Two places of one root, one of whose steps are a prefix of the other's,
are not separated before either ends. -/
theorem separatedBefore_of_prefix (tc : TypeCells Ty) (pr : Query Ty → Bool) {a q : RPlace Ty}
    (hroot : q.root = a.root) (hpre : q.steps <+: a.steps ∨ a.steps <+: q.steps) :
    separatedBefore tc pr a q = false := by
  have hsteps : a.steps.take (min a.steps.length q.steps.length) =
      q.steps.take (min a.steps.length q.steps.length) := by
    rcases hpre with h | h
    · rw [Nat.min_comm]
      exact (take_min_of_prefix h).symm
    · exact take_min_of_prefix h
  have hplace : a.take (min a.steps.length q.steps.length) = q.take (min a.steps.length q.steps.length) := by
    unfold RPlace.take
    rw [hsteps, hroot]
  show ((a.root == q.root || (!a.hasDeref && !q.hasDeref)) &&
    judge tc pr (a.take (min a.steps.length q.steps.length))
      (q.take (min a.steps.length q.steps.length)) == .disjoint) = false
  simp [hplace, judge_self]

/-! ## CoverSound -/

/-- OWN-7, line 12: a cover overlaps its anchor's ancestors and descendants
on either side of the judgment, since the two are not separated before the
shorter ends. -/
theorem coverSound : CoverSound := by
  intro Ty _ tc pr a t s _ q hroot hpre
  have hsep := separatedBefore_of_prefix tc pr hroot hpre
  simp [judgeLoc, hsep]

/-! ## ContentWriteKeepsValidity -/

/-- A step goes no level up. -/
theorem levelStep_ge {Ty : Type} [DecidableEq Ty]
    (acc : Nat × Bool) (x : StepR Ty) : acc.1 ≤ (levelStep acc x).1 := by
  unfold levelStep
  split
  all_goals first
    | exact Nat.le_refl _
    | exact Nat.le_succ _
    | (split <;> first | exact Nat.le_refl _ | exact Nat.le_succ _)

/-- Steps go no level up. -/
theorem foldl_levelStep_ge (l : List (StepR Ty)) (acc : Nat × Bool) :
    acc.1 ≤ (l.foldl levelStep acc).1 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => exact Nat.le_trans (levelStep_ge acc x) (ih _)

/-- A prefix of steps reaches no deeper than the steps. -/
theorem levelsOf_prefix {s t : List (StepR Ty)} (h : t <+: s) : levelsOf t ≤ levelsOf s := by
  obtain ⟨r, rfl⟩ := h
  unfold levelsOf
  rw [List.foldl_append]
  exact foldl_levelStep_ge r _

/-- One root's depth below itself is known. -/
theorem depthsUnknown_self (r : SRoot) : depthsUnknown r r = false := by
  cases r <;> simp [depthsUnknown]

end

/-- REF-2, line 4: a write at or below a reference's path, on its root, is no
proper prefix of it, by the static judgment and on the machine. -/
theorem contentWriteKeepsValidity : ContentWriteKeepsValidity := by
  refine ⟨?_, ?_⟩
  · intro Ty _ tc pr w t hroot hpre
    have hd : depthsUnknown w.root t.root = false := by
      rw [hroot]
      exact depthsUnknown_self t.root
    have hl : ¬ levelsOf w.steps < levelsOf t.steps := Nat.not_lt.mpr (levelsOf_prefix hpre)
    have hp : t.steps.isPrefixOf w.steps = true := List.isPrefixOf_iff_prefix.mpr hpre
    simp [mayProperPrefix, hd, hl, hp]
  · intro w t h
    simp only [Place.covers, Bool.and_eq_true] at h
    have hlen : t.path.length ≤ w.path.length := (List.isPrefixOf_iff_prefix.mp h.2).length_le
    simp [invalidates, machineRel, Nat.not_lt.mpr hlen]

/-! ## WindowPartsSound -/

/-- The offsets from `lo` up to `hi`. -/
theorem mem_offsets {lo hi i : Nat} : i ∈ offsets lo hi ↔ lo ≤ i ∧ i < hi := by
  simp only [offsets, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨i - lo, by omega, by omega⟩

/-- The append slot is the offset `len`, below `cap`. -/
theorem mem_partOffsets_next {n c i : Nat} : i ∈ partOffsets .next n c ↔ i = n ∧ n < c := by
  show i ∈ (if n < c then [n] else []) ↔ _
  by_cases h : n < c
  · rw [ite_eq_left h, List.mem_singleton]
    exact ⟨fun e => ⟨e, h⟩, fun e => e.1⟩
  · rw [ite_eq_right h]
    exact ⟨fun e => by simp at e, fun e => absurd e.2 h⟩

/-- The last filled slot is the offset `len - 1`, where `len` is positive. -/
theorem mem_partOffsets_last {n c i : Nat} : i ∈ partOffsets .last n c ↔ 0 < n ∧ i = n - 1 := by
  show i ∈ (if 0 < n then [n - 1] else []) ↔ _
  by_cases h : 0 < n
  · rw [ite_eq_left h, List.mem_singleton]
    exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩
  · rw [ite_eq_right h]
    exact ⟨fun e => by simp at e, fun e => absurd e.1 h⟩

/-- The filled slots are the offsets below `len`. -/
theorem mem_partOffsets_filled {n c i : Nat} : i ∈ partOffsets .filled n c ↔ i < n := by
  show i ∈ offsets 0 n ↔ _
  rw [mem_offsets]
  exact ⟨fun h => h.2, fun h => ⟨Nat.zero_le i, h⟩⟩

/-- The free slots are the offsets from `len` up to `cap`. -/
theorem mem_partOffsets_free {n c i : Nat} : i ∈ partOffsets .free n c ↔ n ≤ i ∧ i < c := by
  show i ∈ offsets n c ↔ _
  exact mem_offsets

/-- WIN-2, line 2: the fixed answers about a window's named parts agree with
the offsets the parts select. -/
theorem windowPartsSound : WindowPartsSound := by
  intro n c _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy i hx hy
    cases x <;> cases y <;> simp [partPart] at hxy <;>
      simp only [mem_partOffsets_next, mem_partOffsets_last, mem_partOffsets_filled,
        mem_partOffsets_free] at hx hy <;> omega
  · intro i hi
    simp only [mem_partOffsets_next, mem_partOffsets_free]
    exact ⟨fun h => by omega, fun h => by omega⟩
  · intro lo hi hb i hmem
    rw [mem_offsets] at hmem
    simp only [mem_partOffsets_next, mem_partOffsets_free]
    exact ⟨fun h => by omega, fun h => by omega⟩
  · intro k b i hmem
    rw [mem_offsets] at hmem
    simp only [mem_partOffsets_next, mem_partOffsets_free]
    have hlt : i < n := Nat.lt_of_lt_of_le hmem.2 (Nat.min_le_right _ _)
    clear hmem
    exact ⟨fun h => by omega, fun h => by omega⟩
  · intro i h
    rw [mem_partOffsets_next] at h
    rw [mem_partOffsets_free]
    exact ⟨by omega, by omega⟩
  · intro i h
    rw [mem_partOffsets_last] at h
    rw [mem_partOffsets_filled]
    omega

/-! ## Places, covers and overlap on the machine -/

theorem ov_covers_iff {p q : Place} : p.covers q = true ↔ q.root = p.root ∧ p.path <+: q.path := by
  simp [Place.covers, List.isPrefixOf_iff_prefix]

theorem ov_covers_refl (p : Place) : p.covers p = true :=
  ov_covers_iff.mpr ⟨rfl, ⟨[], List.append_nil _⟩⟩

/-- Two places that cover each other are the same place. -/
theorem covers_antisymm {a b : Place} (hab : a.covers b = true) (hba : b.covers a = true) : a = b := by
  obtain ⟨r1, p1⟩ := ov_covers_iff.mp hab
  have p2 := (ov_covers_iff.mp hba).2
  have eq : a.path = b.path := p1.eq_of_length (Nat.le_antisymm p1.length_le p2.length_le)
  cases a
  cases b
  simp only at r1 eq
  subst r1
  subst eq
  rfl

theorem ov_prefix_trans {l₁ l₂ l₃ : List Nat} (h₁ : l₁ <+: l₂) (h₂ : l₂ <+: l₃) : l₁ <+: l₃ := by
  obtain ⟨t₁, rfl⟩ := h₁
  obtain ⟨t₂, rfl⟩ := h₂
  exact ⟨t₁ ++ t₂, by rw [List.append_assoc]⟩

theorem ov_covers_trans {p q r : Place} (h₁ : p.covers q = true) (h₂ : q.covers r = true) :
    p.covers r = true := by
  obtain ⟨e₁, h₁⟩ := ov_covers_iff.mp h₁
  obtain ⟨e₂, h₂⟩ := ov_covers_iff.mp h₂
  exact ov_covers_iff.mpr ⟨e₂.trans e₁, ov_prefix_trans h₁ h₂⟩

theorem ov_covers_below (p : Place) (s : List Nat) : p.covers (p.below s) = true :=
  ov_covers_iff.mpr ⟨rfl, ⟨s, rfl⟩⟩

theorem ov_below_ne_nil (q : Place) (k : Nat) (rest : List Nat) : (q.below (k :: rest)).path ≠ [] := by
  simp [Place.below]

/-- Two places do not overlap where, of one root, neither path is a prefix of
the other. -/
theorem ov_overlaps_false {x y : Place}
    (h : x.root = y.root → ¬ x.path <+: y.path ∧ ¬ y.path <+: x.path) : x.overlaps y = false := by
  have h₁ : x.covers y = false := by
    cases hc : x.covers y
    · rfl
    · obtain ⟨hr, hp⟩ := ov_covers_iff.mp hc
      exact absurd hp (h hr.symm).1
  have h₂ : y.covers x = false := by
    cases hc : y.covers x
    · rfl
    · obtain ⟨hr, hp⟩ := ov_covers_iff.mp hc
      exact absurd hp (h hr).2
  simp [Place.overlaps, h₁, h₂]

theorem ov_overlaps_of_root {x y : Place} (h : x.root ≠ y.root) : x.overlaps y = false :=
  ov_overlaps_false fun e => absurd e h

/-- Two prefixes of one path are prefixes one of the other. -/
theorem ov_prefix_total : ∀ (l₁ l₂ l : List Nat), l₁ <+: l → l₂ <+: l → l₁ <+: l₂ ∨ l₂ <+: l₁
  | [], _, _, _, _ => .inl ⟨_, rfl⟩
  | _ :: _, [], _, _, _ => .inr ⟨_, rfl⟩
  | a :: l₁, b :: l₂, l, ⟨s₁, h₁⟩, ⟨s₂, h₂⟩ => by
    subst h₁
    simp only [List.cons_append, List.cons.injEq] at h₂
    obtain ⟨hba, h₂⟩ := h₂
    subst hba
    rcases ov_prefix_total l₁ l₂ (l₁ ++ s₁) ⟨s₁, rfl⟩ ⟨s₂, h₂⟩ with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact .inl ⟨t, by rw [List.cons_append, ht]⟩
    · exact .inr ⟨t, by rw [List.cons_append, ht]⟩

/-- Places under two places that do not overlap do not overlap. -/
theorem ov_apart_of_covers {x y x' y' : Place} (h : x.overlaps y = false) (hx : x.covers x' = true)
    (hy : y.covers y' = true) : x'.overlaps y' = false := by
  obtain ⟨rx, px⟩ := ov_covers_iff.mp hx
  obtain ⟨ry, py⟩ := ov_covers_iff.mp hy
  have hc₁ : x.covers y = false := by
    cases hc : x.covers y
    · rfl
    · simp [Place.overlaps, hc] at h
  have hc₂ : y.covers x = false := by
    cases hc : y.covers x
    · rfl
    · simp [Place.overlaps, hc] at h
  apply ov_overlaps_false
  intro hr
  have hxy : x.root = y.root := by rw [← rx, ← ry, hr]
  have n₁ : ¬ x.path <+: y.path := fun hp => by
    rw [ov_covers_iff.mpr ⟨hxy.symm, hp⟩] at hc₁
    cases hc₁
  have n₂ : ¬ y.path <+: x.path := fun hp => by
    rw [ov_covers_iff.mpr ⟨hxy, hp⟩] at hc₂
    cases hc₂
  constructor
  · intro hp
    rcases ov_prefix_total _ _ _ (ov_prefix_trans px hp) py with h' | h'
    · exact n₁ h'
    · exact n₂ h'
  · intro hp
    rcases ov_prefix_total _ _ _ px (ov_prefix_trans py hp) with h' | h'
    · exact n₁ h'
    · exact n₂ h'

/-! ### Outside the value of a frozen object

Two paths judged apart may meet in the value of one frozen object, which two
handles name. So what a comparison says of a pair of places it says outside
such a value: `Place.clashes` for an overlap, `Place.strikes` for a cover. -/

theorem ov_outside {b f : Bool} (h : b = false) : (b && !f) = false := by rw [h]; rfl

/-- What a comparison says holds as it stands of a place of no frozen value. -/
theorem ov_unfrozen {b f : Bool} (nf : f = false) (h : (b && !f) = false) : b = false := by
  rw [nf] at h
  simpa using h

/-- A property to show outside a frozen value may take the place to be of none. -/
theorem ov_outside_of {b f : Bool} (h : f = false → b = false) : (b && !f) = false := by
  cases f with
  | false => rw [h rfl]; rfl
  | true => simp

theorem ov_frozen_covers {x y : Place} (h : x.covers y = true) : y.root.isFrozen = x.root.isFrozen := by
  rw [(ov_covers_iff.mp h).1]

/-- Places under two places that do not clash do not clash. -/
theorem ov_clear_covers {x y x' y' : Place} (h : x.clashes y = false) (hx : x.covers x' = true)
    (hy : y.covers y' = true) : x'.clashes y' = false :=
  ov_outside_of fun nf => ov_apart_of_covers (ov_unfrozen (by rw [← ov_frozen_covers hx]; exact nf) h) hx hy

theorem ov_clear_flip {x y : Place} (h : x.clashes y = false) : y.clashes x = false := by
  refine ov_outside_of fun nf => ?_
  cases e : y.overlaps x with
  | false => rfl
  | true =>
    have root : y.root = x.root := by
      rcases Bool.or_eq_true_iff.mp e with c | c
      · exact (ov_covers_iff.mp c).1.symm
      · exact (ov_covers_iff.mp c).1
    obtain ⟨hab, hba⟩ := Bool.or_eq_false_iff.mp (ov_unfrozen (by rw [← root]; exact nf) h)
    rw [Place.overlaps, hab, hba] at e
    cases e

/-- Two places clash only where neither lies in a frozen value. -/
theorem ov_clear_of {x y : Place} (h : x.root.isFrozen = false → y.root.isFrozen = false → x.clashes y = false) :
    x.clashes y = false := by
  refine ov_outside_of fun nfx => ?_
  cases nfy : y.root.isFrozen with
  | false => exact ov_unfrozen nfx (h nfx nfy)
  | true =>
    refine ov_overlaps_of_root fun e => ?_
    rw [e, nfy] at nfx
    cases nfx

/-- Places apart outside a frozen value are apart where either is of none. -/
theorem ov_unfrozen_right {x y : Place} (nf : y.root.isFrozen = false) (h : x.clashes y = false) :
    x.overlaps y = false := by
  cases e : x.overlaps y with
  | false => rfl
  | true =>
    have root : x.root = y.root := by
      rcases Bool.or_eq_true_iff.mp e with c | c
      · exact (ov_covers_iff.mp c).1.symm
      · exact (ov_covers_iff.mp c).1
    exact e.symm.trans (ov_unfrozen (by rw [root]; exact nf) h)

theorem ov_clear_strikes {x y : Place} (h : x.clashes y = false) : x.strikes y = false :=
  ov_outside_of fun nf => (Bool.or_eq_false_iff.mp (ov_unfrozen nf h)).1

theorem ov_strikes_under {x y x' : Place} (h : x.strikes y = false) (hx : x.covers x' = true) :
    x'.strikes y = false :=
  ov_outside_of fun nf => by
    cases e : x'.covers y with
    | false => rfl
    | true =>
      exact (ov_covers_trans hx e).symm.trans (ov_unfrozen (by rw [← ov_frozen_covers hx]; exact nf) h)

/-- Two places under one place whose paths part at one step do not overlap. -/
theorem ov_below_apart (q : Place) (pre : List Nat) {u v : Nat} (s s' : List Nat) (huv : u ≠ v) :
    (q.below (pre ++ u :: s)).overlaps (q.below (pre ++ v :: s')) = false := by
  apply ov_overlaps_false
  intro _
  constructor
  · rintro ⟨t, ht⟩
    simp [Place.below] at ht
    first | exact huv ht.1 | exact huv ht.1.symm | exact huv ht | exact huv ht.symm
  · rintro ⟨t, ht⟩
    simp [Place.below] at ht
    first | exact huv ht.1 | exact huv ht.1.symm | exact huv ht | exact huv ht.symm

/-- Two slots of one storage are one place or do not overlap. -/
theorem ov_slots_eq_or_apart (b : Place) (u v : Nat) :
    b.below [Layout.slots, u] = b.below [Layout.slots, v] ∨
      (b.below [Layout.slots, u]).overlaps (b.below [Layout.slots, v]) = false := by
  by_cases h : u = v
  · exact .inl (by rw [h])
  · exact .inr (ov_below_apart b [Layout.slots] [] [] h)

/-! ## Lists of places -/

theorem ov_mem_of_get : ∀ (es : List Place) (k : Nat) (x : Place), es[k]? = some x → x ∈ es
  | [], _, _, h => by simp at h
  | e :: es, 0, x, h => by
    simp at h
    subst h
    exact List.mem_cons.mpr (.inl rfl)
  | e :: es, k + 1, x, h => by
    simp at h
    exact List.mem_cons.mpr (.inr (ov_mem_of_get es k x h))

theorem ov_nodup_get : ∀ (es : List Place) (k k' : Nat) (x : Place), es.Nodup → es[k]? = some x →
    es[k']? = some x → k = k'
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | e :: es, 0, k' + 1, x, hnd, h, h' => by
    simp at h h'
    subst h
    exact absurd (ov_mem_of_get es k' e h') (List.nodup_cons.mp hnd).1
  | e :: es, k + 1, 0, x, hnd, h, h' => by
    simp at h h'
    subst h'
    exact absurd (ov_mem_of_get es k e h) (List.nodup_cons.mp hnd).1
  | e :: es, k + 1, k' + 1, x, hnd, h, h' => by
    simp at h h'
    rw [ov_nodup_get es k k' x (List.nodup_cons.mp hnd).2 h h']

/-- An element of a range of a list is its element at an offset of the range. -/
theorem ov_mem_drop_take : ∀ (es : List Place) (lo m : Nat) (x : Place), x ∈ (es.drop lo).take m →
    ∃ k, lo ≤ k ∧ k < lo + m ∧ es[k]? = some x
  | [], lo, m, x, h => by simp at h
  | e :: es, 0, 0, x, h => by simp at h
  | e :: es, 0, m + 1, x, h => by
    rw [show ((e :: es).drop 0).take (m + 1) = e :: es.take m from rfl, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, Nat.le_refl 0, by omega, by simp⟩
    · obtain ⟨k, _, hk, hx⟩ := ov_mem_drop_take es 0 m x h
      exact ⟨k + 1, by omega, by omega, by simpa using hx⟩
  | e :: es, lo + 1, m, x, h => by
    rw [show ((e :: es).drop (lo + 1)).take m = (es.drop lo).take m from rfl] at h
    obtain ⟨k, h₁, h₂, hx⟩ := ov_mem_drop_take es lo m x h
    exact ⟨k + 1, by omega, by omega, by simpa using hx⟩

theorem ov_nodup_map_on {α β : Type} (f : α → β) (l : List α)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih (fun x hx y hy => hf x (List.mem_cons.mpr (.inr hx)) y
      (List.mem_cons.mpr (.inr hy))) hl.2⟩
    obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hm
    have := hf x (List.mem_cons.mpr (.inr hx)) a (List.mem_cons.mpr (.inl rfl)) hfx
    subst this
    exact hl.1 hx

theorem ov_offsets_nodup (lo hi : Nat) : (offsets lo hi).Nodup :=
  ov_nodup_map_on _ _ (fun _ _ _ _ h => Nat.add_right_cancel h) List.nodup_range

theorem ov_partOffsets_nodup (w : WinPart) (n c : Nat) : (partOffsets w n c).Nodup := by
  cases w
  · show (if n < c then [n] else []).Nodup
    split <;> simp
  · show (if 0 < n then [n - 1] else []).Nodup
    split <;> simp
  · exact ov_offsets_nodup 0 n
  · exact ov_offsets_nodup n c

theorem ov_distinct_nodup (l : List Place) (h : distinctPlaces l = true) : l.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons e es ih =>
    simp only [distinctPlaces, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h.2⟩
    have hc : es.contains e = true := List.contains_iff_mem.mpr hm
    have h₁ := h.1
    rw [hc] at h₁
    exact absurd h₁ (by decide)

/-! ## The store -/

theorem ov_at?_append : ∀ (v : Owned) (l₁ l₂ : Path),
    v.at? (l₁ ++ l₂) = (v.at? l₁).bind (fun w => w.at? l₂)
  | v, [], l₂ => by simp [Owned.at?]
  | v, i :: l₁, l₂ => by
    cases v with
    | agg h t ps =>
      simp only [List.cons_append, Owned.at?]
      cases hp : ps.get? i with
      | none => simp
      | some o =>
        cases o with
        | none => simp
        | some w => exact ov_at?_append w l₁ l₂
    | keyed s =>
      simp only [List.cons_append, Owned.at?]
      cases h : s.get i with
      | none => rfl
      | some w => exact ov_at?_append w l₁ l₂
    | int b s z => simp [Owned.at?]
    | float w x => simp [Owned.at?]
    | unit => simp [Owned.at?]
    | handle o => simp [Owned.at?]

/-- A place below a root holds an owned value or nothing: no value holds a
reference [EXEC-1]. -/
theorem ov_get_deep {st : Store} {q : Place} (hq : q.path ≠ []) {h : Held} (hg : st.get? q = some h) :
    ∃ v, h = .owned v := by
  obtain ⟨r, path⟩ := q
  cases path with
  | nil => exact absurd rfl hq
  | cons i rest =>
    cases hr : st.root? r with
    | none => simp [Store.get?, hr] at hg
    | some hd =>
      cases hd with
      | ref p => simp [Store.get?, hr] at hg
      | range b es => simp [Store.get?, hr] at hg
      | owned v₀ =>
        simp only [Store.get?, hr] at hg
        cases hv : v₀.at? (i :: rest) with
        | none => simp [hv] at hg
        | some w =>
          simp [hv] at hg
          exact ⟨w, by subst hg; rfl⟩

/-- The value below a held place, along a whole path. -/
theorem ov_get_path {s : Store} {c : Place} {v : Owned} (hg : s.get? c = some (.owned v)) (p : Path) :
    s.get? (c.below p) = (v.at? p).map Held.owned := by
  obtain ⟨r, cp⟩ := c
  cases cp with
  | nil =>
    have hr : s.root? r = some (.owned v) := hg
    cases p with
    | nil => simpa [Place.below, Store.get?, Owned.at?] using hr
    | cons i rest => simp [Place.below, Store.get?, hr]
  | cons x xs =>
    cases hr : s.root? r with
    | none => simp [Store.get?, hr] at hg
    | some hd =>
      cases hd with
      | ref _ => simp [Store.get?, hr] at hg
      | range _ _ => simp [Store.get?, hr] at hg
      | owned v0 =>
        have h0 : v0.at? (x :: xs) = some v := by
          simp only [Store.get?, hr] at hg
          cases hv : v0.at? (x :: xs) with
          | none => simp [hv] at hg
          | some w =>
            simp [hv] at hg
            simp [hg]
        show s.get? ⟨r, (x :: xs) ++ p⟩ = _
        simp only [List.cons_append, Store.get?, hr]
        rw [← List.cons_append, ov_at?_append, h0]
        rfl

theorem ov_get_below {st : Store} {q : Place} {v : Owned} (hg : st.get? q = some (.owned v)) (i : Nat) :
    st.get? (q.below [i]) = (v.at? [i]).map Held.owned :=
  ov_get_path hg [i]

theorem ov_desc_words {st : Store} {q : Place} {n hh c : Nat} (hd : descriptor st q = some (n, hh, c)) :
    wordAt st q Layout.len = some n ∧ wordAt st q Layout.cap = some c := by
  unfold descriptor at hd
  revert hd
  cases wordAt st q Layout.len <;> cases wordAt st q Layout.head <;> cases wordAt st q Layout.cap <;>
    intro hd <;> simp_all

theorem ov_root?_mem {st : Store} {r : Root} {h : Held} (hr : st.root? r = some h) : (r, h) ∈ st.roots := by
  unfold Store.root? at hr
  cases hf : st.roots.find? (·.1 == r) with
  | none => rw [hf] at hr; cases hr
  | some e =>
    rw [hf] at hr
    have hm := List.mem_of_find?_eq_some hf
    have hp : e.1 = r := by simpa using List.find?_some hf
    obtain ⟨e₁, e₂⟩ := e
    have h₁ : e₁ = r := hp
    have h₂ : e₂ = h := Option.some.inj hr
    rw [← h₁, ← h₂]
    exact hm

/-- Each place of `es` is a slot of the storage at `b`. -/
def SlotsOf (b : Place) (es : List Place) : Prop := ∀ e ∈ es, ∃ k, e = b.below [Layout.slots, k]

theorem ov_range_ok {r : Root} {b : RunBase} {es keys : List Place}
    (h : rangeHeldOk (r, .range b es keys) = true) : SlotsOf b es ∧ es.Nodup := by
  simp only [rangeHeldOk, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun e he => ⟨e.path.getLastD 0, by simpa using h.1 e he⟩, ov_distinct_nodup es h.2⟩

/-- A range reference the store holds holds distinct slots of its base
(`rangesWellFormed`). -/
theorem ov_root_range {st : Store} (hwf : rangesWellFormed st = true) {r : Root} {b : RunBase}
    {es keys : List Place} (hr : st.root? r = some (.range b es keys)) : SlotsOf b es ∧ es.Nodup := by
  exact ov_range_ok (r := r) (b := b) (es := es) (keys := keys) (List.all_eq_true.mp hwf _ (ov_root?_mem hr))

theorem ov_get_range {st : Store} (hwf : rangesWellFormed st = true) {q : Place} {b : RunBase}
    {es keys : List Place} (hg : st.get? q = some (.range b es keys)) : SlotsOf b es ∧ es.Nodup := by
  obtain ⟨r, path⟩ := q
  cases path with
  | nil => exact ov_root_range hwf hg
  | cons x xs =>
    obtain ⟨v, hv⟩ := ov_get_deep (by simp) hg
    cases hv

theorem ov_take_append (l₁ l₂ : List Char) : (l₁ ++ l₂).take l₁.length = l₁ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

/-- The binding a reference parameter's target is held in has an entry name. -/
theorem ov_isEntryName (x : String) : isEntryName (entryName x) = true := by
  have he : entryName x = "$in" ++ x := by
    first
      | rfl
      | (simp [entryName]; done)
  have ht : ("$in" ++ x).toList = "$in".toList ++ x.toList := by
    first
      | exact String.toList_append
      | exact String.toList_append ..
      | simp
      | rfl
  unfold isEntryName
  rw [he, ht, ov_take_append]
  all_goals exact beq_self_eq_true _

/-- A binding of activation `act` named as an entry binding holds targets
outside `act`, where `passedOutside` holds of it. -/
theorem ov_passedOutside_entry {act : ActId} {n : String} {h : Held} (hn : isEntryName n = true)
    (hp : passedOutside act (.binding act n, h) = true) : (h.targets.getD []).all (outsideAct act) = true := by
  have hne : (act != act) = false := by simp
  simp only [passedOutside, hne, hn, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hp
  exact hp.1

/-- The targets a reference parameter was passed on entry lie outside the
activation (`passedRefsOutside`). -/
theorem ov_entry_outside {st : Store} {act : ActId} (hent : passedRefsOutside st act = true) (n : String)
    {h : Held} (hr : st.root? (.binding act (entryName n)) = some h) :
    ∀ q ∈ h.targets.getD [], ∀ m, q.root ≠ .binding act m := by
  intro q hq m hqm
  have h₁ : passedOutside act (.binding act (entryName n), h) = true :=
    List.all_eq_true.mp hent _ (ov_root?_mem hr)
  have h₂ := ov_passedOutside_entry (ov_isEntryName n) h₁
  have h₃ := List.all_eq_true.mp h₂ q hq
  simp [outsideAct, hqm] at h₃

/-- The base of a range a reference parameter was passed lies outside the
activation too. -/
theorem ov_entry_base_outside {st : Store} {act : ActId} (hent : passedRefsOutside st act = true) (n : String)
    {b : RunBase} {es ks : List Place}
    (hr : st.root? (.binding act (entryName n)) = some (.range b es ks)) : ∀ m, b.root ≠ .binding act m := by
  have hp := List.all_eq_true.mp hent _ (ov_root?_mem hr)
  simp [passedOutside, ov_isEntryName, Held.support, RefSupport.places, Held.base] at hp
  intro m eq
  simp [outsideAct, eq] at hp

/-! ## Selections -/

/-- The machine places an optional selection holds. -/
def ovPlaces : Option Sel → List Place
  | some s => s.places
  | none => []

theorem ov_mem_none {x : Place} : x ∉ ovPlaces none := by simp [ovPlaces]

theorem ov_mem_one {x p : Place} : x ∈ ovPlaces (some (.one p)) ↔ x = p := by simp [ovPlaces, Sel.places]

theorem ov_mem_elems {x : Place} {b : RunBase} {es : List Place} : x ∈ ovPlaces (some (.elems b es)) ↔ x ∈ es :=
  Iff.rfl

/-- What an optional selection reaches (`Sel.reach`). -/
def ovReach : Option Sel → List Place
  | some s => s.reach
  | none => []

theorem ov_reach_none {x : Place} : x ∉ ovReach none := by simp [ovReach]

theorem ov_reach_one {x p : Place} : x ∈ ovReach (some (.one p)) ↔ x = p := by
  simp [ovReach, Sel.reach]

theorem ov_reach_elems {x : Place} {b : RunBase} {es : List Place} :
    x ∈ ovReach (some (.elems b es)) ↔ x ∈ es ∨ (b.keyed = true ∧ x = b.below [Layout.lengths]) := by
  cases h : b.keyed <;> simp [ovReach, Sel.reach, h]

theorem ov_places_reach {o : Option Sel} {x : Place} (h : x ∈ ovPlaces o) : x ∈ ovReach o := by
  cases o with
  | none => exact absurd h ov_mem_none
  | some sel => exact Sel.places_reach h

/-- The places a selection's own steps land in: those it selects, and for
entries of a map each of the map's lengths. All lie equally deep. -/
def ovCell (o : Option Sel) (x : Place) : Prop :=
  x ∈ ovPlaces o ∨ ∃ b es n, o = some (.elems b es) ∧ b.keyed = true ∧ x = b.below [Layout.lengths, n]

theorem ov_cell_none {x : Place} : ¬ ovCell none x := by
  rintro (h | ⟨_, _, _, h, _⟩)
  · exact ov_mem_none h
  · cases h

theorem ov_cell_one {x p : Place} : ovCell (some (.one p)) x ↔ x = p := by
  constructor
  · rintro (h | ⟨_, _, _, h, _⟩)
    · exact ov_mem_one.mp h
    · cases h
  · exact fun h => .inl (ov_mem_one.mpr h)

theorem ov_cell_elems {x : Place} {b : RunBase} {es : List Place} :
    ovCell (some (.elems b es)) x ↔
      x ∈ es ∨ (b.keyed = true ∧ ∃ n, x = b.below [Layout.lengths, n]) := by
  constructor
  · rintro (h | ⟨_, _, n, h, map, eq⟩)
    · exact .inl h
    · cases h
      exact .inr ⟨map, n, eq⟩
  · rintro (h | ⟨map, n, eq⟩)
    · exact .inl h
    · exact .inr ⟨_, _, n, rfl, map, eq⟩

/-- Each such place is one the selection reaches or lies under one. -/
theorem ov_cell_reach {o : Option Sel} {x : Place} (h : ovCell o x) :
    ∃ y ∈ ovReach o, y.covers x = true := by
  rcases h with h | ⟨b, es, n, rfl, map, rfl⟩
  · exact ⟨x, ov_places_reach h, ov_covers_refl x⟩
  · exact ⟨_, ov_reach_elems.mpr (.inr ⟨map, rfl⟩), ov_covers_iff.mpr ⟨rfl, by simp [Place.below]⟩⟩

theorem ov_holds_iff {x : Sel} {q : Place} :
    x.holds q = true ↔ ∃ a, ovCell (some x) a ∧ a.covers q = true := by
  cases x with
  | one p =>
    simp only [Sel.holds, Sel.places, Bool.or_false, List.any_cons, List.any_nil]
    exact ⟨fun h => ⟨p, ov_cell_one.mpr rfl, h⟩, fun ⟨a, ha, h⟩ => ov_cell_one.mp ha ▸ h⟩
  | elems b es =>
    simp only [Sel.holds, Sel.places, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne]
    constructor
    · rintro (⟨a, ha, h⟩ | ⟨⟨map, h⟩, ne⟩)
      · exact ⟨a, ov_cell_elems.mpr (.inl ha), h⟩
      · obtain ⟨root, tail, path⟩ := ov_covers_iff.mp h
        cases tail with
        | nil =>
          refine absurd ?_ ne
          cases q with
          | mk r p =>
            have root' : r = b.root := root
            have path' : (b.below [Layout.lengths]).path ++ [] = p := path
            subst root'
            subst path'
            simp [Place.below]
        | cons n rest =>
          refine ⟨b.below [Layout.lengths, n], ov_cell_elems.mpr (.inr ⟨map, n, rfl⟩), ov_covers_iff.mpr ⟨root, rest, ?_⟩⟩
          rw [← path]
          simp [Place.below]
    · rintro ⟨a, ha, h⟩
      rcases ov_cell_elems.mp ha with ha | ⟨map, n, rfl⟩
      · exact .inl ⟨a, ha, h⟩
      · obtain ⟨root, tail, path⟩ := ov_covers_iff.mp h
        refine .inr ⟨⟨map, ov_covers_iff.mpr ⟨root, n :: tail, ?_⟩⟩, ?_⟩
        · rw [← path]
          simp [Place.below]
        · intro eq
          have len := congrArg (fun p : Place => p.path.length) eq
          simp only [← path, List.length_append] at len
          simp [Place.below] at len
          omega

/-- Every place of a selection of elements is a slot of its base. -/
def SibsO : Option Sel → Prop
  | some (.elems b es) => SlotsOf b es
  | _ => True

/-- The elements a selection of elements holds are distinct. -/
def NodupO : Option Sel → Prop
  | some (.elems _ es) => es.Nodup
  | _ => True

/-- Every place a selection reaches has a nonempty path or lies in a frozen
object's value, so a referent step does not move it. -/
def DeepO (o : Option Sel) : Prop := ∀ x ∈ ovReach o, x.path ≠ [] ∨ x.root.isFrozen = true

/-- No place one selection reaches overlaps a place the other reaches. -/
def ApartO (o₁ o₂ : Option Sel) : Prop :=
  ∀ x ∈ ovReach o₁, ∀ y ∈ ovReach o₂, x.overlaps y = false

/-- The same outside the value of a frozen object. -/
def ClearO (o₁ o₂ : Option Sel) : Prop :=
  ∀ x ∈ ovReach o₁, ∀ y ∈ ovReach o₂, x.clashes y = false

theorem ApartO.clear {o₁ o₂ : Option Sel} (h : ApartO o₁ o₂) : ClearO o₁ o₂ :=
  fun x hx y hy => ov_outside (h x hx y hy)

/-- Every pair of places of two selections is one place or does not overlap. -/
def SameOrApart (o₁ o₂ : Option Sel) : Prop :=
  ∀ x ∈ ovPlaces o₁, ∀ y ∈ ovPlaces o₂, x = y ∨ x.overlaps y = false

/-- The same outside the value of a frozen object. -/
def EqOrApart (o₁ o₂ : Option Sel) : Prop :=
  ∀ x ∈ ovPlaces o₁, ∀ y ∈ ovPlaces o₂, x = y ∨ x.clashes y = false

/-- No selection, or a selection of elements of `q₀` that are its slots. -/
def SlotsUnder (q₀ : Place) : Option Sel → Prop
  | none => True
  | some (.one _) => False
  | some (.elems b es) => b.toPlace = q₀ ∧ SlotsOf q₀ es

/-- No selection, or one slot of `q₀`. -/
def OneSlot (q₀ : Place) : Option Sel → Prop
  | none => True
  | some (.one x) => ∃ k, x = q₀.below [Layout.slots, k]
  | some (.elems _ _) => False

/-- What two selections reached by identical or transparent steps from one
selection are: one selection, selections of slots of one storage, or
selections of places a referent step does not move, none of which overlaps one
of the other's. -/
def Inv2 (o₁ o₂ : Option Sel) : Prop :=
  (o₁ = o₂ ∧ SibsO o₁) ∨ (∃ q₀, SlotsUnder q₀ o₁ ∧ SlotsUnder q₀ o₂) ∨
    (ApartO o₁ o₂ ∧ DeepO o₁ ∧ DeepO o₂)

/-- What a static root's selection's places are rooted in. -/
def RootOK (act : ActId) : SRoot → Root → Prop
  | .binding n, R => R = .binding act n
  | .refParam _, R => ∀ n, R ≠ .binding act n
  | .constant c, R => R = .constant c
  | .state _, R => ∃ o, R = .state o

theorem ov_slotsOf_slotPlaces (sub : Subscript) (q : Place) (hh c : Nat) (offs : List Nat) :
    SlotsOf q (slotPlaces sub q hh c offs) := by
  intro e he
  unfold slotPlaces at he
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
  exact ⟨_, rfl⟩

theorem ov_rootOK_apart {act : ActId} {r₁ r₂ : SRoot} {R₁ R₂ : Root} (h : rootsApart r₁ r₂ = true)
    (h₁ : RootOK act r₁ R₁) (h₂ : RootOK act r₂ R₂) : R₁ ≠ R₂ := by
  intro e
  cases r₁ with
  | binding n =>
    have e₁ : R₁ = .binding act n := h₁
    cases r₂ with
    | binding n' =>
      have e₂ : R₂ = .binding act n' := h₂
      rw [e₁, e₂] at e
      injection e with _ hn
      subst hn
      simp [rootsApart] at h
    | refParam _ => exact h₂ n (by rw [← e]; exact e₁)
    | constant c =>
      have e₂ : R₂ = .constant c := h₂
      rw [e₁, e₂] at e
      cases e
    | state _ =>
      obtain ⟨o, e₂⟩ := h₂
      rw [e₁, e₂] at e
      cases e
  | refParam _ =>
    cases r₂ with
    | binding n' =>
      have e₂ : R₂ = .binding act n' := h₂
      exact h₁ n' (by rw [e]; exact e₂)
    | refParam _ => simp [rootsApart] at h
    | constant _ => simp [rootsApart] at h
    | state _ => simp [rootsApart] at h
  | constant c =>
    have e₁ : R₁ = .constant c := h₁
    cases r₂ with
    | binding n' =>
      have e₂ : R₂ = .binding act n' := h₂
      rw [e₁, e₂] at e
      cases e
    | refParam _ => simp [rootsApart] at h
    | constant c' =>
      have e₂ : R₂ = .constant c' := h₂
      rw [e₁, e₂] at e
      injection e with hc
      subst hc
      simp [rootsApart] at h
    | state _ =>
      obtain ⟨o, e₂⟩ := h₂
      rw [e₁, e₂] at e
      cases e
  | state _ =>
    obtain ⟨o, e₁⟩ := h₁
    cases r₂ with
    | binding n' =>
      have e₂ : R₂ = .binding act n' := h₂
      rw [e₁, e₂] at e
      cases e
    | refParam _ => simp [rootsApart] at h
    | constant c =>
      have e₂ : R₂ = .constant c := h₂
      rw [e₁, e₂] at e
      cases e
    | state _ => simp [rootsApart] at h

theorem ov_under_slot {q₀ : Place} {o : Option Sel} (h : SlotsUnder q₀ o) {x : Place}
    (hx : x ∈ ovPlaces o) : ∃ k, x = q₀.below [Layout.slots, k] := by
  cases o with
  | none => exact absurd hx ov_mem_none
  | some sel =>
    cases sel with
    | one _ => exact (h : False).elim
    | elems _ es => exact h.2 x (ov_mem_elems.mp hx)

theorem ov_oneSlot_deep {q₀ : Place} {r : Option Sel} (h : OneSlot q₀ r) : DeepO r := by
  intro x hx
  cases r with
  | none => exact absurd hx ov_reach_none
  | some s =>
    cases s with
    | elems _ _ => exact (h : False).elim
    | one y =>
      obtain ⟨k, rfl⟩ := h
      rw [ov_reach_one.mp hx]
      exact .inl (ov_below_ne_nil q₀ _ _)

/-- Two selections each no place or one slot of `q₀` are one selection, or
select places that do not overlap. -/
theorem ov_inv2_ones {q₀ : Place} {r₁ r₂ : Option Sel} (h₁ : OneSlot q₀ r₁) (h₂ : OneSlot q₀ r₂) :
    Inv2 r₁ r₂ := by
  cases r₁ with
  | none =>
    cases r₂ with
    | none => exact .inl ⟨rfl, trivial⟩
    | some s₂ =>
      exact .inr (.inr ⟨fun x hx => absurd hx ov_reach_none, fun x hx => absurd hx ov_reach_none,
        ov_oneSlot_deep h₂⟩)
  | some s₁ =>
    cases r₂ with
    | none =>
      exact .inr (.inr ⟨fun _ _ y hy => absurd hy ov_reach_none, ov_oneSlot_deep h₁,
        fun x hx => absurd hx ov_reach_none⟩)
    | some s₂ =>
      cases s₁ with
      | elems _ _ => exact (h₁ : False).elim
      | one x =>
        cases s₂ with
        | elems _ _ => exact (h₂ : False).elim
        | one y =>
          obtain ⟨u, rfl⟩ := h₁
          obtain ⟨v, rfl⟩ := h₂
          by_cases huv : u = v
          · subst huv
            exact .inl ⟨rfl, trivial⟩
          · refine .inr (.inr ⟨?_, ov_oneSlot_deep ⟨u, rfl⟩, ov_oneSlot_deep ⟨v, rfl⟩⟩)
            intro a ha b hb
            rw [ov_reach_one.mp ha, ov_reach_one.mp hb]
            exact ov_below_apart q₀ [Layout.slots] [] [] huv

/-- A map's lengths at two counts are one place or do not overlap. -/
theorem ov_inv2_lengths {q : Place} (n k : Nat) :
    Inv2 (some (.one (q.below [Layout.lengths, n]))) (some (.one (q.below [Layout.lengths, k]))) := by
  by_cases h : n = k
  · subst h
    exact .inl ⟨rfl, trivial⟩
  · refine .inr (.inr ⟨?_, ?_, ?_⟩)
    · intro a ha b hb
      rw [ov_reach_one.mp ha, ov_reach_one.mp hb]
      exact ov_below_apart q [Layout.lengths] [] [] h
    · intro a ha
      rw [ov_reach_one.mp ha]
      exact .inl (ov_below_ne_nil q _ _)
    · intro a ha
      rw [ov_reach_one.mp ha]
      exact .inl (ov_below_ne_nil q _ _)

/-- What `Inv2` gives at the end of two places: each pair of their machine
places is one place or does not overlap. -/
theorem ov_inv2_final {o₁ o₂ : Option Sel} (h : Inv2 o₁ o₂) : SameOrApart o₁ o₂ := by
  intro x hx y hy
  rcases h with ⟨he, hs⟩ | ⟨q₀, h₁, h₂⟩ | ⟨ha, _, _⟩
  · rw [← he] at hy
    cases o₁ with
    | none => exact absurd hx ov_mem_none
    | some sel =>
      cases sel with
      | one p => exact .inl (by rw [ov_mem_one.mp hx, ov_mem_one.mp hy])
      | elems b es =>
        obtain ⟨u, rfl⟩ := hs x (ov_mem_elems.mp hx)
        obtain ⟨v, rfl⟩ := hs y (ov_mem_elems.mp hy)
        exact ov_slots_eq_or_apart b u v
  · obtain ⟨u, rfl⟩ := ov_under_slot h₁ hx
    obtain ⟨v, rfl⟩ := ov_under_slot h₂ hy
    exact ov_slots_eq_or_apart q₀ u v
  · exact .inr (ha x (ov_places_reach hx) y (ov_places_reach hy))

/-! ## One step of `concretize` -/

section
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}
  {pr : Query Ty → Bool}

/-- One step of `concretize`'s fold. -/
def ovStep (tc : TypeCells Ty) (val : Valuation) (st : Store) (o : Option Sel) (s : StepR Ty) :
    Option Sel :=
  o.bind fun sel => selStep tc val st sel s

/-- The `len` of a selection's storage or range (`lenOf`). -/
def ovLen (st : Store) : Option Sel → Option Nat
  | some (.one q) => wordAt st q Layout.len
  | some (.elems _ es) => some es.length
  | none => none

/-- The logical offsets a step that selects slots selects in a storage of
`len` `n` and capacity `c`, as `selStep` computes them, `all` every offset
below the capacity; none for a segment, whose offsets its value's extent
gives. -/
def ovOffs (tc : TypeCells Ty) (val : Valuation) (n c : Nat) : StepR Ty → List Nat
  | .index _ i => [val i]
  | .range _ lo hi => offsets (val lo) (val hi)
  | .page t k => offsets (val k * tc.pageSize t) (min ((val k + 1) * tc.pageSize t) n)
  | .segAll _ => offsets 0 c
  | .part _ w => partOffsets w n c
  | _ => []

/-- Whether a step selects slots by offsets below the `len` of the storage
it steps from: an index, a range, a page or a window part, and not a
segment or `all`. -/
def ovLenSlot : StepR Ty → Bool
  | .index .. | .range .. | .page .. | .part .. => true
  | _ => false

/-- The bounds and storage shape used in one comparison. A segment uses
the run's element total in place of its segment count. -/
def OkO (tc : TypeCells Ty) (val : Valuation) (st : Store) (o : Option Sel) (s : StepR Ty) : Prop :=
  (match s with
   | .index _ i => ∃ n, ovLen st o = some n ∧ val i < n
   | .range _ _ hi => ∃ n, ovLen st o = some n ∧ val hi ≤ n
   | .segment t i => (∃ n, ovLen st o = some n ∧ val i < n) ∧
       ∀ q, o = some (.one q) → (Sel.one q).stepShaped tc val st (.segment t i) = true
   | _ => True) ∧
  (ovLenSlot s = true → ∀ q, o = some (.one q) → ∀ n hh c, descriptor st q = some (n, hh, c) → n ≤ c)

/-- The bound `OkO` gives a step at a `len` `n`. -/
def OkN (val : Valuation) (n : Nat) : StepR Ty → Prop
  | .index _ i => val i < n
  | .range _ _ hi => val hi ≤ n
  | _ => True

/-- `OkO` along the steps after a prefix `pa` of a place rooted at `r`. -/
def OkAlong (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (r : SRoot) :
    List (StepR Ty) → List (StepR Ty) → Prop
  | _, [] => True
  | pa, s :: l => OkO tc val st (concretize tc val st act ⟨r, pa⟩) s ∧ OkAlong tc val st act r (pa ++ [s]) l

/-- `stepJudge`'s third guard. -/
def ovGuard (tc : TypeCells Ty) (base : RPlace Ty) (a b : StepR Ty) : Bool :=
  a.isSlot && b.isSlot && !(a.injectiveIn tc && base.elemsDistinct tc)

theorem ov_step_some {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    (sel : Sel) (s : StepR Ty) : ovStep tc val st (some sel) s = selStep tc val st sel s :=
  rfl

theorem ov_selPlaces {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {act : ActId} (p : RPlace Ty) :
    selPlaces tc val st act p = ovPlaces (concretize tc val st act p) := by
  unfold selPlaces
  cases concretize tc val st act p <;> rfl

theorem ov_conc_append {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {act : ActId} (r : SRoot) (pa l : List (StepR Ty)) :
    concretize tc val st act ⟨r, pa ++ l⟩ = l.foldl (ovStep tc val st) (concretize tc val st act ⟨r, pa⟩) := by
  simp only [concretize, List.foldl_append] <;> rfl

theorem ov_conc_snoc (r : SRoot) (pa : List (StepR Ty)) (s : StepR Ty) :
    concretize tc val st act ⟨r, pa ++ [s]⟩ = ovStep tc val st (concretize tc val st act ⟨r, pa⟩) s := by
  rw [ov_conc_append] <;> rfl

theorem ov_conc_fold {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {act : ActId} (p : RPlace Ty) :
    concretize tc val st act p = p.steps.foldl (ovStep tc val st) (rootSel st act p.root) := rfl

omit [DecidableEq Ty] in
/-- A final selector acts on the selection of its prefix, including
when the leading referent step reads a binding made in this row. -/
theorem resolve_final_step (step : Sel → StepR Ty → Option Sel) (b : Body Ty)
    (st : Store) (act : ActId) (refs : List (String × Option Sel)) (p : RPlace Ty)
    (s : StepR Ty) (hs : s ≠ .deref) :
    resolvePlaceWith step b st act refs (p.extend [s]) =
      (resolvePlaceWith step b st act refs p).bind (fun x => step x s) := by
  rcases p with ⟨root, steps⟩
  cases root with
  | refParam | constant | state => simp [resolvePlaceWith, RPlace.extend, List.foldl_append]
  | binding r =>
    cases steps with
    | nil => cases s <;> first | contradiction | rfl
    | cons x rest =>
      cases x <;> simp [resolvePlaceWith, RPlace.extend, List.foldl_append]
      split <;> rfl

/-- What a row step reads from a selection: a part of one place, or the length
of selected entries, which their map keeps (`Layout.lengths`). It reads no
store, and is `rowSel` but for that length, which nothing writes. -/
def rowReadStep (o : Option Sel) (s : RowStep) : Option Sel :=
  match o, s with
  | some (.one q), s => some (.one (q.below [s.part]))
  | some (.elems b es), .measure m =>
    if m == Layout.len && b.keyed then some (.one (b.below [Layout.lengths, es.length])) else none
  | _, _ => none

/-- What a row path's steps read from a selection. -/
def rowReach (steps : List RowStep) (o : Option Sel) : Option Sel := steps.foldl rowReadStep o

theorem rowReach_of_sels {steps : List RowStep} {o : Option Sel} {z : Sel}
    (h : rowSels steps o = some z) : rowReach steps o = some z := by
  induction steps generalizing o with
  | nil => exact h
  | cons s ss ih =>
    change rowSels ss (rowSel o s) = some z at h
    change rowReach ss (rowReadStep o s) = some z
    cases o with
    | none => exact absurd ((rowSels_none ss).symm.trans h) nofun
    | some x =>
      cases x with
      | one q => exact ih h
      | elems b es => exact absurd ((rowSels_none ss).symm.trans h) nofun

/-- What a row path writes below a selection lies under a place it selects. -/
theorem rowSels_below {steps : List RowStep} {o : Option Sel} {q : Place}
    (h : q ∈ ovPlaces (rowSels steps o)) : ∃ y ∈ ovPlaces o, y.covers q = true := by
  cases o with
  | none => rw [rowSels_none] at h; exact absurd h ov_mem_none
  | some x =>
    cases x with
    | one p =>
      rw [rowSels_one] at h
      exact ⟨p, ov_mem_one.mpr rfl, by rw [ov_mem_one.mp h]; exact ov_covers_below p _⟩
    | elems b es =>
      cases steps with
      | nil => exact ⟨q, h, ov_covers_refl q⟩
      | cons s ss =>
        change q ∈ ovPlaces (rowSels ss none) at h
        rw [rowSels_none] at h
        exact absurd h ov_mem_none

theorem rowReach_one (steps : List RowStep) (q : Place) :
    rowReach steps (some (.one q)) = some (.one (q.below (steps.map RowStep.part))) :=
  rowReach_of_sels (rowSels_one steps q)

/-- What an entry's path writes below a passed reference is among what it reads. -/
theorem rowReach_places {path : RowPath} {v : Option Held} {q : Place} (h : q ∈ heldRowPlaces path v) :
    q ∈ ovPlaces (rowReach path.steps (v.bind Held.sel?)) := by
  unfold heldRowPlaces at h
  cases s : rowSels path.steps (v.bind Held.sel?) with
  | none => simp [s] at h
  | some z =>
    rw [rowReach_of_sels s]
    simpa [s, ovPlaces] using h

omit [DecidableEq Ty] in
theorem ovStep_rowStep (o : Option Sel) (s : RowStep) :
    ovStep tc val st o (RowStep.toStepR s) = rowReadStep o s := by
  cases o with
  | none => rfl
  | some sel => cases sel <;> cases s <;> rfl

omit [DecidableEq Ty] in
theorem fold_rowSteps (steps : List RowStep) (o : Option Sel) :
    (steps.map RowStep.toStepR).foldl (ovStep tc val st) o = rowReach steps o := by
  induction steps generalizing o with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.foldl_cons, ovStep_rowStep]
    exact ih _

/-- A substituted row path selects what its steps select from what the
argument's place selects. -/
theorem concretize_subst (path : RowPath) (p : RPlace Ty) :
    concretize tc val st act (path.subst p) = rowReach path.steps (concretize tc val st act p) :=
  (ov_conc_append p.root p.steps (path.steps.map RowStep.toStepR)).trans (fold_rowSteps _ _)

/-- A row path selects what its steps read from what its parameter's
entry binding holds. -/
theorem concretize_entry (path : RowPath) :
    concretize tc val st act path.place =
      rowReach path.steps ((st.root? (.binding act (entryName path.param))).bind Held.sel?) := by
  rw [ov_conc_fold]
  show (path.steps.map RowStep.toStepR).foldl (ovStep tc val st) (rootSel st act (.refParam path.param)) = _
  rw [fold_rowSteps]
  congr 1
  simp only [rootSel]
  cases st.root? (.binding act (entryName path.param)) with
  | none => rfl
  | some h => cases h <;> rfl

/-- What an entry's path writes below its parameter's entry target is among
what it selects. -/
theorem selPlaces_entry {path : RowPath} {q : Place}
    (h : q ∈ heldRowPlaces path (st.root? (.binding act (entryName path.param)))) :
    q ∈ selPlaces tc val st act path.place := by
  rw [ov_selPlaces, concretize_entry]
  exact rowReach_places h

/-- A row path's selection reads the store only at its parameter's entry
binding: each of its steps selects a part of one place. -/
theorem row_path_selection_eq {st' : Store} (path : RowPath)
    (h : st.root? (.binding act (entryName path.param)) = st'.root? (.binding act (entryName path.param))) :
    concretize tc val st act path.place = concretize tc val st' act path.place := by
  rw [concretize_entry, concretize_entry, h]

theorem ov_isSlot_of_baseTy {Ty : Type} [DecidableEq Ty]
    {s : StepR Ty} {t : Ty} (h : s.baseTy? = some t) : s.isSlot = true := by
  cases s <;> first | rfl | cases h

theorem ov_baseTy_of_isSlot {Ty : Type} [DecidableEq Ty]
    {s : StepR Ty} (h : s.isSlot = true) :
    (∃ i, s = .key i) ∨ (∃ i, s = .keys i) ∨ ∃ t, s.baseTy? = some t := by
  cases s <;> first
    | exact .inl ⟨_, rfl⟩
    | exact .inr (.inl ⟨_, rfl⟩)
    | exact .inr (.inr ⟨_, rfl⟩)
    | cases h

/-! ### What one step selects -/

omit [DecidableEq Ty] in
theorem ov_sel_key (q : Place) (i : Sym) :
    selStep tc val st (.one q) (.key i) = none ∨
      selStep tc val st (.one q) (.key i) = some (.one (q.below [Layout.slots, val i])) := by
  simp only [selStep]
  split <;> simp

omit [DecidableEq Ty] in
theorem ov_sel_keys (q : Place) (i : Sym) :
    selStep tc val st (.one q) (.keys i) = none ∨
      ∃ es, selStep tc val st (.one q) (.keys i) = some (.elems q.keyedBase es) ∧ SlotsOf q es ∧ es.Nodup := by
  simp only [selStep]
  split
  · unfold entriesAt
    split
    · exact .inl rfl
    · try dsimp only
      split
      · rename_i nd
        refine .inr ⟨_, rfl, ?_, nd⟩
        intro p hp
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
        exact ⟨Sparse.index k, rfl⟩
      · exact .inl rfl
  · exact .inl rfl

theorem ov_sel_index {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {q : Place} {n hh c : Nat} (hd : descriptor st q = some (n, hh, c)) (t : Ty) (i : Sym) :
    selStep tc val st (.one q) (.index t i) =
      some (.one (q.below [Layout.slots, (tc.subscript t).slot hh c (val i)])) := by
  simp only [selStep, hd] <;> rfl

def ovStart (tc : TypeCells Ty) (val : Valuation) : StepR Ty → Nat
  | .range _ lo _ => val lo
  | .page t k => val k * tc.pageSize t
  | _ => 0

theorem ov_sel_elems {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {q : Place} {n hh c : Nat} (hd : descriptor st q = some (n, hh, c)) {s : StepR Ty}
    {t : Ty} (ht : s.baseTy? = some t) (he : s.selectsElems = true) (hs : ∀ t' i, s ≠ .segment t' i) :
    selStep tc val st (.one q) s = some (.elems (q.run.advance (ovStart tc val s)) (slotPlaces (tc.subscript t) q hh c (ovOffs tc val n c s))) := by
  cases s with
  | deref => cases ht
  | field _ => cases ht
  | payload _ _ => cases ht
  | measure _ => cases ht
  | content => cases ht
  | key _ | keys _ => cases ht
  | index _ _ => cases he
  | segment t' i => exact absurd rfl (hs t' i)
  | range t' lo hi =>
    cases ht
    simp only [selStep, hd] <;> rfl
  | segAll t' =>
    cases ht
    simp only [selStep, hd] <;> rfl
  | page t' k =>
    cases ht
    simp only [selStep, hd] <;> rfl
  | part t' w =>
    cases ht
    simp only [selStep, hd] <;> rfl

theorem ov_one_slot_none {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {q : Place} (hd : descriptor st q = none) {s : StepR Ty} {t : Ty}
    (ht : s.baseTy? = some t) (hs : ∀ t' i, s ≠ .segment t' i) : selStep tc val st (.one q) s = none := by
  cases s with
  | deref => cases ht
  | field _ => cases ht
  | payload _ _ => cases ht
  | measure _ => cases ht
  | content => cases ht
  | segment t' i => exact absurd rfl (hs t' i)
  | key _ | keys _ => cases ht
  | index _ _ => simp only [selStep, hd] <;> rfl
  | range _ _ _ => simp only [selStep, hd] <;> rfl
  | segAll _ => simp only [selStep, hd] <;> rfl
  | page _ _ => simp only [selStep, hd] <;> rfl
  | part _ _ => simp only [selStep, hd] <;> rfl

theorem ov_one_slot_places {q : Place} {n hh c : Nat} (hd : descriptor st q = some (n, hh, c))
    {s : StepR Ty} {t : Ty} (ht : s.baseTy? = some t) (hs : ∀ t' i, s ≠ .segment t' i) :
    ovPlaces (selStep tc val st (.one q) s) = slotPlaces (tc.subscript t) q hh c (ovOffs tc val n c s) := by
  cases s with
  | deref => cases ht
  | field _ => cases ht
  | payload _ _ => cases ht
  | measure _ => cases ht
  | content => cases ht
  | segment t' i => exact absurd rfl (hs t' i)
  | key _ | keys _ => cases ht
  | index t' i =>
    cases ht
    rw [ov_sel_index hd] <;> rfl
  | range t' lo hi => rw [ov_sel_elems hd ht rfl hs] <;> rfl
  | segAll t' => rw [ov_sel_elems hd ht rfl hs] <;> rfl
  | page t' k => rw [ov_sel_elems hd ht rfl hs] <;> rfl
  | part t' w => rw [ov_sel_elems hd ht rfl hs] <;> rfl

theorem ov_sel_segment {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    (q : Place) (t : Ty) (i : Sym) :
    selStep tc val st (.one q) (.segment t i) = none ∨
      ∃ hh c lo hi, selStep tc val st (.one q) (.segment t i) =
        some (.elems (q.run.advance lo) (slotPlaces (tc.subscript t) q hh c (offsets lo hi))) := by
  cases hg : st.get? q with
  | none => exact .inl (by simp only [selStep, hg] <;> rfl)
  | some h =>
    cases h with
    | ref p => exact .inl (by simp only [selStep, hg] <;> rfl)
    | range b es => exact .inl (by simp only [selStep, hg] <;> rfl)
    | owned v =>
      cases hd : descriptor st q with
      | none => exact .inl (by simp only [selStep, hg, hd] <;> rfl)
      | some d =>
        obtain ⟨n, hh, c⟩ := d
        cases he : tc.segmentExtent t v (val i) with
        | none => exact .inl (by simp only [selStep, hg, hd, he] <;> rfl)
        | some ab =>
          obtain ⟨lo, hi⟩ := ab
          exact .inr ⟨hh, c, lo, hi, by simp only [selStep, hg, hd, he] <;> rfl⟩

theorem ov_sel_elems_index {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    (b : RunBase) (es : List Place) (t : Ty) (i : Sym) :
    selStep tc val st (.elems b es) (.index t i) = es[val i]?.map Sel.one := rfl

theorem ov_sel_elems_range {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    (b : RunBase) (es : List Place) (t : Ty) (lo hi : Sym) :
    selStep tc val st (.elems b es) (.range t lo hi) =
      if b.keyed then none else some (.elems (b.advance (val lo)) ((es.drop (val lo)).take (val hi - val lo))) := rfl

theorem ov_sel_elems_measure {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    (b : RunBase) (es : List Place) (m : Nat) :
    selStep tc val st (.elems b es) (.measure m : StepR Ty) =
      if m == Layout.len && b.keyed then some (.one (b.below [Layout.lengths, es.length])) else none := rfl

theorem ov_sel_elems_deref {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    (b : RunBase) (es : List Place) :
    selStep tc val st (.elems b es) (.deref : StepR Ty) = some (.elems b es) := rfl

theorem ov_deref_deep {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {q : Place} (hq : q.path ≠ [] ∨ q.root.isFrozen = true) :
    selStep tc val st (.one q) (.deref : StepR Ty) = some (.one q) := by
  rcases hq with hq | hq
  · cases hg : st.get? q with
    | none => simp only [selStep, hg] <;> rfl
    | some h =>
      obtain ⟨v, rfl⟩ := ov_get_deep hq hg
      simp only [selStep, hg] <;> rfl
  · cases hg : st.get? q with
    | none => simp only [selStep, hg] <;> rfl
    | some h => cases h <;> simp [selStep, hg, hq]

/-- What a content step selects: the value of the object a handle at the place
names, or nothing. -/
theorem ov_content_shape {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    (sel : Sel) : selStep tc val st sel (.content : StepR Ty) = none ∨
      ∃ q o, sel = .one q ∧ st.get? q = some (.owned (.handle o)) ∧
        selStep tc val st sel (.content : StepR Ty) = some (.one ⟨.frozen o, []⟩) := by
  cases sel with
  | elems b es => exact .inl rfl
  | one q =>
    cases hg : st.get? q with
    | none => exact .inl (by simp [selStep, hg])
    | some h =>
      cases h with
      | ref _ _ => exact .inl (by simp [selStep, hg])
      | range _ _ _ => exact .inl (by simp [selStep, hg])
      | owned v =>
        cases v with
        | handle o => exact .inr ⟨q, o, rfl, hg, by simp [selStep, hg]⟩
        | _ => exact .inl (by simp [selStep, hg])

/-- What a content step reaches lies in a frozen object's value. -/
theorem ov_content_frozen {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {o : Option Sel} {x : Place} (hx : x ∈ ovReach (o.bind fun sel => selStep tc val st sel (.content : StepR Ty))) :
    x.root.isFrozen = true := by
  cases o with
  | none => exact absurd hx ov_reach_none
  | some sel =>
    change x ∈ ovReach (selStep tc val st sel (.content : StepR Ty)) at hx
    rcases ov_content_shape (tc := tc) (val := val) (st := st) sel with e | ⟨_, o, _, _, e⟩ <;> rw [e] at hx
    · exact absurd hx ov_reach_none
    · rw [ov_reach_one.mp hx]
      rfl

/-- What a step other than a referent or a content step selects from one place:
nothing, one place below it, or slots of its storage. -/
theorem ov_one_shape (q : Place) (s : StepR Ty) (hs : s ≠ .deref) (hc : s ≠ .content) :
    selStep tc val st (.one q) s = none ∨
      (∃ k rest, selStep tc val st (.one q) s = some (.one (q.below (k :: rest)))) ∨
      ∃ (start : Option Nat) (es : List Place),
        selStep tc val st (.one q) s = some (.elems ⟨q, start⟩ es) ∧ SlotsOf q es := by
  cases s with
  | deref => exact absurd rfl hs
  | content => exact absurd rfl hc
  | field i => exact .inr (.inl ⟨i, [], rfl⟩)
  | payload _ i => exact .inr (.inl ⟨i, [], rfl⟩)
  | measure m => exact .inr (.inl ⟨m, [], rfl⟩)
  | key i =>
    rcases ov_sel_key (tc := tc) (val := val) (st := st) q i with e | e
    · exact .inl e
    · exact .inr (.inl ⟨_, _, e⟩)
  | keys i =>
    rcases ov_sel_keys (tc := tc) (val := val) (st := st) q i with e | ⟨es, e, slots, _⟩
    · exact .inl e
    · exact .inr (.inr ⟨none, es, e, slots⟩)
  | index t i =>
    cases hd : descriptor st q with
    | none => exact .inl (ov_one_slot_none hd rfl (fun _ _ e => by cases e))
    | some d =>
      obtain ⟨n, hh, c⟩ := d
      exact .inr (.inl ⟨_, _, ov_sel_index hd t i⟩)
  | segment t i =>
    rcases ov_sel_segment (tc := tc) (val := val) (st := st) q t i with e | ⟨hh, c, lo, hi, e⟩
    · exact .inl e
    · exact .inr (.inr ⟨(q.run.advance lo).start, _, e, ov_slotsOf_slotPlaces _ _ _ _ _⟩)
  | range t lo hi =>
    cases hd : descriptor st q with
    | none => exact .inl (ov_one_slot_none hd rfl (fun _ _ e => by cases e))
    | some d =>
      obtain ⟨n, hh, c⟩ := d
      exact .inr (.inr ⟨(q.run.advance (ovStart tc val (.range t lo hi))).start, _,
        ov_sel_elems (s := (.range t lo hi)) hd rfl rfl (fun _ _ e => by cases e), ov_slotsOf_slotPlaces _ _ _ _ _⟩)
  | segAll t =>
    cases hd : descriptor st q with
    | none => exact .inl (ov_one_slot_none hd rfl (fun _ _ e => by cases e))
    | some d =>
      obtain ⟨n, hh, c⟩ := d
      exact .inr (.inr ⟨(q.run.advance (ovStart tc val (.segAll t))).start, _,
        ov_sel_elems (s := (.segAll t)) hd rfl rfl (fun _ _ e => by cases e), ov_slotsOf_slotPlaces _ _ _ _ _⟩)
  | page t k =>
    cases hd : descriptor st q with
    | none => exact .inl (ov_one_slot_none hd rfl (fun _ _ e => by cases e))
    | some d =>
      obtain ⟨n, hh, c⟩ := d
      exact .inr (.inr ⟨(q.run.advance (ovStart tc val (.page t k))).start, _,
        ov_sel_elems (s := (.page t k)) hd rfl rfl (fun _ _ e => by cases e), ov_slotsOf_slotPlaces _ _ _ _ _⟩)
  | part t w =>
    cases hd : descriptor st q with
    | none => exact .inl (ov_one_slot_none hd rfl (fun _ _ e => by cases e))
    | some d =>
      obtain ⟨n, hh, c⟩ := d
      exact .inr (.inr ⟨(q.run.advance (ovStart tc val (.part t w))).start, _,
        ov_sel_elems (s := (.part t w)) hd rfl rfl (fun _ _ e => by cases e), ov_slotsOf_slotPlaces _ _ _ _ _⟩)

/-- What a step other than a referent step selects from elements: nothing,
one of them, a run of them, or their length where they are entries of a map. -/
theorem ov_elems_shape (b : RunBase) (es : List Place) (s : StepR Ty) (hs : s ≠ .deref) :
    selStep tc val st (.elems b es) s = none ∨
      (∃ x, x ∈ es ∧ selStep tc val st (.elems b es) s = some (.one x)) ∨
      (∃ es', es'.Sublist es ∧ selStep tc val st (.elems b es) s = some (.elems (b.advance (ovStart tc val s)) es')) ∨
      (b.keyed = true ∧ s = .measure Layout.len ∧
        selStep tc val st (.elems b es) s = some (.one (b.below [Layout.lengths, es.length]))) := by
  cases s with
  | deref => exact absurd rfl hs
  | index t i =>
    cases h : es[val i]? with
    | none => exact .inl (by rw [ov_sel_elems_index, h] <;> rfl)
    | some x => exact .inr (.inl ⟨x, ov_mem_of_get es _ x h, by rw [ov_sel_elems_index, h] <;> rfl⟩)
  | range t lo hi =>
    cases h : b.keyed with
    | true => exact .inl (by rw [ov_sel_elems_range, h] <;> rfl)
    | false =>
      exact .inr (.inr (.inl ⟨_, (List.take_sublist _ _).trans (List.drop_sublist _ _),
        by rw [ov_sel_elems_range, h] <;> rfl⟩))
  | field _ => exact .inl rfl
  | payload _ _ => exact .inl rfl
  | measure m =>
    by_cases hm : m = Layout.len
    · subst hm
      cases h : b.keyed with
      | true => exact .inr (.inr (.inr ⟨rfl, rfl, by rw [ov_sel_elems_measure, h] <;> rfl⟩))
      | false => exact .inl (by rw [ov_sel_elems_measure, h] <;> rfl)
    · exact .inl (by rw [ov_sel_elems_measure, beq_false_of_ne hm] <;> rfl)
  | key _ | keys _ | segment _ _ | content => exact .inl rfl
  | segAll _ => exact .inl rfl
  | page _ _ => exact .inl rfl
  | part _ _ => exact .inl rfl

/-- A step that selects slots from one place selects slots of its storage. -/
theorem ov_one_slot_below {q : Place} {s : StepR Ty} (hs : s.isSlot = true) {y : Place}
    (hy : y ∈ ovPlaces (selStep tc val st (.one q) s)) : ∃ k, y = q.below [Layout.slots, k] := by
  rcases ov_baseTy_of_isSlot hs with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨t, ht⟩
  · rcases ov_sel_key (tc := tc) (val := val) (st := st) q i with e | e <;> rw [e] at hy
    · exact absurd hy ov_mem_none
    · exact ⟨val i, ov_mem_one.mp hy⟩
  · rcases ov_sel_keys (tc := tc) (val := val) (st := st) q i with e | ⟨es, e, slots, _⟩ <;> rw [e] at hy
    · exact absurd hy ov_mem_none
    · exact slots y (ov_mem_elems.mp hy)
  by_cases hseg : ∃ t' i, s = .segment t' i
  · obtain ⟨t', i, rfl⟩ := hseg
    rcases ov_sel_segment (tc := tc) (val := val) (st := st) q t' i with e | ⟨hh, c, lo, hi, e⟩
    · rw [e] at hy
      exact absurd hy ov_mem_none
    · rw [e] at hy
      exact ov_slotsOf_slotPlaces _ _ _ _ _ y (ov_mem_elems.mp hy)
  · have hns : ∀ t' i, s ≠ .segment t' i := fun t' i e => hseg ⟨t', i, e⟩
    cases hd : descriptor st q with
    | none =>
      rw [ov_one_slot_none hd ht hns] at hy
      exact absurd hy ov_mem_none
    | some d =>
      obtain ⟨n, hh, c⟩ := d
      rw [ov_one_slot_places hd ht hns] at hy
      exact ov_slotsOf_slotPlaces _ _ _ _ _ y hy

/-- A step whose cell the type names selects no entries of a map, so it
reaches the places it selects alone. -/
theorem ov_slot_reach {sel : Sel} {s : StepR Ty} {t : Ty} (ht : s.baseTy? = some t) :
    ovReach (selStep tc val st sel s) = ovPlaces (selStep tc val st sel s) := by
  have plain {b : RunBase} {es : List Place} (h : b.keyed = false) :
      ovReach (some (.elems b es)) = ovPlaces (some (.elems b es)) := by
    simp [ovReach, Sel.reach, ovPlaces, Sel.places, h]
  cases sel with
  | one q =>
    by_cases hseg : ∃ t' i, s = .segment t' i
    · obtain ⟨t', i, rfl⟩ := hseg
      cases hd : descriptor st q with
      | none =>
        have e : selStep tc val st (.one q) (.segment t' i) = none := by
          cases hg : st.get? q with
          | none => simp only [selStep, hg] <;> rfl
          | some h =>
            cases h with
            | owned v => simp only [selStep, hg, hd] <;> rfl
            | ref p => simp only [selStep, hg] <;> rfl
            | range b es => simp only [selStep, hg] <;> rfl
        rw [e]
        rfl
      | some d =>
        rcases ov_sel_segment (tc := tc) (val := val) (st := st) q t' i with e | ⟨hh, c, lo, hi, e⟩
        · rw [e]
          rfl
        · rw [e]
          exact plain rfl
    · have hns : ∀ t' i, s ≠ .segment t' i := fun t' i e => hseg ⟨t', i, e⟩
      cases hd : descriptor st q with
      | none =>
        rw [ov_one_slot_none hd ht hns]
        rfl
      | some d =>
        obtain ⟨n, hh, c⟩ := d
        by_cases one : ∃ t' i, s = .index t' i
        · obtain ⟨t', i, rfl⟩ := one
          rw [ov_sel_index hd]
          rfl
        · have elems : s.selectsElems = true := by
            cases s <;> first
              | rfl
              | exact (one ⟨_, _, rfl⟩).elim
              | cases ht
          rw [ov_sel_elems hd ht elems hns]
          exact plain rfl
  | elems b es =>
    cases s with
    | index t' i =>
      rw [ov_sel_elems_index]
      cases es[val i]? <;> rfl
    | range t' lo hi =>
      rw [ov_sel_elems_range]
      cases h : b.keyed with
      | true => rfl
      | false => exact plain ((RunBase.advance_keyed b (val lo)).trans h)
    | deref | field _ | payload _ _ | measure _ | key _ | keys _ | content => cases ht
    | segment _ _ | segAll _ | page _ _ | part _ _ => rfl

/-- What a step that selects slots from one place reaches lies in the slots
part or, for entries of a map, in its lengths. -/
theorem ov_one_slot_reach {q : Place} {s : StepR Ty} (hs : s.isSlot = true) {y : Place}
    (hy : y ∈ ovReach (selStep tc val st (.one q) s)) :
    ∃ k rest, y = q.below (k :: rest) ∧ Layout.slots ≤ k := by
  rcases ov_baseTy_of_isSlot hs with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨t, ht⟩
  · rcases ov_sel_key (tc := tc) (val := val) (st := st) q i with e | e <;> rw [e] at hy
    · exact absurd hy ov_reach_none
    · exact ⟨_, _, ov_reach_one.mp hy, Nat.le_refl _⟩
  · rcases ov_sel_keys (tc := tc) (val := val) (st := st) q i with e | ⟨es, e, slots, _⟩ <;> rw [e] at hy
    · exact absurd hy ov_reach_none
    · rcases ov_reach_elems.mp hy with h | ⟨_, h⟩
      · obtain ⟨k, h⟩ := slots y h
        exact ⟨_, _, h, Nat.le_refl _⟩
      · exact ⟨_, _, h, by decide⟩
  · rw [ov_slot_reach ht] at hy
    obtain ⟨k, h⟩ := ov_one_slot_below hs hy
    exact ⟨_, _, h, Nat.le_refl _⟩

/-! ### Covers and nonempty paths along the fold -/

/-- What a step reaches lies under what the selection it steps from reaches,
but for a content step, which leaves it for a frozen object's value. -/
theorem ov_step_covers (o : Option Sel) (s : StepR Ty) (h : s ≠ .deref ∨ DeepO o) :
    ∀ x ∈ ovReach (ovStep tc val st o s), x.root.isFrozen = false ∨ s ≠ .content →
      ∃ y ∈ ovReach o, y.covers x = true := by
  intro x hx out
  have hc : s ≠ .content := by
    rintro rfl
    rcases out with out | out
    · rw [ov_content_frozen (tc := tc) (val := val) (st := st) (o := o) hx] at out
      cases out
    · exact out rfl
  cases o with
  | none => exact absurd hx ov_reach_none
  | some sel =>
    rw [ov_step_some] at hx
    cases sel with
    | one q =>
      by_cases hs : s = .deref
      · subst hs
        have hq : q.path ≠ [] ∨ q.root.isFrozen = true := by
          rcases h with h | h
          · exact absurd rfl h
          · exact h q (ov_reach_one.mpr rfl)
        rw [ov_deref_deep hq] at hx
        exact ⟨q, ov_reach_one.mpr rfl, by rw [ov_reach_one.mp hx]; exact ov_covers_refl q⟩
      · refine ⟨q, ov_reach_one.mpr rfl, ?_⟩
        rcases ov_one_shape (tc := tc) (val := val) (st := st) q s hs hc with e | ⟨k, rest, e⟩ | ⟨_, es, e, hes⟩
        · rw [e] at hx
          exact absurd hx ov_reach_none
        · rw [e] at hx
          rw [ov_reach_one.mp hx]
          exact ov_covers_below q _
        · rw [e] at hx
          rcases ov_reach_elems.mp hx with hx | ⟨_, rfl⟩
          · obtain ⟨k, rfl⟩ := hes x hx
            exact ov_covers_below q _
          · exact ov_covers_below q _
    | elems b es =>
      by_cases hs : s = .deref
      · subst hs
        rw [ov_sel_elems_deref] at hx
        exact ⟨x, hx, ov_covers_refl x⟩
      · rcases ov_elems_shape (tc := tc) (val := val) (st := st) b es s hs with
          e | ⟨y, hy, e⟩ | ⟨es', hsub, e⟩ | ⟨map, _, e⟩
        · rw [e] at hx
          exact absurd hx ov_reach_none
        · rw [e] at hx
          rw [ov_reach_one.mp hx]
          exact ⟨y, ov_reach_elems.mpr (.inl hy), ov_covers_refl y⟩
        · rw [e] at hx
          refine ⟨x, ov_reach_elems.mpr ?_, ov_covers_refl x⟩
          rcases ov_reach_elems.mp hx with hx | hx
          · exact .inl (hsub.subset hx)
          · rw [RunBase.advance_keyed] at hx
            exact .inr hx
        · rw [e] at hx
          rw [ov_reach_one.mp hx]
          exact ⟨_, ov_reach_elems.mpr (.inr ⟨map, rfl⟩), ov_covers_iff.mpr ⟨rfl, by simp [Place.below]⟩⟩

/-- A step other than a referent or a content step lands under the selection it
steps from. -/
theorem ov_step_cell {o : Option Sel} {s : StepR Ty} (hs : s ≠ .deref) (hc : s ≠ .content) {x : Place}
    (hx : ovCell (ovStep tc val st o s) x) : ∃ y, ovCell o y ∧ y.covers x = true := by
  cases o with
  | none => exact absurd hx ov_cell_none
  | some sel =>
    rw [ov_step_some] at hx
    cases sel with
    | one q =>
      refine ⟨q, ov_cell_one.mpr rfl, ?_⟩
      rcases ov_one_shape (tc := tc) (val := val) (st := st) q s hs hc with e | ⟨k, rest, e⟩ | ⟨_, es, e, hes⟩
      · rw [e] at hx
        exact absurd hx ov_cell_none
      · rw [e] at hx
        rw [ov_cell_one.mp hx]
        exact ov_covers_below q _
      · rw [e] at hx
        rcases ov_cell_elems.mp hx with hx | ⟨_, n, rfl⟩
        · obtain ⟨k, rfl⟩ := hes x hx
          exact ov_covers_below q _
        · exact ov_covers_below q _
    | elems b es =>
      refine ⟨x, ?_, ov_covers_refl x⟩
      rcases ov_elems_shape (tc := tc) (val := val) (st := st) b es s hs with
        e | ⟨y, hy, e⟩ | ⟨es', hsub, e⟩ | ⟨map, _, e⟩
      · rw [e] at hx
        exact absurd hx ov_cell_none
      · rw [e] at hx
        rw [ov_cell_one.mp hx]
        exact ov_cell_elems.mpr (.inl hy)
      · rw [e] at hx
        have cell := ov_cell_elems.mp hx
        rw [RunBase.advance_keyed] at cell
        exact ov_cell_elems.mpr (cell.imp_left fun h => hsub.subset h)
      · rw [e] at hx
        rw [ov_cell_one.mp hx]
        exact ov_cell_elems.mpr (.inr ⟨map, _, rfl⟩)

theorem ov_step_deep {o : Option Sel} (ho : DeepO o) (s : StepR Ty) : DeepO (ovStep tc val st o s) := by
  intro x hx
  cases frozen : x.root.isFrozen with
  | true => exact .inr rfl
  | false =>
  obtain ⟨y, hy, hc⟩ := ov_step_covers o s (.inr ho) x hx (.inl frozen)
  obtain ⟨root, ⟨t, ht⟩⟩ := ov_covers_iff.mp hc
  have hy' := (ho y hy).resolve_right (by rw [← root, frozen]; decide)
  refine .inl fun hx₀ => ?_
  rw [hx₀] at ht
  cases hp : y.path with
  | nil => exact hy' hp
  | cons a l =>
    rw [hp] at ht
    cases ht

/-- A step other than a referent or a content step lands strictly below the
storage, also when selecting among the slots of a previously captured range. -/
theorem ov_below_step {sel : Sel} (ho : SibsO (some sel)) {s : StepR Ty} (hs : s ≠ .deref) (hc : s ≠ .content) :
    ∀ x ∈ ovReach (ovStep tc val st (some sel) s), ∃ k rest, x = sel.storage.below (k :: rest) := by
  intro x hx
  rw [ov_step_some] at hx
  cases sel with
  | one q =>
    rcases ov_one_shape (tc := tc) (val := val) (st := st) q s hs hc with e | ⟨k, rest, e⟩ | ⟨_, es, e, hes⟩
    · rw [e] at hx
      exact absurd hx ov_reach_none
    · rw [e] at hx
      rw [ov_reach_one.mp hx]
      exact ⟨k, rest, rfl⟩
    · rw [e] at hx
      rcases ov_reach_elems.mp hx with hx | ⟨_, rfl⟩
      · obtain ⟨k, rfl⟩ := hes x hx
        exact ⟨Layout.slots, [k], rfl⟩
      · exact ⟨Layout.lengths, [], rfl⟩
  | elems b es =>
    have hes : SlotsOf b es := ho
    rcases ov_elems_shape (tc := tc) (val := val) (st := st) b es s hs with
      e | ⟨y, hy, e⟩ | ⟨es', hsub, e⟩ | ⟨_, _, e⟩
    · rw [e] at hx
      exact absurd hx ov_reach_none
    · rw [e] at hx
      rw [ov_reach_one.mp hx]
      obtain ⟨k, rfl⟩ := hes y hy
      exact ⟨Layout.slots, [k], rfl⟩
    · rw [e] at hx
      rcases ov_reach_elems.mp hx with hx | ⟨_, rfl⟩
      · obtain ⟨k, rfl⟩ := hes x (hsub.subset hx)
        exact ⟨Layout.slots, [k], rfl⟩
      · exact ⟨Layout.lengths, [], rfl⟩
    · rw [e] at hx
      exact ⟨_, _, ov_reach_one.mp hx⟩

/-- A step other than a referent step selects places a referent step does not
move. -/
theorem ov_deep_step {o : Option Sel} (ho : SibsO o) {s : StepR Ty} (hs : s ≠ .deref) :
    DeepO (ovStep tc val st o s) := by
  intro x hx
  cases o with
  | none => exact absurd hx ov_reach_none
  | some sel =>
    by_cases hc : s = .content
    · subst hc
      exact .inr (ov_content_frozen (tc := tc) (val := val) (st := st) (o := some sel) hx)
    · obtain ⟨k, rest, rfl⟩ := ov_below_step (tc := tc) (val := val) (st := st) ho hs hc x hx
      exact .inl (ov_below_ne_nil _ k rest)

omit [DecidableEq Ty] in
/-- Whether a place outside every frozen value, or steps that enter none, put
the place under where the steps start. -/
theorem ov_out_back {x y : Place} {s : StepR Ty} {l : List (StepR Ty)} (hyx : y.covers x = true)
    (out : x.root.isFrozen = false ∨ .content ∉ s :: l) : y.root.isFrozen = false ∨ s ≠ .content :=
  out.imp (fun nf => by rw [← ov_frozen_covers hyx]; exact nf) fun h e => h (e ▸ List.mem_cons_self)

theorem ov_fold_covers_nd (l : List (StepR Ty)) (hl : ∀ s ∈ l, s ≠ .deref) (o : Option Sel) :
    ∀ x ∈ ovReach (l.foldl (ovStep tc val st) o), x.root.isFrozen = false ∨ .content ∉ l →
      ∃ y ∈ ovReach o, y.covers x = true := by
  induction l generalizing o with
  | nil => exact fun x hx _ => ⟨x, hx, ov_covers_refl x⟩
  | cons s l ih =>
    intro x hx out
    obtain ⟨y, hy, hyx⟩ := ih (fun s' hs' => hl s' (List.mem_cons.mpr (.inr hs'))) _ x hx
      (out.imp_right fun h m => h (List.mem_cons_of_mem _ m))
    obtain ⟨z, hz, hzy⟩ := ov_step_covers o s (.inl (hl s (List.mem_cons.mpr (.inl rfl)))) y hy (ov_out_back hyx out)
    exact ⟨z, hz, ov_covers_trans hzy hyx⟩

omit [DecidableEq Ty] in
theorem leavesStorage_append {o : Option Sel} {l₁ l₂ : List (StepR Ty)}
    (h : leavesStorage tc val st o (l₁ ++ l₂) = false) :
    leavesStorage tc val st o l₁ = false ∧
      leavesStorage tc val st (l₁.foldl (ovStep tc val st) o) l₂ = false := by
  induction l₁ generalizing o with
  | nil => exact ⟨rfl, h⟩
  | cons s l ih =>
    simp only [List.cons_append, leavesStorage, Bool.or_eq_false_iff] at h ⊢
    obtain ⟨left, right⟩ := ih h.2
    exact ⟨⟨h.1, left⟩, right⟩

omit [DecidableEq Ty] in
theorem leavesStorage_join {o : Option Sel} {l₁ l₂ : List (StepR Ty)}
    (h₁ : leavesStorage tc val st o l₁ = false)
    (h₂ : leavesStorage tc val st (l₁.foldl (ovStep tc val st) o) l₂ = false) :
    leavesStorage tc val st o (l₁ ++ l₂) = false := by
  induction l₁ generalizing o with
  | nil => exact h₂
  | cons s l ih =>
    simp only [List.cons_append, leavesStorage, Bool.or_eq_false_iff] at h₁ ⊢
    exact ⟨h₁.1, ih h₁.2 h₂⟩

omit [DecidableEq Ty] in
/-- Steps that stay in the storage a write may reach enter no frozen value. -/
theorem leavesStorage_content {o : Option Sel} {l : List (StepR Ty)} (h : leavesStorage tc val st o l = false) :
    StepR.content ∉ l := by
  induction l generalizing o with
  | nil => exact List.not_mem_nil
  | cons s l ih =>
    simp only [leavesStorage, Bool.or_eq_false_iff] at h
    intro mem
    rcases List.mem_cons.mp mem with eq | mem
    · subst eq
      have h := h.1
      cases o with
      | none => cases h
      | some x => cases x <;> cases h
    · exact ih h.2 mem

omit [DecidableEq Ty] in
/-- Row steps that take no length of selected elements select what a write
under their entry may reach. -/
theorem rowReach_stored {steps : List RowStep} {o : Option Sel}
    (h : leavesStorage tc val st o (steps.map RowStep.toStepR) = false) : rowReach steps o = rowSels steps o := by
  induction steps generalizing o with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, leavesStorage, Bool.or_eq_false_iff] at h
    have rest : leavesStorage tc val st (rowReadStep o s) (ss.map RowStep.toStepR) = false := by
      rw [← ovStep_rowStep (tc := tc) (val := val) (st := st)]
      exact h.2
    have same : rowReadStep o s = rowSel o s := by
      cases o with
      | none => rfl
      | some x =>
        cases x with
        | one => rfl
        | elems => cases s <;> first | rfl | exact absurd (show true = false from h.1) (by decide)
    change rowReach ss (rowReadStep o s) = rowSels ss (rowSel o s)
    rw [ih rest, same]

omit [DecidableEq Ty] in
theorem leavesStorage_one (steps : List RowStep) (q : Place) :
    leavesStorage tc val st (some (.one q)) (steps.map RowStep.toStepR) = false := by
  induction steps generalizing q with
  | nil => rfl
  | cons s ss ih => cases s <;> exact ih _

omit [DecidableEq Ty] in
/-- Steps that cross no measure and no handle of a frozen object stay in the
storage a write may reach. -/
theorem leavesStorage_plain {l : List (StepR Ty)} (o : Option Sel) (h : l.any StepR.isMeasure = false)
    (hc : l.any StepR.isContent = false) :
    leavesStorage tc val st o l = false := by
  induction l generalizing o with
  | nil => rfl
  | cons s l ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h hc
    simp only [leavesStorage, Bool.or_eq_false_iff]
    refine ⟨?_, ih _ h.2 hc.2⟩
    split
    · exact absurd (show true = false from hc.1) (by decide)
    · exact absurd (show true = false from h.1) (by decide)
    · rfl

/-- A place selected in the storage a write may reach lies under a selected
place of each selection on the way. -/
theorem ov_fold_stored (l : List (StepR Ty)) (hl : ∀ s ∈ l, s ≠ .deref) (o : Option Sel)
    (plain : leavesStorage tc val st o l = false) :
    ∀ x ∈ ovPlaces (l.foldl (ovStep tc val st) o), ∃ y ∈ ovPlaces o, y.covers x = true := by
  induction l generalizing o with
  | nil => exact fun x hx => ⟨x, hx, ov_covers_refl x⟩
  | cons s l ih =>
    intro x hx
    have hc : s ≠ .content := fun e => leavesStorage_content plain (e ▸ List.mem_cons_self)
    simp only [leavesStorage, Bool.or_eq_false_iff] at plain
    obtain ⟨y, hy, hyx⟩ := ih (fun s' hs' => hl s' (List.mem_cons.mpr (.inr hs'))) _ plain.2 x hx
    have hs : s ≠ .deref := hl s (List.mem_cons.mpr (.inl rfl))
    suffices ∃ z ∈ ovPlaces o, z.covers y = true by
      obtain ⟨z, hz, hzy⟩ := this
      exact ⟨z, hz, ov_covers_trans hzy hyx⟩
    cases o with
    | none => exact absurd hy ov_mem_none
    | some sel =>
      change y ∈ ovPlaces (selStep tc val st sel s) at hy
      cases sel with
      | one q =>
        obtain ⟨z, hz, h⟩ := ov_step_covers (tc := tc) (val := val) (st := st) (some (.one q)) s (.inl hs) y
          (ov_places_reach hy) (.inr hc)
        exact ⟨z, ov_mem_one.mpr (ov_reach_one.mp hz), h⟩
      | elems b es =>
        rcases ov_elems_shape (tc := tc) (val := val) (st := st) b es s hs with
          e | ⟨z, hz, e⟩ | ⟨es', hsub, e⟩ | ⟨_, measure, _⟩
        · rw [e] at hy
          exact absurd hy ov_mem_none
        · rw [e] at hy
          rw [ov_mem_one.mp hy]
          exact ⟨z, ov_mem_elems.mpr hz, ov_covers_refl z⟩
        · rw [e] at hy
          exact ⟨y, ov_mem_elems.mpr (hsub.subset (ov_mem_elems.mp hy)), ov_covers_refl y⟩
        · subst measure
          exact absurd (show true = false from plain.1) (by decide)

theorem ov_fold_deep (l : List (StepR Ty)) (o : Option Sel) (ho : DeepO o) :
    DeepO (l.foldl (ovStep tc val st) o) ∧
      ∀ x ∈ ovReach (l.foldl (ovStep tc val st) o), x.root.isFrozen = false ∨ .content ∉ l →
        ∃ y ∈ ovReach o, y.covers x = true := by
  induction l generalizing o with
  | nil => exact ⟨ho, fun x hx _ => ⟨x, hx, ov_covers_refl x⟩⟩
  | cons s l ih =>
    obtain ⟨hd, hc⟩ := ih _ (ov_step_deep ho s)
    refine ⟨hd, fun x hx out => ?_⟩
    obtain ⟨y, hy, hyx⟩ := hc x hx (out.imp_right fun h m => h (List.mem_cons_of_mem _ m))
    obtain ⟨z, hz, hzy⟩ := ov_step_covers o s (.inr ho) y hy (ov_out_back hyx out)
    exact ⟨z, hz, ov_covers_trans hzy hyx⟩

/-- Places below selections whose places do not clash and are moved by no
referent step do not clash. -/
theorem ov_apart_fold {o₁ o₂ : Option Sel} (h : ClearO o₁ o₂) (h₁ : DeepO o₁) (h₂ : DeepO o₂)
    (l₁ l₂ : List (StepR Ty)) :
    ClearO (l₁.foldl (ovStep tc val st) o₁) (l₂.foldl (ovStep tc val st) o₂) := by
  intro x hx y hy
  refine ov_clear_of fun nfx nfy => ?_
  obtain ⟨x₀, hx₀, hcx⟩ := (ov_fold_deep l₁ o₁ h₁).2 x hx (.inl nfx)
  obtain ⟨y₀, hy₀, hcy⟩ := (ov_fold_deep l₂ o₂ h₂).2 y hy (.inl nfy)
  exact ov_clear_covers (h x₀ hx₀ y₀ hy₀) hcx hcy

/-- One step below selections whose places do not overlap and are moved by no
referent step leaves such places, where it is no content step. -/
theorem ov_apart_step {o₁ o₂ : Option Sel} (h : ApartO o₁ o₂) (h₁ : DeepO o₁) (h₂ : DeepO o₂)
    {a b : StepR Ty} (ha : a ≠ .content) (hb : b ≠ .content) :
    ApartO (ovStep tc val st o₁ a) (ovStep tc val st o₂ b) := by
  intro x hx y hy
  obtain ⟨x₀, hx₀, hcx⟩ := ov_step_covers o₁ a (.inr h₁) x hx (.inr ha)
  obtain ⟨y₀, hy₀, hcy⟩ := ov_step_covers o₂ b (.inr h₂) y hy (.inr hb)
  exact ov_apart_of_covers (h x₀ hx₀ y₀ hy₀) hcx hcy

/-! ### Slots selected as elements stay slots, and stay distinct -/

theorem ov_sibs_one (hwf : rangesWellFormed st = true) (q : Place) (s : StepR Ty) :
    SibsO (selStep tc val st (.one q) s) := by
  by_cases hs : s = .deref
  · subst hs
    cases hg : st.get? q with
    | none => simp only [selStep, hg]; trivial
    | some h =>
      cases h with
      | owned v => simp only [selStep, hg]; trivial
      | ref p => simp only [selStep, hg]; trivial
      | range b es =>
        simp only [selStep, hg]
        split
        · trivial
        · exact (ov_get_range hwf hg).1
  · by_cases hc : s = .content
    · subst hc
      rcases ov_content_shape (tc := tc) (val := val) (st := st) (.one q) with e | ⟨_, _, _, _, e⟩ <;> rw [e] <;> trivial
    rcases ov_one_shape (tc := tc) (val := val) (st := st) q s hs hc with e | ⟨k, rest, e⟩ | ⟨_, es, e, hes⟩
    · rw [e]; trivial
    · rw [e]; trivial
    · rw [e]; exact hes

theorem ov_sibs_step (hwf : rangesWellFormed st = true) {o : Option Sel} (ho : SibsO o) (s : StepR Ty) :
    SibsO (ovStep tc val st o s) := by
  cases o with
  | none => trivial
  | some sel =>
    rw [ov_step_some]
    cases sel with
    | one q => exact ov_sibs_one hwf q s
    | elems b es =>
      have hes : SlotsOf b es := ho
      by_cases hs : s = .deref
      · subst hs
        rw [ov_sel_elems_deref]
        exact hes
      · rcases ov_elems_shape (tc := tc) (val := val) (st := st) b es s hs with
          e | ⟨y, hy, e⟩ | ⟨es', hsub, e⟩ | ⟨_, _, e⟩
        · rw [e]; trivial
        · rw [e]; trivial
        · rw [e]
          exact fun x hx => hes x (hsub.subset hx)
        · rw [e]; trivial

theorem ov_root_sibs (hwf : rangesWellFormed st = true) (r : SRoot) :
    SibsO (rootSel st act r) ∧ NodupO (rootSel st act r) := by
  cases r with
  | binding x => exact ⟨trivial, trivial⟩
  | constant c => exact ⟨trivial, trivial⟩
  | state h =>
    simp only [rootSel]
    split <;> exact ⟨trivial, trivial⟩
  | refParam x =>
    cases hr : st.root? (.binding act (entryName x)) with
    | none =>
      simp only [rootSel, hr]
      exact ⟨trivial, trivial⟩
    | some h =>
      cases h with
      | owned v =>
        simp only [rootSel, hr]
        exact ⟨trivial, trivial⟩
      | ref p =>
        simp only [rootSel, hr]
        exact ⟨trivial, trivial⟩
      | range b es =>
        simp only [rootSel, hr]
        exact ov_root_range hwf hr

theorem ov_slotPlaces_nodup {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty}
    (hL : LawfulSubscripts tc) {t : Ty} (hinj : (tc.subscript t).injective = true)
    (q : Place) (hh c : Nat) {offs : List Nat} (hlt : ∀ k ∈ offs, k < c) (hnd : offs.Nodup) :
    (slotPlaces (tc.subscript t) q hh c offs).Nodup := by
  unfold slotPlaces
  refine ov_nodup_map_on _ _ (fun x hx y hy hxy => ?_) hnd
  have hs : (tc.subscript t).slot hh c x = (tc.subscript t).slot hh c y := by
    have := congrArg Place.path hxy
    simpa [Place.below, Layout.slotPath] using this
  exact hL t hinj hh c c (Nat.le_refl c) x y (hlt x hx) (hlt y hy) hs

theorem ov_ovOffs_nodup {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}
    (n c : Nat) (s : StepR Ty) : (ovOffs tc val n c s).Nodup := by
  cases s with
  | index _ _ => simp [ovOffs]
  | range _ _ _ => exact ov_offsets_nodup _ _
  | page _ _ => exact ov_offsets_nodup _ _
  | segAll _ => exact ov_offsets_nodup _ _
  | part _ w => exact ov_partOffsets_nodup w n c
  | deref => exact List.Pairwise.nil
  | field _ => exact List.Pairwise.nil
  | payload _ _ => exact List.Pairwise.nil
  | key _ | keys _ | segment _ _ => exact List.Pairwise.nil
  | measure _ => exact List.Pairwise.nil
  | content => exact List.Pairwise.nil

/-- The offsets a step selects lie below the capacity, where `len` is at most
it for a step that reads `len` (`ovLenSlot`) and the step's own bound
holds. -/
theorem ov_offs_lt {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}
    {n c : Nat} {s : StepR Ty} (hnc' : ovLenSlot s = true → n ≤ c) (hn : OkN val n s) :
    ∀ k ∈ ovOffs tc val n c s, k < c := by
  intro k hk
  cases s with
  | index t i =>
    have hnc := hnc' rfl
    have h₁ : k = val i := List.mem_singleton.mp hk
    have h₂ : val i < n := hn
    omega
  | range t lo hi =>
    have hnc := hnc' rfl
    have h₁ := mem_offsets.mp hk
    have h₂ : val hi ≤ n := hn
    omega
  | page t k₀ =>
    have hnc := hnc' rfl
    have h₁ := mem_offsets.mp hk
    have h₂ := Nat.lt_of_lt_of_le h₁.2 (Nat.min_le_right _ _)
    omega
  | segAll t =>
    have h₁ := mem_offsets.mp hk
    omega
  | part t w =>
    have hnc := hnc' rfl
    cases w
    · have := mem_partOffsets_next.mp hk
      omega
    · have := (mem_partOffsets_last (c := c)).mp hk
      omega
    · have := (mem_partOffsets_filled (c := c)).mp hk
      omega
    · have := mem_partOffsets_free.mp hk
      omega
  | deref => simp [ovOffs] at hk
  | field _ => simp [ovOffs] at hk
  | payload _ _ => simp [ovOffs] at hk
  | key _ | keys _ | segment _ _ => simp [ovOffs] at hk
  | measure _ => simp [ovOffs] at hk
  | content => simp [ovOffs] at hk

theorem ov_okN_one {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {q : Place} {n hh c : Nat} {s : StepR Ty} (ho : OkO tc val st (some (.one q)) s)
    (hd : descriptor st q = some (n, hh, c)) : OkN val n s := by
  have hl := (ov_desc_words hd).1
  cases s with
  | index t i =>
    obtain ⟨n', hn', hlt⟩ := ho.1
    have e : wordAt st q Layout.len = some n' := hn'
    rw [hl] at e
    cases e
    exact hlt
  | range t lo hi =>
    obtain ⟨n', hn', hlt⟩ := ho.1
    have e : wordAt st q Layout.len = some n' := hn'
    rw [hl] at e
    cases e
    exact hlt
  | deref => trivial
  | field _ => trivial
  | payload _ _ => trivial
  | key _ | keys _ | segment _ _ | content => trivial
  | segAll _ => trivial
  | page _ _ => trivial
  | part _ _ => trivial
  | measure _ => trivial

theorem ov_okN_elems {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {b : RunBase} {es : List Place} {s : StepR Ty} (ho : OkO tc val st (some (.elems b es)) s) :
    OkN val es.length s := by
  cases s with
  | index t i =>
    obtain ⟨n', hn', hlt⟩ := ho.1
    cases hn'
    exact hlt
  | range t lo hi =>
    obtain ⟨n', hn', hlt⟩ := ho.1
    cases hn'
    exact hlt
  | deref => trivial
  | field _ => trivial
  | payload _ _ => trivial
  | key _ | keys _ | segment _ _ | content => trivial
  | segAll _ => trivial
  | page _ _ => trivial
  | part _ _ => trivial
  | measure _ => trivial

theorem ov_nodup_one (hL : LawfulSubscripts tc) {q : Place} {a : StepR Ty} {t : Ty}
    (ht : a.baseTy? = some t) (he : a.selectsElems = true) (hs : ∀ t' i, a ≠ .segment t' i)
    (hinj : (tc.subscript t).injective = true) (hoa : OkO tc val st (some (.one q)) a) :
    NodupO (selStep tc val st (.one q) a) := by
  cases hd : descriptor st q with
  | none =>
    rw [ov_one_slot_none hd ht hs]
    trivial
  | some d =>
    obtain ⟨n, hh, c⟩ := d
    rw [ov_sel_elems hd ht he hs]
    have hnc : ovLenSlot a = true → n ≤ c := fun hb => hoa.2 hb q rfl n hh c hd
    exact ov_slotPlaces_nodup hL hinj q hh c (ov_offs_lt hnc (ov_okN_one hoa hd)) (ov_ovOffs_nodup n c a)

omit [DecidableEq Ty] in
/-- A successful segment extent lies below the capacity in the descriptor
read by the step. Both the descriptor and the type cell read the same word. -/
theorem ov_segment_lt (hL : LawfulCells tc) {q : Place} {v : Owned} {t : Ty} {n hh c i a b : Nat}
    (hg : st.get? q = some (.owned v)) (ht : tc.segmented t = true) (hw : windowShaped tc t v = true)
    (hd : descriptor st q = some (n, hh, c)) (he : tc.segmentExtent t v i = some (a, b)) :
    ∀ k ∈ offsets a b, k < c := by
  obtain ⟨total, htotal, _, hb⟩ := (hL.2.2.2.2.1 t ht).2.1 v i a b hw he
  have hc := (ov_desc_words hd).2
  unfold wordAt at hc
  rw [ov_get_below hg] at hc
  have eq : total = c := by
    unfold windowShaped windowShapedExcept at hw
    split at hw
    · simp [Owned.at?, Parts.get?, Layout.cap] at hc
      simp [storedTotal] at htotal
      omega
    · cases hw
  intro k hk
  exact Nat.lt_of_lt_of_le (mem_offsets.mp hk).2 (eq ▸ hb)

omit [DecidableEq Ty] in
/-- Each selected segment contributes its own extent bound. -/
theorem ov_segment_facts {q : Place} {t : Ty} {i : Sym}
    (ho : OkO tc val st (some (.one q)) (.segment t i)) :
    ∃ v n hh c a b, st.get? q = some (.owned v) ∧ descriptor st q = some (n, hh, c) ∧
      tc.segmented t = true ∧ tc.segmentExtent t v (val i) = some (a, b) ∧ a ≤ b ∧ b ≤ c := by
  have h := ho.1.2 q rfl
  simp only [Sel.stepShaped] at h
  split at h
  · rename_i v n hh c hg hd
    obtain ⟨ht, he⟩ := Bool.and_eq_true_iff.mp h
    cases e : tc.segmentExtent t v (val i) with
    | none => simp [e] at he
    | some ab =>
      obtain ⟨a, b⟩ := ab
      exact ⟨v, n, hh, c, a, b, hg, hd, ht, e, by simpa [e] using he⟩
  · contradiction

theorem ov_nodup_segment (hL : LawfulCells tc) {q : Place} {t : Ty} {i : Sym}
    (ho : OkO tc val st (some (.one q)) (.segment t i)) :
    NodupO (selStep tc val st (.one q) (.segment t i)) := by
  obtain ⟨v, n, hh, c, a, b, hg, hd, ht, he, _, hb⟩ := ov_segment_facts ho
  simp only [selStep, hg, hd, he, Option.map_some]
  exact ov_slotPlaces_nodup hL.1 (hL.2.2.2.2.1 t ht).1 q hh c
    (fun _ hk => Nat.lt_of_lt_of_le (mem_offsets.mp hk).2 hb) (ov_offsets_nodup a b)

/-- An identical step keeps the elements a selection holds distinct, where
the step's own cell is injective if it selects elements. -/
theorem ov_nodup_step (cells : LawfulCells tc) (hwf : rangesWellFormed st = true) {o : Option Sel}
    (hnd : NodupO o) {a : StepR Ty} (hinj : a.selectsElems = true → a.injectiveIn tc = true)
    (hoa : OkO tc val st o a) : NodupO (ovStep tc val st o a) := by
  have hL := cells.1
  cases o with
  | none => trivial
  | some sel =>
    rw [ov_step_some]
    cases sel with
    | one q =>
      cases a with
      | deref =>
        cases hg : st.get? q with
        | none => simp only [selStep, hg]; trivial
        | some h =>
          cases h with
          | owned v => simp only [selStep, hg]; trivial
          | ref p => simp only [selStep, hg]; trivial
          | range b es =>
            simp only [selStep, hg]
            split
            · trivial
            · exact (ov_get_range hwf hg).2
      | content =>
        rcases ov_content_shape (tc := tc) (val := val) (st := st) (.one q) with e | ⟨_, _, _, _, e⟩ <;> rw [e] <;> trivial
      | field _ => trivial
      | payload _ _ => trivial
      | measure _ => trivial
      | index t i =>
        cases hd : descriptor st q with
        | none =>
          rw [ov_one_slot_none (s := StepR.index t i) hd rfl (fun _ _ e => by cases e)]
          trivial
        | some d =>
          obtain ⟨n, hh, c⟩ := d
          rw [ov_sel_index hd]
          trivial
      | key i =>
        rcases ov_sel_key (tc := tc) (val := val) (st := st) q i with e | e <;> rw [e] <;> trivial
      | keys i =>
        rcases ov_sel_keys (tc := tc) (val := val) (st := st) q i with e | ⟨es, e, _, nd⟩ <;> rw [e]
        · trivial
        · exact nd
      | segment t i => exact ov_nodup_segment cells hoa
      | range t lo hi => exact ov_nodup_one hL rfl rfl (fun _ _ e => by cases e) (hinj rfl) hoa
      | segAll t => exact ov_nodup_one hL rfl rfl (fun _ _ e => by cases e) (hinj rfl) hoa
      | page t k => exact ov_nodup_one hL rfl rfl (fun _ _ e => by cases e) (hinj rfl) hoa
      | part t w => exact ov_nodup_one hL rfl rfl (fun _ _ e => by cases e) (hinj rfl) hoa
    | elems b es =>
      have hes : es.Nodup := hnd
      cases a with
      | deref => exact hes
      | index t i =>
        rw [ov_sel_elems_index]
        cases es[val i]? <;> trivial
      | range t lo hi =>
        rw [ov_sel_elems_range]
        split
        · trivial
        · exact List.Pairwise.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _)) hes
      | field _ => trivial
      | payload _ _ => trivial
      | measure _ =>
        rw [ov_sel_elems_measure]
        split <;> trivial
      | key _ | keys _ | segment _ _ | content => trivial
      | segAll _ => trivial
      | page _ _ => trivial
      | part _ _ => trivial

/-! ### Separation of slot steps -/

/-- Slots at distinct offsets below the capacity of a storage whose cell is
injective do not overlap. -/
theorem ov_slots_apart_one {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty}
    (hL : LawfulSubscripts tc) {t : Ty} (hinj : (tc.subscript t).injective = true)
    {q : Place} {hh c : Nat} {xs ys : List Nat} (hx : ∀ k ∈ xs, k < c) (hy : ∀ k ∈ ys, k < c)
    (hxy : ∀ k ∈ xs, ∀ k' ∈ ys, k ≠ k') :
    ∀ x ∈ slotPlaces (tc.subscript t) q hh c xs, ∀ y ∈ slotPlaces (tc.subscript t) q hh c ys,
      x.overlaps y = false := by
  intro x hxm y hym
  unfold slotPlaces at hxm hym
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hxm
  obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hym
  have hne : (tc.subscript t).slot hh c k ≠ (tc.subscript t).slot hh c k' := fun e =>
    hxy k hk k' hk' (hL t hinj hh c c (Nat.le_refl c) k k' (hx k hk) (hy k' hk') e)
  exact ov_below_apart q [Layout.slots] [] [] hne

/-- Distinct elements of a run of distinct slots do not overlap. -/
theorem ov_elems_apart {bs : Place} {es : List Place} (hs : SlotsOf bs es) (hnd : es.Nodup) {x y : Place}
    {k k' : Nat} (hk : es[k]? = some x) (hk' : es[k']? = some y) (hne : k ≠ k') : x.overlaps y = false := by
  obtain ⟨u, rfl⟩ := hs x (ov_mem_of_get es k x hk)
  obtain ⟨v, rfl⟩ := hs y (ov_mem_of_get es k' y hk')
  have huv : u ≠ v := by
    intro e
    subst e
    exact hne (ov_nodup_get es k k' _ hnd hk hk')
  exact ov_below_apart bs [Layout.slots] [] [] huv

theorem ov_elems_idx {b : RunBase} {es : List Place} {s : StepR Ty} (hs : s.isSlot = true) {x : Place}
    (hx : x ∈ ovPlaces (selStep tc val st (.elems b es) s)) :
    ∃ k, es[k]? = some x ∧ ∀ n c, k ∈ ovOffs tc val n c s := by
  cases s with
  | index t i =>
    rw [ov_sel_elems_index] at hx
    cases h : es[val i]? with
    | none =>
      rw [h] at hx
      exact absurd hx ov_mem_none
    | some y =>
      rw [h] at hx
      have : x = y := ov_mem_one.mp hx
      subst this
      exact ⟨val i, h, fun _ _ => List.mem_singleton.mpr rfl⟩
  | range t lo hi =>
    rw [ov_sel_elems_range] at hx
    split at hx
    · exact absurd hx ov_mem_none
    obtain ⟨k, h₁, h₂, hk⟩ := ov_mem_drop_take es (val lo) (val hi - val lo) x (ov_mem_elems.mp hx)
    exact ⟨k, hk, fun _ _ => mem_offsets.mpr ⟨h₁, by omega⟩⟩
  | key _ | keys _ | segment _ _ => exact absurd hx ov_mem_none
  | segAll _ => exact absurd hx ov_mem_none
  | page _ _ => exact absurd hx ov_mem_none
  | part _ _ => exact absurd hx ov_mem_none
  | deref => cases hs
  | field _ => cases hs
  | payload _ _ => cases hs
  | measure _ => cases hs
  | content => cases hs

/-- Two slot steps of one type, other than segments, whose offsets the state
separates, select places of which no two overlap. -/
theorem ov_apart_slots (hL : LawfulSubscripts tc) {o : Option Sel} {a b : StepR Ty} {t : Ty}
    (hoa : OkO tc val st o a) (hob : OkO tc val st o b)
    (hta : a.baseTy? = some t) (htb : b.baseTy? = some t)
    (hga : ∀ t' i, a ≠ .segment t' i) (hgb : ∀ t' i, b ≠ .segment t' i)
    (hinj : (tc.subscript t).injective = true) (hsib : SibsO o) (hnd : NodupO o)
    (hdisj : ∀ n c, (ovLenSlot a = true → n ≤ c) → OkN val n a → OkN val n b →
      ∀ k ∈ ovOffs tc val n c a, ∀ k' ∈ ovOffs tc val n c b, k ≠ k') :
    ApartO (ovStep tc val st o a) (ovStep tc val st o b) := by
  have hsa : a.isSlot = true := ov_isSlot_of_baseTy hta
  have hsb : b.isSlot = true := ov_isSlot_of_baseTy htb
  intro x hx y hy
  cases o with
  | none => exact absurd hx ov_reach_none
  | some sel =>
    rw [ov_step_some, ov_slot_reach hta] at hx
    rw [ov_step_some, ov_slot_reach htb] at hy
    cases sel with
    | one q =>
      cases hd : descriptor st q with
      | none =>
        rw [ov_one_slot_none hd hta hga] at hx
        exact absurd hx ov_mem_none
      | some d =>
        obtain ⟨n, hh, c⟩ := d
        have hnc : ovLenSlot a = true → n ≤ c := fun h => hoa.2 h q rfl n hh c hd
        have hnc' : ovLenSlot b = true → n ≤ c := fun h => hob.2 h q rfl n hh c hd
        have hna := ov_okN_one hoa hd
        have hnb := ov_okN_one hob hd
        rw [ov_one_slot_places hd hta hga] at hx
        rw [ov_one_slot_places hd htb hgb] at hy
        exact ov_slots_apart_one hL hinj (ov_offs_lt hnc hna) (ov_offs_lt hnc' hnb)
          (hdisj n c hnc hna hnb) x hx y hy
    | elems bs es =>
      obtain ⟨k, hk, hka⟩ := ov_elems_idx hsa hx
      obtain ⟨k', hk', hkb⟩ := ov_elems_idx hsb hy
      have hne : k ≠ k' := hdisj es.length es.length (fun _ => Nat.le_refl _) (ov_okN_elems hoa) (ov_okN_elems hob)
        k (hka _ _) k' (hkb _ _)
      exact ov_elems_apart hsib hnd hk hk' hne

/-! ### What the state's answers mean -/

theorem ov_holds_le {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {act : ActId} {pr : Query Ty → Bool} (hf : ∀ x, pr x = true → x.answerHolds tc val st act = true) {a b : Sym}
    (h : pr (.le a b) = true) : val a ≤ val b := by
  have := hf _ h
  simpa [Query.answerHolds, Query.holds] using this

theorem ov_holds_lt {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {act : ActId} {pr : Query Ty → Bool} (hf : ∀ x, pr x = true → x.answerHolds tc val st act = true) {a b : Sym}
    (h : pr (.lt a b) = true) : val a < val b := by
  have := hf _ h
  simpa [Query.answerHolds, Query.holds] using this

theorem ov_holds_ne {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {act : ActId} {pr : Query Ty → Bool} (hf : ∀ x, pr x = true → x.answerHolds tc val st act = true) {a b : Sym}
    (h : pr (.ne a b) = true) : val a ≠ val b := by
  have := hf _ h
  simpa [Query.answerHolds, Query.holds] using this

theorem ov_provedNe (hf : ∀ x, pr x = true → x.answerHolds tc val st act = true) {i j : Sym}
    (h : provedNe pr i j = true) : val i ≠ val j := by
  unfold provedNe at h
  simp only [Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h
  · exact ov_holds_ne hf h
  · exact fun e => ov_holds_ne hf h e.symm
  · have := ov_holds_lt hf h
    omega
  · have := ov_holds_lt hf h
    omega

theorem ov_rangesApart (hf : ∀ x, pr x = true → x.answerHolds tc val st act = true) {lo hi lo' hi' : Sym}
    (h : rangesApart pr lo hi lo' hi' = true) :
    val hi ≤ val lo' ∨ val hi' ≤ val lo ∨ val hi ≤ val lo ∨ val hi' ≤ val lo' := by
  unfold rangesApart at h
  simp only [Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h
  · exact .inl (ov_holds_le hf h)
  · exact .inr (.inl (ov_holds_le hf h))
  · exact .inr (.inr (.inl (ov_holds_le hf h)))
  · exact .inr (.inr (.inr (ov_holds_le hf h)))

theorem ov_indexApart (hf : ∀ x, pr x = true → x.answerHolds tc val st act = true) {i lo hi : Sym}
    (h : indexApart pr i lo hi = true) : val i < val lo ∨ val hi ≤ val i ∨ val hi ≤ val lo := by
  unfold indexApart at h
  simp only [Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h
  · exact .inl (ov_holds_lt hf h)
  · exact .inr (.inl (ov_holds_le hf h))
  · exact .inr (.inr (ov_holds_le hf h))

/-! ### The judgment's guards and verdicts on one position -/

theorem ov_guard {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty}
    {base : RPlace Ty} {a b : StepR Ty} (h : ¬ovGuard tc base a b = true)
    (ha : a.isSlot = true) (hb : b.isSlot = true) :
    a.injectiveIn tc = true ∧ base.elemsDistinct tc = true := by
  unfold ovGuard at h
  rw [ha, hb] at h
  cases h₁ : a.injectiveIn tc <;> cases h₂ : base.elemsDistinct tc <;> simp_all

theorem ov_same_ty {a b : StepR Ty} {t u : Ty} (h : ¬typesDiffer a b = true) (ha : a.baseTy? = some t)
    (hb : b.baseTy? = some u) : t = u := by
  have e : typesDiffer a b = (t != u) := by simp [typesDiffer, ha, hb]
  rw [e] at h
  first
    | simpa using h
    | exact Decidable.byContradiction fun hne => h (by simp [hne])

theorem ov_id_part {t t' : Ty} {x y : WinPart} (h₂ : ¬typesDiffer (StepR.part t x) (StepR.part t' y) = true)
    (h : partPart x y = .identical) : (StepR.part t x : StepR Ty) = .part t' y := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  have hxy : x = y := by
    cases x <;> cases y <;> first | rfl | (simp [partPart] at h)
  rw [htt, hxy]

/-- A position the judgment finds identical holds one step. -/
theorem ov_identical {base : RPlace Ty} {a b : StepR Ty} (h : stepJudge tc pr base a b = .identical) :
    a = b := by
  unfold stepJudge at h
  split at h
  · exact beq_iff_eq.mp ‹_›
  split at h
  · cases h
  split at h
  · cases h
  rename_i _ h₂ _
  split at h
  all_goals first
    | contradiction
    | (split at h <;> contradiction)
    | exact ov_id_part h₂ h
    | (unfold indexPair at h; split at h <;> (try split at h) <;> contradiction)
    | (unfold partIndex at h; split at h <;> (try split at h) <;> contradiction)
    | (unfold partRange at h; split at h <;> (try split at h) <;> contradiction)
    | (unfold partPage at h; split at h <;> contradiction)

theorem ov_partPart_tr {x y : WinPart} (h : partPart x y = .transparent) : False := by
  cases x <;> cases y <;> simp [partPart] at h

theorem ov_tr_index {base : RPlace Ty} {t t' : Ty} {i j : Sym}
    (h₂ : ¬typesDiffer (StepR.index t i) (StepR.index t' j) = true)
    (h₃ : ¬ovGuard tc base (.index t i) (.index t' j) = true) :
    ∃ t₀ i₀ j₀, ((StepR.index t i = .index t₀ i₀ ∧ StepR.index t' j = .index t₀ j₀) ∨
      (StepR.index t i = .segment t₀ i₀ ∧ StepR.index t' j = .segment t₀ j₀)) ∧
      (tc.subscript t₀).injective = true ∧ base.elemsDistinct tc = true := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  subst htt
  obtain ⟨hinj, hed⟩ := ov_guard h₃ rfl rfl
  exact ⟨t, i, j, .inl ⟨rfl, rfl⟩, hinj, hed⟩

theorem ov_tr_segment {base : RPlace Ty} {t t' : Ty} {i j : Sym}
    (h₂ : ¬typesDiffer (StepR.segment t i) (StepR.segment t' j) = true)
    (h₃ : ¬ovGuard tc base (.segment t i) (.segment t' j) = true) :
    ∃ t₀ i₀ j₀, ((StepR.segment t i = .index t₀ i₀ ∧ StepR.segment t' j = .index t₀ j₀) ∨
      (StepR.segment t i = .segment t₀ i₀ ∧ StepR.segment t' j = .segment t₀ j₀)) ∧
      (tc.subscript t₀).injective = true ∧ base.elemsDistinct tc = true := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  subst htt
  obtain ⟨hinj, hed⟩ := ov_guard h₃ rfl rfl
  exact ⟨t, i, j, .inr ⟨rfl, rfl⟩, hinj, hed⟩

/-- A position the judgment finds transparent holds two subscripts, or two
segment indices, of one type whose cell is injective, below a place whose
elements are distinct. -/
theorem ov_transparent {base : RPlace Ty} {a b : StepR Ty} (h : stepJudge tc pr base a b = .transparent) :
    ∃ t i j, ((a = .index t i ∧ b = .index t j) ∨ (a = .segment t i ∧ b = .segment t j)) ∧
      (tc.subscript t).injective = true ∧ base.elemsDistinct tc = true := by
  unfold stepJudge at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i _ h₂ h₃
  split at h
  all_goals first
    | contradiction
    | (split at h <;> contradiction)
    | exact ov_tr_index h₂ h₃
    | exact ov_tr_segment h₂ h₃
    | exact (ov_partPart_tr h).elim
    | (unfold partIndex at h; split at h <;> (try split at h) <;> contradiction)
    | (unfold partRange at h; split at h <;> (try split at h) <;> contradiction)
    | (unfold partPage at h; split at h <;> contradiction)

/-- A separating position holds no referent step. -/
theorem ov_sep_ne_deref {base : RPlace Ty} {a b : StepR Ty} (h : stepJudge tc pr base a b = .separates) :
    a ≠ .deref ∧ b ≠ .deref := by
  constructor
  · rintro rfl
    cases b <;> simp [stepJudge, typesDiffer, StepR.baseTy?, StepR.isSlot, StepR.clearOf] at h
  · rintro rfl
    cases a <;> simp [stepJudge, typesDiffer, StepR.baseTy?, StepR.isSlot, StepR.clearOf] at h

/-! ### Each separating pair -/

theorem ov_apart_below {o : Option Sel} {a b : StepR Ty} {u v : Nat} (huv : u ≠ v)
    (ha : ∀ q, selStep tc val st (.one q) a = some (.one (q.below [u])))
    (hb : ∀ q, selStep tc val st (.one q) b = some (.one (q.below [v])))
    (he : ∀ bs es, selStep tc val st (.elems bs es) a = none) :
    ApartO (ovStep tc val st o a) (ovStep tc val st o b) := by
  intro x hx y hy
  cases o with
  | none => exact absurd hx ov_reach_none
  | some sel =>
    rw [ov_step_some] at hx hy
    cases sel with
    | one q =>
      rw [ha q] at hx
      rw [hb q] at hy
      rw [ov_reach_one.mp hx, ov_reach_one.mp hy]
      exact ov_below_apart q [] [] [] huv
    | elems bs es =>
      rw [he bs es] at hx
      exact absurd hx ov_reach_none

theorem ov_sep_field {o : Option Sel} {i j : Nat} (h₁ : ¬(StepR.field i == (StepR.field j : StepR Ty)) = true) :
    ApartO (ovStep tc val st o (.field i : StepR Ty)) (ovStep tc val st o (.field j)) :=
  ov_apart_below (fun e => h₁ (by subst e; exact beq_self_eq_true _)) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl)

theorem ov_sep_measure {o : Option Sel} {m m' : Nat}
    (h₁ : ¬(StepR.measure m == (StepR.measure m' : StepR Ty)) = true) :
    ApartO (ovStep tc val st o (.measure m : StepR Ty)) (ovStep tc val st o (.measure m')) := by
  have ne : m ≠ m' := fun e => h₁ (by subst e; exact beq_self_eq_true _)
  intro x hx y hy
  cases o with
  | none => exact absurd hx ov_reach_none
  | some sel =>
    rw [ov_step_some] at hx hy
    cases sel with
    | one q =>
      rw [show x = q.below [m] from ov_reach_one.mp hx, show y = q.below [m'] from ov_reach_one.mp hy]
      exact ov_below_apart q [] [] [] ne
    | elems bs es =>
      rw [ov_sel_elems_measure] at hx hy
      split at hx
      · split at hy
        · rename_i h h'
          exact absurd ((beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1).trans
            (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h').1).symm) ne
        · exact absurd hy ov_reach_none
      · exact absurd hx ov_reach_none

theorem ov_sep_payload {o : Option Sel} {v w i j : Nat}
    (h : (if v == w && i != j then PosV.separates else PosV.overlaps) = PosV.separates) :
    ApartO (ovStep tc val st o (.payload v i : StepR Ty)) (ovStep tc val st o (.payload w j)) := by
  have hij : i ≠ j := by
    intro e
    subst e
    simp at h
  exact ov_apart_below hij (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

theorem ov_apart_ii (hL : LawfulSubscripts tc) {o : Option Sel} {t : Ty} {i j : Sym}
    (hoa : OkO tc val st o (.index t i)) (hob : OkO tc val st o (.index t j))
    (hinj : (tc.subscript t).injective = true) (hv : val i ≠ val j) (hsib : SibsO o) (hnd : NodupO o) :
    ApartO (ovStep tc val st o (.index t i)) (ovStep tc val st o (.index t j)) :=
  ov_apart_slots hL hoa hob rfl rfl (fun _ _ e => by cases e) (fun _ _ e => by cases e) hinj hsib hnd
    (fun _ _ _ _ _ k hk k' hk' => by
      have h₁ : k = val i := List.mem_singleton.mp hk
      have h₂ : k' = val j := List.mem_singleton.mp hk'
      omega)

theorem ov_apart_segments (hL : LawfulCells tc) {o : Option Sel} {t : Ty} {i j : Sym}
    (hoa : OkO tc val st o (.segment t i)) (hob : OkO tc val st o (.segment t j)) (hv : val i ≠ val j) :
    ApartO (ovStep tc val st o (.segment t i)) (ovStep tc val st o (.segment t j)) := by
  intro x hx y hy
  cases o with
  | none => exact absurd hx ov_reach_none
  | some sel =>
    cases sel with
    | elems => exact absurd hx ov_reach_none
    | one q =>
      obtain ⟨v, n, hh, c, a, b, hg, hd, ht, hi, _, hb⟩ := ov_segment_facts hoa
      obtain ⟨v', n', hh', c', a', b', hg', hd', _, hj, _, hb'⟩ := ov_segment_facts hob
      rw [hg] at hg'
      rw [hd] at hd'
      cases hg'
      cases hd'
      rw [ov_step_some, ov_slot_reach (s := .segment t i) (t := t) rfl] at hx
      rw [ov_step_some, ov_slot_reach (s := .segment t j) (t := t) rfl] at hy
      simp only [selStep, hg, hd, hi, hj, Option.map_some] at hx hy
      refine ov_slots_apart_one hL.1 (hL.2.2.2.2.1 t ht).1 (q := q) (hh := hh) (c := c)
        (fun _ hk => Nat.lt_of_lt_of_le (mem_offsets.mp hk).2 hb)
        (fun _ hl => Nat.lt_of_lt_of_le (mem_offsets.mp hl).2 hb') ?_ x hx y hy
      intro k hk l hl
      have := mem_offsets.mp hk
      have := mem_offsets.mp hl
      rcases Nat.lt_or_gt_of_ne hv with lt | gt
      · have := hL.segmentExtent_ordered t ht v _ _ _ _ _ _ lt hi hj
        omega
      · have := hL.segmentExtent_ordered t ht v _ _ _ _ _ _ gt hj hi
        omega

theorem ov_sep_segment {entry : Store} (hL : LawfulCells tc)
    (hf : ∀ x, pr x = true → x.answerHolds tc val entry act = true)
    {o : Option Sel} {t u : Ty} {i j : Sym} (ho : OkO tc val st o (.segment t i))
    (ho' : OkO tc val st o (.segment u j))
    (ht : ¬typesDiffer (StepR.segment t i) (StepR.segment u j) = true)
    (h : indexPair tc pr t i j = .separates) :
    ApartO (ovStep tc val st o (.segment t i)) (ovStep tc val st o (.segment u j)) := by
  have he : t = u := ov_same_ty ht rfl rfl
  subst u
  apply ov_apart_segments hL ho ho'
  apply ov_provedNe hf
  unfold indexPair at h
  split at h
  · split at h
    · assumption
    · cases h
  · cases h

theorem ov_sep_index {entry : Store} (hL : LawfulSubscripts tc)
    (hf : ∀ x, pr x = true → x.answerHolds tc val entry act = true)
    {base : RPlace Ty} {o : Option Sel} (hsib : SibsO o) (hnd : base.elemsDistinct tc = true → NodupO o)
    {t t' : Ty} {i j : Sym} (hoa : OkO tc val st o (.index t i)) (hob : OkO tc val st o (.index t' j))
    (h₂ : ¬typesDiffer (StepR.index t i) (StepR.index t' j) = true)
    (h₃ : ¬ovGuard tc base (.index t i) (.index t' j) = true)
    (h : indexPair tc pr t i j = .separates) :
    ApartO (ovStep tc val st o (.index t i)) (ovStep tc val st o (.index t' j)) := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  subst htt
  obtain ⟨hinj, hed⟩ := ov_guard h₃ rfl rfl
  have hne : provedNe pr i j = true := by
    unfold indexPair at h
    split at h
    · split at h
      · assumption
      · cases h
    · cases h
  exact ov_apart_ii hL hoa hob hinj (ov_provedNe hf hne) hsib (hnd hed)

theorem ov_pages_apart {x y B n k k' : Nat} (hxy : x ≠ y) (h₁ : x * B ≤ k ∧ k < min ((x + 1) * B) n)
    (h₂ : y * B ≤ k' ∧ k' < min ((y + 1) * B) n) : k ≠ k' := by
  have a₁ : k < (x + 1) * B := Nat.lt_of_lt_of_le h₁.2 (Nat.min_le_left _ _)
  have a₂ : k' < (y + 1) * B := Nat.lt_of_lt_of_le h₂.2 (Nat.min_le_left _ _)
  have b₁ := h₁.1
  have b₂ := h₂.1
  intro e
  subst e
  rcases Nat.lt_or_gt_of_ne hxy with hl | hl
  · have hl' : x + 1 ≤ y := hl
    have : (x + 1) * B ≤ y * B := Nat.mul_le_mul hl' (Nat.le_refl B)
    omega
  · have hl' : y + 1 ≤ x := hl
    have : (y + 1) * B ≤ x * B := Nat.mul_le_mul hl' (Nat.le_refl B)
    omega

theorem ov_sep_page {entry : Store} (hL : LawfulSubscripts tc)
    (hf : ∀ x, pr x = true → x.answerHolds tc val entry act = true)
    {base : RPlace Ty} {o : Option Sel} (hsib : SibsO o) (hnd : base.elemsDistinct tc = true → NodupO o)
    {t t' : Ty} {i j : Sym} (hoa : OkO tc val st o (.page t i)) (hob : OkO tc val st o (.page t' j))
    (h₂ : ¬typesDiffer (StepR.page t i) (StepR.page t' j) = true)
    (h₃ : ¬ovGuard tc base (.page t i) (.page t' j) = true)
    (h : (if provedNe pr i j then PosV.separates else PosV.overlaps) = PosV.separates) :
    ApartO (ovStep tc val st o (.page t i)) (ovStep tc val st o (.page t' j)) := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  subst htt
  obtain ⟨hinj, hed⟩ := ov_guard h₃ rfl rfl
  have hne : provedNe pr i j = true := by
    split at h
    · assumption
    · cases h
  have hv := ov_provedNe hf hne
  refine ov_apart_slots hL hoa hob rfl rfl (fun _ _ e => by cases e) (fun _ _ e => by cases e) hinj hsib
    (hnd hed) ?_
  intro n c _ _ _ k hk k' hk'
  exact ov_pages_apart hv (mem_offsets.mp hk) (mem_offsets.mp hk')

theorem ov_sep_range {entry : Store} (hL : LawfulSubscripts tc)
    (hf : ∀ x, pr x = true → x.answerHolds tc val entry act = true)
    {base : RPlace Ty} {o : Option Sel} (hsib : SibsO o) (hnd : base.elemsDistinct tc = true → NodupO o)
    {t t' : Ty} {lo hi lo' hi' : Sym} (hoa : OkO tc val st o (.range t lo hi))
    (hob : OkO tc val st o (.range t' lo' hi'))
    (h₂ : ¬typesDiffer (StepR.range t lo hi) (StepR.range t' lo' hi') = true)
    (h₃ : ¬ovGuard tc base (.range t lo hi) (.range t' lo' hi') = true)
    (h : (if rangesApart pr lo hi lo' hi' then PosV.separates else PosV.overlaps) = PosV.separates) :
    ApartO (ovStep tc val st o (.range t lo hi)) (ovStep tc val st o (.range t' lo' hi')) := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  subst htt
  obtain ⟨hinj, hed⟩ := ov_guard h₃ rfl rfl
  have hra : rangesApart pr lo hi lo' hi' = true := by
    split at h
    · assumption
    · cases h
  have hv := ov_rangesApart hf hra
  refine ov_apart_slots hL hoa hob rfl rfl (fun _ _ e => by cases e) (fun _ _ e => by cases e) hinj hsib
    (hnd hed) ?_
  intro n c _ _ _ k hk k' hk'
  have m₁ := mem_offsets.mp hk
  have m₂ := mem_offsets.mp hk'
  omega

theorem ov_sep_ir {entry : Store} (hL : LawfulSubscripts tc)
    (hf : ∀ x, pr x = true → x.answerHolds tc val entry act = true)
    {base : RPlace Ty} {o : Option Sel} (hsib : SibsO o) (hnd : base.elemsDistinct tc = true → NodupO o)
    {t t' : Ty} {i lo hi : Sym} (hoa : OkO tc val st o (.index t i)) (hob : OkO tc val st o (.range t' lo hi))
    (h₂ : ¬typesDiffer (StepR.index t i) (StepR.range t' lo hi) = true)
    (h₃ : ¬ovGuard tc base (.index t i) (.range t' lo hi) = true)
    (h : (if indexApart pr i lo hi then PosV.separates else PosV.overlaps) = PosV.separates) :
    ApartO (ovStep tc val st o (.index t i)) (ovStep tc val st o (.range t' lo hi)) := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  subst htt
  obtain ⟨hinj, hed⟩ := ov_guard h₃ rfl rfl
  have hia : indexApart pr i lo hi = true := by
    split at h
    · assumption
    · cases h
  have hv := ov_indexApart hf hia
  refine ov_apart_slots hL hoa hob rfl rfl (fun _ _ e => by cases e) (fun _ _ e => by cases e) hinj hsib
    (hnd hed) ?_
  intro n c _ _ _ k hk k' hk'
  have m₁ : k = val i := List.mem_singleton.mp hk
  have m₂ := mem_offsets.mp hk'
  omega

theorem ov_sep_ri {entry : Store} (hL : LawfulSubscripts tc)
    (hf : ∀ x, pr x = true → x.answerHolds tc val entry act = true)
    {base : RPlace Ty} {o : Option Sel} (hsib : SibsO o) (hnd : base.elemsDistinct tc = true → NodupO o)
    {t t' : Ty} {i lo hi : Sym} (hoa : OkO tc val st o (.range t lo hi)) (hob : OkO tc val st o (.index t' i))
    (h₂ : ¬typesDiffer (StepR.range t lo hi) (StepR.index t' i) = true)
    (h₃ : ¬ovGuard tc base (.range t lo hi) (.index t' i) = true)
    (h : (if indexApart pr i lo hi then PosV.separates else PosV.overlaps) = PosV.separates) :
    ApartO (ovStep tc val st o (.range t lo hi)) (ovStep tc val st o (.index t' i)) := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  subst htt
  obtain ⟨hinj, hed⟩ := ov_guard h₃ rfl rfl
  have hia : indexApart pr i lo hi = true := by
    split at h
    · assumption
    · cases h
  have hv := ov_indexApart hf hia
  refine ov_apart_slots hL hoa hob rfl rfl (fun _ _ e => by cases e) (fun _ _ e => by cases e) hinj hsib
    (hnd hed) ?_
  intro n c _ _ _ k hk k' hk'
  have m₁ := mem_offsets.mp hk
  have m₂ : k' = val i := List.mem_singleton.mp hk'
  omega

theorem ov_sep_pp (hL : LawfulSubscripts tc) {base : RPlace Ty} {o : Option Sel} (hsib : SibsO o)
    (hnd : base.elemsDistinct tc = true → NodupO o) {t t' : Ty} {x y : WinPart}
    (hoa : OkO tc val st o (.part t x)) (hob : OkO tc val st o (.part t' y))
    (h₂ : ¬typesDiffer (StepR.part t x) (StepR.part t' y) = true)
    (h₃ : ¬ovGuard tc base (.part t x) (.part t' y) = true) (h : partPart x y = .separates) :
    ApartO (ovStep tc val st o (.part t x)) (ovStep tc val st o (.part t' y)) := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  subst htt
  obtain ⟨hinj, hed⟩ := ov_guard h₃ rfl rfl
  refine ov_apart_slots hL hoa hob rfl rfl (fun _ _ e => by cases e) (fun _ _ e => by cases e) hinj hsib
    (hnd hed) ?_
  intro n c hnc _ _ k hk k' hk' e
  subst e
  exact (windowPartsSound n c (hnc rfl)).1 x y h k hk hk'

theorem ov_partIndex_nf {Ty : Type} [DecidableEq Ty] {pr : Query Ty → Bool}
    {base : RPlace Ty} {w : WinPart} {i : Sym} (h : partIndex pr base w i = .separates) :
    w = .next ∨ w = .free := by
  cases w
  · exact .inl rfl
  · simp [partIndex] at h
  · simp [partIndex] at h
  · exact .inr rfl

theorem ov_partRange_nf {Ty : Type} [DecidableEq Ty] {pr : Query Ty → Bool}
    {base : RPlace Ty} {w : WinPart} {lo hi : Sym}
    (h : partRange pr base w lo hi = .separates) : w = .next ∨ w = .free := by
  cases w
  · exact .inl rfl
  · simp [partRange] at h
  · simp [partRange] at h
  · exact .inr rfl

theorem ov_partPage_nf {w : WinPart} (h : partPage w = .separates) : w = .next ∨ w = .free := by
  cases w
  · exact .inl rfl
  · simp [partPage] at h
  · simp [partPage] at h
  · exact .inr rfl

/-- The append slot and the free slots lie at or past `len`. -/
theorem ov_part_ge {w : WinPart} (hw : w = .next ∨ w = .free) {n c k : Nat} (hk : k ∈ partOffsets w n c) :
    n ≤ k := by
  rcases hw with rfl | rfl
  · have := mem_partOffsets_next.mp hk
    omega
  · have := mem_partOffsets_free.mp hk
    omega

theorem ov_sep_pi (hL : LawfulSubscripts tc) {base : RPlace Ty} {o : Option Sel} (hsib : SibsO o)
    (hnd : base.elemsDistinct tc = true → NodupO o) {t t' : Ty} {w : WinPart} {i : Sym}
    (hoa : OkO tc val st o (.part t w)) (hob : OkO tc val st o (.index t' i))
    (h₂ : ¬typesDiffer (StepR.part t w) (StepR.index t' i) = true)
    (h₃ : ¬ovGuard tc base (.part t w) (.index t' i) = true) (h : partIndex pr base w i = .separates) :
    ApartO (ovStep tc val st o (.part t w)) (ovStep tc val st o (.index t' i)) := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  subst htt
  obtain ⟨hinj, hed⟩ := ov_guard h₃ rfl rfl
  have hw := ov_partIndex_nf h
  refine ov_apart_slots hL hoa hob rfl rfl (fun _ _ e => by cases e) (fun _ _ e => by cases e) hinj hsib
    (hnd hed) ?_
  intro n c _ _ hnb k hk k' hk'
  have h₁ := ov_part_ge hw hk
  have h₂ : k' = val i := List.mem_singleton.mp hk'
  have h₃ : val i < n := hnb
  omega

theorem ov_sep_ip (hL : LawfulSubscripts tc) {base : RPlace Ty} {o : Option Sel} (hsib : SibsO o)
    (hnd : base.elemsDistinct tc = true → NodupO o) {t t' : Ty} {w : WinPart} {i : Sym}
    (hoa : OkO tc val st o (.index t i)) (hob : OkO tc val st o (.part t' w))
    (h₂ : ¬typesDiffer (StepR.index t i) (StepR.part t' w) = true)
    (h₃ : ¬ovGuard tc base (.index t i) (.part t' w) = true) (h : partIndex pr base w i = .separates) :
    ApartO (ovStep tc val st o (.index t i)) (ovStep tc val st o (.part t' w)) := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  subst htt
  obtain ⟨hinj, hed⟩ := ov_guard h₃ rfl rfl
  have hw := ov_partIndex_nf h
  refine ov_apart_slots hL hoa hob rfl rfl (fun _ _ e => by cases e) (fun _ _ e => by cases e) hinj hsib
    (hnd hed) ?_
  intro n c _ hna _ k hk k' hk'
  have h₁ := ov_part_ge hw hk'
  have h₂ : k = val i := List.mem_singleton.mp hk
  have h₃ : val i < n := hna
  omega

theorem ov_sep_prg (hL : LawfulSubscripts tc) {base : RPlace Ty} {o : Option Sel} (hsib : SibsO o)
    (hnd : base.elemsDistinct tc = true → NodupO o) {t t' : Ty} {w : WinPart} {lo hi : Sym}
    (hoa : OkO tc val st o (.part t w)) (hob : OkO tc val st o (.range t' lo hi))
    (h₂ : ¬typesDiffer (StepR.part t w) (StepR.range t' lo hi) = true)
    (h₃ : ¬ovGuard tc base (.part t w) (.range t' lo hi) = true)
    (h : partRange pr base w lo hi = .separates) :
    ApartO (ovStep tc val st o (.part t w)) (ovStep tc val st o (.range t' lo hi)) := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  subst htt
  obtain ⟨hinj, hed⟩ := ov_guard h₃ rfl rfl
  have hw := ov_partRange_nf h
  refine ov_apart_slots hL hoa hob rfl rfl (fun _ _ e => by cases e) (fun _ _ e => by cases e) hinj hsib
    (hnd hed) ?_
  intro n c _ _ hnb k hk k' hk'
  have h₁ := ov_part_ge hw hk
  have h₂ := mem_offsets.mp hk'
  have h₃ : val hi ≤ n := hnb
  omega

theorem ov_sep_rgp (hL : LawfulSubscripts tc) {base : RPlace Ty} {o : Option Sel} (hsib : SibsO o)
    (hnd : base.elemsDistinct tc = true → NodupO o) {t t' : Ty} {w : WinPart} {lo hi : Sym}
    (hoa : OkO tc val st o (.range t lo hi)) (hob : OkO tc val st o (.part t' w))
    (h₂ : ¬typesDiffer (StepR.range t lo hi) (StepR.part t' w) = true)
    (h₃ : ¬ovGuard tc base (.range t lo hi) (.part t' w) = true)
    (h : partRange pr base w lo hi = .separates) :
    ApartO (ovStep tc val st o (.range t lo hi)) (ovStep tc val st o (.part t' w)) := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  subst htt
  obtain ⟨hinj, hed⟩ := ov_guard h₃ rfl rfl
  have hw := ov_partRange_nf h
  refine ov_apart_slots hL hoa hob rfl rfl (fun _ _ e => by cases e) (fun _ _ e => by cases e) hinj hsib
    (hnd hed) ?_
  intro n c _ hna _ k hk k' hk'
  have h₁ := ov_part_ge hw hk'
  have h₂ := mem_offsets.mp hk
  have h₃ : val hi ≤ n := hna
  omega

theorem ov_sep_pg (hL : LawfulSubscripts tc) {base : RPlace Ty} {o : Option Sel} (hsib : SibsO o)
    (hnd : base.elemsDistinct tc = true → NodupO o) {t t' : Ty} {w : WinPart} {k₀ : Sym}
    (hoa : OkO tc val st o (.part t w)) (hob : OkO tc val st o (.page t' k₀))
    (h₂ : ¬typesDiffer (StepR.part t w) (StepR.page t' k₀) = true)
    (h₃ : ¬ovGuard tc base (.part t w) (.page t' k₀) = true) (h : partPage w = .separates) :
    ApartO (ovStep tc val st o (.part t w)) (ovStep tc val st o (.page t' k₀)) := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  subst htt
  obtain ⟨hinj, hed⟩ := ov_guard h₃ rfl rfl
  have hw := ov_partPage_nf h
  refine ov_apart_slots hL hoa hob rfl rfl (fun _ _ e => by cases e) (fun _ _ e => by cases e) hinj hsib
    (hnd hed) ?_
  intro n c _ _ _ k hk k' hk'
  have h₁ := ov_part_ge hw hk
  have h₂ := mem_offsets.mp hk'
  have h₃ := Nat.lt_of_lt_of_le h₂.2 (Nat.min_le_right _ _)
  omega

theorem ov_sep_gp (hL : LawfulSubscripts tc) {base : RPlace Ty} {o : Option Sel} (hsib : SibsO o)
    (hnd : base.elemsDistinct tc = true → NodupO o) {t t' : Ty} {w : WinPart} {k₀ : Sym}
    (hoa : OkO tc val st o (.page t k₀)) (hob : OkO tc val st o (.part t' w))
    (h₂ : ¬typesDiffer (StepR.page t k₀) (StepR.part t' w) = true)
    (h₃ : ¬ovGuard tc base (.page t k₀) (.part t' w) = true) (h : partPage w = .separates) :
    ApartO (ovStep tc val st o (.page t k₀)) (ovStep tc val st o (.part t' w)) := by
  have htt : t = t' := ov_same_ty h₂ rfl rfl
  subst htt
  obtain ⟨hinj, hed⟩ := ov_guard h₃ rfl rfl
  have hw := ov_partPage_nf h
  refine ov_apart_slots hL hoa hob rfl rfl (fun _ _ e => by cases e) (fun _ _ e => by cases e) hinj hsib
    (hnd hed) ?_
  intro n c _ _ _ k hk k' hk'
  have h₁ := ov_part_ge hw hk'
  have h₂ := mem_offsets.mp hk
  have h₃ := Nat.lt_of_lt_of_le h₂.2 (Nat.min_le_right _ _)
  omega

omit [DecidableEq Ty] in
theorem ov_clear {m : Nat} {b : StepR Ty} (h : b.clearOf m = true) :
    b.isSlot = true ∧ (m < Layout.slots ∨ (m ≠ Layout.slots ∧ ∃ t, b.baseTy? = some t)) := by
  cases b with
  | segment t i | segAll t => exact ⟨rfl, .inr ⟨of_decide_eq_true h, t, rfl⟩⟩
  | _ =>
    simp only [StepR.clearOf, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, .inl h.2⟩

/-- A measure and a slot step clear of it reach, from one selection, different
parts. -/
theorem ov_measure_slot {o : Option Sel} (hsib : SibsO o) {m : Nat} {b : StepR Ty}
    (clear : b.clearOf m = true) :
    ApartO (ovStep tc val st o (.measure m)) (ovStep tc val st o b) := by
  obtain ⟨hb, hm⟩ := ov_clear clear
  intro x hx y hy
  cases o with
  | none => exact absurd hx ov_reach_none
  | some sel =>
    rw [ov_step_some] at hx hy
    cases sel with
    | elems bs es =>
      rw [ov_sel_elems_measure] at hx
      split at hx
      case isFalse => exact absurd hx ov_reach_none
      rename_i h
      have map := (Bool.and_eq_true_iff.mp h).2
      rw [ov_reach_one.mp hx]
      have ne : b ≠ .deref := by
        rintro rfl
        cases hb
      rcases ov_elems_shape (tc := tc) (val := val) (st := st) bs es b ne with
        e | ⟨z, hz, e⟩ | ⟨es', _, e⟩ | ⟨_, rfl, _⟩
      · rw [e] at hy
        exact absurd hy ov_reach_none
      · rw [e] at hy
        obtain ⟨k, hk⟩ := hsib z hz
        rw [ov_reach_one.mp hy, hk]
        exact ov_below_apart bs [] [es.length] [k] (by decide)
      · cases b with
        | range t lo hi =>
          rw [ov_sel_elems_range, map] at e
          cases e
        | index t i =>
          rw [ov_sel_elems_index] at e
          cases h' : es[val i]? <;> rw [h'] at e <;> cases e
        | _ => first | (cases hb; done) | (simp [selStep] at e; done)
      · cases hb
    | one q =>
      rw [show x = q.below [m] from ov_reach_one.mp hx]
      rcases hm with lt | ⟨ne, t, ht⟩
      · obtain ⟨k, rest, hk, le⟩ := ov_one_slot_reach hb hy
        rw [hk]
        exact ov_below_apart q [] [] rest (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt le))
      · rw [ov_slot_reach ht] at hy
        obtain ⟨k, hk⟩ := ov_one_slot_below hb hy
        rw [hk]
        exact ov_below_apart q [] [] [k] ne

theorem ov_sep_ms {o : Option Sel} (hsib : SibsO o) {m : Nat} {b : StepR Ty}
    (h : (if b.clearOf m then PosV.separates else PosV.overlaps) = PosV.separates) :
    ApartO (ovStep tc val st o (.measure m)) (ovStep tc val st o b) := by
  split at h
  · exact ov_measure_slot hsib ‹_›
  · cases h

theorem ov_sep_sm {o : Option Sel} (hsib : SibsO o) {m : Nat} {a : StepR Ty}
    (h : (if a.clearOf m then PosV.separates else PosV.overlaps) = PosV.separates) :
    ApartO (ovStep tc val st o a) (ovStep tc val st o (.measure m)) := by
  intro x hx y hy
  obtain ⟨h₁, h₂⟩ := Bool.or_eq_false_iff.mp (ov_sep_ms hsib h y hy x hx)
  exact Bool.or_eq_false_iff.mpr ⟨h₂, h₁⟩

/-- A position the judgment separates selects, from one selection whose
elements are slots and distinct where the place is, places of which none
overlaps one of the other's. -/
theorem ov_sep {entry : Store} (cells : LawfulCells tc)
    (hf : ∀ x, pr x = true → x.answerHolds tc val entry act = true)
    {base : RPlace Ty} {o : Option Sel} (hsib : SibsO o) (hnd : base.elemsDistinct tc = true → NodupO o)
    {a b : StepR Ty} (hoa : OkO tc val st o a) (hob : OkO tc val st o b)
    (h : stepJudge tc pr base a b = .separates) :
    ApartO (ovStep tc val st o a) (ovStep tc val st o b) := by
  have hL := cells.1
  unfold stepJudge at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h₁ h₂ h₃
  split at h
  all_goals first
    | contradiction
    | exact ov_sep_field h₁
    | exact ov_sep_measure h₁
    | exact ov_sep_payload h
    | exact ov_sep_segment cells hf hoa hob h₂ h
    | exact ov_sep_index hL hf hsib hnd hoa hob h₂ h₃ h
    | exact ov_sep_page hL hf hsib hnd hoa hob h₂ h₃ h
    | exact ov_sep_range hL hf hsib hnd hoa hob h₂ h₃ h
    | exact ov_sep_ir hL hf hsib hnd hoa hob h₂ h₃ h
    | exact ov_sep_ri hL hf hsib hnd hoa hob h₂ h₃ h
    | exact ov_sep_pp hL hsib hnd hoa hob h₂ h₃ h
    | exact ov_sep_pi hL hsib hnd hoa hob h₂ h₃ h
    | exact ov_sep_ip hL hsib hnd hoa hob h₂ h₃ h
    | exact ov_sep_prg hL hsib hnd hoa hob h₂ h₃ h
    | exact ov_sep_rgp hL hsib hnd hoa hob h₂ h₃ h
    | exact ov_sep_pg hL hsib hnd hoa hob h₂ h₃ h
    | exact ov_sep_gp hL hsib hnd hoa hob h₂ h₃ h
    | exact ov_sep_ms hsib h
    | exact ov_sep_sm hsib h

/-! ### From the premises to the steps -/

theorem ov_lenOf {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}
    (b : RPlace Ty) : lenOf tc val st act b = ovLen st (concretize tc val st act b) := by
  unfold lenOf
  cases concretize tc val st act b with
  | none => rfl
  | some s => cases s <;> rfl

theorem ov_ltLen {i : Sym} {b : RPlace Ty} (h : (Query.ltLen i b).holds tc val st act = true) :
    ∃ n, ovLen st (concretize tc val st act b) = some n ∧ val i < n := by
  simp only [Query.holds, ov_lenOf] at h
  cases hl : ovLen st (concretize tc val st act b) with
  | none => simp [hl] at h
  | some n => exact ⟨n, rfl, by simpa [hl] using h⟩

theorem ov_leLen {i : Sym} {b : RPlace Ty} (h : (Query.leLen i b).holds tc val st act = true) :
    ∃ n, ovLen st (concretize tc val st act b) = some n ∧ val i ≤ n := by
  simp only [Query.holds, ov_lenOf] at h
  cases hl : ovLen st (concretize tc val st act b) with
  | none => simp [hl] at h
  | some n => exact ⟨n, rfl, by simpa [hl] using h⟩

omit [DecidableEq Ty] in
theorem ov_lenShaped {t : Ty} {q : Place} (h : (Sel.one q).lenShaped tc st t = true)
    {n hh c : Nat} (hd : descriptor st q = some (n, hh, c)) : n ≤ c := by
  simpa [Sel.lenShaped, hd] using (Bool.and_eq_true_iff.mp h).2

omit [DecidableEq Ty] in
/-- Each step using length as the slot limit tests the capacity. -/
theorem ov_step_capacity {o : Option Sel} {s : StepR Ty}
    (h : (o.all fun z => z.stepShaped tc val st s) = true) (hl : ovLenSlot s = true)
    (q : Place) (hq : o = some (.one q)) (n hh c : Nat) (hd : descriptor st q = some (n, hh, c)) :
    n ≤ c := by
  subst o
  change (Sel.one q).stepShaped tc val st s = true at h
  cases s with
  | index t _ | part t _ => exact ov_lenShaped (t := t) h hd
  | page t _ | range t _ _ => exact ov_lenShaped (t := t) (Bool.and_eq_true_iff.mp h).1 hd
  | _ => cases hl

/-- What `boundsHold` and `shapedAlong` give each step of a place. -/
theorem ov_stepOk {p : RPlace Ty} (hb : boundsHold tc val st act p = true)
    (hs : shapedAlong tc val st act p = true) (n : Nat) (hn : n < p.steps.length) :
    OkO tc val st (concretize tc val st act (p.take n)) p.steps[n] := by
  have h₁ := List.all_eq_true.mp hb n (List.mem_range.mpr hn)
  have h₂ := List.all_eq_true.mp hs n (List.mem_range.mpr hn)
  simp only [List.getElem?_eq_getElem hn] at h₁ h₂
  revert h₁ h₂
  generalize p.steps[n] = s
  generalize p.take n = b
  intro h₁ h₂
  refine ⟨?_, ov_step_capacity h₂⟩
  cases s with
  | index t i => exact ov_ltLen h₁
  | range t lo hi => exact ov_leLen h₁
  | segment t i =>
    refine ⟨ov_ltLen h₁, ?_⟩
    intro q hq
    simpa [hq] using h₂
  | _ => trivial

theorem ov_okAlong {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {act : ActId} (r : SRoot) : ∀ (l pa : List (StepR Ty)),
    (∀ n (hn : n < l.length), OkO tc val st (concretize tc val st act ⟨r, pa ++ l.take n⟩) l[n]) →
    OkAlong tc val st act r pa l := by
  intro l
  induction l with
  | nil => intro _ _; trivial
  | cons s l ih =>
    intro pa h
    refine ⟨?_, ih (pa ++ [s]) fun n hn => ?_⟩
    · have h₀ := h 0 (Nat.zero_lt_succ _)
      simpa using h₀
    · have h₁ := h (n + 1) (Nat.succ_lt_succ hn)
      simpa [List.take_succ_cons, List.append_assoc] using h₁

theorem ov_okAlong_of {p : RPlace Ty} (hb : boundsHold tc val st act p = true)
    (hs : shapedAlong tc val st act p = true) (r : SRoot) (hr : r = p.root) :
    OkAlong tc val st act r [] p.steps := by
  subst hr
  exact ov_okAlong p.root p.steps [] fun n hn => ov_stepOk hb hs n hn

theorem ov_elemsDistinct_snoc {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty}
    {r : SRoot} {pa : List (StepR Ty)} {a : StepR Ty}
    (h : RPlace.elemsDistinct tc ⟨r, pa ++ [a]⟩ = true) :
    RPlace.elemsDistinct tc ⟨r, pa⟩ = true ∧ (a.selectsElems = true → a.injectiveIn tc = true) := by
  unfold RPlace.elemsDistinct at h ⊢
  simp only [List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
  refine ⟨h.1, fun hs => ?_⟩
  have h₂ := h.2
  rw [hs] at h₂
  simpa using h₂

theorem ov_index_val {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {i j : Sym} (h : val i = val j) (sel : Sel) (t : Ty) :
    selStep tc val st sel (.index t i) = selStep tc val st sel (.index t j) := by
  cases sel <;> simp only [selStep, h]

theorem ov_step_index_val {i j : Sym} (h : val i = val j) (o : Option Sel) (t : Ty) :
    ovStep tc val st o (.index t i) = ovStep tc val st o (.index t j) := by
  cases o with
  | none => rfl
  | some sel => exact ov_index_val h sel t

/-! ### Disjoint walks from a common selection -/

/-- Disjoint reach and protection of the second selection's range base,
even in the absence of elements, outside the value of a frozen object. -/
def ApartBaseO (x y : Option Sel) : Prop :=
  ClearO x y ∧ ∀ w ∈ ovReach x, ∀ b es, y = some (.elems b es) → w.strikes b = false

/-- A subrange keeps the storage place even when its starting offset changes. -/
theorem ov_elems_base {p b : RunBase} {ps es : List Place} {s : StepR Ty}
    (h : ovStep tc val st (some (.elems p ps)) s = some (.elems b es)) : b.toPlace = p.toPlace := by
  rw [ov_step_some] at h
  by_cases hd : s = .deref
  · subst s
    rw [ov_sel_elems_deref] at h
    cases h
    rfl
  rcases ov_elems_shape (tc := tc) (val := val) (st := st) p ps s hd with
    e | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h
  rfl

/-- A new range starts at the selected storage. A subrange keeps its base. -/
theorem ov_step_base {sel : Sel} {s : StepR Ty} {b : RunBase} {es : List Place}
    (hs : s ≠ .deref ∨ DeepO (some sel))
    (h : ovStep tc val st (some sel) s = some (.elems b es)) : b.toPlace = sel.storage := by
  rw [ov_step_some] at h
  cases sel with
  | one q =>
    by_cases hd : s = .deref
    · subst s
      rw [ov_deref_deep (hs.resolve_left (by simp) q (ov_reach_one.mpr rfl))] at h
      cases h
    by_cases hc : s = .content
    · subst hc
      rcases ov_content_shape (tc := tc) (val := val) (st := st) (.one q) with e | ⟨_, _, _, _, e⟩ <;>
        rw [e] at h <;> cases h
    rcases ov_one_shape (tc := tc) (val := val) (st := st) q s hd hc with
      e | ⟨_, _, e⟩ | ⟨_, _, e, _⟩ <;> rw [e] at h <;> cases h
    rfl
  | elems p ps => exact ov_elems_base (tc := tc) (val := val) (st := st) h

/-- A base outside every frozen value, below a deep selection, is either its
original base or below one of its places. In particular a dereference cannot
switch roots here. -/
theorem ov_fold_base (ss : List (StepR Ty)) {o : Option Sel} (hd : DeepO o)
    {b : RunBase} {es : List Place} (h : ss.foldl (ovStep tc val st) o = some (.elems b es))
    (nf : b.root.isFrozen = false) :
    (∃ y ∈ ovReach o, y.covers b = true) ∨
      ∃ (base : RunBase) (ps : List Place), b.toPlace = base.toPlace ∧ o = some (.elems base ps) := by
  induction ss generalizing o with
  | nil => exact .inr ⟨b, es, rfl, h⟩
  | cons s ss ih =>
    rcases ih (ov_step_deep hd s) h with ⟨y, hy, hb⟩ | ⟨base, ps, same, he⟩
    · obtain ⟨z, hz, hzy⟩ := ov_step_covers (tc := tc) (val := val) (st := st) o s (.inr hd) y hy
        (.inl (by rw [← ov_frozen_covers hb]; exact nf))
      exact .inl ⟨z, hz, ov_covers_trans hzy hb⟩
    · cases o with
      | none => cases he
      | some sel =>
        cases sel with
        | one p =>
          have eq : b.toPlace = p := same.trans (ov_step_base (.inr hd) he)
          exact .inl ⟨p, ov_reach_one.mpr rfl, by rw [eq]; exact ov_covers_refl p⟩
        | elems p xs =>
          exact .inr ⟨p, xs, same.trans (ov_elems_base he), rfl⟩

theorem ov_apart_tails {o : Option Sel} (hs : SibsO o) {a b : StepR Ty} (ha : a ≠ .deref)
    (hb : b ≠ .deref) (hap : ClearO (ovStep tc val st o a) (ovStep tc val st o b))
    (as bs : List (StepR Ty)) :
    ApartBaseO (as.foldl (ovStep tc val st) (ovStep tc val st o a))
      (bs.foldl (ovStep tc val st) (ovStep tc val st o b)) := by
  have da := ov_deep_step (tc := tc) (val := val) (st := st) hs ha
  have db := ov_deep_step (tc := tc) (val := val) (st := st) hs hb
  refine ⟨ov_apart_fold hap da db as bs, ?_⟩
  intro w hw p es hp
  refine ov_outside_of fun nf => ?_
  obtain ⟨x, hx, hxw⟩ := (ov_fold_deep (tc := tc) (val := val) (st := st) as _ da).2 w hw (.inl nf)
  cases hc : w.covers p with
  | false => rfl
  | true =>
    have hxp := ov_covers_trans hxw hc
    rcases ov_fold_base bs db hp (by rw [ov_frozen_covers hc]; exact nf) with ⟨y, hy, hyp⟩ | ⟨base, ps, same, he⟩
    · have hh := ov_apart_of_covers (ov_unfrozen (by rw [← ov_frozen_covers hxw]; exact nf) (hap x hx y hy)) hxp hyp
      simp [Place.overlaps, ov_covers_refl] at hh
    · cases o with
      | none => cases he
      | some sel =>
        have ac : a ≠ .content := by
          rintro rfl
          rw [ov_frozen_covers hxw, ov_content_frozen (tc := tc) (val := val) (st := st) (o := some sel) hx] at nf
          cases nf
        obtain ⟨k, rest, rfl⟩ := ov_below_step (tc := tc) (val := val) (st := st) hs ha ac x hx
        rw [same, ov_step_base (.inl hb) he] at hxp
        have hl := (ov_covers_iff.mp hxp).2.length_le
        simp [Place.below] at hl
        omega

/-- Bounds following the selection itself, without reconstructing a root. -/
def OkFrom (tc : TypeCells Ty) (val : Valuation) (st : Store) : Option Sel → List (StepR Ty) → Prop
  | _, [] => True
  | o, s :: ss => OkO tc val st o s ∧ OkFrom tc val st (ovStep tc val st o s) ss

theorem ov_okFrom {r : SRoot} {pa ss : List (StepR Ty)} (h : OkAlong tc val st act r pa ss) :
    OkFrom tc val st (concretize tc val st act ⟨r, pa⟩) ss := by
  induction ss generalizing pa with
  | nil => trivial
  | cons s ss ih =>
    have ht := ih h.2
    rw [ov_conc_snoc] at ht
    exact ⟨h.1, ht⟩

omit [DecidableEq Ty] in
theorem ov_step_segment_val {i j : Sym} (h : val i = val j) (o : Option Sel) (t : Ty) :
    ovStep tc val st o (.segment t i) = ovStep tc val st o (.segment t j) := by
  cases o with
  | none => rfl
  | some sel => cases sel <;> simp only [ov_step_some, selStep, h]

/-- Once a step separates, either tail may retain an empty range. -/
theorem ov_beside_tails {o : Option Sel} (hs : SibsO o) {a b : StepR Ty} (ha : a ≠ .deref)
    (hb : b ≠ .deref) (hap : ClearO (ovStep tc val st o a) (ovStep tc val st o b))
    (as bs : List (StepR Ty)) :
    let x := as.foldl (ovStep tc val st) (ovStep tc val st o a)
    let y := bs.foldl (ovStep tc val st) (ovStep tc val st o b)
    ApartBaseO x y ∧ ApartBaseO y x := by
  refine ⟨ov_apart_tails hs ha hb hap as bs, ov_apart_tails hs hb ha ?_ bs as⟩
  intro y hy x hx
  exact ov_clear_flip (hap x hx y hy)

/-- Stop the right walk before the extra steps used by the comparison.
Either the walks have separated in both directions, or they reach a common
selection and the remaining comparison starts there. -/
theorem ov_besidePrefix {entry : Store} (hL : LawfulCells tc)
    (hf : ∀ x, pr x = true → x.answerHolds tc val entry act = true)
    (hwf : rangesWellFormed st = true) {base : RPlace Ty} {o : Option Sel}
    {as bs tail : List (StepR Ty)} {same : Bool}
    (hj : judgeSteps tc pr base as (bs ++ tail) same = .disjoint)
    (hsib : SibsO o) (hnd : base.elemsDistinct tc = true → NodupO o)
    (ha : OkFrom tc val st o as) (hb : OkFrom tc val st o bs) :
    let x := as.foldl (ovStep tc val st) o
    let y := bs.foldl (ovStep tc val st) o
    let rest := as.drop bs.length
    (ApartBaseO x y ∧ ApartBaseO y x) ∨
      (x = rest.foldl (ovStep tc val st) y ∧
        ∃ p same', judgeSteps tc pr p rest tail same' = .disjoint) := by
  induction as generalizing bs o base same with
  | nil =>
    cases h : bs ++ tail <;> cases same <;> simp [judgeSteps, h] at hj
  | cons a as ih =>
    cases bs with
    | nil => exact .inr ⟨rfl, base, same, hj⟩
    | cons b bs =>
      obtain ⟨hoa, hoka⟩ := ha
      obtain ⟨hob, hokb⟩ := hb
      simp only [List.foldl_cons, List.length_cons, List.drop_succ_cons]
      have continueWalk (eq : ovStep tc val st o a = ovStep tc val st o b) (same' : Bool)
          (hj' : judgeSteps tc pr (base.extend [a]) as (bs ++ tail) same' = .disjoint) :
          let x := as.foldl (ovStep tc val st) (ovStep tc val st o a)
          let y := bs.foldl (ovStep tc val st) (ovStep tc val st o b)
          let rest := as.drop bs.length
          (ApartBaseO x y ∧ ApartBaseO y x) ∨
            (x = rest.foldl (ovStep tc val st) y ∧
              ∃ p same'', judgeSteps tc pr p rest tail same'' = .disjoint) := by
        rw [← eq] at hokb ⊢
        refine ih hj' (ov_sibs_step hwf hsib a) ?_ hoka hokb
        intro he
        obtain ⟨he₀, hinj⟩ := ov_elemsDistinct_snoc (r := base.root) (pa := base.steps) (a := a) he
        exact ov_nodup_step hL hwf (hnd he₀) hinj hoa
      cases hsj : stepJudge tc pr base a b with
      | identical =>
        simp only [List.cons_append, judgeSteps, hsj] at hj
        exact continueWalk (by rw [ov_identical hsj]) same hj
      | transparent =>
        obtain ⟨t, i, j, hshape, hinj, hed⟩ := ov_transparent hsj
        simp only [List.cons_append, judgeSteps, hsj] at hj
        rcases hshape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hv : val i = val j
          · exact continueWalk (ov_step_index_val hv o t) false hj
          · exact .inl (ov_beside_tails hsib (by intro e; cases e) (by intro e; cases e)
              (ov_apart_ii hL.1 hoa hob hinj hv hsib (hnd hed)).clear as bs)
        · by_cases hv : val i = val j
          · exact continueWalk (ov_step_segment_val hv o t) false hj
          · exact .inl (ov_beside_tails hsib (by intro e; cases e) (by intro e; cases e)
              (ov_apart_segments hL hoa hob hv).clear as bs)
      | separates =>
        obtain ⟨hna, hnb⟩ := ov_sep_ne_deref hsj
        exact .inl (ov_beside_tails hsib hna hnb (ov_sep hL hf hsib hnd hoa hob hsj).clear as bs)
      | overlaps => simp [List.cons_append, judgeSteps, hsj] at hj

theorem ov_besideFrom {entry : Store} (hL : LawfulCells tc)
    (hf : ∀ x, pr x = true → x.answerHolds tc val entry act = true)
    (hwf : rangesWellFormed st = true) {base : RPlace Ty} {o : Option Sel}
    {as bs : List (StepR Ty)} {same : Bool} (hj : judgeSteps tc pr base as bs same = .disjoint)
    (hsib : SibsO o) (hnd : base.elemsDistinct tc = true → NodupO o)
    (ha : OkFrom tc val st o as) (hb : OkFrom tc val st o bs) :
    ApartBaseO (as.foldl (ovStep tc val st) o) (bs.foldl (ovStep tc val st) o) ∧
    ApartBaseO (bs.foldl (ovStep tc val st) o) (as.foldl (ovStep tc val st) o) := by
  rcases ov_besidePrefix (tail := []) hL hf hwf (by simpa using hj) hsib hnd ha hb with
    apart | ⟨_, p, same', rest⟩
  · exact apart
  · cases h : as.drop bs.length <;> cases same' <;> simp [judgeSteps, h] at rest

theorem ov_walkFrom {entry : Store} (hL : LawfulCells tc)
    (hf : ∀ x, pr x = true → x.answerHolds tc val entry act = true)
    (hwf : rangesWellFormed st = true) {base : RPlace Ty} {o : Option Sel}
    {as bs : List (StepR Ty)} {same : Bool} (hj : judgeSteps tc pr base as bs same = .disjoint)
    (hsib : SibsO o) (hnd : base.elemsDistinct tc = true → NodupO o)
    (ha : OkFrom tc val st o as) (hb : OkFrom tc val st o bs) :
    ApartBaseO (as.foldl (ovStep tc val st) o) (bs.foldl (ovStep tc val st) o) :=
  (ov_besideFrom hL hf hwf hj hsib hnd ha hb).1

/-- The path instance starts at the common selection of its two prefixes. -/
theorem ov_walk {entry : Store} (hL : LawfulCells tc)
    (hf : ∀ x, pr x = true → x.answerHolds tc val entry act = true)
    (hwf : rangesWellFormed st = true) (r : SRoot) (as bs pa pb : List (StepR Ty)) (same : Bool)
    (hj : judgeSteps tc pr ⟨r, pa⟩ as bs same = .disjoint)
    (heq : concretize tc val st act ⟨r, pa⟩ = concretize tc val st act ⟨r, pb⟩)
    (hsib : SibsO (concretize tc val st act ⟨r, pa⟩))
    (hnd : RPlace.elemsDistinct tc ⟨r, pa⟩ = true → NodupO (concretize tc val st act ⟨r, pa⟩))
    (ha : OkAlong tc val st act r pa as) (hb : OkAlong tc val st act r pb bs) :
    ClearO (concretize tc val st act ⟨r, pa ++ as⟩) (concretize tc val st act ⟨r, pb ++ bs⟩) := by
  have hok := ov_okFrom hb
  rw [← heq] at hok
  rw [ov_conc_append, ov_conc_append, ← heq]
  exact (ov_walkFrom hL hf hwf hj hsib hnd (ov_okFrom ha) hok).1

/-! ### SameOrDisjointSound's walk -/

theorem ov_index_one (q : Place) (t : Ty) (i : Sym) : OneSlot q (selStep tc val st (.one q) (.index t i)) := by
  cases hd : descriptor st q with
  | none =>
    rw [ov_one_slot_none (s := StepR.index t i) hd rfl (fun _ _ e => by cases e)]
    trivial
  | some d =>
    obtain ⟨n, hh, c⟩ := d
    rw [ov_sel_index hd]
    exact ⟨_, rfl⟩

theorem ov_index_elems {b : RunBase} {q₀ : Place} {es : List Place} (hs : SlotsOf q₀ es) (t : Ty) (i : Sym) :
    OneSlot q₀ (selStep tc val st (.elems b es) (.index t i)) := by
  rw [ov_sel_elems_index]
  cases h : es[val i]? with
  | none => trivial
  | some x => exact hs x (ov_mem_of_get es _ x h)

theorem ov_under_index {q₀ : Place} {o : Option Sel} (h : SlotsUnder q₀ o) (t : Ty) (i : Sym) :
    OneSlot q₀ (ovStep tc val st o (.index t i)) := by
  cases o with
  | none => trivial
  | some s =>
    rw [ov_step_some]
    cases s with
    | one _ => exact (h : False).elim
    | elems b es => exact ov_index_elems h.2 t i

theorem ov_sibs_index {o : Option Sel} (h : SibsO o) (t : Ty) (i j : Sym) :
    Inv2 (ovStep tc val st o (.index t i)) (ovStep tc val st o (.index t j)) := by
  cases o with
  | none => exact .inl ⟨rfl, trivial⟩
  | some s =>
    rw [ov_step_some, ov_step_some]
    cases s with
    | one q => exact ov_inv2_ones (ov_index_one q t i) (ov_index_one q t j)
    | elems b es => exact ov_inv2_ones (ov_index_elems h t i) (ov_index_elems h t j)

theorem ov_segment_under (q : Place) (t : Ty) (i : Sym) :
    SlotsUnder q (selStep tc val st (.one q) (.segment t i)) := by
  rcases ov_sel_segment (tc := tc) (val := val) (st := st) q t i with e | ⟨hh, c, lo, hi, e⟩
  · rw [e]
    trivial
  · rw [e]
    exact ⟨rfl, ov_slotsOf_slotPlaces _ _ _ _ _⟩

theorem ov_sibs_segment {o : Option Sel} (t : Ty) (i j : Sym) :
    Inv2 (ovStep tc val st o (.segment t i)) (ovStep tc val st o (.segment t j)) := by
  cases o with
  | none => exact .inl ⟨rfl, trivial⟩
  | some s =>
    rw [ov_step_some, ov_step_some]
    cases s with
    | elems b es => exact .inl ⟨rfl, trivial⟩
    | one q => exact .inr (.inl ⟨q, ov_segment_under q t i, ov_segment_under q t j⟩)

theorem ov_under_none {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {q₀ : Place} {o : Option Sel} (h : SlotsUnder q₀ o) {a : StepR Ty}
    (ha : ∀ b es, selStep tc val st (.elems b es) a = none) : ovStep tc val st o a = none := by
  cases o with
  | none => rfl
  | some s =>
    cases s with
    | one _ => exact (h : False).elim
    | elems b es => exact ha b es

theorem ov_under_deref {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {q₀ : Place} {o : Option Sel} (h : SlotsUnder q₀ o) :
    SlotsUnder q₀ (ovStep tc val st o (.deref : StepR Ty)) := by
  cases o with
  | none => trivial
  | some s =>
    cases s with
    | one _ => exact (h : False).elim
    | elems b es => exact h

theorem ov_under_range {q₀ : Place} {o : Option Sel} (h : SlotsUnder q₀ o) (t : Ty) (lo hi : Sym) :
    SlotsUnder q₀ (ovStep tc val st o (.range t lo hi)) := by
  cases o with
  | none => trivial
  | some s =>
    cases s with
    | one _ => exact (h : False).elim
    | elems b es =>
      obtain ⟨rfl, hes⟩ : b.toPlace = q₀ ∧ SlotsOf q₀ es := h
      rw [ov_step_some, ov_sel_elems_range]
      split
      · trivial
      · exact ⟨rfl, fun x hx => hes x (((List.take_sublist _ _).trans (List.drop_sublist _ _)).subset hx)⟩

theorem ov_under_nil {q₀ : Place} {o₁ o₂ : Option Sel} (h₁ : SlotsUnder q₀ o₁) (h₂ : SlotsUnder q₀ o₂)
    (a : StepR Ty) (ha : ∀ b es, selStep tc val st (.elems b es) a = none) :
    Inv2 (ovStep tc val st o₁ a) (ovStep tc val st o₂ a) := by
  rw [ov_under_none h₁ ha, ov_under_none h₂ ha]
  exact .inl ⟨rfl, trivial⟩

/-- Selections of elements of one storage have length places in it alike. -/
theorem ov_under_measure {q₀ : Place} {o₁ o₂ : Option Sel} (h₁ : SlotsUnder q₀ o₁) (h₂ : SlotsUnder q₀ o₂)
    (m : Nat) : Inv2 (ovStep tc val st o₁ (.measure m)) (ovStep tc val st o₂ (.measure m)) := by
  have shape {o : Option Sel} (h : SlotsUnder q₀ o) :
      ovStep tc val st o (.measure m) = none ∨
        ∃ n, ovStep tc val st o (.measure m) = some (.one (q₀.below [Layout.lengths, n])) := by
    cases o with
    | none => exact .inl rfl
    | some s =>
      cases s with
      | one _ => exact (h : False).elim
      | elems b es =>
        obtain ⟨rfl, _⟩ : b.toPlace = q₀ ∧ SlotsOf q₀ es := h
        rw [ov_step_some, ov_sel_elems_measure]
        split
        · exact .inr ⟨_, rfl⟩
        · exact .inl rfl
  have deep (n : Nat) : DeepO (some (.one (q₀.below [Layout.lengths, n]))) := by
    intro x hx
    rw [ov_reach_one.mp hx]
    exact .inl (ov_below_ne_nil q₀ _ _)
  rcases shape h₁ with e₁ | ⟨n, e₁⟩ <;> rcases shape h₂ with e₂ | ⟨k, e₂⟩ <;> rw [e₁, e₂]
  · exact .inl ⟨rfl, trivial⟩
  · exact .inr (.inr ⟨fun x hx => absurd hx ov_reach_none, fun x hx => absurd hx ov_reach_none, deep k⟩)
  · exact .inr (.inr ⟨fun _ _ y hy => absurd hy ov_reach_none, deep n, fun x hx => absurd hx ov_reach_none⟩)
  · exact ov_inv2_lengths n k

theorem ov_under_step {q₀ : Place} {o₁ o₂ : Option Sel} (h₁ : SlotsUnder q₀ o₁) (h₂ : SlotsUnder q₀ o₂)
    (a : StepR Ty) : Inv2 (ovStep tc val st o₁ a) (ovStep tc val st o₂ a) := by
  cases a with
  | deref => exact .inr (.inl ⟨q₀, ov_under_deref h₁, ov_under_deref h₂⟩)
  | range t lo hi => exact .inr (.inl ⟨q₀, ov_under_range h₁ t lo hi, ov_under_range h₂ t lo hi⟩)
  | index t i => exact ov_inv2_ones (ov_under_index h₁ t i) (ov_under_index h₂ t i)
  | field i => exact ov_under_nil h₁ h₂ (.field i) (fun _ _ => rfl)
  | payload v i => exact ov_under_nil h₁ h₂ (.payload v i) (fun _ _ => rfl)
  | measure m => exact ov_under_measure h₁ h₂ m
  | key i => exact ov_under_nil h₁ h₂ (.key i) (fun _ _ => rfl)
  | keys i => exact ov_under_nil h₁ h₂ (.keys i) (fun _ _ => rfl)
  | segment t i => exact ov_under_nil h₁ h₂ (.segment t i) (fun _ _ => rfl)
  | segAll t => exact ov_under_nil h₁ h₂ (.segAll t) (fun _ _ => rfl)
  | content => exact ov_under_nil h₁ h₂ .content (fun _ _ => rfl)
  | page t k => exact ov_under_nil h₁ h₂ (.page t k) (fun _ _ => rfl)
  | part t w => exact ov_under_nil h₁ h₂ (.part t w) (fun _ _ => rfl)

/-- Two content steps enter one object's value, or two whose places do not
overlap. -/
theorem ov_inv2_content (o₁ o₂ : Option Sel) :
    Inv2 (ovStep tc val st o₁ .content) (ovStep tc val st o₂ .content) := by
  have shape (o : Option Sel) : ovStep tc val st o (.content : StepR Ty) = none ∨
      ∃ k, ovStep tc val st o (.content : StepR Ty) = some (.one ⟨.frozen k, []⟩) := by
    cases o with
    | none => exact .inl rfl
    | some sel =>
      rcases ov_content_shape (tc := tc) (val := val) (st := st) sel with e | ⟨_, k, _, _, e⟩
      · exact .inl e
      · exact .inr ⟨k, e⟩
  have deep (k : ObjId) : DeepO (some (.one ⟨.frozen k, []⟩)) := by
    intro x hx
    rw [ov_reach_one.mp hx]
    exact .inr rfl
  rcases shape o₁ with e₁ | ⟨n, e₁⟩ <;> rcases shape o₂ with e₂ | ⟨k, e₂⟩ <;> rw [e₁, e₂]
  · exact .inl ⟨rfl, trivial⟩
  · exact .inr (.inr ⟨fun x hx => absurd hx ov_reach_none, fun x hx => absurd hx ov_reach_none, deep k⟩)
  · exact .inr (.inr ⟨fun _ _ y hy => absurd hy ov_reach_none, deep n, fun x hx => absurd hx ov_reach_none⟩)
  · by_cases same : n = k
    · subst same
      exact .inl ⟨rfl, trivial⟩
    · refine .inr (.inr ⟨fun x hx y hy => ?_, deep n, deep k⟩)
      rw [ov_reach_one.mp hx, ov_reach_one.mp hy]
      refine ov_overlaps_of_root fun e => same ?_
      injection e

theorem ov_inv2_identical (hwf : rangesWellFormed st = true) {o₁ o₂ : Option Sel} (h : Inv2 o₁ o₂)
    (a : StepR Ty) : Inv2 (ovStep tc val st o₁ a) (ovStep tc val st o₂ a) := by
  rcases h with ⟨he, hs⟩ | ⟨q₀, h₁, h₂⟩ | ⟨ha, hd₁, hd₂⟩
  · rw [← he]
    exact .inl ⟨rfl, ov_sibs_step hwf hs a⟩
  · exact ov_under_step h₁ h₂ a
  · by_cases hc : a = .content
    · subst hc
      exact ov_inv2_content o₁ o₂
    · exact .inr (.inr ⟨ov_apart_step ha hd₁ hd₂ hc hc, ov_step_deep hd₁ a, ov_step_deep hd₂ a⟩)

theorem ov_inv2_transparent {o₁ o₂ : Option Sel} (h : Inv2 o₁ o₂) {a b : StepR Ty} {t : Ty} {i j : Sym}
    (hab : (a = .index t i ∧ b = .index t j) ∨ (a = .segment t i ∧ b = .segment t j)) :
    Inv2 (ovStep tc val st o₁ a) (ovStep tc val st o₂ b) := by
  rcases h with ⟨he, hs⟩ | ⟨q₀, h₁, h₂⟩ | ⟨ha, hd₁, hd₂⟩
  · rw [← he]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ov_sibs_index hs t i j
    · exact ov_sibs_segment t i j
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ov_inv2_ones (ov_under_index h₁ t i) (ov_under_index h₂ t j)
    · rw [ov_under_none (a := StepR.segment t i) h₁ (fun _ _ => rfl),
        ov_under_none (a := StepR.segment t j) h₂ (fun _ _ => rfl)]
      exact .inl ⟨rfl, trivial⟩
  · exact .inr (.inr ⟨ov_apart_step ha hd₁ hd₂ (by rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact nofun)
      (by rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact nofun), ov_step_deep hd₁ a, ov_step_deep hd₂ b⟩)

/-- Two subscripts of a map by keys, or two by key sets: from one map each
selects slots of that map, and below a run of elements nothing. -/
theorem ov_inv2_keyed {o₁ o₂ : Option Sel} (h : Inv2 o₁ o₂) {a b : StepR Ty} {i j : Sym}
    (hab : (a = .key i ∧ b = .key j) ∨ (a = .keys i ∧ b = .keys j)) :
    Inv2 (ovStep tc val st o₁ a) (ovStep tc val st o₂ b) := by
  have key (q : Place) (k : Sym) : OneSlot q (selStep tc val st (.one q) (.key k)) := by
    rcases ov_sel_key (tc := tc) (val := val) (st := st) q k with e | e
    · rw [e]
      trivial
    · rw [e]
      exact ⟨_, rfl⟩
  have keys (q : Place) (k : Sym) : SlotsUnder q (selStep tc val st (.one q) (.keys k)) := by
    rcases ov_sel_keys (tc := tc) (val := val) (st := st) q k with e | ⟨es, e, slots, _⟩
    · rw [e]
      trivial
    · rw [e]
      exact ⟨rfl, slots⟩
  rcases h with ⟨he, _⟩ | ⟨q₀, h₁, h₂⟩ | ⟨ha, hd₁, hd₂⟩
  · rw [← he]
    cases o₁ with
    | none => exact .inl ⟨rfl, trivial⟩
    | some s =>
      rw [ov_step_some, ov_step_some]
      cases s with
      | elems b es => rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .inl ⟨rfl, trivial⟩
      | one q =>
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ov_inv2_ones (key q i) (key q j)
        · exact .inr (.inl ⟨q, keys q i, keys q j⟩)
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ov_under_none (a := StepR.key i) h₁ (fun _ _ => rfl),
        ov_under_none (a := StepR.key j) h₂ (fun _ _ => rfl)]
      exact .inl ⟨rfl, trivial⟩
    · rw [ov_under_none (a := StepR.keys i) h₁ (fun _ _ => rfl),
        ov_under_none (a := StepR.keys j) h₂ (fun _ _ => rfl)]
      exact .inl ⟨rfl, trivial⟩
  · exact .inr (.inr ⟨ov_apart_step ha hd₁ hd₂ (by rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact nofun)
      (by rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact nofun), ov_step_deep hd₁ a, ov_step_deep hd₂ b⟩)

/-- Two steps `sameOrIndex` admits are one step, or two index steps of one
type or of one map. -/
theorem ov_sameOrIndex {a b : StepR Ty} (h : a.sameOrIndex b = true) :
    a = b ∨ (∃ t i j, (a = .index t i ∧ b = .index t j) ∨ (a = .segment t i ∧ b = .segment t j)) ∨
      ∃ i j, (a = .key i ∧ b = .key j) ∨ (a = .keys i ∧ b = .keys j) := by
  by_cases e : a = b
  · exact .inl e
  · right
    have ne : (a == b) = false := beq_eq_false_iff_ne.mpr e
    unfold StepR.sameOrIndex at h
    rw [ne, Bool.false_or] at h
    cases a with
    | index t i =>
      cases b with
      | index u j =>
        have same : (t == u) = true := h
        have eq : t = u := beq_iff_eq.mp same
        subst eq
        exact .inl ⟨t, i, j, .inl ⟨rfl, rfl⟩⟩
      | _ => exact absurd (show false = true from h) (by decide)
    | segment t i =>
      cases b with
      | segment u j =>
        have same : (t == u) = true := h
        have eq : t = u := beq_iff_eq.mp same
        subst eq
        exact .inl ⟨t, i, j, .inr ⟨rfl, rfl⟩⟩
      | _ => exact absurd (show false = true from h) (by decide)
    | key i =>
      cases b with
      | key j => exact .inr ⟨i, j, .inl ⟨rfl, rfl⟩⟩
      | _ => exact absurd (show false = true from h) (by decide)
    | keys i =>
      cases b with
      | keys j => exact .inr ⟨i, j, .inr ⟨rfl, rfl⟩⟩
      | _ => exact absurd (show false = true from h) (by decide)
    | _ => cases b <;> exact absurd (show false = true from h) (by decide)

/-- Two step lists of one length whose positions are identical or both index
steps, from two starts `Inv2` relates: each pair of machine places the two
folds select is one place or does not overlap. -/
theorem ov_walk_same (hwf : rangesWellFormed st = true) :
    ∀ (as bs : List (StepR Ty)) (o₁ o₂ : Option Sel), sameOrIndexSteps as bs = true → Inv2 o₁ o₂ →
      SameOrApart (as.foldl (ovStep tc val st) o₁) (bs.foldl (ovStep tc val st) o₂) := by
  intro as
  induction as with
  | nil =>
    intro bs o₁ o₂ hs hinv
    cases bs with
    | nil => exact ov_inv2_final hinv
    | cons b bs => simp [sameOrIndexSteps] at hs
  | cons a as ih =>
    intro bs o₁ o₂ hs hinv
    cases bs with
    | nil => simp [sameOrIndexSteps] at hs
    | cons b bs =>
      rw [List.foldl_cons, List.foldl_cons]
      simp only [sameOrIndexSteps, Bool.and_eq_true] at hs
      refine ih bs _ _ hs.2 ?_
      rcases ov_sameOrIndex hs.1 with hab | ⟨t, i, j, hshape⟩ | ⟨i, j, hshape⟩
      · rw [← hab]
        exact ov_inv2_identical hwf hinv a
      · exact ov_inv2_transparent hinv hshape
      · exact ov_inv2_keyed hinv hshape

/-- `ov_walk_same` as a comparison of paths uses it. -/
theorem ov_walk_equalFrom (hwf : rangesWellFormed st = true) (as bs : List (StepR Ty)) (o₁ o₂ : Option Sel)
    (hs : sameOrIndexSteps as bs = true) (hinv : Inv2 o₁ o₂) :
    EqOrApart (as.foldl (ovStep tc val st) o₁) (bs.foldl (ovStep tc val st) o₂) :=
  fun x hx y hy => (ov_walk_same hwf as bs o₁ o₂ hs hinv x hx y hy).imp_right ov_outside

/-- `ov_walk_same` for two paths of one root. -/
theorem ov_walk_equal (hwf : rangesWellFormed st = true) (r : SRoot)
    (as bs pa pb : List (StepR Ty)) (hs : sameOrIndexSteps as bs = true)
    (hinv : Inv2 (concretize tc val st act ⟨r, pa⟩) (concretize tc val st act ⟨r, pb⟩)) :
    SameOrApart (concretize tc val st act ⟨r, pa ++ as⟩) (concretize tc val st act ⟨r, pb ++ bs⟩) := by
  rw [ov_conc_append, ov_conc_append]
  exact ov_walk_same hwf as bs _ _ hs hinv

/-- Where the judgment's walk says one place, or equal or disjoint, each
position holds one step or two index steps. -/
theorem ov_transparent_steps : ∀ (as bs : List (StepR Ty)) (base : RPlace Ty) (same : Bool),
    (judgeSteps tc pr base as bs same = .same ∨ judgeSteps tc pr base as bs same = .sameOrDisjoint) →
      sameOrIndexSteps as bs = true := by
  intro as
  induction as with
  | nil =>
    intro bs base same h
    cases bs with
    | nil => rfl
    | cons b bs => simp [judgeSteps] at h
  | cons a as ih =>
    intro bs base same h
    cases bs with
    | nil => simp [judgeSteps] at h
    | cons b bs =>
      simp only [sameOrIndexSteps, Bool.and_eq_true]
      cases hsj : stepJudge tc pr base a b with
      | identical =>
        simp only [judgeSteps, hsj] at h
        refine ⟨?_, ih bs _ same h⟩
        rw [← ov_identical hsj]
        simp [StepR.sameOrIndex]
      | transparent =>
        simp only [judgeSteps, hsj] at h
        refine ⟨?_, ih bs _ false h⟩
        obtain ⟨t, i, j, hshape, _, _⟩ := ov_transparent hsj
        rcases hshape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [StepR.sameOrIndex]
      | separates => simp [judgeSteps, hsj] at h
      | overlaps => simp [judgeSteps, hsj] at h

theorem ov_same_steps : ∀ (as bs : List (StepR Ty)) (base : RPlace Ty) (same : Bool),
    judgeSteps tc pr base as bs same = .same → same = true ∧ as = bs := by
  intro as
  induction as with
  | nil =>
    intro bs base same h
    cases bs with
    | nil => cases same <;> simp [judgeSteps] at h ⊢
    | cons b bs => simp [judgeSteps] at h
  | cons a as ih =>
    intro bs base same h
    cases bs with
    | nil => simp [judgeSteps] at h
    | cons b bs =>
      cases hsj : stepJudge tc pr base a b with
      | identical =>
        simp only [judgeSteps, hsj] at h
        obtain ⟨hs, he⟩ := ih bs _ same h
        exact ⟨hs, by rw [ov_identical hsj, he]⟩
      | transparent =>
        simp only [judgeSteps, hsj] at h
        obtain ⟨hs, _⟩ := ih bs _ false h
        cases hs
      | separates => simp [judgeSteps, hsj] at h
      | overlaps => simp [judgeSteps, hsj] at h

/-- Where the judgment says one place, the two places are one. -/
theorem ov_judge_same {p q : RPlace Ty} (h : judge tc pr p q = .same) : p = q := by
  unfold judge at h
  split at h
  · rename_i hr
    obtain ⟨-, he⟩ := ov_same_steps p.steps q.steps _ true h
    have hr' : p.root = q.root := beq_iff_eq.mp hr
    cases p with
    | mk rp sp =>
      cases q with
      | mk rq sq =>
        have e₁ : rp = rq := hr'
        have e₂ : sp = sq := he
        subst e₁
        subst e₂
        rfl
  · split at h
    · cases h
    · split at h <;> cases h

/-! ### Different roots -/

theorem ov_root_ok (hent : passedRefsOutside st act = true) (r : SRoot) :
    ∀ x ∈ ovReach (rootSel st act r), RootOK act r x.root := by
  intro x hx
  cases r with
  | binding n =>
    rw [ov_reach_one.mp hx]
    exact rfl
  | constant c =>
    rw [ov_reach_one.mp hx]
    exact rfl
  | state hn =>
    simp only [rootSel] at hx
    split at hx
    · rename_i o _ _
      rw [ov_reach_one.mp hx]
      exact ⟨o, rfl⟩
    · exact absurd hx ov_reach_none
  | refParam n =>
    intro m
    cases hr : st.root? (.binding act (entryName n)) with
    | none =>
      simp only [rootSel, hr] at hx
      exact absurd hx ov_reach_none
    | some h =>
      cases h with
      | owned v =>
        simp only [rootSel, hr] at hx
        exact absurd hx ov_reach_none
      | ref p =>
        simp only [rootSel, hr] at hx
        rw [ov_reach_one.mp hx]
        exact ov_entry_outside hent n hr p (by simp [Held.targets]) m
      | range b es =>
        simp only [rootSel, hr] at hx
        rcases ov_reach_elems.mp hx with hx | ⟨_, rfl⟩
        · exact ov_entry_outside hent n hr x hx m
        · exact ov_entry_base_outside hent n hr m

theorem ov_rootsApartFor {p q : RPlace Ty} (h : rootsApartFor p q = true) :
    rootsApart p.root q.root = true ∧ (∀ s ∈ p.steps, s ≠ .deref) ∧ (∀ s ∈ q.steps, s ≠ .deref) := by
  unfold rootsApartFor RPlace.hasDeref at h
  have key : rootsApart p.root q.root = true ∧ p.steps.contains .deref = false ∧
      q.steps.contains .deref = false := by
    revert h
    cases rootsApart p.root q.root <;> cases p.steps.contains .deref <;> cases q.steps.contains .deref <;>
      decide
  refine ⟨key.1, fun s hs e => ?_, fun s hs e => ?_⟩
  · subst e
    have := List.contains_iff_mem.mpr hs
    rw [key.2.1] at this
    cases this
  · subst e
    have := List.contains_iff_mem.mpr hs
    rw [key.2.2] at this
    cases this

/-- Two places whose roots `rootsApart` separates, and which hold no referent
step, select places that do not overlap outside a frozen object's value, which
handles in both may name. -/
theorem ov_roots_apart (hent : passedRefsOutside st act = true) {p q : RPlace Ty}
    (h : rootsApartFor p q = true) : ClearO (concretize tc val st act p) (concretize tc val st act q) := by
  obtain ⟨hra, hdp, hdq⟩ := ov_rootsApartFor h
  intro x hx y hy
  refine ov_clear_of fun nfx nfy => ov_outside ?_
  rw [ov_conc_fold] at hx hy
  obtain ⟨x₀, hx₀, hcx⟩ := ov_fold_covers_nd p.steps hdp _ x hx (.inl nfx)
  obtain ⟨y₀, hy₀, hcy⟩ := ov_fold_covers_nd q.steps hdq _ y hy (.inl nfy)
  have hne := ov_rootOK_apart hra (ov_root_ok hent p.root x₀ hx₀) (ov_root_ok hent q.root y₀ hy₀)
  apply ov_overlaps_of_root
  rw [(ov_covers_iff.mp hcx).1, (ov_covers_iff.mp hcy).1]
  exact hne

/-! ### What a run gives -/

theorem ov_premises {C P : Type} [Code C P] {R : SeqRun C P Ty} {m : Machine P} {sr : Strand P}
    {f : Frame P} {fn j : Nat} (hr : R.runs m sr f fn j) :
    LawfulCells R.tc ∧ ∀ x, R.pr fn j x = true → x.answerHolds R.tc (R.val m f) m.store f.act = true := by
  obtain ⟨⟨hreal, hprov, _⟩, ⟨s, hrun⟩, hnode⟩ := hr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcells⟩ := hreal
  exact ⟨hcells, fun x hx => hprov m (Or.inr ⟨trivial, rfl⟩) s sr f fn j hrun hnode _ (KeyVals.refl _) x hx⟩

/-- The path judgment at a single frame [OWN-7]. The only facts it needs
from the execution are the cell laws, the answers at this node and the
shape of the frame's references and the places the two paths traverse. -/
theorem ov_disjoint (hcells : LawfulCells tc)
    (hf : ∀ x, pr x = true → x.answerHolds tc val st act = true)
    (hheld : heldWellFormed st act = true) (p q : RPlace Ty)
    (hj : judge tc pr p q = .disjoint)
    (hbp : boundsHold tc val st act p = true) (hbq : boundsHold tc val st act q = true)
    (hsp : shapedAlong tc val st act p = true) (hsq : shapedAlong tc val st act q = true) :
    ∀ a ∈ selPlaces tc val st act p, ∀ b ∈ selPlaces tc val st act q, a.clashes b = false := by
  intro a ha b hb
  simp only [heldWellFormed, Bool.and_eq_true] at hheld
  obtain ⟨hent, hwf⟩ := hheld
  unfold judge at hj
  split at hj
  · rename_i hroot
    have hr' : p.root = q.root := beq_iff_eq.mp hroot
    have hap := ov_walk hcells hf hwf p.root p.steps q.steps [] [] true hj rfl
      (ov_root_sibs hwf p.root).1 (fun _ => (ov_root_sibs hwf p.root).2)
      (ov_okAlong_of hbp hsp p.root rfl) (ov_okAlong_of hbq hsq p.root hr')
    have e₁ : (⟨p.root, [] ++ p.steps⟩ : RPlace Ty) = p := rfl
    have e₂ : (⟨p.root, [] ++ q.steps⟩ : RPlace Ty) = q := by rw [hr'] <;> rfl
    rw [e₁, e₂] at hap
    simp only [ov_selPlaces] at ha hb
    exact hap a (ov_places_reach ha) b (ov_places_reach hb)
  · split at hj
    · rename_i hra
      simp only [ov_selPlaces] at ha hb
      exact ov_roots_apart hent hra a (ov_places_reach ha) b (ov_places_reach hb)
    · split at hj
      · rename_i hap
        have h := Query.apart_of_bounded (hf _ hap) (Bool.and_eq_true_iff.mpr ⟨hbp, hsp⟩)
          (Bool.and_eq_true_iff.mpr ⟨hbq, hsq⟩)
        simp only [Query.holds, Bool.and_eq_true, List.all_eq_true] at h
        have reached {o : Option Sel} {x : Place} (hx : x ∈ ovPlaces o) : x ∈ (o.map Sel.reach).getD [] := by
          cases o with
          | none => cases hx
          | some s => exact Sel.places_reach hx
        simp only [ov_selPlaces] at ha hb
        have h₂ := h.1.1 a (reached ha) b (reached hb)
        simpa using h₂
      · cases hj

end

/-- OWN-7, line 1. -/
theorem SeqRun.overlapSound : SeqRun.OverlapSound := by
  intro C P Ty _ _ R m sr f fn j hr hheld
  obtain ⟨hcells, hf⟩ := ov_premises hr
  exact ov_disjoint hcells hf hheld

/-- OWN-7, lines 4 and 11. -/
theorem SeqRun.sameOrDisjointSound : SeqRun.SameOrDisjointSound := by
  intro C P Ty _ _ R m sr f fn j _ hheld p q
  simp only [heldWellFormed, Bool.and_eq_true] at hheld
  obtain ⟨_, hwf⟩ := hheld
  have key : p.root = q.root → sameOrIndexSteps p.steps q.steps = true →
      ∀ a ∈ R.places m f p, ∀ b ∈ R.places m f q, a = b ∨ a.overlaps b = false := by
    intro hr hs a ha b hb
    have hw := ov_walk_equal (tc := R.tc) (val := R.val m f) (act := f.act) hwf p.root
      p.steps q.steps [] [] hs (.inl ⟨rfl, (ov_root_sibs hwf p.root).1⟩)
    have e₁ : (⟨p.root, [] ++ p.steps⟩ : RPlace Ty) = p := rfl
    have e₂ : (⟨p.root, [] ++ q.steps⟩ : RPlace Ty) = q := by rw [hr] <;> rfl
    rw [e₁, e₂] at hw
    simp only [SeqRun.places, ov_selPlaces] at ha hb
    exact hw a ha b hb
  refine ⟨?_, ?_, ?_⟩
  · intro hj
    rw [ov_judge_same hj]
  · intro hj
    unfold judge at hj
    split at hj
    · rename_i hroot
      exact key (beq_iff_eq.mp hroot) (ov_transparent_steps _ _ _ _ (.inr hj))
    · split at hj
      · cases hj
      · split at hj <;> cases hj
  · intro he
    simp only [equalOrDisjoint, Bool.and_eq_true] at he
    exact key (beq_iff_eq.mp he.1) he.2

end Kernel

namespace Kernel

namespace EventCut

section Geometry

/-- The elements a stored range selects are slots of its base. -/
theorem held_sibs {s : Store} (ranges : rangesWellFormed s = true) {r : Root} {held : Held} {z : Sel}
    (stored : s.root? r = some held) (sel : held.sel? = some z) : SibsO (some z) := by
  cases held with
  | owned v => cases sel
  | ref q ks => cases sel; trivial
  | range b es ks => cases sel; exact (ov_root_range ranges stored).1

end Geometry

end EventCut

end Kernel

namespace Kernel

namespace MemberRowRun

/-- An access is defined alike in two stores that agree at its place. -/
theorem definedSame {a b : Store} {x : Access} {hs : List ObjId} (h : PlaceAgrees a b x.place) :
    x.defined a hs = x.defined b hs := by
  unfold Access.defined Store.holds
  rw [h.1, h.2 x.place (ov_covers_refl _)]

end MemberRowRun

end Kernel
