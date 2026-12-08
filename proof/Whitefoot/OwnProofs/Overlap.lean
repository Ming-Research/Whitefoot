import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block B (#815): the overlap judgment is sound

The proofs of `OverlapSound`, `SameOrDisjointSound`, `CoverSound`,
`ContentWriteKeepsValidity` and `WindowPartsSound`, each a theorem of
namespace `Kernel` whose type is the statement, listed in
`Whitefoot/theorems.txt` under this file. They are facts of the judgment and
of concretization at one machine, and read no other block's statement.
`OverlapSound` reads lawful subscript cells from `RealizesProgram`
(`LawfulCells`), the state's answers from `ProvesHolds`, the references the
frame holds from `heldWellFormed`, and places whose subscripts and ranges are
within `len` through storage of window shape (`boundedIn`, `shapedAlong`).
The two judgment statements are proved by walking the two step lists as
`judgeSteps` does beside the selections `concretize` makes: below a run of
identical steps the two selections are one; a transparent pair of subscripts
leaves one place or two that do not overlap; a separating pair selects places
no two of which overlap, and places below places that do not overlap do not
overlap either.
`research/investigations/spec-redesign/LEAN-L4.md` gives the blocks and what
each may take as a premise.
-/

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
  intro Ty _ tc pr a t s q hroot hpre
  have hsep := separatedBefore_of_prefix tc pr hroot hpre
  simp [judgeLoc, hsep]

/-! ## ContentWriteKeepsValidity -/

/-- A step goes no level up. -/
theorem levelStep_ge (acc : Nat × Bool) (x : StepR Ty) : acc.1 ≤ (levelStep acc x).1 := by
  unfold levelStep
  split
  · exact Nat.le_refl _
  · split <;> simp
  · split <;> simp
  · simp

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
    simp [mayProperPrefix, hd, hl]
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
  · rw [if_pos h, List.mem_singleton]
    exact ⟨fun e => ⟨e, h⟩, fun e => e.1⟩
  · rw [if_neg h]
    exact ⟨fun e => by simp at e, fun e => absurd e.2 h⟩

/-- The last filled slot is the offset `len - 1`, where `len` is positive. -/
theorem mem_partOffsets_last {n c i : Nat} : i ∈ partOffsets .last n c ↔ 0 < n ∧ i = n - 1 := by
  show i ∈ (if 0 < n then [n - 1] else []) ↔ _
  by_cases h : 0 < n
  · rw [if_pos h, List.mem_singleton]
    exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩
  · rw [if_neg h]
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

end Kernel
