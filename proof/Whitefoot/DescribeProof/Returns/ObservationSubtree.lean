import Whitefoot.DescribeProof.Returns.ObservationCalls
import Whitefoot.StateProof.Header.Observed

/-!
# Reconstructing an unchanged subtree at an earlier return

The machine supplies the value at listed writes. The frame supplies
values away from them, including vacant children. At a strict parent
the shape and all children determine both aggregates and sparse maps.
-/

namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.PlacesAgree

variable {s t : Store} {z : Place} {W : Place → Prop}

private theorem parent_equal (same : SameParent s t z)
    (children : ∀ i, ownedAt s (z.below [i]) = ownedAt t (z.below [i])) :
    ownedAt s z = ownedAt t z := by
  have parts : ∃ a b, ownedAt s z = some a ∧ ownedAt t z = some b ∧ SameParts a b := by
    rcases same with ⟨hp, tag, ps, qs, left, right, len⟩ | ⟨m, n, left, right, _⟩
    · exact ⟨_, _, left, right, .agg hp tag ps qs len⟩
    · exact ⟨_, _, left, right, .keyed m n⟩
  obtain ⟨a, b, left, right, alike⟩ := parts
  rw [left, right]
  exact congrArg some (alike.ext fun i => by rw [← owned_below left, ← owned_below right, children])

private theorem subtree_equal (change : Changed W s t) (n : Nat)
    (bound : ∀ q, W q → q.path.length < z.path.length + n)
    (fixed : ∀ q, W q → z.covers q = true → ownedAt s q = ownedAt t q)
    (outside : ∀ q, W q → q.covers z = true → z.covers q = true) :
    ownedAt s z = ownedAt t z := by
  induction n generalizing z with
  | zero =>
    refine (change.value fun q listed => ?_).symm
    have lt := bound q listed
    have no : z.covers q ≠ true := fun h => by
      have le := (ov_covers_iff.mp h).2.length_le
      omega
    exact Bool.or_eq_false_iff.mpr ⟨Bool.eq_false_iff.mpr fun h => no (outside q listed h),
      Bool.eq_false_iff.mpr no⟩
  | succ n ih =>
    by_cases above : ∃ q, W q ∧ q.covers z = true
    · obtain ⟨q, listed, cover⟩ := above
      have below := outside q listed cover
      rw [covers_antisymm below cover]
      exact fixed q listed below
    have off : ∀ q, W q → q.covers z = false := fun q h =>
      Bool.eq_false_iff.mpr fun hit => above ⟨q, h, hit⟩
    by_cases under : ∃ q, W q ∧ z.covers q = true
    · obtain ⟨q, listed, cover⟩ := under
      refine parent_equal (change.above q listed z cover (fun eq => above ⟨q, listed, eq ▸ ov_covers_refl _⟩) off) ?_
      intro i
      refine ih (fun y hy => ?_) (fun y hy hit => fixed y hy (ov_covers_trans (ov_covers_below _ _) hit)) ?_
      · have lt := bound y hy
        simp only [Place.below, List.length_append, List.length_singleton]
        omega
      intro y hy hit
      obtain ⟨root, pre⟩ := ov_covers_iff.mp hit
      have back : z.path <+: y.path :=
        (List.prefix_or_prefix_of_prefix (ov_covers_iff.mp (ov_covers_below z [i])).2 pre).resolve_right
          (fun initial => Bool.false_ne_true ((off y hy).symm.trans (ov_covers_iff.mpr ⟨root, initial⟩)))
      have diff : z.path ≠ y.path := fun eq => Bool.false_ne_true
        ((off y hy).symm.trans (ov_covers_iff.mpr ⟨root, by rw [eq]; exact List.prefix_refl _⟩))
      have lt := Nat.lt_of_le_of_ne back.length_le (fun h => diff (back.eq_of_length h))
      have len := pre.length_le
      simp only [Place.below, List.length_append, List.length_singleton] at len
      have eq := pre.eq_of_length (by simp only [Place.below, List.length_append, List.length_singleton]; omega)
      exact ov_covers_iff.mpr ⟨root.symm, by rw [eq]; exact List.prefix_refl _⟩
    exact (change.value fun q h => Bool.or_eq_false_iff.mpr
      ⟨off q h, Bool.eq_false_iff.mpr fun hit => under ⟨q, h, hit⟩⟩).symm

private theorem depth_bound (xs : List (String × Place)) :
    ∃ n : Nat, ∀ x ∈ xs, x.2.path.length < n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨n, bound⟩ := ih
    refine ⟨n + x.2.path.length + 1, ?_⟩
    intro y h
    rcases List.mem_cons.mp h with rfl | mem
    · omega
    · have lt := bound y mem
      omega

theorem earlier_subtree {R : Reader} {src : SourceProgram} {from_ atEnd : Machine SourcePt}
    {p q : SPt} {a b : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    {v : SValuation}
    (leaves : R.CallLeaves src from_ atEnd p q a args b)
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post)
    (state : R.stateAt src p = some st) (given : args v)
    (cover : CoversUnder (R.setting src) (st.applyAll pre) a v)
    (change : Changed (StateProof.CallWrites.WrittenAt (st.applyAll pre) info v a.store) a.store b.store)
    (outside : ∀ y, StateProof.CallWrites.WrittenAt (st.applyAll pre) info v a.store y → y.covers z = true → z.covers y = true)
    (kept : ownedAt a.store z = ownedAt atEnd.store z) :
    ownedAt a.store z = ownedAt b.store z := by
  obtain ⟨n, bound⟩ := depth_bound (callPlaces (R.setting src) (st.applyAll pre) info v a.store)
  have listed : ∀ y, StateProof.CallWrites.WrittenAt (st.applyAll pre) info v a.store y →
      ∃ r, (r, y) ∈ callPlaces (R.setting src) (st.applyAll pre) info v a.store := by
    rintro y ⟨e, he, target, ps, one, places, mem⟩
    exact ⟨target.root, mem_callPlaces.mpr ⟨e, he, target, by rw [one]; exact List.mem_cons_self, rfl,
      by rw [places]; exact mem⟩⟩
  refine subtree_equal change n ?_ ?_ outside
  · intro y write
    obtain ⟨r, mem⟩ := listed y write
    exact Nat.lt_of_lt_of_le (bound (r, y) mem) (Nat.le_add_left _ _)
  intro y write below
  obtain ⟨r, mem⟩ := listed y write
  have eq : b.store.get? y = atEnd.store.get? y := leaves.2 pre info post st into state v given cover (r, y) mem
  rw [ownedAt_eq, ownedAt_eq, eq, ← ownedAt_eq, ← ownedAt_eq]
  obtain ⟨tail, rfl⟩ := covers_split below
  rw [ownedAt_suffix, ownedAt_suffix, kept]

end Kernel.ReferentVersions
