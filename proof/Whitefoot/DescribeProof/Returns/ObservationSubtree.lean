module

public import Whitefoot.OwnProofs.WaitingKept
public import Whitefoot.StateProof.CallSpared
public import Whitefoot.DescribeProof.Returns.ObservationCalls
public import Whitefoot.StateProof.Header.Observed

/-!
# Reconstructing an unchanged subtree at an earlier return

The machine supplies the value at listed writes. The frame supplies
values away from them, including vacant children. At a strict parent
the shape and all children determine both aggregates and sparse maps.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.PlacesAgree

variable {s t : Store} {z : Place} {W : Place → Prop}

private theorem parent_equal (same : SameParent s t z)
    (children : ∀ i, ownedAt s (z.below [i]) = ownedAt t (z.below [i])) :
    ownedAt s z = ownedAt t z := by
  have parts : ∃ a b, ownedAt s z = some a ∧ ownedAt t z = some b ∧ SameParts a b ∧ a.heap? = b.heap? := by
    rcases same with ⟨hp, tag, ps, qs, left, right, len⟩ | ⟨m, n, left, right, rule⟩
    · exact ⟨_, _, left, right, .agg hp hp tag ps qs len, rfl⟩
    · exact ⟨_, _, left, right, .keyed m n rule.symm, rfl⟩
  obtain ⟨a, b, left, right, alike, heap⟩ := parts
  rw [left, right]
  exact congrArg some (alike.ext heap fun i => by rw [← owned_below left, ← owned_below right, children])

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
  have value : ownedAt b.store y = ownedAt atEnd.store y := by unfold ownedAt; rw [eq]
  rw [value]
  obtain ⟨tail, rfl⟩ := covers_split below
  rw [ownedAt_suffix, ownedAt_suffix, kept]

section Edits

open StoreEdits

variable {T : Type} {tc : TypeCells T} {rt : Root → Option T} {c p : Place} {b u : T} {j : Nat}

/-- Ordinary typed destinations can only descend into the slots. -/
theorem typed_spares_support (addr : RowEdit.addressTy tc s rt c = some b) (elem : tc.elem b = some u)
    (slot : j ≠ Layout.slots) (off : p.covers c = false)
    {v : T} (dest : RowEdit.addressTy tc s rt p = some v) : p.overlaps (c.below [j]) = false := by
  rcases TypedPath.under_window addr dest elem off with apart | ⟨i, tail, rfl⟩
  · exact ov_apart_of_covers apart (ov_covers_refl p) (ov_covers_below c _)
  exact Bool.eq_false_iff.mpr fun hit => slot (UnderRow.heads_meet hit).symm

private theorem support_step [DecidableEq T] {k : Limits} (step : Step k tc rt s p t)
    (kept : k.kept (c.below [j])) (addr : RowEdit.addressTy tc s rt c = some b)
    (elem : tc.elem b = some u) (slot : j ≠ Layout.slots) :
    p.overlaps (c.below [j]) = false := by
  have off := not_covers (step.protect _ kept) (ov_covers_below c [j]) below_lt
  rcases step.form with root | ⟨_, typed⟩ | ⟨base, ty, eq, storage, protectedBase⟩
  · apply ov_overlaps_false
    intro same
    have cover : p.covers c = true := ov_covers_iff.mpr ⟨same.symm, by rw [root]; exact List.nil_prefix⟩
    rw [off] at cover
    cases cover
  · exact typed_spares_support addr elem slot off typed
  · obtain ⟨atBase, _, _, has⟩ := RowEdit.storage_facts storage
    rw [eq]
    refine Bool.eq_false_iff.mpr fun hit => ?_
    have same := (UnderRow.words_meet addr elem atBase has slot (by decide) hit).1
    have outside := not_covers (protectedBase _ kept) (ov_covers_below c [j]) below_lt
    rw [same, ov_covers_refl] at outside
    cases outside

/-- Compare the two addresses in the same intermediate store of the
chain. A length edit protects the base of the kept word, so even the
length itself is preserved when the window is protected. -/
theorem support_chain [DecidableEq T] {k : Limits} (chain : Chain k tc rt s t)
    (kept : k.kept (c.below [j])) (addr : RowEdit.addressTy tc s rt c = some b)
    (elem : tc.elem b = some u) (slot : j ≠ Layout.slots) :
    RowEdit.addressTy tc t rt c = some b ∧ ownedAt t (c.below [j]) = ownedAt s (c.below [j]) := by
  induction chain with
  | refl => exact ⟨addr, rfl⟩
  | @step mid last dest _ step ih =>
    have miss := support_step step kept ih.1 elem slot
    refine ⟨(step.part kept).trans ih.1, Eq.trans ?_ ih.2⟩
    rcases step.edit with rfl | ⟨value, put⟩
    · rfl
    · unfold ownedAt
      rw [FrameStep.get?_put_apart put miss]

/-- The row need only spare the window itself. Its entries can name
the descriptor or its descendants without authorizing a machine edit there. -/
theorem support_row {C P : Type} [Code C P] [DecidableEq T] (d : RowDone C P T)
    (outside : RowEdits.Outside d c.root)
    (off : ∀ y, RowEdits.Entry d y → (∀ n, y.root ≠ .constant n) → y.covers c = false)
    (addr : RowEdit.addressTy d.R.tc d.m.store (RowKept.startTy d.toRowContext.toInput) c = some b)
    (elem : d.R.tc.elem b = some u) (slot : j ≠ Layout.slots) :
    RowEdit.addressTy d.R.tc d.store (RowKept.startTy d.toRowContext.toInput) c = some b ∧
      ownedAt d.store (c.below [j]) = ownedAt d.m.store (c.below [j]) ∧
      ∀ x : RowAccess d.toRowRun, x.access.kind ≠ .read → x.access.place.overlaps (c.below [j]) = false := by
  have kept : (WaitingKept.limits d).kept (c.below [j]) := by
    refine ⟨outside, .inl ?_⟩
    intro y entry nc
    apply RowKept.protect
    intro hit
    rcases cover_one hit with above | rfl
    · rw [off y entry nc] at above
      cases above
    · exact Nat.le_refl _
  obtain ⟨next, same⟩ := support_chain (WaitingKept.chain d) kept addr elem slot
  refine ⟨next, same, ?_⟩
  intro x write
  obtain ⟨prior, edit⟩ := RowEdits.access_step (WaitingKept.respects d) x write
  exact support_step edit kept (support_chain prior kept addr elem slot).1 elem slot

end Edits

end Kernel.ReferentVersions
