module

public import Whitefoot.StateProof.CallWrites

/-! # Unchanged parts in a call's region fold (#2263)

The returned input can differ from the old version outside the writes.
Only compare the two at an outermost written path. If they agree there,
every descendant supplied by that write agrees as well.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites

variable {Q : Path → Prop} {w p m : Owned}

/-- A write that replaces a part by itself does not change any descendant.
The outermost write controls the comparison even when entries overlap. -/
private theorem unchanged_below (mix : Mixed Q w p m) (due : ∀ q, Q q → Due Q w p q)
    {x q : Path} (written : Q q) (above : q <+: x)
    (same : ∀ y, Q y → y <+: x → (∀ z, Q z → z <+: y → z = y) → w.at? y = p.at? y) :
    m.at? x = w.at? x := by
  obtain ⟨y, hy, pre, first⟩ := outermost (Q := Q) q.length q (Nat.le_refl _) written
  have prefixOfX := pre.trans above
  rw [mix.under y x hy (due y hy first) prefixOfX]
  have eq := same y hy prefixOfX first
  obtain ⟨tail, rfl⟩ := prefixOfX
  rw [rel_at?_append, rel_at?_append, eq]

/-- Paths needed only for rebuilding a version. -/
def DifferingWrite (Q : Path → Prop) (w p : Owned) (q : Path) : Prop :=
  Q q ∧ (∀ z, Q z → z <+: q → z = q) ∧ w.at? q ≠ p.at? q

/-- The same value is a mixture over just the outermost writes whose
parts differ. The original fold and the set of declared writes are intact. -/
theorem mixed_differences (mix : Mixed Q w p m) (due : ∀ q, Q q → Due Q w p q) :
    Mixed (DifferingWrite Q w p) w p m := by
  refine ⟨fun q x h => mix.under q x h.1, ?_, ?_⟩
  · intro x off
    by_cases seen : ∃ q, Q q ∧ q <+: x
    · obtain ⟨q, written, above⟩ := seen
      have eq := unchanged_below mix due written above fun y hy pre first =>
        Classical.byContradiction fun ne => off y ⟨hy, first, ne⟩ pre
      rw [writeShapeAt_some, writeShapeAt_some, eq]
    exact mix.parents x fun q h pre => seen ⟨q, h, pre⟩
  · intro x off
    refine write_content_ext fun r => ?_
    rw [← rel_at?_append, ← rel_at?_append]
    by_cases seen : ∃ q, Q q ∧ q <+: x ++ r
    · obtain ⟨q, written, above⟩ := seen
      refine Or.inl (unchanged_below mix due written above ?_)
      intro y hy pre first
      apply Classical.byContradiction
      intro ne
      have sep := off y ⟨hy, first, ne⟩
      exact (List.prefix_or_prefix_of_prefix pre (show x <+: x ++ r from ⟨r, rfl⟩)).elim sep.1 sep.2
    have noneAbove : ∀ q, Q q → ¬ q <+: x ++ r := fun q h pre => seen ⟨q, h, pre⟩
    by_cases below : ∃ q, Q q ∧ x ++ r <+: q
    · obtain ⟨q, written, pre⟩ := below
      have hs : ∀ v : Owned, writeShapeAt (v.at? x) r = writeShapeAt (some v) (x ++ r) := by
        intro v
        rw [writeShapeAt_some, rel_at?_append]
        rfl
      right
      rw [hs, hs, mix.parents _ noneAbove]
      exact ⟨rfl, (shape_over due written pre noneAbove).2⟩
    exact Or.inl (mix.beside _ fun q h => ⟨noneAbove q h, fun pre => below ⟨q, h, pre⟩⟩)

/-- The shape comparison for an outermost write comes from the actual
selected row and the same supplied root, before taking any table result. -/
theorem takes_returned_path {σ : StateSetting} {st : State σ} {info : CallInfo σ}
    {v : SValuation} {a b : ArrivalAt σ} {r : String} {h : Held} {q : Path}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (laws : StateLaws σ) (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (ret : CallReturned σ st info v a b params result) (capt : Captured st v a b r h)
    (old : (st.rootVer r).bind (contentValue (evalAll σ v st)) = some w)
    (actual : captureContents b.store h = some p) (path : PathAt st info v a.store r q)
    (first : ∀ y, PathAt st info v a.store r y → y <+: q → y = q) : CallWrites.Takes w p q := by
  obtain ⟨e, mem, t, ps, one, places, rfl, z, hz, eq⟩ := path
  obtain ⟨x, found, due⟩ := takes_written laws cover (call_rooted formed)
    (returned_of (u := v) rfl rfl rfl ret) mem one places old (capt.after.trans actual) hz
  cases Option.some.inj (found.symm.trans eq)
  exact due first

end Kernel.ReferentVersions
