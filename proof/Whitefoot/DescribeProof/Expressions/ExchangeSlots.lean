module

public import Whitefoot.DescribeProof.Expressions.ReadsFound
public import Whitefoot.DescribeProof.HeldReferences.Alive
public import Whitefoot.OwnProofs.Overlap

/-!
# Physical slots of the second exchange operand [OP-11]

A slice retains the paths of the original slots. Their last components
can change from slot to slot, but every strict ancestor is shared.
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof HeldReferences

/-- The physical prefix is independent of the ordinal in a projection. -/
def ExchangeSlots (base : Place) (es : List Place) : Prop :=
  ∃ stem : Path, ∀ e ∈ es, ∃ k, e = base.below (stem ++ [k])

theorem ExchangeSlots.subset {base : Place} {es xs : List Place}
    (slots : ExchangeSlots base es) (sub : ∀ x ∈ xs, x ∈ es) : ExchangeSlots base xs := by
  obtain ⟨stem, each⟩ := slots
  exact ⟨stem, fun x hx => each x (sub x hx)⟩

theorem ExchangeSlots.stored {s : Store} {r : Root} {b : RunBase} {es ks : List Place}
    (wf : rangesWellFormed s = true) (got : s.root? r = some (.range b es ks)) :
    ExchangeSlots b.toPlace es :=
  ⟨[Layout.slots], (ov_root_range wf got).1⟩

theorem ExchangeSlots.formed {σ : StateSetting} {base ref : Option σ.Ty}
    {b : RunBase} {es ks : List Place}
    (slots : TakesSlots σ base ref (some (.range b es ks))) : ExchangeSlots b.toPlace es := by
  obtain ⟨ty, _, _, _, _, _, _, _, eq, each⟩ := slots
  cases eq
  exact ⟨σ.toRelSetting.slotsPath ty, each⟩

/-- A write allowed beside the selected place cannot be strictly above
any sibling slot, even one outside the selected subpath. -/
theorem ExchangeSlots.spares {base p q e : Place} {es : List Place}
    (slots : ExchangeSlots base es) (mem : e ∈ es) (above : e.covers q = true)
    (safe : p.covers q = true → p = q) (x : Place) (hx : x ∈ es)
    (over : p.covers x = true) : p = x := by
  obtain ⟨stem, each⟩ := slots
  obtain ⟨i, he⟩ := each e mem
  obtain ⟨j, hxs⟩ := each x hx
  subst e x
  obtain ⟨root, pre⟩ := covers_iff.1 over
  change base.root = p.root at root
  change p.path <+: base.path ++ (stem ++ [j]) at pre
  rw [← List.append_assoc] at pre
  by_cases short : p.path.length ≤ (base.path ++ stem).length
  · have common := List.prefix_of_prefix_length_le pre (List.prefix_append _ [j]) short
    have hit : p.covers (base.below (stem ++ [i])) = true := by
      apply covers_iff.2
      refine ⟨root, ?_⟩
      simpa only [Place.below, List.append_assoc] using common.trans (List.prefix_append _ [i])
    have eq := spared_above safe above hit
    have len := congrArg (fun a : Place => a.path.length) eq
    simp only [Place.below, List.length_append, List.length_singleton] at short len
    omega
  · apply covers_antisymm over
    have len := pre.length_le
    have same := pre.eq_of_length (Nat.le_antisymm len (by
      simp only [List.length_append, List.length_singleton] at short ⊢
      omega))
    apply covers_iff.2
    refine ⟨root.symm, ?_⟩
    rw [same]
    simp only [Place.below, List.append_assoc, List.prefix_refl]

theorem ExchangeSlots.selected {σ : StateSetting} {s : Store} {idx : String → Option Int}
    {ty : σ.Ty} {b : RunBase} {es ks : List Place} {path : SPath} {p q : Place}
    (slots : ExchangeSlots b.toPlace es)
    (sel : selectedPlace σ s idx ty (.range b es ks) path = some q)
    (safe : p.covers q = true → p = q) :
    ∀ x ∈ es, p.covers x = true → p = x := by
  obtain ⟨e, shape, above⟩ := FormsProof.selected_below sel
  rcases shape with ⟨_, eq⟩ | ⟨_, _, _, eq, mem⟩
  · cases eq
  · cases eq
    exact slots.spares mem above safe

end Kernel.DescribeProof
