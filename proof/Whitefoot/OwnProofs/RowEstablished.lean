import Whitefoot.OwnProofs.RowPrefixBindings
import Whitefoot.OwnProofs.RowPrefixReferences

/-!
# Part L4, block D, part 4a (#921): the facts a row's checks give

A step that realizes its node leaves values of their types' shapes against
the state the node's events leave (`fitsAfter`), and that state is the
analysis's after the node (`RowContext.output_after`, in
`RowSteps.lean`). The fit of the live
own-mode bindings, of the entry targets the row reaches and of the argument
temporaries after the row are its three parts. `RowHeldWellFormed` is
part 5c4c3's `RowPrefixReferences` at the row's end.
-/

namespace Kernel

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- After the row the frame's values are of their types' shapes against the
analysis's state after the node, but at the places its control writes later
(`fitsAfter`, `stepLeaves`). -/
theorem RowContext.fitsAfterRow (d : RowContext C P Ty) :
    fitsIn d.R.tc d.store d.b d.f.act d.ctl.pendingDest d.output = true := by
  rw [d.output_after]
  exact (stepLeaves_parts d.stepChecks.2).2.2.2.2.2.1

/-- The three parts of `fitsIn` after the row. -/
theorem RowContext.fitParts (d : RowContext C P Ty) :
    liveFit d.R.tc d.store d.b d.f.act d.ctl.pendingDest d.output = true ∧
      entryTargetsFit d.R.tc d.store d.b d.f.act d.ctl.pendingDest = true ∧
      temporariesFit d.R.tc d.store d.b d.f.act d.ctl.pendingDest = true := by
  have fit := d.fitsAfterRow
  simp only [fitsIn, Bool.and_eq_true] at fit
  exact ⟨fit.1.1, fit.1.2, fit.2⟩

end

theorem rowLiveFit : RowLiveFit := by
  intro C P Ty _ _ d
  exact d.fitParts.1

theorem rowEntryTargetsFit : RowEntryTargetsFit := by
  intro C P Ty _ _ d
  exact d.fitParts.2.1

theorem rowTemporariesFit : RowTemporariesFit := by
  intro C P Ty _ _ d
  exact d.fitParts.2.2

/-- `RowHeldWellFormed` is the last clause of `RowPrefixReferences`, whose
premise on the row's binding records part 5c4c2 gives (`rowPrefixBindings`). -/
theorem rowHeldWellFormed_of_prefixReferences (refs : RowPrefixReferences) :
    RowHeldWellFormed := by
  intro C P Ty _ _ d
  exact (refs C P Ty d (rowPrefixBindings C P Ty d).1).2.2

theorem rowHeldWellFormed : RowHeldWellFormed :=
  rowHeldWellFormed_of_prefixReferences rowPrefixReferences

end Kernel
