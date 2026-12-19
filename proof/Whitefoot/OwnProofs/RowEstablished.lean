import Whitefoot.OwnProofs.RowPrefixBindings
import Whitefoot.OwnProofs.RowPrefixReferences

/-!
# Part L4, block D, part 4a (#921): the facts a row's checks give

A step that realizes its node leaves values of their types' shapes against
the state the node's events leave (`fitsAfter`), and that state is the
analysis's after the node (`RowContext.output_after`). The fit of the live
own-mode bindings, of the entry targets the row reaches and of the argument
temporaries after the row are its three parts. `RowHeldWellFormed` is
part 5c4c3's `RowPrefixReferences` at the row's end, so it also takes that
proof's open `TailSelectorsOutside`.
-/

namespace Kernel

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The analysis's state after the row's node is what the node's events
leave of the state on entry to it. -/
theorem RowContext.output_after (d : RowContext C P Ty) :
    d.output = d.node.evs.foldl (fun s e => (evStep d.context s e).1) d.input := by
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have hj := (List.getElem?_eq_some_iff.mp d.atNode).1
  have eqi := Option.some.inj (Option.some.inj
    ((pass.atNode hj).before.symm.trans (Realized.ins_of_stateAt d.body d.state)))
  have eqo := Option.some.inj (d.out.symm.trans (Realized.outAt_of (R := d.R) d.body (pass.atNode hj).after))
  have eq : d.output = (passEvents (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) d.input d.node.evs).1 := by
    simpa only [Joins.output, eqi, d.atNode, Option.getD_some] using eqo
  exact eq.trans (Joins.passEvents_fst _ _ _)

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

/-- `RowHeldWellFormed` given that a self-tail temporary's key sets lie
outside its activation, the premise `rowPrefixReferences_of` takes. -/
theorem rowHeldWellFormed_of (tails : TailSelectorsOutside) : RowHeldWellFormed :=
  rowHeldWellFormed_of_prefixReferences (rowPrefixReferences_of tails)

end Kernel
