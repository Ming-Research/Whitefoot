module

public import Whitefoot.OwnProofs.RowShares

/-!
# The holders after a row

The types of the holders that survive a completed row, at the store it returns.
-/

@[expose] public section

namespace Kernel

variable {C P Ty : Type}

section

variable [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {st : Strand P} {f : Frame P} {store : Store}
  {evs : List RowEvent}

/-- The last boundary is the store returned by the row, including
the records of the final access. Its surviving holders therefore have
the physical types of their declarations in that store, or select in a frozen
value. -/
theorem RowDone.qualifiedAfter (d : RowDone C P Ty) :
    ∀ y ∈ d.output.holders, y.invalid = none →
      ∀ v, d.store.root? (.binding d.f.act y.name) = some v → v.intoFrozen = true ∨
        v.qualified d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b y = true := by
  obtain ⟨G, shared⟩ := d.shares
  have witnesses := RowShares.rowBoundaryWitnesses C P Ty d G shared
  have cut := d.finalBoundary
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have atJ := pass.atNode (List.getElem?_eq_some_iff.mp d.atNode).1
  have eq := Option.some.inj (Option.some.inj
    (atJ.before.symm.trans (Realized.ins_of_stateAt d.body d.state)))
  have out := Option.some.inj (d.out.symm.trans (SeqRun.outAt_of (R := d.R) d.body atJ.after))
  have final : d.output = (d.captures d.node.evs).input := by
    rw [out, (d.toRowRun.capturePositions d.node.evs).2.2.1]
    simp only [Joins.output, eq, d.atNode, Option.getD_some, Joins.passEvents_fst, RowRun.context]
  intro y hy hv v hv'
  rw [final] at hy
  rcases witnesses _ _ _ cut y hy hv with ⟨w, root, into, _⟩ | ⟨w, hw⟩
  · rw [Option.some.inj (hv'.symm.trans root)]
    exact .inl into
  have same := Option.some.inj (hv'.symm.trans hw.1.1)
  rw [same]
  exact .inr hw.1.2.2.2.2.1

end

end Kernel
