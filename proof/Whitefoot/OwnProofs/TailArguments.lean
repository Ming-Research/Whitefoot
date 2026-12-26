import Whitefoot.OwnProofs.CallWaits
import Whitefoot.OwnProofs.StateLanding

/-!
# What a self-tail transfer passes

A self-tail transfer binds the arguments of its node's call in the activation
that replaces the running one [FN-10]. Each reference argument selects only
through reference parameters (`tailArgsFromParams`), so what it selects, and
the key sets it depends on, lie outside the activation. The accesses from the
call on move bindings of the activation alone, so both are at the end of the
row what they were at the call.
-/

namespace Kernel

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Each value a self-tail transfer passes has its key sets live after the
row, where each valid reference's were at every boundary of it. -/
theorem RowDone.tailKeys (d : RowDone C P Ty) {entry : P} {bindings : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (ctl : d.ctl = .tail entry bindings rel)
    (backed : ∀ pre before prior, pre <+: d.node.evs → d.boundary pre before prior →
      ∀ g ∈ (d.captures pre).input.holders, g.invalid = none →
        ∃ w, RowSelected d.toRowRun g before prior w ∧ selectorRootsLive before w.held = true) :
    ∀ n v, (n, v) ∈ bindings → selectorRootsLive d.store v = true := by
  sorry

/-- Each range a self-tail transfer passes keeps its base and its elements. -/
theorem RowDone.tailRanges (d : RowDone C P Ty) {entry : P} {bindings : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (ctl : d.ctl = .tail entry bindings rel) :
    ∀ z ∈ bindings, ∀ r : Root, rangeHeldOk (r, z.2) = true := by
  sorry

end Kernel
