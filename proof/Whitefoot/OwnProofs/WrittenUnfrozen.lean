import Whitefoot.OwnProofs.StackCalls
import Whitefoot.OwnProofs.WriteSource

/-!
# What a row writes through its references is of no frozen value

A `writes` entry of a row selects no place of a frozen value: each frame that
waits below covers it by a write of its own, and the root frame writes nothing
(`writesNotFrozen`) [SHARE-1, EFF-5].
-/

namespace Kernel

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

theorem RowContext.entry_unfrozen (d : RowContext C P Ty) {e : RowEntry} (mem : e ∈ d.b.row)
    (writes : e.cat = .writes) {z : Place}
    (selected : z ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param)))) :
    z.root.isFrozen = false := by
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  have below := d.reached.stack d.running.2.1 d.running.2.2.1
  rw [stack] at below
  have all := d.history.agree.2 d.running.2.1 d.strand d.st d.running.2.2.1
  rw [d.running.2.2.2.1, stack] at all
  exact writesNotFrozen d.reached callers [] d.f _ all.2 below d.fn d.j d.b d.point d.body z
    (WriteSource.entry_place mem writes selected)

end Kernel
