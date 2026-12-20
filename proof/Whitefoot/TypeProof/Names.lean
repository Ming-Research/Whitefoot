import Whitefoot.TypeProof.ModuleReports
import Whitefoot.Chapter6Statements

/-! # TYPE-6 lookup

A successful lookup of a single name returns its one candidate, and the
verdict of a lookup reads neither the use's role nor its site.
-/

namespace Kernel

theorem lookupUnique : LookupUnique := by
  intro sc u x ne single h
  unfold lookup at h
  split at h
  next path => simp [path] at single
  next name path =>
    dsimp only at h
    split at h
    next label => exact (ne (eq_of_beq label)).elim
    · try dsimp only at h
      split at h
      next y eq => cases h; exact eq
      · try dsimp only at h
        split at h <;> contradiction

theorem lookupByRoleOnly : LookupByRoleOnly := by
  intro sc u v path dom admits point
  simp only [lookup, qualifiedMiss, NameScope.candidates, path, dom, admits, point]

end Kernel
