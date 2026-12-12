import Whitefoot.OwnProofs.Handles

/-!
# Part L4, block H, part 4 (#1039) — handles at termination

`Realized.TerminalHandles` takes the row conclusions and the count along
the execution. To apply the trace balance, the terminal argument must
cover both live objects and objects whose state has been consumed.
-/

namespace Kernel

/-- Once the outstanding count vanishes, every issued handle has ended. -/
theorem ReleaseTrace.ended_eq {P : Type} {m : Machine P} (h : ReleaseTrace m) (o : ObjId)
    (hz : m.outstanding o = 0) : handlesEnded m.trace o = handlesGiven m.trace o := by
  simpa only [hz, Nat.add_zero] using h.2.1 o

end Kernel
