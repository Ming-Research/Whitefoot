import Whitefoot.OwnProofs.Handles

/-!
# Part L4, block H, part 3 (#1038) — handles at each machine

`Realized.CountHandles` gives the count in the form `StepsFaithful.counted`
uses. Agreement at a passed machine uses only reachability, so the count
can be used to prove race freedom.
-/

namespace Kernel

/-- A pointwise proof at reached machines supplies the count throughout
the execution. Only reachability changes when taking a prefix. -/
theorem counted_of_reached {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    (h : ∀ m, R.Reached m → HandlesCountedIn m) {m : Machine P} (hr : R.Reached m) :
    ∀ m₀, PassesThrough R.code R.env m m₀ → HandlesCountedIn m₀ :=
  fun m₀ hp => h m₀ ⟨hr.1, hr.2.1, hp.1, hr.2.2.2⟩

end Kernel
