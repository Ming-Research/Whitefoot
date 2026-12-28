import Whitefoot.CallProof.Covers

/-! # A call's covering positions under a loop's key-set valuation -/

namespace Kernel.CallProof

/-- Changing the opaque identities of a loop's key sets preserves the
positions of a cover resolved entirely with ordinary symbols. -/
theorem samePositionsOfKeys {T : Type} {val v : Valuation} {ts : List (StepR T)}
    (keys : KeyVals val v) (plain : (ts.flatMap StepR.syms).any Sym.keyed = false) :
    SamePositions v val ts ts := by
  refine List.map_congr_left fun s hs => List.map_congr_left fun i hi => keys i ?_
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp plain i (List.mem_flatMap.mpr ⟨s, hs, hi⟩))

end Kernel.CallProof
