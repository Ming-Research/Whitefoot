import Whitefoot.ReadProgram.Parameters

/-! # Member ends in the program reader's witness

`ends_are_code_ends` speaks of the witness the reader's maps are installed
in. A witness that keeps other marks does not have the property. -/

namespace Kernel.ReadProgram

/-- A witness that keeps a mark of its own where the code has none does not
meet the premise at that point. -/
example {g : Given} {std : Modules.DirId} (p : SourceProgram) (w : Witness (reader g std)) (pt : SourcePt)
    (none : ((reader g std).code p).memberEnd pt = none) :
    let bad : Witness (reader g std) := { w with memberEnd := fun _ => some "other" }
    ¬ ((bad.realization p).memberEnd pt = some "other" → ((reader g std).code p).memberEnd pt = some "other") := by
  intro bad same
  have found := same rfl
  rw [none] at found
  cases found

end Kernel.ReadProgram
