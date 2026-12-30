import Lean
import Whitefoot.ReadProgram.ParallelLaws

-- Witness the two "proved and open" cases of Theorems.lean.
open Lean
run_cmd do
  let env ← getEnv
  for (name, proofName) in [(``Kernel.ChapterMeasureInside, ``Kernel.measureInside),
                            (``Kernel.ChapterProjectionRowSlots, ``Kernel.projectionSlots)] do
    let some (.defnInfo d) := env.find? name | throwError "missing statement"
    let some (.thmInfo th) := env.find? proofName | throwError "missing proof"
    let .const statement [] := th.type | throwError "different proof type"
    unless d.type.isProp && !name.isInternal && statement == name do
      throwError "not an exact proof of the closed statement"
#guard (include_str "../Whitefoot/open/ChapterMeasureInside") == "ChapterMeasureInside\n"
#guard (include_str "../Whitefoot/open/ChapterProjectionRowSlots") == "ChapterProjectionRowSlots\n"
