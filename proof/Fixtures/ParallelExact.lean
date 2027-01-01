import Lean
import Whitefoot.ReadProgram.ParallelLaws

-- Recheck exact types after removal of the two markers.
open Lean
run_cmd do
  let env ← getEnv
  for (name, proofName) in [(``Kernel.ChapterMeasureInside, ``Kernel.chapterMeasureInside),
                            (``Kernel.ChapterProjectionRowSlots, ``Kernel.chapterProjectionRowSlots)] do
    let some (.defnInfo d) := env.find? name | throwError "missing statement"
    let some (.thmInfo th) := env.find? proofName | throwError "missing proof"
    let .const statement [] := th.type | throwError "different proof type"
    unless d.type.isProp && !name.isInternal && statement == name do
      throwError "not an exact proof of the closed statement"
run_cmd do
  for n in ["ChapterMeasureInside","ChapterProjectionRowSlots"] do
    if ← System.FilePath.pathExists ("Whitefoot/open/" ++ n) then
      throwError "obsolete marker remains"
