import Lean
import Fixtures.Review2391Copy
import Fixtures.Review2391Return
import Fixtures.Review2391Launch
import Fixtures.CellDomains
import Fixtures.CellWriteValues
import Fixtures.CopyStepValues
import Fixtures.JoinCopies
import Whitefoot.CellStatements
import Whitefoot.ConcurrencyProof.CellDelivery
import Whitefoot.ConcurrencyProof.CellPrefixValues
import Whitefoot.ConcurrencyProof.CellReturnValues
import Whitefoot.ConcurrencyProof.CellTargetAccess
import Whitefoot.ConcurrencyProof.CellTransfer
import Whitefoot.ConcurrencyProof.CellWriteValues
import Whitefoot.ConcurrencyProof.CellWriteback
import Whitefoot.ConcurrencyProof.SourceCopyValues
import Whitefoot.ConcurrencyProof.SourceTargetRights
import Whitefoot.SourceCellHandles
open Lean Elab Command

/-- Fails unless every declaration of every module under `Whitefoot`
and `Fixtures` depends on no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`, and each root contributes at least one
declaration. -/
elab "#check_cell_dependencies" : command => do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [`Whitefoot, `Fixtures] do
    let mut checked : Nat := 0
    for i in [0:env.header.moduleNames.size] do
      if root.isPrefixOf env.header.moduleNames[i]! then
        for name in env.header.moduleData[i]!.constNames do
          let axioms ← liftCoreM <| collectAxioms name
          let extra := axioms.toList.filter (fun a => !standard.contains a)
          unless extra.isEmpty do
            logError m!"{name} depends on {extra}"
          checked := checked + 1
    if checked == 0 then
      logError m!"found no declaration under {root} to check"
    else
      logInfo m!"{checked} declarations of {root} depend on no axiom beyond the standard three"

#check_cell_dependencies
