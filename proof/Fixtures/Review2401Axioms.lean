import Fixtures.Review2401
import Fixtures.Review2401Reading
import Fixtures.Review2401Client
import Whitefoot.SafetyProof.HostFinish
import Lean
import Fixtures.FirstHostOperands
import Fixtures.FirstLaunch
import Fixtures.FirstWrite
import Fixtures.HostArray
import Fixtures.HostCallViews
import Fixtures.HostComparison
import Fixtures.HostDestinations
import Fixtures.HostEntry
import Fixtures.HostReading
import Fixtures.MemberFirst
import Whitefoot.DescribeProof.PassedEntry
import Whitefoot.DescribeProof.RowCalls
import Whitefoot.SafetyProof.FirstControl
import Whitefoot.SafetyProof.FirstCopies
import Whitefoot.SafetyProof.FirstDestination
import Whitefoot.SafetyProof.FirstHost
import Whitefoot.SafetyProof.FirstLaunch
import Whitefoot.SafetyProof.FirstReturn
import Whitefoot.SafetyProof.FirstScope
import Whitefoot.SafetyProof.FirstShare
import Whitefoot.SafetyProof.HostBindings
import Whitefoot.SafetyProof.HostComparison
import Whitefoot.SafetyProof.HostCut
import Whitefoot.SafetyProof.HostDestinations
import Whitefoot.SafetyProof.HostEntry
import Whitefoot.SafetyProof.HostInstance
import Whitefoot.SafetyProof.HostRelocation
import Whitefoot.SafetyProof.HostSource
import Whitefoot.SafetyProof.HostTable
import Whitefoot.SafetyProof.LaunchBatch
import Whitefoot.SafetyProof.MemberControl
import Whitefoot.SafetyProof.MemberControlOrder
import Whitefoot.SafetyProof.MemberFirst
import Whitefoot.SafetyProof.MemberOccurrence
import Whitefoot.SafetyProof.SourceFirst
-- From StandardAxioms.lean, limited to modules in the reviewed diff.
open Lean Elab Command

/-- Check declarations from the reviewed files against the three standard axioms. -/
elab "#review_axioms" : command => do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let reviewed : List Name := [`Fixtures.Review2401,`Fixtures.Review2401Reading,`Fixtures.Review2401Client,
    `Whitefoot.SafetyProof.HostEvaluation,`Whitefoot.SafetyProof.HostStorage,`Whitefoot.SafetyProof.HostSelection,`Whitefoot.SafetyProof.HostFinish,`Fixtures.FirstHostOperands,`Fixtures.FirstLaunch,`Fixtures.FirstWrite,`Fixtures.HostArray,`Fixtures.HostCallViews,`Fixtures.HostComparison,`Fixtures.HostDestinations,`Fixtures.HostEntry,`Fixtures.HostReading,`Fixtures.MemberFirst,`Whitefoot.DescribeProof.PassedEntry,`Whitefoot.DescribeProof.RowCalls,`Whitefoot.SafetyProof.FirstControl,`Whitefoot.SafetyProof.FirstCopies,`Whitefoot.SafetyProof.FirstDestination,`Whitefoot.SafetyProof.FirstHost,`Whitefoot.SafetyProof.FirstLaunch,`Whitefoot.SafetyProof.FirstReturn,`Whitefoot.SafetyProof.FirstScope,`Whitefoot.SafetyProof.FirstShare,`Whitefoot.SafetyProof.HostBindings,`Whitefoot.SafetyProof.HostComparison,`Whitefoot.SafetyProof.HostCut,`Whitefoot.SafetyProof.HostDestinations,`Whitefoot.SafetyProof.HostEntry,`Whitefoot.SafetyProof.HostInstance,`Whitefoot.SafetyProof.HostRelocation,`Whitefoot.SafetyProof.HostSource,`Whitefoot.SafetyProof.HostTable,`Whitefoot.SafetyProof.LaunchBatch,`Whitefoot.SafetyProof.MemberControl,`Whitefoot.SafetyProof.MemberControlOrder,`Whitefoot.SafetyProof.MemberFirst,`Whitefoot.SafetyProof.MemberOccurrence,`Whitefoot.SafetyProof.SourceFirst]
  for root in [`Whitefoot, `Fixtures] do
    let mut checked : Nat := 0
    for i in [0:env.header.moduleNames.size] do
      if root.isPrefixOf env.header.moduleNames[i]! && reviewed.contains env.header.moduleNames[i]! then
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

#review_axioms
