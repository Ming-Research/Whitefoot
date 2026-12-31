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
import Fixtures.LaunchValues
import Fixtures.MemberArguments
import Fixtures.MemberBinder
import Fixtures.MemberFirst
import Fixtures.MemberFirstRow
import Fixtures.MemberLayers
import Fixtures.MemberOldValue
import Fixtures.MemberOperands
import Fixtures.MemberReading
import Fixtures.Review2358Cuts
import Fixtures.Review2358Evaluation
import Fixtures.Review2358Mixed
import Fixtures.Review2358Reader
import Fixtures.Review2401
import Fixtures.Review2401Axioms
import Fixtures.Review2401Client
import Fixtures.Review2401Reading
import Whitefoot.DescribeProof.PassedEntry
import Whitefoot.DescribeProof.RowCalls
import Whitefoot.SafetyProof.FirstControl
import Whitefoot.SafetyProof.FirstCopies
import Whitefoot.SafetyProof.FirstDestination
import Whitefoot.SafetyProof.FirstHistory
import Whitefoot.SafetyProof.FirstHost
import Whitefoot.SafetyProof.FirstJudgments
import Whitefoot.SafetyProof.FirstLaunch
import Whitefoot.SafetyProof.FirstPhysical
import Whitefoot.SafetyProof.FirstReturn
import Whitefoot.SafetyProof.FirstScope
import Whitefoot.SafetyProof.FirstShare
import Whitefoot.SafetyProof.HostBindings
import Whitefoot.SafetyProof.HostComparison
import Whitefoot.SafetyProof.HostCut
import Whitefoot.SafetyProof.HostDestinations
import Whitefoot.SafetyProof.HostEntry
import Whitefoot.SafetyProof.HostEvaluation
import Whitefoot.SafetyProof.HostFinish
import Whitefoot.SafetyProof.HostInstance
import Whitefoot.SafetyProof.HostRelocation
import Whitefoot.SafetyProof.HostSelection
import Whitefoot.SafetyProof.HostSource
import Whitefoot.SafetyProof.HostStorage
import Whitefoot.SafetyProof.HostTable
import Whitefoot.SafetyProof.LaunchActions
import Whitefoot.SafetyProof.LaunchBatch
import Whitefoot.SafetyProof.LaunchHeader
import Whitefoot.SafetyProof.MemberArguments
import Whitefoot.SafetyProof.MemberBinder
import Whitefoot.SafetyProof.MemberControl
import Whitefoot.SafetyProof.MemberControlOrder
import Whitefoot.SafetyProof.MemberFirst
import Whitefoot.SafetyProof.MemberFirstRow
import Whitefoot.SafetyProof.MemberIteration
import Whitefoot.SafetyProof.MemberLayers
import Whitefoot.SafetyProof.MemberOccurrence
import Whitefoot.SafetyProof.MemberOldValue
import Whitefoot.SafetyProof.MemberOperands
import Whitefoot.SafetyProof.MemberSelection
import Whitefoot.SafetyProof.SourceFirst
import Whitefoot.SiteStates
import Whitefoot.StateProof.Header.Binder
-- From StandardAxioms.lean, limited to modules in the reviewed diff.
open Lean Elab Command

/-- Check declarations from the reviewed files against the three standard axioms. -/
elab "#review_join_axioms" : command => do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let reviewed : List Name := [
    `Fixtures.FirstHostOperands,
    `Fixtures.FirstLaunch,
    `Fixtures.FirstWrite,
    `Fixtures.HostArray,
    `Fixtures.HostCallViews,
    `Fixtures.HostComparison,
    `Fixtures.HostDestinations,
    `Fixtures.HostEntry,
    `Fixtures.HostReading,
    `Fixtures.LaunchValues,
    `Fixtures.MemberArguments,
    `Fixtures.MemberBinder,
    `Fixtures.MemberFirst,
    `Fixtures.MemberFirstRow,
    `Fixtures.MemberLayers,
    `Fixtures.MemberOldValue,
    `Fixtures.MemberOperands,
    `Fixtures.MemberReading,
    `Fixtures.Review2358Cuts,
    `Fixtures.Review2358Evaluation,
    `Fixtures.Review2358Mixed,
    `Fixtures.Review2358Reader,
    `Fixtures.Review2401,
    `Fixtures.Review2401Axioms,
    `Fixtures.Review2401Client,
    `Fixtures.Review2401Reading,
    `Whitefoot.DescribeProof.PassedEntry,
    `Whitefoot.DescribeProof.RowCalls,
    `Whitefoot.SafetyProof.FirstControl,
    `Whitefoot.SafetyProof.FirstCopies,
    `Whitefoot.SafetyProof.FirstDestination,
    `Whitefoot.SafetyProof.FirstHistory,
    `Whitefoot.SafetyProof.FirstHost,
    `Whitefoot.SafetyProof.FirstJudgments,
    `Whitefoot.SafetyProof.FirstLaunch,
    `Whitefoot.SafetyProof.FirstPhysical,
    `Whitefoot.SafetyProof.FirstReturn,
    `Whitefoot.SafetyProof.FirstScope,
    `Whitefoot.SafetyProof.FirstShare,
    `Whitefoot.SafetyProof.HostBindings,
    `Whitefoot.SafetyProof.HostComparison,
    `Whitefoot.SafetyProof.HostCut,
    `Whitefoot.SafetyProof.HostDestinations,
    `Whitefoot.SafetyProof.HostEntry,
    `Whitefoot.SafetyProof.HostEvaluation,
    `Whitefoot.SafetyProof.HostFinish,
    `Whitefoot.SafetyProof.HostInstance,
    `Whitefoot.SafetyProof.HostRelocation,
    `Whitefoot.SafetyProof.HostSelection,
    `Whitefoot.SafetyProof.HostSource,
    `Whitefoot.SafetyProof.HostStorage,
    `Whitefoot.SafetyProof.HostTable,
    `Whitefoot.SafetyProof.LaunchActions,
    `Whitefoot.SafetyProof.LaunchBatch,
    `Whitefoot.SafetyProof.LaunchHeader,
    `Whitefoot.SafetyProof.MemberArguments,
    `Whitefoot.SafetyProof.MemberBinder,
    `Whitefoot.SafetyProof.MemberControl,
    `Whitefoot.SafetyProof.MemberControlOrder,
    `Whitefoot.SafetyProof.MemberFirst,
    `Whitefoot.SafetyProof.MemberFirstRow,
    `Whitefoot.SafetyProof.MemberIteration,
    `Whitefoot.SafetyProof.MemberLayers,
    `Whitefoot.SafetyProof.MemberOccurrence,
    `Whitefoot.SafetyProof.MemberOldValue,
    `Whitefoot.SafetyProof.MemberOperands,
    `Whitefoot.SafetyProof.MemberSelection,
    `Whitefoot.SafetyProof.SourceFirst,
    `Whitefoot.SiteStates,
    `Whitefoot.StateProof.Header.Binder]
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

#review_join_axioms
