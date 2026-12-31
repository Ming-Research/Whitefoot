module

public import Whitefoot.TypeProof.ActualCells
public import Whitefoot.TypeProof.ArgumentComposition
public import Whitefoot.TypeProof.ArgumentTraces
public import Whitefoot.TypeProof.BoundaryTypes
public import Whitefoot.TypeProof.Capabilities
public import Whitefoot.TypeProof.Closure
public import Whitefoot.TypeProof.ClosureWalk
public import Whitefoot.TypeProof.ConstNames
public import Whitefoot.TypeProof.ConstReceivers
public import Whitefoot.TypeProof.ConstSources
public import Whitefoot.TypeProof.Constants
public import Whitefoot.TypeProof.ConstsTraced
public import Whitefoot.TypeProof.CycleFields
public import Whitefoot.TypeProof.CycleReports
public import Whitefoot.TypeProof.CycleSearch
public import Whitefoot.TypeProof.EntryChecks
public import Whitefoot.TypeProof.EntryConsts
public import Whitefoot.TypeProof.EntryReports
public import Whitefoot.TypeProof.EntryRequestTransport
public import Whitefoot.TypeProof.EntryRows
public import Whitefoot.TypeProof.EntryViews
public import Whitefoot.TypeProof.EntryVisits
public import Whitefoot.TypeProof.FixedPoint
public import Whitefoot.TypeProof.FullArguments
public import Whitefoot.TypeProof.FunctionChecks
public import Whitefoot.TypeProof.InstanceFiniteness
public import Whitefoot.TypeProof.Interface
public import Whitefoot.TypeProof.Interfaces
public import Whitefoot.TypeProof.Layout
public import Whitefoot.TypeProof.ModuleFields
public import Whitefoot.TypeProof.ModuleInputCompose
public import Whitefoot.TypeProof.ModuleResolution
public import Whitefoot.TypeProof.ModuleVerdicts
public import Whitefoot.TypeProof.PartTypes
public import Whitefoot.TypeProof.PartsWalk
public import Whitefoot.TypeProof.Placement
public import Whitefoot.TypeProof.PreludeSignatures
public import Whitefoot.TypeProof.Release
public import Whitefoot.TypeProof.RequestCoverage
public import Whitefoot.TypeProof.RootArguments
public import Whitefoot.TypeProof.RootCycles
public import Whitefoot.TypeProof.RootFields
public import Whitefoot.TypeProof.RootInstances
public import Whitefoot.TypeProof.RootValues
public import Whitefoot.TypeProof.Roots
public import Whitefoot.TypeProof.Rows
public import Whitefoot.TypeProof.ScopeCongruence
public import Whitefoot.TypeProof.ScopeTypes
public import Whitefoot.TypeProof.Typing
public import Whitefoot.TypeProof.ViewSources
public import Whitefoot.TypeProof.WrittenConsts

/-! # The statements of part L3, composed

Each piece proves its statement from the statements it reads. Here each is
applied to the proofs of those statements, in the order they depend on each
other, so that every row of part L3 has one theorem without a premise. -/

@[expose] public section


namespace Kernel

/-! ## The property table and the layout -/

theorem copyDecides : CopyDecides := copyDecides_of summaryFixedPoint
theorem dropDecides : DropDecides := dropDecides_of summaryFixedPoint
theorem eqTypeDecides : EqTypeDecides := eqTypeDecides_of summaryFixedPoint
theorem constAdmittedDecides : ConstAdmittedDecides := constAdmittedDecides_of summaryFixedPoint
theorem boundGrantsCapability : BoundGrantsCapability := boundGrantsCapability_of summaryFixedPoint
theorem placementDecides : PlacementDecides := placementDecides_of summaryFixedPoint

theorem layoutFieldsRetained : LayoutFieldsRetained :=
  layoutFieldsRetained_of expandedArguments writtenEdges Modules.acceptedGraphAcyclic
theorem layoutCycleDecides : LayoutCycleDecides := layoutCycleDecides_of_fields layoutFieldsRetained
theorem layoutCyclesBelow : LayoutCyclesBelow := layoutCyclesBelow_of_fields layoutFieldsRetained

theorem partTypesFinite : PartTypesFinite :=
  partTypesFinite_of lookupExtendsResolve Modules.acceptedGraphAcyclic writtenEdges expandedArguments
    lookupByRoleOnly
theorem partTypesFromFields : PartTypesFromFields := partTypesFromFields_of expandedArguments lookupByRoleOnly
theorem releasePartsDecides : ReleasePartsDecides := releasePartsDecides_of partTypesFinite
theorem layoutAcyclicWellFormed : LayoutAcyclicWellFormed := layoutAcyclicWellFormed_of partTypesFinite

/-! ## What an accepted module gives -/

theorem moduleResolutionSources : ModuleResolutionSources :=
  moduleResolutionSources_of_inventory inventoryConditionsGiveOnce
theorem moduleFieldSources : ModuleFieldSources := moduleFieldSources_of expandedArguments lookupByRoleOnly
theorem moduleVerdictSources : ModuleVerdictSources :=
  moduleVerdictSources_of_parts inventorySources moduleReportSources moduleResolutionSources
    moduleFieldSources
theorem interfaceConstantsTyped : InterfaceConstantsTyped :=
  interfaceConstantsTyped_of expandedArguments lookupUnique lookupByRoleOnly moduleVerdictSources
theorem rawExchangeSources : RawExchangeSources :=
  rawExchangeSources_of expandedArguments moduleVerdictSources
theorem scopeTypeSources : ScopeTypeSources :=
  scopeTypeSources_of expandedArguments lookupUnique lookupByRoleOnly lookupExtendsResolve placementDecides
    constArgumentSources inventorySources moduleReportSources moduleVerdictSources preludeSignatureTypes

/-! ## The types and consts of a successful entry -/

theorem constsTraced : ConstsTraced := constsTraced_of constApplicationSources
theorem writtenConstsEvaluate : WrittenConstsEvaluate :=
  writtenConstsEvaluate_of constApplicationSources constNameValues
theorem rootInstanceChecks : RootInstanceChecks := rootInstanceChecks_of moduleVerdictSources
theorem rootArgumentsLiteral : RootArgumentsLiteral :=
  rootArgumentsLiteral_of constsTraced boundaryConstsQuiet moduleVerdictSources inventoryConditionsGiveOnce
theorem rootValuesConcrete : RootValuesConcrete :=
  rootValuesConcrete_of constsTraced boundaryConstsQuiet moduleVerdictSources expandedArguments
    (fieldProjection_of expandedArguments lookupByRoleOnly moduleVerdictSources)
theorem rootFieldsConcrete : RootFieldsConcrete :=
  rootFieldsConcrete_of expandedArguments lookupByRoleOnly moduleVerdictSources inventoryConditionsGiveOnce
    constsTraced
theorem rootCycleTransfer : RootCycleTransfer :=
  rootCycleTransfer_of layoutCyclesBelow moduleReportSources moduleVerdictSources generatedFinite
    expandedArguments lookupByRoleOnly
theorem successfulRootsHold : SuccessfulRootsHold :=
  successfulRootsHold_of_parts rootInstanceChecks writtenConstsEvaluate rootArgumentsLiteral
    rootValuesConcrete rootFieldsConcrete rootCycleTransfer
theorem typedViewSources : TypedViewSources :=
  typedViewSources_of_parts typedViewsEntryFree moduleVerdictSources scopeTypeSources viewSources
    successfulRootsHold

/-! ## The checks and the walks of an entry -/

theorem entryConstChecks : EntryConstChecks :=
  entryConstChecks_of constApplicationSources moduleVerdictSources inventoryConditionsGiveOnce
    writtenConstsEvaluate
theorem entryFunctionChecks : EntryFunctionChecks := entryFunctionChecks_of moduleVerdictSources
theorem entryRowsRecovered : EntryRowsRecovered := entryRowsRecovered_of_viewSources viewSources
theorem requestsCovered : RequestsCovered := requestsCovered_of moduleVerdictSources

/-- Every reachable function and requested nominal is checked once, each
report names a real requesting call, and no report means success. -/
theorem entryChecksExact : EntryChecksExact :=
  entryChecksExact_of_parts viewSources entryConstChecks entryFunctionChecks fullArgumentsRead
    entryRequestsEnumerated entryRowsRecovered requestsCovered entryVisitsScheduled entryReportsExact

theorem heapWalkDecides : HeapWalkDecides :=
  heapWalkDecides_of heapProjection partTypesFinite moduleVerdictSources successfulRootsHold
theorem rootWalksDecide : RootWalksDecide :=
  rootWalksDecide_of heapProjection partTypesFinite moduleVerdictSources scopeTypeSources
theorem acceptedClosureEnds : AcceptedClosureEnds :=
  acceptedClosureEnds_of_parts closureWalkExact heapWalkDecides rootWalksDecide entryChecksExact
    allEntryChecksIndependent typedViewSources instancesFinite

/-- The parameters part L13 runs with are built from the inventory, which
they do not change, so the rows it reads are the property table's. -/
private theorem rows_kept (base : Modules.Params) (l3 : L3Params) (p : Modules.Program) :
    let inv := Inventory.ofProgram base l3 p
    Inventory.ofProgram (L3.withRows inv base) l3 p = inv ∧
      L3.UsesRows (L3.withRows inv base) (Inventory.ofProgram (L3.withRows inv base) l3 p) := by
  dsimp only
  have same := paramsInventory base (L3.withRows (Inventory.ofProgram base l3 p) base) l3 p
  exact ⟨same, by rw [same]; exact ⟨rfl, rfl⟩⟩

private theorem entry_inputs (visit : L3.NominalVisits) (base : Modules.Params) (fuel : Nat)
    (l3 : L3Params) (p : Modules.Program) : L3.EntryInputsIndependent visit base fuel l3 p := by
  intro es e
  dsimp only
  intro hp hq
  rw [← (typedViewsEntryFree base l3 p es hp hq).1]
  generalize L3.withRows (Inventory.ofProgram base l3 p) base = pr
  obtain ⟨_, typed, unit⟩ := typedViewsEntryFree pr l3 p es hp hq
  obtain ⟨_, _, reports, ends⟩ := allEntryChecksIndependent visit pr fuel l3 p es e hp hq
  exact ⟨rfl, typed, unit, entryJudgmentsIndependent pr l3 p es hp hq, reports, ends⟩

/-- The entry checks part L13 runs, at the parameters built from the
program's own inventory: independent of the other entries, ended at some
fuel, and exact at every reachable instance. -/
theorem actualEntryChecks : ActualEntryChecks := by
  obtain ⟨enc, faithful, views⟩ := viewSources
  obtain ⟨_, visits⟩ := entryChecksExact
  obtain ⟨visit, independent, walks⟩ := acceptedClosureEnds
  refine ⟨enc, faithful, visit, fun base l3 sel supplied p u => ?_⟩
  dsimp only
  obtain ⟨same, rows⟩ := rows_kept base l3 p
  refine ⟨same, fun passed => ((walks _ l3 sel supplied p).1 u passed).1 rows, fun fuel =>
    ⟨independent _ fuel l3 p, entry_inputs visit base fuel l3 p, fun passed => ?_⟩⟩
  have view := views _ l3 sel p u passed
  refine ⟨view, ((walks _ l3 sel supplied p).1 u passed).2 fuel, fun r entry i reach =>
    ⟨(visits _ l3 sel p u passed r entry).1 enc faithful view i reach, fun success => ⟨?_, ?_⟩⟩⟩
  · intro t root
    have parts := heapWalkDecides.1 _ fuel _ t rows (moduleVerdictSources _ l3 sel p u passed).2.2.1
      (successfulRootsHold enc faithful _ l3 sel p u passed view r entry success i reach t root).2.1
    rwa [same] at parts
  · exact fun b answer =>
      (heapWalkDecides.2 _ l3 sel p u passed enc faithful view r entry i reach fuel b answer).2 rows success

end Kernel
