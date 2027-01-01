module

public import Whitefoot.ReadProgram.InventoryNames
public import Whitefoot.ReadProgram.ProcessSelection
public import Whitefoot.ReadProgram.AcceptedSignatures

@[expose] public section

namespace Kernel.ReadProgram

attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

/-- TYPE-6 covers the inventory of the same projection used for execution,
including declarations with no calls and packed result records. -/
theorem acceptedNames (ok : (reader g std).Accepts p) :
    Laws.DistinctNames (project g p).input := by
  obtain ⟨_,pass,_⟩ := composition ok
  obtain ⟨built,outer,_⟩ := parallelSource (projected ok).1
  unfold Parallel.input
  rw [outer,built]
  refine checkedNames (fun _ mem => inventory_clean ok mem) ?_ _
  intro i inside m f d get
  obtain ⟨home,decl⟩ := declaration_mem (instance_declared pass inside) get
  exact L3.local_faults_nil (checked_inventory pass home) decl

/-- Constant lookup uses the projected table even for a rewritten binder. -/
theorem acceptedConstantNames (_ok : (reader g std).Accepts p) :
    ∀ x, ((project g p).input.consts x).isSome = true →
      ∀ c ∈ x.toList, c ∉ [' ', '#', '?', '^', '&'] :=
  programConstNames (project g p).built (project g p).outer (project g p).code.base.params

theorem acceptedStateLaws (ok : (reader g std).Accepts p)
    (plain : (project g p).input.StructsPlain) : StateLaws ((reader g std).setting p) := by
  have names := acceptedNames ok
  change StateLaws (project g p).input.chapterSetting
  obtain ⟨built,outer,_⟩ := parallelSource (projected ok).1
  unfold Parallel.input at names plain ⊢
  rw [outer,built] at names plain ⊢
  exact ChapterInput.stateLaws (programLawful g p _ plain names.variantNames names.fieldNames)

theorem acceptedProcessModes (ok : (reader g std).Accepts p)
    {sig : EntrySig ((reader g std).setting p)} (entry : (reader g std).entrySig p = some sig)
    {b : Body Ty} (first : (project g p).calls.points.bodies.prog[0]? = some b) :
    (project g p).mapping.name 0 = "main" ∧
    sig.params.map (fun x => (x.1,x.2.2)) = b.params.map (fun x => (x.1,x.2.2 == .ref)) :=
  Declarations.processModes (vm := (project g p).mapping) (sig := sig)
    (projected ok).1 entry rfl (signatures_agree ok) first

end Kernel.ReadProgram

#print axioms Kernel.ReadProgram.acceptedNames
#print axioms Kernel.ReadProgram.acceptedConstantNames
#print axioms Kernel.ReadProgram.acceptedStateLaws
#print axioms Kernel.ReadProgram.acceptedProcessModes
