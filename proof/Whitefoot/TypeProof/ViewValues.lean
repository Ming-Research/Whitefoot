module

public import Whitefoot.TypeProof.Arguments
public import Whitefoot.TypeProof.ModuleFields
public import Whitefoot.TypeProof.ModuleResolution
public import Whitefoot.TypeProof.ModuleVerdicts
public import Whitefoot.TypeProof.ValueSources

/-! # Value types of the declarations of one accepted program

The view substitutes an instance's arguments into the types its declaration
records. The types lie in that declaration's scope. The operation table and
the prelude templates give the results of its operations and calls. -/

@[expose] public section


namespace Kernel.L3.ViewProof
open Modules (Params)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {sel : Modules.Select}
  {u : Modules.BoundUnit} {sc : NameScope} {inv : Inventory}

theorem arguments_pass (passed : ModulesPass pr l3 sel p u) : ArgumentsPass pr l3 p :=
  argumentsPass_of_sources moduleReportSources
    (moduleResolutionSources_of_inventory inventoryConditionsGiveOnce) passed

theorem formed_of (passed : ModulesPass pr l3 sel p u) (applications : UnitApplications pr l3 p) :
    Formed pr l3 p := by
  have args := arguments_pass passed
  exact (moduleVerdicts_of inventorySources moduleReportSources passed args
    (moduleFields_of argumentEncoding lookupByRoleOnly passed.source
      (fun m hm => (moduleReportSources pr l3 sel p u passed m hm).2) args applications)).1

/-- The fixed heads of a template stay in any scope. -/
theorem domain_builders : RootRows.Builders inv (Scope.domain sc inv) (ConstScoped (Scope.ncOf sc)) := by
  exact argumentBuilders

/-- Every value of a declaration of an accepted program has a type in its
declaration's scope. -/
theorem value_domain (passed : ModulesPass pr l3 sel p u)
    (applications : UnitApplications pr l3 p) {m f d}
    (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m) :
    let sc := NameScope.of pr l3 p m f d
    let inv := Inventory.ofProgram pr l3 p
    ∀ t, ValueType (typeDecl sc inv).2 t → Scope.domain sc inv t := by
  have formed := formed_of passed applications
  refine Scope.valuesOf argumentEncoding lookupUnique lookupByRoleOnly lookupExtendsResolve
    inventorySources passed applications formed.declarations formed.arguments hm hd ?_ ?_
  · intro j stmt pos c he context args
    exact ⟨fun name _ => RootValues.operationOf domain_builders formed.declarations.1
        (fun xs read => (args xs read).1),
      fun name _ => RootValues.preludeOf domain_builders formed.declarations.1
        (fun h => ⟨(applied_named.mp h.1).2.1 _ List.mem_cons_self,
          (scoped_named.mp h.2).1 _ List.mem_cons_self⟩) args⟩
  · intro j stmt pos op l r site he context x y left right hx hy ctx t out
    exact RootValues.binaryOf domain_builders formed.declarations.1 hx hy out

end Kernel.L3.ViewProof
