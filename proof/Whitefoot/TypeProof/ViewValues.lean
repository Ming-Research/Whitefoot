import Whitefoot.TypeProof.Arguments
import Whitefoot.TypeProof.ModuleFields
import Whitefoot.TypeProof.ModuleResolution
import Whitefoot.TypeProof.ModuleVerdicts
import Whitefoot.TypeProof.ValueSources

/-! # Value types of the declarations of one accepted program

The view substitutes an instance's arguments into the types its declaration
records. The types lie in that declaration's scope. The rows and the prelude
templates give the results the program uses, so nothing is assumed about the
rest of the supplied tables. -/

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
  refine ⟨ArgumentType.unit, ?_, ?_, fun _ => True.intro,
    fun _ _ _ _ arity tys cs => ArgumentType.named arity tys cs fun _ h => nomatch h⟩
  · intro b s prim
    simp [Scope.domain, ArgumentType, Applied, Inventory.Applies, Scoped,
      Ty.paramsIn, Ty.namedIn, Ty.withArgs, Ty.fnArgs, prim]
  · intro b prim
    simp [Scope.domain, ArgumentType, Applied, Inventory.Applies, Scoped,
      Ty.paramsIn, Ty.namedIn, Ty.withArgs, Ty.fnArgs, prim]

/-- Every value of a declaration of an accepted program has a type in its
declaration's scope, given the results supplied at its operations and
prelude calls. -/
theorem value_domain (passed : ModulesPass pr l3 sel p u) (given : ExternalResults pr l3 p)
    (applications : UnitApplications pr l3 p) {m f d}
    (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m) :
    let sc := NameScope.of pr l3 p m f d
    let inv := Inventory.ofProgram pr l3 p
    ∀ t, ValueType (typeDecl sc inv).2 t → Scope.domain sc inv t := by
  have formed := formed_of passed applications
  refine Scope.valuesOf argumentEncoding lookupUnique lookupByRoleOnly lookupExtendsResolve
    inventorySources passed applications formed.declarations formed.arguments hm hd ?_ ?_
  · intro j stmt pos c he context args
    have input := RootValues.external given hm hd pos he
    exact ⟨fun name target => RootValues.operationOf domain_builders formed.declarations.1
        context input (fun xs read => (args xs read).1) target,
      fun name target => RootValues.preludeOf domain_builders
        (fun h => ⟨(applied_named.mp h.1).2.1 _ List.mem_cons_self,
          (scoped_named.mp h.2).1 _ List.mem_cons_self⟩) context input args target⟩
  · intro j stmt pos op l r site he context x y left right hx hy t out
    exact RootValues.binaryOf domain_builders formed.declarations.1 context
      (RootValues.external given hm hd pos he) left right hx hy out

end Kernel.L3.ViewProof
