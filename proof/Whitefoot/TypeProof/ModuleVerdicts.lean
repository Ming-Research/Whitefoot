module

public import Whitefoot.TypeProof.Calls
public import Whitefoot.TypeProof.Instances

/-! # Part L3, piece 11, part 4a (#1269)

MOD-15 transfers a graph entry's empty generic list to its implementation.
In a bundle the invocation already names that implementation. The module
reports, name resolution and field types have separate statements. -/

@[expose] public section


namespace Kernel
namespace L3
open Modules (Params ModId FileId DeclView)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program}

/-- MOD-15 compares the first matching body and reports each additional
body. Thus any body found by definitionOf must be that first one. -/
private theorem bodyGenerics {m n : ModId} {f : FileId} {d iface : DeclView}
    (graph : p.isBundleModule m = false) (clean : Modules.mod15 pr p m = [])
    (listed : iface ∈ (p.view m.interfaceFile).decls) (empty : emptyEntryHeader iface = true)
    (found : Modules.definitionOf p (.decl m iface.name) = some (n, f, d)) :
    d.header.generics = [] := by
  obtain ⟨_, hf, hd, name, kind, body⟩ := definitionRecord found
  obtain ⟨func, noArgs⟩ := Bool.and_eq_true_iff.mp empty
  let defs := (p.implRecords m).flatMap fun file =>
    ((p.view file).decls.filter fun x => x.kind == .func && x.body).map (file, ·)
  have member : (f, d) ∈ defs.filter (·.2.name == iface.name) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, rfl⟩⟩, ?_⟩
    · rw [kind, body]
      rfl
    · exact beq_iff_eq.mpr name
  simp only [Modules.mod15, graph, Bool.false_eq_true, ↓reduceIte] at clean
  have checked := List.flatMap_eq_nil_iff.mp clean iface (List.mem_filter.mpr ⟨listed, func⟩)
  cases bodies : defs.filter (·.2.name == iface.name) with
  | nil =>
    rw [bodies] at member
    contradiction
  | cons first more =>
    rw [bodies] at member
    unfold defs at bodies
    simp only [bodies] at checked
    obtain ⟨same, rest⟩ := List.append_eq_nil_iff.mp checked
    obtain rfl := List.map_eq_nil_iff.mp rest
    have firstEq := List.mem_singleton.mp member
    subst first
    split at same
    · rename_i agree
      have gens := congrArg Modules.NSig.generics (of_decide_eq_true agree)
      simp only [Modules.normalize, List.isEmpty_iff.mp noArgs, List.map_nil] at gens
      exact List.map_eq_nil_iff.mp gens.symm
    · contradiction

/-- Existence of a definition is a separate composition obligation. -/
theorem selectedEntryHeader {u : Modules.BoundUnit} {e : Modules.EntryDecl}
    (bound : Modules.boundUnit (p.typed pr l3) = .ok u)
    (clean : ∀ m ∈ p.unitModules, Modules.mod15 pr p m = [])
    (selected : Selected pr l3 p e) {sc : NameScope}
    (defined : Defined pr l3 p (Modules.entryFunction (p.typed pr l3).ownRoot e) sc) :
    header sc = [] := by
  obtain ⟨mem, _, invoke⟩ := selected
  obtain ⟨m, f, d, found, rfl⟩ := defined
  change e ∈ Modules.namedEntries p at mem
  change Invocation p (Modules.entryFunction p.ownRoot e) at invoke
  change Modules.definitionOf p (Modules.entryFunction p.ownRoot e) = some (m, f, d) at found
  have noParams : d.header.generics = [] := by
    cases main : p.main with
    | bundle files =>
      simp only [Modules.entryFunction, Invocation, main] at invoke found
      obtain ⟨_, _, same, empty⟩ := invoke
      have eq := Option.some.inj (same.symm.trans found)
      simp only [Prod.mk.injEq] at eq
      rw [← eq.2.2]
      exact List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp empty).2
    | graph root =>
      obtain ⟨unit, hu⟩ := typedUnitOk bound
      simp only [Modules.namedEntries, main] at mem
      obtain ⟨hm, _⟩ := graphEntryModule hu main mem
      simp only [Modules.Program.ownRoot, main, Modules.entryFunction, Invocation] at invoke found
      obtain ⟨iface, listed, name, _, empty⟩ := invoke
      rw [← name] at found
      exact bodyGenerics (by simp [Modules.Program.isBundleModule, main]) (clean _ hm) listed empty found
  have h : (NameScope.of pr l3 p m f d).d.header.generics = [] := noParams
  rw [header, h]
  rfl

end L3

/-- A program that passes module checking passes the argument checks of
every declaration: the original reports give the inventory, cycle and
argument checks, and name resolution the rest. -/
theorem argumentsPass_of_sources (reports : ModuleReportSources) (resolution : ModuleResolutionSources)
    {pr : Modules.Params} {l3 : L3Params} {sel : Modules.Select} {p : Modules.Program}
    {u : Modules.BoundUnit} (passed : L3.ModulesPass pr l3 sel p u) : L3.ArgumentsPass pr l3 p := by
  have original := reports pr l3 sel p u passed
  have resolved := resolution pr l3 sel p u passed original
  intro m hm
  have checked := (original m hm).2
  refine ⟨checked.inventory, checked.cycles, ?_⟩
  intro f d hd
  have names := resolved m hm f d hd
  exact ⟨names.1, names.2, (checked.declarations f d hd).arguments⟩

/-- The verdicts of one accepted program. Formation is recovered from its
field facts, and the very same inventory and program witness regularity. -/
theorem moduleVerdicts_of (inventory : InventorySources) (reports : ModuleReportSources)
    {pr : Modules.Params} {l3 : L3Params} {sel : Modules.Select} {p : Modules.Program}
    {u : Modules.BoundUnit} (passed : L3.ModulesPass pr l3 sel p u) (args : L3.ArgumentsPass pr l3 p)
    (allFields : let inv := Inventory.ofProgram pr l3 p
      ∀ id d, (id, d) ∈ inv.decls → ∀ f ∈ d.allFields,
        L3.Applied inv f.ty ∧ L3.Scoped d.tparams.length d.cparams f.ty ∧
          ∀ k ∈ f.ty.fnParams, k < d.fparams) :
    L3.Formed pr l3 p ∧ L3.PassesFN6 pr l3 p ∧ L3.Regular (Inventory.ofProgram pr l3 p) ∧
      ∀ e, L3.Selected pr l3 p e →
        L3.Entry pr l3 p (Modules.entryFunction (p.typed pr l3).ownRoot e) ∧
          ∀ sc, L3.Defined pr l3 p (Modules.entryFunction (p.typed pr l3).ownRoot e) sc →
            L3.header sc = [] := by
  let inv := Inventory.ofProgram pr l3 p
  have original := reports pr l3 sel p u passed
  obtain ⟨ids, spellings, _, modules⟩ := inventory.2 pr l3 sel p u passed
  have wf : inv.WellFormed := by
    refine ⟨ids, ?_⟩
    intro id d hd f hf
    have typed := allFields id d hd f hf
    exact ⟨typed.1.1, typed.2.1.1⟩
  have decls : L3.Declarations inv := ⟨inventory.1 pr l3 p, wf, spellings, allFields⟩
  have formed : L3.Formed pr l3 p := ⟨decls, args, passed.source⟩
  have fn6 : L3.PassesFN6 pr l3 p := by
    intro m hm x hx
    rw [(original m hm).2.staged] at hx
    contradiction
  have clean : ∀ m ∈ p.unitModules, Modules.mod15 pr p m = [] := fun m hm => (modules m hm).2.1
  refine ⟨formed, fn6, ⟨decls, pr, l3, p, rfl, formed, fn6⟩, ?_⟩
  intro e he
  exact ⟨⟨e, he, rfl, clean⟩, fun _ h => L3.selectedEntryHeader passed.raw.bound clean he h⟩

/-- Recover argument formation before asking for field types. -/
theorem moduleVerdictSources_of_parts (inventory : InventorySources)
    (reports : ModuleReportSources) (resolution : ModuleResolutionSources)
    (fields : ModuleFieldSources) : ModuleVerdictSources := by
  intro pr l3 sel p u passed
  have args := argumentsPass_of_sources reports resolution passed
  exact moduleVerdicts_of inventory reports passed args
    (fields pr l3 sel p u passed (reports pr l3 sel p u passed) args)

end Kernel
