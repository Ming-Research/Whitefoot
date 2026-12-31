module

public import Whitefoot.TypeProof.InstanceChecks
public import Whitefoot.TypeProof.ModuleFields
public import Whitefoot.TypeProof.ModuleReports
public import Whitefoot.TypeProof.PartsWalk

/-! # Reading the function instances of an entry (L3, piece 14.4)

The header orders all three kinds of arguments. The key stores the types
and constants separately from the callbacks, with the types first.
-/

@[expose] public section


namespace Kernel
namespace L3
open Modules (Params DeclView FileId)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {enc : Encoding}
  {r : Modules.DeclRef} {i : Instance} {sc : NameScope}

private theorem validHeader (src : SourceFormat p) {f : FileId} {d : DeclView}
    (mem : d ∈ (p.view f).decls) (fn : d.kind = .func) :
    ∀ g ∈ d.header.generics, SourceRecord.genericParam g = true := by
  have shape := src.shape f d mem
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  apply List.all_eq_true.mp
  simpa only [SourceRecord.genericHeader, fn] using shape.1

/-- The same split applies to a body and to a signature awaiting a body. -/
theorem functionArgumentCount (src : SourceFormat p)
    (scope : Defined pr l3 p i.fn sc ∨ boundaryScope pr l3 p i.fn = some sc)
    (kinds : i.args.map Argument.kind = header sc) :
    (typeParts i.args).length = (typeBinders sc.d.header.generics).length := by
  rw [(argument_counts i.args).1, kinds]
  apply ModuleFields.type_count
  rcases scope with ⟨m, f, d, body, rfl⟩ | sig
  · cases h : i.fn with
    | prel => rw [h] at body; contradiction
    | decl n name =>
      rw [h] at body
      obtain ⟨_, _, mem, _, fn, _⟩ := definitionRecord body
      exact validHeader src mem fn
  · cases h : i.fn with
    | prel => rw [h] at sig; contradiction
    | decl n name =>
      rw [h, boundaryScope] at sig
      cases found : (Modules.inventory p n).find? (fun x => x.2.name == name && x.2.kind == .func) with
      | none => simp [inventoryScope, found] at sig
      | some pair =>
        obtain ⟨f, d⟩ := pair
        simp [inventoryScope, found] at sig
        subst sc
        have hit := List.find?_some found
        have fn := (Bool.and_eq_true_iff.mp hit).2
        have mem := List.mem_of_find?_eq_some found
        unfold Modules.inventory at mem
        obtain ⟨file, _, ds⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
        obtain ⟨decl, hd, eq⟩ := List.mem_map.mp ds
        cases eq
        exact validHeader src hd (GeneratedProof.func_of_beq fn)

/-- No evaluation of a const argument is needed to read it back. -/
theorem readFunctionArguments (src : SourceFormat p)
    (decls : Declarations (Inventory.ofProgram pr l3 p))
    (faithful : EncodingFaithful enc) (view : ViewOf enc pr l3 p)
    (entry : Entry pr l3 p r) (reach : Reachable pr l3 p r i)
    (scope : Defined pr l3 p i.fn sc ∨ boundaryScope pr l3 p i.fn = some sc) :
    instanceArgs (Inventory.ofProgram pr l3 p) (typeBinders sc.d.header.generics).length
      (enc.pack i).tys = some (typeParts i.args, constants i.args) ∧
    instanceFns (Inventory.ofProgram pr l3 p) (enc.pack i).fns = some (fnParts i.args) := by
  obtain ⟨closed, headers, _, _, _, applied, _, _⟩ := view r entry i reach
  obtain ⟨_, _, _, _, _, _, read⟩ := faithful
  rw [← functionArgumentCount src scope (headers sc scope).1]
  exact read _ i decls closed applied

/-- Both inspections use the same written records for declaration lookup
and inventory construction, even when the key does not decode. -/
theorem functionCheck_typed (pr : Params) (l3 : L3Params) (p : Modules.Program) (k : Modules.Inst) :
    chapter6InstanceCheck pr l3 (p.typed pr l3) k = chapter6InstanceCheck pr l3 p k := by
  simp only [chapter6InstanceCheck, untypedTyped]

/-- A definition supplies the scope, and otherwise the callable
declaration does [MOD-8]. -/
theorem selectedScope (selected : instanceScope pr l3 p r = some sc) :
    Defined pr l3 p r sc ∨ boundaryScope pr l3 p r = some sc := by
  cases defn : Modules.definitionOf p r with
  | some src =>
    obtain ⟨m, f, d⟩ := src
    simp only [instanceScope, defn, Option.some.injEq] at selected
    exact .inl ⟨m, f, d, defn, selected.symm⟩
  | none => exact .inr (by simpa only [instanceScope, defn] using selected)

theorem functionReadback (src : SourceFormat p)
    (decls : Declarations (Inventory.ofProgram pr l3 p))
    (faithful : EncodingFaithful enc) (view : ViewOf enc pr l3 p)
    (entry : Entry pr l3 p r) (reach : Reachable pr l3 p r i) :
    FunctionReadback enc pr l3 p i := by
  dsimp only [FunctionReadback]
  rw [functionCheck_typed, chapter6InstanceCheck, src.untyped_eq, faithful.2.1 i]
  constructor
  · intro absent
    simp only [absent]
  · intro sc selected
    have read := readFunctionArguments src decls faithful view entry reach (selectedScope selected)
    refine ⟨read.1, read.2, ?_⟩
    simp only [selected, read.1, read.2]
    exact congrArg (constQuestions sc _ ++ ·) (instancePlacements sc _ _)

end L3

theorem entryFunctionChecks_of (verdicts : ModuleVerdictSources) : EntryFunctionChecks := by
  intro e i reach
  obtain ⟨sel, u, passed⟩ := e.modules
  have decls := (verdicts e.pr e.l3 sel e.p u passed).1.1
  exact L3.functionReadback passed.source decls e.faithful e.view e.entry reach

end Kernel
