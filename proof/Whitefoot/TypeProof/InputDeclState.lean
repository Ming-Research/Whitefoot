module

public import Whitefoot.TypeProof.InputCalls

/-! # A retained declaration's signature and typing state (#1560)

The `signatures` field of `ModuleInput.Typing`, and the parts of
`declarationReads` the walk gives at once: the state typing ends in, and
its final locals and bounds. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView)
open InputTyping (paramMem typeDeclEq)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-- A retained function's source signature reads the same in the two
programs, whatever the inventories and arguments. -/
theorem signatures_eq (E : Expansions pr l3 p m) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) (ia ib : Inventory) (σ : List Ty) (ρ : List CArg) (φ : List FnTy) :
    sourceSig (TCtx.of (NameScope.of pr l3 (read p m).program n f d) ia) n f d σ ρ φ =
      sourceSig (TCtx.of (NameScope.of pr l3 p n f d) ib) n f d σ ρ φ := by
  have ea : sourceSig (TCtx.of (NameScope.of pr l3 (read p m).program n f d) ia) n f d σ ρ φ =
      { params := d.header.params.map fun x =>
          (x.name, (paramMT (NameScope.of pr l3 (read p m).program n f d) x).subst σ ρ φ),
        results := d.header.results.map fun x =>
          (paramMT (NameScope.of pr l3 (read p m).program n f d) x).subst σ ρ φ,
        row := d.header.row } := rfl
  have eb : sourceSig (TCtx.of (NameScope.of pr l3 p n f d) ib) n f d σ ρ φ =
      { params := d.header.params.map fun x => (x.name, (paramMT (NameScope.of pr l3 p n f d) x).subst σ ρ φ),
        results := d.header.results.map fun x => (paramMT (NameScope.of pr l3 p n f d) x).subst σ ρ φ,
        row := d.header.row } := rfl
  rw [ea, eb]
  congr 1
  · apply List.map_congr_left
    intro x hx
    rw [paramAt E h (paramMem (List.mem_append_left _ hx))]
  · apply List.map_congr_left
    intro x hx
    rw [paramAt E h (paramMem (List.mem_append_right _ hx))]

variable {u0 : Modules.BoundUnit}

/-- A declaration of the module ends typing in the same state, locals and
bounds in the two programs. -/
theorem state_eq (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (T : Tables pr l3 p m) (O : Operations pr l3 p m) (hm : m ∈ p.unitModules) {f : FileId} {d : DeclView}
    (hd : (f, d) ∈ moduleDecls p m) :
    (typeDeclState (NameScope.of pr l3 (read p m).program m f d) ((read p m).inventory pr l3)).1 =
        (typeDeclState (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p)).1 ∧
      (typeDeclState (NameScope.of pr l3 (read p m).program m f d) ((read p m).inventory pr l3)).2.locals =
        (typeDeclState (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p)).2.locals ∧
      (typeDeclState (NameScope.of pr l3 (read p m).program m f d) ((read p m).inventory pr l3)).2.bounds =
        (typeDeclState (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p)).2.bounds := by
  have e := (typeDeclEq (retained_reads C L E T O hm (own_retained hd))).1
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

end Kernel.L3.ModuleInput
