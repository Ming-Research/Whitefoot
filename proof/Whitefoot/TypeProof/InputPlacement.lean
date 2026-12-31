module

public import Whitefoot.TypeProof.InputDeclReports
public import Whitefoot.TypeProof.InputQuestionReads
public import Whitefoot.TypeProof.InputQuestionScope

/-! # The TYPE-9 questions of a module's restricted input (#1662)

A declaration of the module asks the same TYPE-9 questions in the restricted
input and in the original program, and where the restricted inventory
refuses none of them, neither does the original one: every type a question
places names only nominals the two inventories agree on. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView)
open InputTyping (PlaceReads typeDeclEq questions_eq questions_known paramMem fieldMem)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId} {u0 : Modules.BoundUnit}

/-- `PlaceReads` for a retained declaration. -/
theorem place_reads (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) :
    PlaceReads (key p m) (NameScope.of pr l3 (read p m).program n f d)
      (NameScope.of pr l3 p n f d) where
  header := fun _ hx => paramAt E h (paramMem hx)
  headerKnown := fun _ hx => header_known C L h hx
  fields := fun fl hf => by
    rw [elabTy!_declared, elabTy!_declared, (E.scopes n f d h).2.2.2.1 fl hf]
  fieldsKnown := fun _ hf => bang_written C L h (fieldMem hf)
  raw := rawExchanges_agree C L hm h id
  rawKnown := rawExchanges_known C L h
  sites := fun _ _ hc _ _ hx hy => callTypeSites_agree C L hm h hc hx hy

theorem placement_reports (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (T : Tables pr l3 p m) (O : Operations pr l3 p m) (hm : m ∈ p.unitModules) :
    PlacementReportsAgree pr l3 p m := by
  intro f d hd
  have ret : retained p m m f d := own_retained hd
  have R := retained_reads C L E T O hm ret
  have Q := place_reads C L E hm ret
  obtain ⟨state, hsc, hinv, known⟩ := typeDeclEq R
  dsimp only
  rw [state]
  dsimp only
  generalize (typeDeclState (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p)).2 = cx
    at hsc hinv known ⊢
  rw [← hsc, ← hinv] at R
  rw [← hsc] at Q
  have same := questions_eq R known Q
  have placed := questions_known R known Q
  rw [hsc] at same placed
  rw [same]
  exact ⟨rfl, InputInventory.placementReports_carry (agree T) placed⟩

end Kernel.L3.ModuleInput

namespace Kernel

/-- A module's restricted input asks the original's TYPE-9 questions, and its
placement passing carries to the original program. -/
theorem modulePlacementReports : ModulePlacementReports :=
  fun _ _ _ _ C _ hm L E T _ O => L3.ModuleInput.placement_reports C L E T O hm

end Kernel
