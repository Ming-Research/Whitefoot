module

public import Whitefoot.TypeProof.ArgumentChildren
public import Whitefoot.TypeProof.ArgumentRoots

/-! # TYPE-8 inside function signatures

A header type and a nested signature's type are judged by one function
(`headerType8Faults`), so neither has a form without a placement among its
arguments where the declaration reports nothing. -/

@[expose] public section


namespace Kernel.L3.ArgumentExpansion

open Modules (TyW WTok Site)
open SourceRecord (arguments)
variable {sc : NameScope} {parent : Site} {w : TyW}

/-- A run below the outer token. A reference parameter may itself be a run,
including a contiguous run with a single child. -/
def NestedRun (sc : NameScope) (w : TyW) : Prop :=
  ∃ ws : List TyW, w.tail = ws.flatten ∧ (∀ v ∈ ws, arguments 1 v = true) ∧
    ∃ v ∈ ws, RunPath sc none v

theorem Clean.signature (h : Clean sc) {p : Modules.Param} {result : Bool}
    (mem : (parent, p, result) ∈ sc.d.signatureTypeRoots)
    {t : Ty} (form : formTy sc none parent p.ty = .ok t) :
    argumentForms (Inventory.ofProgram sc.pr sc.l3 sc.p) t = [] := by
  obtain ⟨j, get⟩ := List.mem_iff_getElem?.mp mem
  have all := h.forms
  simp only [writtenType8Faults, List.append_eq_nil_iff] at all
  have check := List.flatMap_eq_nil_iff.mp all.1.1.2 (j, parent, p, result) (indexed_iff.mpr get)
  simp only [List.map_eq_nil_iff, signatureType8Faults, form] at check
  exact TypingState.arguments_of_type8 (TypingState.type8_of_header check)

/-- All header rows forbid a form without a placement below the outer
token. -/
theorem Clean.header_arguments (h : Clean sc) (mem : (none, w, parent) ∈ headerTypes sc.d)
    {t : Ty} (read : shapeTy sc none parent w = .ok t) :
    argumentForms (Inventory.ofProgram sc.pr sc.l3 sc.p) t = [] := by
  simp only [headerTypes, List.mem_append] at mem
  rcases mem with (((parameters | signatures) | fields) | constant)
  · obtain ⟨p, hp, eq⟩ := List.mem_map.mp parameters
    cases eq
    exact argumentForms_written read fun u form => TypingState.parameter_forms h.types hp form
  · obtain ⟨⟨site, p, result⟩, hp, eq⟩ := List.mem_map.mp signatures
    cases eq
    exact argumentForms_written read fun u form => h.signature hp form
  · obtain ⟨f, hf, eq⟩ := List.mem_map.mp fields
    cases eq
    have placed := noPlaceForms_written read fun u form => TypingState.field_forms h.types hf form
    exact Classical.byContradiction fun bad =>
      Unrepresented.unplaced (.inr bad) placed
  · split at constant
    · contradiction
    rename_i nonempty
    cases List.mem_singleton.mp constant
    have all := h.forms
    simp only [writtenType8Faults, List.append_eq_nil_iff] at all
    have ok := all.2
    refine argumentForms_written read fun u form => ?_
    simp only [nonempty, Bool.false_eq_true, ↓reduceIte, form, List.map_eq_nil_iff] at ok
    exact TypingState.arguments_of_type8 ok

end Kernel.L3.ArgumentExpansion
