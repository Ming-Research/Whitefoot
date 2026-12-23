import Whitefoot.TypeProof.ArgumentChildren
import Whitefoot.TypeProof.ArgumentRoots

/-! # TYPE-8 inside function signatures

The signature walk descends through names and skips raw functions.
Complete earlier siblings guarantee the walk reaches the selected item
with its original suffix, even when a sibling is a function. -/

namespace Kernel.L3.ArgumentExpansion

open Modules (TyW WTok Site)
open SourceRecord (arguments)
variable {sc : NameScope} {inv : Inventory} {root tok fuel : Nat} {parent : Site}
    {w pre tail : TyW} {ws : List TyW}

namespace SignatureForms

private theorem skip {n : Nat} (full : arguments n pre = true)
    (room : (pre ++ tail).length ≤ fuel)
    (clear : signatureType8Faults.nested sc inv root parent tok (pre ++ tail) fuel = []) :
    ∃ pos steps, tail.length ≤ steps ∧
      signatureType8Faults.nested sc inv root parent pos tail steps = [] := by
  induction fuel generalizing pre tok n with
  | zero =>
    rw [List.length_append] at room
    exact ⟨tok, 0, by omega, rfl⟩
  | succ fuel ih =>
    cases pre with
    | nil => exact ⟨tok, fuel + 1, room, clear⟩
    | cons x pre =>
      rw [List.cons_append, List.length_cons] at room
      have left := Nat.le_of_succ_le_succ room
      cases n with
      | zero => simp [arguments] at full
      | succ n =>
        cases x with
        | run => simp [arguments] at full
        | fnArg q k a =>
          rw [arguments, Bool.and_eq_true] at full
          obtain ⟨items, rest, read, len, _, later, each⟩ := Prefix.split
            (m := n) (n := a + k) full.2 (Nat.lt_succ_self _)
          have part := Selection.partition_items read
          subst pre
          rw [List.append_assoc, List.length_append] at left
          have resume := Prefix.replay (fuel := (items.flatten ++ (rest ++ tail)).length + 1)
            each (by rw [List.length_append]; omega) (rest ++ tail)
          rw [len] at resume
          simp only [List.cons_append, List.append_assoc, signatureType8Faults.nested, resume] at clear
          exact ih later (by omega) clear
        | prim | name | const =>
          all_goals
            simp only [arguments, Bool.and_eq_true] at full
            simp only [List.cons_append, signatureType8Faults.nested, List.append_eq_nil_iff] at clear
            exact ih full.2 left clear.2

private theorem reach (each : ∀ v ∈ ws, arguments 1 v = true) (mem : w ∈ ws)
    (room : (ws.flatten ++ tail).length ≤ fuel)
    (clear : signatureType8Faults.nested sc inv root parent tok (ws.flatten ++ tail) fuel = []) :
    ∃ pos steps after, (w ++ after).length ≤ steps ∧
      signatureType8Faults.nested sc inv root parent pos (w ++ after) steps = [] := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem mem
  have full := Prefix.complete (ws := left) (fun v h => each v (List.mem_append_left _ h))
  simp only [List.flatten_append, List.flatten_cons, List.append_assoc] at room clear
  obtain ⟨pos, steps, enough, ok⟩ := skip full room clear
  exact ⟨pos, steps, right.flatten ++ tail, enough, ok⟩

private theorem excludes (path : RunPath sc none w) (full : arguments 1 w = true)
    (room : (w ++ tail).length ≤ fuel)
    (clear : signatureType8Faults.nested sc inv root parent tok (w ++ tail) fuel = []) :
    False := by
  induction path generalizing fuel tok tail with
  | @here q k rest b t ok =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      let item : TyW := .name q k :: rest
      have each : ∀ v ∈ [item], arguments 1 v = true := by
        intro v h
        rw [List.mem_singleton.mp h]
        exact full
      have one : takeItems ((item ++ tail).length + 1) 1 (item ++ tail) = some ([item], tail) := by
        simpa using Prefix.replay (fuel := (item ++ tail).length + 1) each
          (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]; omega) tail
      simp only [item, List.cons_append] at one
      simp only [List.cons_append, signatureType8Faults.nested, List.append_eq_nil_iff] at clear
      have absent := clear.1
      rw [one] at absent
      obtain ⟨u, form, rel⟩ := form_of_shape (ok (sc.d.sitesAt root tok parent).argument)
      have run : ∃ e, u = .run b e := by
        rcases rel with rfl | same
        · exact ⟨t, rfl⟩
        · obtain ⟨e, eq, _⟩ := run_of_strip same
          exact ⟨e, eq⟩
      obtain ⟨e, rfl⟩ := run
      cases b <;>
        simp [form, type8Fault, rowOf, Rows.runSlice, Rows.runPaged] at absent
  | @child q items item each mem _ ih =>
    rw [List.cons_append, List.length_cons] at room
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.cons_append, signatureType8Faults.nested, List.append_eq_nil_iff] at clear
      obtain ⟨pos, steps, rest, enough, valid⟩ :=
        reach each mem (Nat.le_of_succ_le_succ room) clear.2
      exact ih (each item mem) enough valid

end SignatureForms

/-- Only a nested run is forbidden here. A reference parameter may
itself be a run, including a contiguous run with a single child. -/
def NestedRun (sc : NameScope) (w : TyW) : Prop :=
  ∃ ws : List TyW, w.tail = ws.flatten ∧ (∀ v ∈ ws, arguments 1 v = true) ∧
    ∃ v ∈ ws, RunPath sc none v

theorem Clean.signature (h : Clean sc) {p : Modules.Param} {result : Bool}
    (mem : (parent, p, result) ∈ sc.d.signatureTypeRoots)
    {t : Ty} (read : shapeTy sc none parent p.ty = .ok t)
    (bad : argumentForms (Inventory.ofProgram sc.pr sc.l3 sc.p) t ≠ [])
    (path : NestedRun sc p.ty) : False := by
  obtain ⟨j, get⟩ := List.mem_iff_getElem?.mp mem
  have all := h.forms
  simp only [writtenType8Faults, List.append_eq_nil_iff] at all
  have check := List.flatMap_eq_nil_iff.mp all.1.1.2 (j, parent, p, result) (indexed_iff.mpr get)
  obtain ⟨u, form, rel⟩ := form_of_shape read
  have bad' : argumentForms (Inventory.ofProgram sc.pr sc.l3 sc.p) u ≠ [] :=
    fun clear => bad ((argumentForms_shape rel).mp clear)
  simp only [List.map_eq_nil_iff, signatureType8Faults, form, List.isEmpty_iff, bad',
    ↓reduceIte, List.append_eq_nil_iff] at check
  obtain ⟨ws, eq, each, v, hv, inside⟩ := path
  have nested := check.2
  rw [eq] at nested
  have original : ws.flatten ++ ([] : TyW) = ws.flatten := List.append_nil _
  obtain ⟨pos, steps, rest, enough, valid⟩ := SignatureForms.reach
    (sc := sc) (inv := Inventory.ofProgram sc.pr sc.l3 sc.p)
    (root := sc.d.constHeaderPrefix.length + j) (parent := parent) (tok := 1)
    (tail := []) (fuel := ws.flatten.length) each hv (by rw [original]; exact Nat.le_refl _)
    (by rw [original]; exact nested)
  exact SignatureForms.excludes inside (each v hv) enough valid

/-- All header rows forbid a run below the outer token. Parameter,
result and field checks operate on the elaborated type. A signature
also needs the original path, because it reports at the child site. -/
theorem Clean.header_arguments (h : Clean sc) (mem : (none, w, parent) ∈ headerTypes sc.d)
    {t : Ty} (read : shapeTy sc none parent w = .ok t) (path : NestedRun sc w) :
    argumentForms (Inventory.ofProgram sc.pr sc.l3 sc.p) t = [] := by
  simp only [headerTypes, List.mem_append] at mem
  rcases mem with (((parameters | signatures) | fields) | constant)
  · obtain ⟨p, hp, eq⟩ := List.mem_map.mp parameters
    cases eq
    exact argumentForms_written read fun u form => TypingState.parameter_forms h.types hp form
  · obtain ⟨⟨site, p, result⟩, hp, eq⟩ := List.mem_map.mp signatures
    cases eq
    exact Classical.byContradiction fun bad => h.signature hp read bad path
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
