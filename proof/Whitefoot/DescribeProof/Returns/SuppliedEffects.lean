module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
public import Whitefoot.DescribeProof.Returns.SuppliedRegions
public import Whitefoot.Prelude.Boundary
public import Whitefoot.OpTable
public import Whitefoot.StateRows

/-! # Write selections of the prelude's instantiated declarations -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open Prelude

/-- A single slot can only be written by an operation of the window table. -/
def suppliedSteps (name : String) : List RStep → Bool
  | [] | [.measure _] | [.part .filled] | [.part .free] => true
  | [.part .next] | [.part .last] => (windowRows.find? (·.op.spelling == name)).isSome
  | _ => false

private theorem written_steps : (Prelude.functions.all fun f =>
    f.effectRow.any fun row => row.all fun e => e.cat != .writes || suppliedSteps f.name e.steps) = true := by
  decide +kernel

/-- The same specialization supplies the reference parameter and the
classification needed to keep its write precise at the caller. -/
theorem specialized_write {name : String} {ts : List Ty} {cs : List CArg}
    {inv : Inventory} {ctx : List Bound} {s : Specialization} {e : Entry}
    (built : specializationOf name ts cs inv ctx = some s)
    (member : e ∈ s.fn.boundary.row) (write : e.cat = .writes) :
    suppliedSteps name e.steps = true ∧
    ∃ p ∈ s.fn.boundary.params, p.name = e.root ∧ p.mode ≠ .owned := by
  unfold specializationOf function? at built
  obtain ⟨f, found, atTypes⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨effects, refs⟩ := Function.instantiated_effects atTypes
  have ok := List.all_eq_true.mp written_steps f (List.mem_of_find?_eq_some found)
  rw [effects] at ok
  have named : f.name = name := by simpa using List.find?_some found
  have valid := List.all_eq_true.mp (show (s.fn.boundary.row.all fun x =>
    x.cat != .writes || suppliedSteps f.name x.steps) = true from ok) e member
  exact ⟨by simpa [write, named] using valid, refs e member⟩

/-- Only the three terminal cases of the program's region lookup are
needed. Subscript and field lookup may depend on the inventory. -/
structure TerminalRegions (read : Ty → List RStep → Option RowRegion) : Prop where
  whole : ∀ t, read t [] = some { path := [] }
  measure : ∀ t x, read t [.measure x] = some { path := [], selection := .measure x }
  part : ∀ t w, read t [.part w] = some { path := [], selection := .window (partWord w) }

/-- The reference ordinals used by the window table, in parameter order. -/
def referenceOrdinals (s : Specialization) : List (String × Nat) :=
  s.fn.boundary.params.zipIdx.filterMap fun (p, i) =>
    if p.mode == .owned then none else some (p.name, i)

theorem specialized_regions {name : String} {ts : List Ty} {cs : List CArg}
    {inv : Inventory} {ctx : List Bound} {s : Specialization} {op : Option String}
    {read : Ty → List RStep → Option RowRegion}
    (built : specializationOf name ts cs inv ctx = some s)
    (terminal : TerminalRegions read)
    (table : (referenceOrdinals s).isEmpty = false →
      (windowRows.find? (·.op.spelling == name)).isSome = true → op.isSome = true)
    {x : String} {r : RowRegion}
    (listed : (x, r) ∈ (s.fn.boundary.row.filter (·.cat == .writes)).filterMap fun e =>
      (((s.fn.boundary.params.map fun p => (p.name, p.type)).lookup e.root).bind
        (fun t => read t e.steps)).map (e.root, ·)) :
    SuppliedRegion op r := by
  obtain ⟨e, member, found⟩ := List.mem_filterMap.mp listed
  obtain ⟨member, write⟩ := List.mem_filter.mp member
  obtain ⟨shape, p, hp, _, ref⟩ := specialized_write built member (eq_of_beq write)
  obtain ⟨_, selected, eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  obtain ⟨t, _, atType⟩ := Option.bind_eq_some_iff.mp selected
  have refs : (referenceOrdinals s).isEmpty = false := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    have mem : (p.name, i) ∈ referenceOrdinals s :=
      List.mem_filterMap.mpr ⟨(p, i), List.mk_mem_zipIdx_iff_getElem?.mpr hi, by simp [ref]⟩
    exact List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem mem)
  generalize e.steps = steps at shape atType
  unfold suppliedSteps at shape
  split at shape
  · rw [terminal.whole] at atType
    cases atType
    exact .whole
  · rw [terminal.measure] at atType
    cases atType
    exact .measure _
  · rw [terminal.part] at atType
    cases atType
    exact .window _ (.inr rfl)
  · rw [terminal.part] at atType
    cases atType
    exact .window _ (.inr rfl)
  · rw [terminal.part] at atType
    cases atType
    exact .window _ (.inl (table refs shape))
  · rw [terminal.part] at atType
    cases atType
    exact .window _ (.inl (table refs shape))
  · contradiction

end Kernel.DescribeProof.Returns
