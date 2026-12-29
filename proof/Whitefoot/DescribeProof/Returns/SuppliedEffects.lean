import Whitefoot.DescribeProof.Returns.SuppliedRegions
import Whitefoot.Prelude.Boundary
import Whitefoot.OpTable

/-! # Write selections of the prelude's instantiated declarations -/

namespace Kernel.DescribeProof.Returns

open Prelude

/-- A single slot can only be written by an operation of the window table. -/
def suppliedSteps (name : String) : List RStep → Bool
  | [] | [.measure _] | [.part .filled] | [.part .free] => true
  | [.part .next] | [.part .last] => (windowRows.find? (·.op.spelling == name)).isSome
  | _ => false

private theorem written_steps : (Prelude.functions.all fun f =>
    f.effects.any fun row => row.all fun e => e.cat != .writes || suppliedSteps f.name e.steps) = true := by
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

end Kernel.DescribeProof.Returns
