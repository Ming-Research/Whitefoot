module

public import Whitefoot.Interpreter

/-!
# The two kinds of machines a parallel group leaves

An execution runs the members of a group in order on the strand that reached
it, or takes the group's permission and runs them as strands of their own
[PAR-1]. The machine keeps a record of every member begun, so it says which of
the two its execution did.
-/

@[expose] public section


namespace Kernel

/-- An execution up to the machine took a group's permission, whose members
are strands of their own. -/
def MembersOverlapped {P : Type} (m : Machine P) : Prop := ∃ x ∈ m.members, x.2.taken = true

/-- Each machine is of one of the two kinds. -/
theorem memberKinds {P : Type} (m : Machine P) : NoneTaken m ∨ MembersOverlapped m := by
  by_cases taken : ∃ x ∈ m.members, x.2.taken = true
  · exact .inr taken
  · refine .inl fun x hx => ?_
    cases h : x.2.taken with
    | false => rfl
    | true => exact absurd ⟨x, hx, h⟩ taken

end Kernel
