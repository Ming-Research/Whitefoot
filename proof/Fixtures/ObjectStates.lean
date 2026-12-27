import Fixtures.SafetyControls
import Whitefoot.DescribeStatements

/-!
# Controls for a shared object's state (#2011)

The reader gives the byte no invariant here. The former requirement on an
unheld object (every value present meets the invariants) therefore holds
even if the store has the wrong width or no value at all.
-/

namespace Kernel.SafetyControls.ObjectStates

def live : Machine SourcePt :=
  { objects := [(([], 0), { kind := .shared, handles := 1 })] }

def stored (bits : Nat) : Machine SourcePt :=
  { live with store := { roots := [(.state ([], 0), .owned (.int bits false 4))] } }

def meets (m : Machine SourcePt) : Prop :=
  lendingReader.StateMeets lendingProgram m ([], 0) (MT.owned (.int 8 false))

theorem no_invariants (m : Machine SourcePt) (w : Owned) :
    InvariantsMet lendingSetting m.trace m.store (.state ([], 0)) w (MT.owned (.int 8 false)) := by
  intro c mem
  cases mem

example : meets (stored 8) := by
  refine fun _ => ⟨fun _ _ _ _ => ⟨.int 8 false 4, rfl⟩, fun w found => ?_⟩
  change some (Held.owned (.int 8 false 4)) = some (.owned w) at found
  cases found
  exact ⟨by decide +kernel, no_invariants (stored 8) (.int 8 false 4)⟩

/-- Presence alone accepts the wider integer. -/
example : (∃ w, (stored 16).store.get? ⟨.state ([], 0), []⟩ = some (.owned w)) ∧ ¬ meets (stored 16) := by
  refine ⟨⟨.int 16 false 4, rfl⟩, fun h => ?_⟩
  have typed := ((h (fun _ mem => by cases mem)).2 (.int 16 false 4) rfl).1
  exact absurd typed (by decide +kernel)

/-- With no value the implication about values holds vacuously. -/
example : ¬ meets live := by
  intro h
  obtain ⟨_, found⟩ := (h (fun _ mem => by cases mem)).1 { kind := .shared, handles := 1 } rfl rfl rfl
  cases found

/-- A strand holding the object can be between writes. -/
example : meets { live with strands := [{ id := [], frames := [], holding := [([], 0)] }] } := by
  intro unheld
  exact (unheld _ List.mem_cons_self List.mem_cons_self).elim

end Kernel.SafetyControls.ObjectStates
