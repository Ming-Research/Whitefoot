import Whitefoot.DescribeProof.ReferentVersions.UseBindings
import Whitefoot.DescribeProof.ReferentVersions.UseEvents
import Whitefoot.DescribeProof.ReferentVersions.UseTraces
import Whitefoot.DescribeProof.ReferentVersions.LocalEdits
import Whitefoot.DescribeProof.ReferentVersions.SourceVersions
import Whitefoot.DescribeProof.ReferentVersions.TrackedTargets
import Whitefoot.DescribeProof.ReferentVersions.SnapshotTargets
import Fixtures.ReferentCombinations

/-! # Direct uses and future uses through a copied reference (#2263) -/

namespace ParameterTargets

open Kernel Kernel.ReferentVersions

#print axioms source_versions
#print axioms OriginCases.trackedTargets
#print axioms snapshot_targets
#print axioms targets_of_changes
#print axioms ReferentVersionsAt.targets
#print axioms FixedUse.valid

#print axioms fixed_direct
#print axioms spare_selected
#print axioms spare_leave

#print axioms FixedUse.prefix_binding
#print axioms FixedUse.spare_declaration

#print axioms BindingAt.away
#print axioms FixedUse.events
#print axioms uses_of_events

#print axioms moves_apart
#print axioms valid_in_place
#print axioms valid_at_origin
#print axioms capture_root
#print axioms local_place
#print axioms capture_local_edit
#print axioms FixedUse.local_edits

private def slot : Place := .binding ([], 0) "slot"
private def refRoot : Root := .binding ([], 1) "p"
private def saved (ts keys : List Place) : History :=
  #[⟨[], .refBind refRoot ts ⟨none, keys⟩, [], false⟩]
private def takeSlot (update : Bool) : Access :=
  { kind := .consume, place := slot, updateTarget := update }

/-- Updating the selected slot preserves the reference. Taking it ends it. -/
example : MovesSpare (saved [slot] []) refRoot [.access (takeSlot true) none] := by
  intro i ts b last a v mem _
  have found : lastBind (saved [slot] []) refRoot = some (0, [slot], ⟨none, []⟩) := by decide
  rw [found] at last
  cases last
  cases List.mem_singleton.mp mem
  decide

example : ¬ MovesSpare (saved [slot] []) refRoot [.access (takeSlot false) none] := by
  intro moves
  have keep := moves 0 [slot] ⟨none, []⟩ (by decide) (takeSlot false) none List.mem_cons_self rfl
  exact (by decide : ¬ [slot].any (invalidates machineRel (.consume slot)) = false) keep.1

/-- An empty selection still depends on its selecting set. -/
example : ¬ MovesSpare (saved [] [slot]) refRoot [.access (takeSlot true) none] := by
  intro moves
  have keep := moves 0 [] ⟨none, [slot]⟩ (by decide) (takeSlot true) none List.mem_cons_self rfl
  exact (by decide : ¬ (RefSupport.mk none [slot]).endedBy (.write slot) = false) keep.2

end ParameterTargets
