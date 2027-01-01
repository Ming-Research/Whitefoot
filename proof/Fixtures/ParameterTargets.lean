import Whitefoot.DescribeProof.ReferentVersions.UseBindings
import Whitefoot.DescribeProof.ReferentVersions.UseEvents
import Whitefoot.DescribeProof.ReferentVersions.UseTraces
import Whitefoot.DescribeProof.ReferentVersions.LocalEdits
import Whitefoot.DescribeProof.ReferentVersions.SourceVersions
import Fixtures.ReferentCombinations

/-! # Direct uses and future uses through a copied reference (#2263) -/

namespace ParameterTargets

open Kernel Kernel.ReferentVersions

-- Both restrictions are on this program alone. No fact of another program, and none of
-- its own calls or loops, is asked for.
example {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (covered : StepStaysCovered) (roots : SourceRootsTyped) (ways : EveryDescribed KeepsWays)
    (selects : ReferencesSelect) (refs : ReferentsTyped) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (lengths : R.NoLengthReferences src) (entries : R.NoEntrySelections src)
    (so : DescribedSoFar (R := R) src env start received m prior) :
    ReferentVersionsHeld R src env start m prior ∧ ReferentContentsHeld R src env start m prior ∧
      TargetVersionsThere R src env start m prior :=
  have both := source_versions covered roots ways selects refs h free lengths entries so
  ⟨both.1, both.2.1, source_targets covered roots ways selects refs h free lengths entries so⟩

#print axioms source_cuts
#print axioms source_versions
#print axioms source_targets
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
