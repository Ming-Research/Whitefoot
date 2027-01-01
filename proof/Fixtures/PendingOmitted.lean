import Fixtures.PendingEntry
import Fixtures.PendingViews

/-! # The pending case without the call's declaration [PAR-1, EFF-5]

`put` writes the element it is passed, and the member that calls it declares
that write. On the one execution, a reading whose first member of the nested
group declares nothing, or declares the assignment's accesses, is no reading of
what its members contribute (`omitted_fails`, `misattributed_fails`). The call
has entered and has made no access, so what fails is not the listing of an
access. -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites CallProof

attribute [local instance] SourceNaming.naming
attribute [local instance] PointReading.own
attribute [-instance] instPointReadingSourcePt

theorem call_member : ((ms 16).members.any fun x => x.1 == [2, 0] && x.2.index == 0 && x.2.taken) = true := by
  decide +kernel

theorem call_begun : ∀ e ∈ news, e.2.2 = ([2, 0], 0) → e.1 = 11 := by decide +kernel

theorem call_contributes : ((nodeContributes prog workBody 7).any fun x =>
    x.path.root == .refParam "a" && !x.path.steps.any RStep.isBelow) = true := by decide +kernel

/-- What the call contributes starts at the parameter `a` of `work`. A reading
in which the member that makes it declares no place there does not read it. -/
theorem declaration_needed {Q : Type} {reads : LaunchReading SourcePt Q String}
    (lacks : ∀ g, head (ms 11) [2] = some g → ∀ a ∈ ((reads.views g.point).member 0).accesses, ∀ q loc,
      a.place = some q → reads.loc g.point q = some loc → loc.known.root ≠ .refParam "a") :
    ¬ ContributionsAt prog termCode env real reads ms 16 := by
  intro listed
  obtain ⟨⟨y, key⟩, mem, ok⟩ := List.any_eq_true.mp call_member
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨rfl, index⟩, taken⟩ := ok
  obtain ⟨j, st, g, members, cells, next, L⟩ := member_launched run_to mem taken
  obtain ⟨_, new, at_⟩ := begins_at L.begins.begins L.begins.lt
  obtain rfl : j = 11 := call_begun _ new rfl
  obtain ⟨sp, fr, begins, act, node, _⟩ := entry_begins
  obtain ⟨x, hx, ok⟩ := List.any_eq_true.mp call_contributes
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨root, flat⟩ := ok
  have res : (real.states "work" 7).resolve x.path = some (.path ⟨x.path.root, x.path.steps.map placed⟩) := by
    show StepwisePaths.exactly placed x.path = _
    unfold StepwisePaths.exactly
    rw [flat]
    rfl
  obtain ⟨a, ha, q, loc, v, _, _, _, place, resolved, _, same⟩ := listed _ _ _ _ _ _ _ _ L 12 _ _ _ _ _ _ _ _ "a" _
    (by decide) (by decide) begins.running (by rw [act]; exact .self) node hx (.inl root) res
  rw [show key.index = 0 from index] at ha
  exact lacks g at_ a ha q loc place resolved ((reads_root same).symm.trans root)

/-- The source's reading with other members at each site. -/
noncomputable def withMembers (members : SourcePt → List (Member SitePlace)) : LaunchReading SourcePt SitePlace String :=
  { view with views := fun pt => .run (members pt) }

theorem omitted_fails : ¬ ContributionsAt prog termCode env real
    (withMembers fun pt => [{ accesses := [] }, (shown pt).member 1]) ms 16 :=
  declaration_needed fun _ _ _ mem => absurd mem List.not_mem_nil

/-- The assignment names the other parameter. -/
theorem assignment_elsewhere : ((head (ms 11) [2]).any fun g => ((shown g.point).member 1).accesses.all fun a =>
    a.place.all fun q => q.loc.known.root != .refParam "a") = true := by decide +kernel

theorem misattributed_fails : ¬ ContributionsAt prog termCode env real
    (withMembers fun pt => [(shown pt).member 1, (shown pt).member 1]) ms 16 := by
  refine declaration_needed fun g at_ a mem q loc place resolved => ?_
  have all := assignment_elsewhere
  rw [at_] at all
  have one := List.all_eq_true.mp (show (((shown g.point).member 1).accesses.all fun a =>
    a.place.all fun q => q.loc.known.root != .refParam "a") = true from all) a mem
  rw [place] at one
  obtain rfl : q.loc = loc := Option.some.inj resolved
  exact bne_iff_ne.mp one

#print axioms omitted_fails
#print axioms misattributed_fails

end MemberProbe.CopyCases.Pending
