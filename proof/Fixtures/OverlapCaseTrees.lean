import Whitefoot.ConcurrencyProof.LaunchAccesses
import Whitefoot.OverlapCasePremisesWalk
import Fixtures.ConcurrencyLemmas
import Fixtures.OverlapCase

/-!
# The two trees' statements on the first case of automatic overlap

Part L12's statements that #918 (an overlap's results are the in-order ones)
and #1031 (a taken member is never stuck) prove for every code each have a
form in `ConcurrencyPremises.lean` and `ConcurrencyLemmas.lean`, on the
library's forms of the premises (`Whitefoot/PremiseForms.lean`), that decides
it on any code. Each `#guard` here runs such a form on `overlapCaseCode`,
the code of `tests/conformance/cases/par1-pos-two-calls-write-two-bindings.wf`
with the site its judgment derives, and fails the build where the form is
false. The environments are the choice that overlaps nothing (`{}`), the one
that takes the site (`overlapTaken`), and the two with orders that name the
end of the execution, the case's one host effect (`endsIn`): the statements
about finals take orders that cover them (`OrdersCover`), and under orders
all open no final is covered. The views' places are read by `sitePlace?`,
which is the denotation `siteDenotes` the statements read
(`sitePlace_eq_some_iff`).

The case has no object, no pending step, no member that starts a site of its
own and no accumulated cell, so the forms of the statements about those
decide nothing here; the first guards show it.
`research/investigations/places-and-progress/OVERLAP-CASE.md` gives each
statement of the two trees with whether the case reaches it and the form
that decides it; `Whitefoot/OverlapCasePremises.lean` proves the per-machine
premises on the case, and `Fixtures/PremiseForms.lean` runs their forms.
-/

namespace OverlapCaseTrees

open Kernel Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas

/-- A code's sites as the forms read them: its views, and the place each
view's place stands for. -/
def sitesFor (c : SiteCode) : SitesOf SitePlace := { view := c.views, place := sitePlace? }

/-- The case's sites, those its premises are proved with
(`Whitefoot/OverlapCasePremises.lean`). -/
def caseSites : SitesOf SitePlace := overlapCaseSitesOf

/-- Orders that name the case's one host effect, the end of the execution,
under the choice `taken` at every site. -/
def endsIn (taken : Bool) : Env :=
  { inputs := { hostOrder := [[]], firstEnd := [[]] }, overlap := fun _ _ => taken }

/-! ## What the executions reach

Under both choices: no strand is stuck and no trace races; no machine has
an object, and each step a strand owes is the release of a value with no
handle, which an assignment displaced and which is of the class objects; every member is the root's, so no member starts a site of its own
and none waits at a join; the taken choice takes the site. -/

/-- Whether each step a strand owes is the release of a value with no handle. -/
def owesHandleFree (m : Machine SourcePt) : Bool :=
  m.strands.all fun st => st.pending.all fun
    | .release p walk =>
      match m.store.get? p with
      | some (.owned v) => v.handles.isEmpty && (walk v).isEmpty
      | _ => false
    | _ => false

#guard Probe.Determinism.safe overlapCaseCode ({} : Env).unordered 20
#guard Probe.Determinism.safe overlapCaseCode overlapTaken.unordered 20
#guard (machinesOf overlapCaseCode {}).all fun m => m.objects.isEmpty
#guard (machinesOf overlapCaseCode overlapTaken).all fun m => m.objects.isEmpty
#guard (machinesOf overlapCaseCode {}).all owesHandleFree
#guard (machinesOf overlapCaseCode overlapTaken).all owesHandleFree
#guard (machinesOf overlapCaseCode {}).all fun m => m.members.all fun (_, k) => k.origin.isEmpty
#guard (machinesOf overlapCaseCode overlapTaken).all fun m => m.members.all fun (_, k) => k.origin.isEmpty
#guard (machinesOf overlapCaseCode overlapTaken).any fun m => m.members.any (·.2.taken)

-- The launch source still admits in-order facts under either choice.
-- The first member record distinguishes an in-order launch from a taken one.
def firstLaunch (env : Env) (taken : Bool) : Bool :=
  (machinesOf overlapCaseCode env).any fun m =>
    m.members.isEmpty && (stepsFrom overlapCaseCode env m).any fun (_, next) =>
      !next.members.isEmpty && next.members.all fun x => x.2.taken == taken

#guard firstLaunch {} false
#guard firstLaunch overlapTaken true

private theorem reachedInWalk {env : Env} {m n : Machine SourcePt} {fuel : Nat}
    (reach : Reaches overlapCaseCode env (Machine.start overlapCaseCode) m)
    (mem : n ∈ Probe.ConcurrencyPremises.passed overlapCaseCode env fuel m) :
    Reaches overlapCaseCode env (Machine.start overlapCaseCode) n := by
  induction fuel generalizing m with
  | zero =>
    obtain rfl := List.mem_singleton.mp mem
    exact reach
  | succ fuel ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact reach
    obtain ⟨u, next, path⟩ := List.mem_flatMap.mp later
    obtain ⟨src, _, step⟩ := List.mem_filterMap.mp next
    exact ih (reach.tail (s := src) step) path

-- Apply the coverage theorem with a taken child at the destination.
example (hit : firstLaunch overlapTaken true = true) {Q : Type} (V : Views Q) (den : Denotes Q) :
    ∃ m : Machine SourcePt, Reaches overlapCaseCode overlapTaken (Machine.start overlapCaseCode) m ∧
      ¬ NoneTaken m ∧ CoveredIn V den m := by
  obtain ⟨u, mem, ok⟩ := List.any_eq_true.mp hit
  obtain ⟨empty, next⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨⟨src, m⟩, edge, taken⟩ := List.any_eq_true.mp next
  obtain ⟨s, _, hs⟩ := List.mem_filterMap.mp edge
  obtain ⟨v, step, eq⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have reach := reachedInWalk (env := overlapTaken) (fuel := 40) (.refl _) mem
  have none : NoneTaken u := by
    intro x hx
    simp [List.isEmpty_iff.mp empty] at hx
  refine ⟨_, reach.tail (s := s) step, ?_, LaunchAccesses.coveredAfterNone reach step none⟩
  intro no
  obtain ⟨nonempty, all⟩ := Bool.and_eq_true _ _ |>.mp taken
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (show v.members ≠ [] from by
    intro h
    simp [h] at nonempty)
  have yes : x.2.taken = true := List.all_eq_true.mp all x hx
  exact Bool.noConfusion ((no x hx).symm.trans yes)

-- Joining the children does not restore NoneTaken.
#guard (machinesOf overlapCaseCode overlapTaken).any fun m =>
  !m.members.isEmpty && m.members.all fun x =>
    x.2.taken && m.trace.any fun e =>
      match e.kind with
      | .join child => child == x.1
      | _ => false

#guard (classesOf overlapCaseCode overlapTaken).contains .rows
#guard (classesOf overlapCaseCode overlapTaken).contains .sites
#guard (classesOf overlapCaseCode overlapTaken).contains .objects
#guard (classesOf overlapCaseCode {}).contains .objects

/-! ## The frame statements and the invariants

`FrameWrites`, `FrameRecords` (#1197), `MembersJoinedByStarter`,
`HolderPrefixesMembers`, `ReferencesStayInContext` and `HeldObjectsLive`
(#827), with the premises `RowsStayLocalIn` and `HandlesCountedIn` they
take, at every machine. -/

#guard framesAndInvariants overlapCaseCode {}
#guard framesAndInvariants overlapCaseCode overlapTaken

/-! ## The exchange (#918, #832)

`StepsExchangeDiamond`, `StepsExchange`, `AlikeRespectsSteps` and
`FrameRepeats` (#824-#826) at every state under every order open, with
pairs of independent steps and of repeated reads to compare, and
`OrdersReadBack` on every schedule. -/

#guard exchangesHold overlapCaseCode {} 20
#guard exchangesHold overlapCaseCode overlapTaken 20
#guard independentPairs overlapCaseCode overlapTaken.unordered 20 != 0
#guard repeatPairs overlapCaseCode overlapTaken.unordered 20 != 0
#guard readBackHolds overlapCaseCode {} overlapCaseWalkSteps
#guard readBackHolds overlapCaseCode overlapTaken overlapCaseWalkSteps

/-! ## The premises of the simulation statements

`SitesFaithfulIn` at the choice, `RowsStayLocalIn`, `HandlesCountedIn` and
the cells' part of `CellsLawfulIn` at every machine, and `CoveredIn` at every
final, under each environment. With views whose places stand for nothing, no
member's access is covered. -/

#guard premisesHold overlapCaseCode.judges caseSites overlapCaseCode {}
#guard premisesHold overlapCaseCode.judges caseSites overlapCaseCode overlapTaken
#guard premisesHold overlapCaseCode.judges caseSites overlapCaseCode (endsIn true)
#guard premisesHold overlapCaseCode.judges caseSites overlapCaseCode (endsIn false)

/-- Sites whose places stand for nothing: no access of a member is covered. -/
def noPlaces : SitesOf SitePlace := { caseSites with place := fun _ _ _ _ => none }

#guard !premisesHold overlapCaseCode.judges noPlaces overlapCaseCode overlapTaken

/-! ## The simulation (#918, #833, #834)

`TakenReordersToSerial`, `LateStepsLeave` (with no late step, every member
having completed) and `SerialMatchesInOrder` (b), with the conclusions of
`PermissionKeepsInOrder` (b) and `HostEffectsFollowSharedState`, at every
final of the taken choice; `SerialMatchesInOrder` (a), with
`PermissionKeepsInOrder` (a), at every final that overlaps nothing.
`NonCompletingIteration` has no instance: every final that the host did not
terminate is settled (`overlapCaseSettled`). -/

#guard piecesHold overlapCaseCode.judges caseSites overlapCaseCode (endsIn true)
#guard inOrderMatched overlapCaseCode (endsIn true)
#guard inOrderMatched overlapCaseCode (endsIn false)

-- The later member now reads what its sibling writes. Every final
-- races (checked independently in OverlapCase.lean), leaving no final
-- that satisfies takenFaithfulB.
#guard !piecesHold (OverlapCaseProbe.forced operandReadSource).judges
  (sitesFor (OverlapCaseProbe.forced operandReadSource)) (OverlapCaseProbe.forced operandReadSource)
  (endsIn true)
-- The control whose calls write one binding, forced: its finals race, so
-- none meets the premises.
#guard !piecesHold (OverlapCaseProbe.forced sameBindingSource).judges
  (sitesFor (OverlapCaseProbe.forced sameBindingSource)) (OverlapCaseProbe.forced sameBindingSource)
  (endsIn true)

/-! ## Taken members (#1031)

`ObligationsSound` and `TakenMemberStepsDefined` (#917) under both choices;
with views whose places stand for nothing, the obligations are not sound. -/

#guard obligationsSoundB overlapCaseCode.judges caseSites overlapCaseCode overlapTaken
#guard obligationsSoundB overlapCaseCode.judges caseSites overlapCaseCode {}
#guard takenMembersDefined overlapCaseCode.judges caseSites overlapCaseCode overlapTaken
#guard !obligationsSoundB overlapCaseCode.judges noPlaces overlapCaseCode overlapTaken

/-! `MemberPlaceFrame` (#1118) at every machine under both choices. The
control pairs a machine with a successor whose `left` was set to another
value by no event: the form is false of it. -/

#guard (machinesOf overlapCaseCode overlapTaken).all (placeFrameAt overlapCaseCode overlapTaken)
#guard (machinesOf overlapCaseCode {}).all (placeFrameAt overlapCaseCode {})

/-- A successor of `m` with `left` set to 7, which no event of the step
names. -/
def leftChanged (m : Machine SourcePt) : Machine SourcePt :=
  { m with store := m.store.setRoot overlapCaseLeft.root (some (.owned (.int 64 false 7))) }

#guard (machinesOf overlapCaseCode overlapTaken).any fun m =>
  (stepsFrom overlapCaseCode overlapTaken m).any fun (_, m') =>
    (m'.store.root? overlapCaseLeft.root).isSome && !placeFrameStep m (leftChanged m')

/-! A position of every taken member at every machine of every execution
(`MemberPrefixesMatch` #1035, with `MemberPlacesStable`'s agreement #1032,
which `MemberPlaceSources` #1120 and `MemberOrdinaryPlaces` #1121 compose to),
with pairs to compare. -/

#guard membersMatched overlapCaseCode overlapTaken 20
#guard matchedPairs overlapCaseCode overlapTaken 20 != 0

end OverlapCaseTrees
