import Fixtures.ConcurrencyLemmas
import Fixtures.OverlapCase

/-!
# Probe for item #1230: the deciders of part L12's statements on the first case of automatic overlap

Each `#guard` runs a decider of `ConcurrencyPremises.lean` or
`ConcurrencyLemmas.lean`, made generic over the code, on
`tests/conformance/cases/par1-pos-two-calls-write-two-bindings.wf` with the
site its judgment derives. A temporary probe of the research before the plan.
-/

namespace OverlapCaseTrees

open Kernel Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas

/-- The place a view's place stands for at a site the root's first
activation reaches (`siteDenotes`), as a function. -/
def casePlace : StrandId → Nat → Nat → SitePlace → Option Place
  | [], _, _, ⟨.binding r, []⟩ => some (Place.binding ([], 0) r)
  | _, _, _, _ => none

/-- A code's sites as the deciders read them. -/
def sitesFor (c : SiteCode) : SitesOf SitePlace := { view := c.views, place := casePlace }

/-- The case's sites. -/
def caseSites : SitesOf SitePlace := sitesFor overlapCaseCode

/-- Orders that name the case's one host effect, the end of the execution,
under the choice `taken` at every site. -/
def endsIn (taken : Bool) : Env :=
  { inputs := { hostOrder := [[]], firstEnd := [[]] }, overlap := fun _ _ => taken }

/-! ## What the executions reach -/

#guard Probe.Determinism.safe overlapCaseCode ({} : Env).unordered 20
#guard Probe.Determinism.safe overlapCaseCode overlapTaken.unordered 20
#guard (machinesOf overlapCaseCode overlapTaken).all fun m => m.objects.isEmpty
#guard (machinesOf overlapCaseCode overlapTaken).all fun m => m.strands.all (·.pending.isEmpty)
#guard (machinesOf overlapCaseCode overlapTaken).all fun m => m.members.all fun (_, k) => k.origin.isEmpty
#guard (machinesOf overlapCaseCode overlapTaken).any fun m => m.members.any (·.2.taken)
#guard (classesOf overlapCaseCode overlapTaken).contains .rows
#guard (classesOf overlapCaseCode overlapTaken).contains .sites
#guard !(classesOf overlapCaseCode overlapTaken).contains .objects
#guard !(classesOf overlapCaseCode {}).contains .objects

/-! ## Frames and invariants (#824-#827, #1197) -/

#guard framesAndInvariants overlapCaseCode {}
#guard framesAndInvariants overlapCaseCode overlapTaken

/-! ## The exchange (#832) -/

#guard exchangesHold overlapCaseCode {} 20
#guard exchangesHold overlapCaseCode overlapTaken 20
#guard independentPairs overlapCaseCode overlapTaken.unordered 20 != 0
#guard repeatPairs overlapCaseCode overlapTaken.unordered 20 != 0
#guard readBackHolds overlapCaseCode {} 14
#guard readBackHolds overlapCaseCode overlapTaken 14

/-! ## The premises' forms -/

#guard premisesHold overlapCaseCode.judges caseSites overlapCaseCode {}
#guard premisesHold overlapCaseCode.judges caseSites overlapCaseCode overlapTaken
#guard premisesHold overlapCaseCode.judges caseSites overlapCaseCode (endsIn true)
#guard premisesHold overlapCaseCode.judges caseSites overlapCaseCode (endsIn false)

/-- Sites whose places stand for nothing: no access of a member is covered. -/
def noPlaces : SitesOf SitePlace := { caseSites with place := fun _ _ _ _ => none }

#guard !premisesHold overlapCaseCode.judges noPlaces overlapCaseCode overlapTaken

/-! ## The pieces of the simulation (#833, #834) and the three statements -/

#guard piecesHold overlapCaseCode.judges caseSites overlapCaseCode (endsIn true)
#guard inOrderMatched overlapCaseCode (endsIn true)

-- The control whose later call's argument reads what the earlier call
-- writes, with the site forced on it: one code under both choices hoists the
-- argument alike (finding 1).
#guard piecesHold (OverlapCaseProbe.forced operandReadSource).judges
  (sitesFor (OverlapCaseProbe.forced operandReadSource)) (OverlapCaseProbe.forced operandReadSource)
  (endsIn true)
-- The control whose calls write one binding, forced: its finals race.
#guard !piecesHold (OverlapCaseProbe.forced sameBindingSource).judges
  (sitesFor (OverlapCaseProbe.forced sameBindingSource)) (OverlapCaseProbe.forced sameBindingSource)
  (endsIn true)

/-! ## Taken members (#1031) -/

#guard obligationsSoundB overlapCaseCode.judges caseSites overlapCaseCode overlapTaken
#guard obligationsSoundB overlapCaseCode.judges caseSites overlapCaseCode {}
#guard takenMembersDefined overlapCaseCode.judges caseSites overlapCaseCode overlapTaken
#guard !obligationsSoundB overlapCaseCode.judges noPlaces overlapCaseCode overlapTaken

section
variable {C P : Type} [Code C P] [BEq P]

/-- `MemberPlaceFrame` at one machine, at the places `placesOf` samples: a
step leaves each place outside its footprint as it was, with whether it
exists and what lies under it. -/
def placeFrameAt (c : C) (env : Env) (m : Machine P) : Bool :=
  (stepsFrom c env m).all fun (_, m') =>
    let ps := placesOf m m'
    ps.all fun p => Kernel.inFootprintB m m' p ||
      (m.store.placeExists p == m'.store.placeExists p &&
        ps.all fun q => !p.covers q || heldSame (m.store.get? q) (m'.store.get? q))

/-- Every execution from `m` within `fuel` steps, as the machines it passes,
first to last; each prefix is one of them. -/
def runsFrom (c : C) (env : Env) : Nat → Machine P → List (List (Machine P))
  | 0, m => [[m]]
  | n + 1, m => [m] :: ((stepsFrom c env m).flatMap fun (_, m') => (runsFrom c env n m').map (m :: ·))

/-- The machine after the step of a run that made `(y, k)` a member. -/
def startOf (y : StrandId) (k : MemberKey) : List (Machine P) → Option (Machine P)
  | a :: rest =>
    match rest with
    | b :: _ => if !a.members.contains (y, k) && b.members.contains (y, k) then some b else startOf y k rest
    | [] => none
  | [] => none

/-- A member's position (`MemberPosition`, `MemberPlacesStable`), decided at
the places its next isolated step names: some machine of its run alone from
`start` holds its strand with the same frames, the same counts of its
origins, and the same values at every place the next isolated step accesses. -/
def positionAt (c : C) (env : Env) (m start : Machine P) (y : StrandId) : Bool :=
  match m.strand? y with
  | none => false
  | some st =>
    st.completed || (alone c env.solo y 30 start).any fun n =>
      match n.strand? y with
      | some t =>
        Probe.Determinism.listSame Probe.Determinism.frameSame st.frames t.frames &&
          st.completed == t.completed && st.redirect == t.redirect &&
          (m.origins.all fun (o, k) => !y.isPrefixOf o || Probe.Determinism.countsSame k (n.counts o)) &&
          (match stepBy c env.solo n y with
           | some n' => (stepEvents n n').all fun e =>
               match e.kind with
               | .access a => heldSame (m.store.get? a.place) (n.store.get? a.place) &&
                   m.store.placeExists a.place == n.store.placeExists a.place
               | _ => true
           | none => false)
      | none => false

/-- Every taken member at every machine of every execution under `env`
that has not ended has a position. -/
def membersMatched (c : C) (env : Env) (fuel : Nat) : Bool :=
  (runsFrom c env fuel (Machine.start c)).all fun run =>
    match run.getLast? with
    | some m => m.ended.isSome || m.members.all fun (y, k) =>
        !k.taken ||
          match startOf y k run with
          | some start => positionAt c env m start y
          | none => false
    | none => true

end

#guard (machinesOf overlapCaseCode overlapTaken).all (placeFrameAt overlapCaseCode overlapTaken)
#guard (machinesOf overlapCaseCode {}).all (placeFrameAt overlapCaseCode {})
#guard membersMatched overlapCaseCode overlapTaken 20
#guard (runsFrom overlapCaseCode overlapTaken 20 (Machine.start overlapCaseCode)).length != 0

end OverlapCaseTrees
