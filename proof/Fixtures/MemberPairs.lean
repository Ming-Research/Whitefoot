import Whitefoot.ConcurrencyProof.MemberSteps
import Fixtures.DrainedStepsMore

/-!
# A member's step beside a step outside it, decided on scripts

`MemberStepsApart` and `MemberStepsSpare` (`Whitefoot/ConcurrencyProof/MemberSteps.lean`)
at every pair of steps they speak of, at every state that has not ended of
every execution of a script with every order open. The guards at the end show
each form false of a script outside its premises or of a step it leaves out.
-/

namespace Probe.MemberPairs

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.CleanupTransfer Probe.DrainedSteps Probe.DrainedStepsMore

/-- The steps from `m` a `MemberPair` may have, with their labels: no cleanup
of a frozen or one-word object and not the host's termination. -/
def ownSteps (c : Script) (u : Env) (m : Machine Pt) : List (DrainedLabel × Machine Pt) :=
  (stepsFrom c u m).filterMap fun (s, m') =>
    if s == .terminate || m.sourceCleans s then none else some (drainedLabelOf m m' s, m')

/-- How the two steps of a pair stand to each other: both from one machine, or
one after the other, with a cleanup step of the later one's strand between
them where `cleaned`. -/
inductive Placed where
  | together
  | inTurn (cleaned : Bool)
  deriving BEq

/-- The pairs `MemberPair` admits at `m`, the member's label first. The site's
starter is taken for a step outside the member where `starter`, which the
statement does not have. -/
def memberPairs (c : Script) (u : Env) (m : Machine Pt) (starter : Bool := false) :
    List (DrainedLabel × DrainedLabel × Placed) :=
  let first := ownSteps c u m
  -- The steps after `(l, m')` of a strand that `ok` admits, its cleanup done.
  let after := fun (ok : StrandId → Bool) (m' : Machine Pt) =>
    (Probe.Determinism.sources m).filter (fun s => ok s.concerns) |>.flatMap fun s =>
      let n := cleanedBy c u s.concerns 60 m'
      ((ownSteps c u n).filter (·.1.source == s)).map fun (l, _) => (l, Placed.inTurn (m'.cleansNext s.concerns))
  m.members.flatMap fun (z, k) =>
    if k.taken && (m.strand? z).any (!·.completed) then
      let inside := fun s => z.isPrefixOf (m.originOf s)
      let outside := fun s => !inside s && (starter || m.originOf s != k.origin)
      let ins := first.filter fun x => inside x.1.source.concerns
      let outs := first.filter fun x => outside x.1.source.concerns
      ins.flatMap (fun a => outs.map fun b => (a.1, b.1, .together)) ++
        ins.flatMap (fun a => (after outside a.2).map fun (b, p) => (a.1, b, p)) ++
        outs.flatMap fun b => (after inside b.2).map fun (a, p) => (a, b.1, p)
    else []

/-- The conclusion of `MemberStepsApart` of one pair at `m`. -/
def apartAt (m : Machine Pt) (a b : DrainedLabel) (p : Placed) : Bool :=
  placesApartB true a b && wordsApartB a b && (p != .together || leavesSharedB m a b)

/-- The conclusion of `MemberStepsSpare` of one pair. -/
def spareAt (a b : DrainedLabel) : Bool :=
  sparesB b.beforeEnd.toStepLabel a.toStepLabel && sparesB a.toStepLabel b.toStepLabel

/-- Both statements at every state of `c` that has not ended. -/
def memberStepsHold (c : Script) (env : Env := takeAll) : Bool :=
  !(openStates c env).isEmpty && everyOpen (fun u m =>
    (memberPairs c u m).all fun (a, b, p) => apartAt m a b p && spareAt a b) c env

/-- Whether some pair of `c` is one `ok` admits. -/
def somePair (ok : DrainedLabel → DrainedLabel → Placed → Bool) (c : Script) (env : Env := takeAll) : Bool :=
  !everyOpen (fun u m => (memberPairs c u m).all fun (a, b, p) => !ok a b p) c env

#guard [flatRelease, nestedRelease, hostAfter, besideFlat, besideNested, cutBeforeFirst, cutBeforeJoin,
  cutInCleanup, cutBeside, sharesInside, sharesInsideStuck, sharesBesideStatement, sharedFirst, localWrite,
  reduction, nestedAccumulation, siteInStatement, stuckMember, twiceInside,
  nestedSiteReleases].all fun c => memberStepsHold c
#guard memberStepsHold twoHosts { secondFirstCovered with overlap := fun _ _ => true }
#guard memberStepsHold hostBetween betweenCovered
#guard memberStepsHold hostAccumulate accumulateCovered

-- The pairs read are of every kind: both ends of one object's handles, the
-- later strand's own cleanup between the steps, a step outside that ends the
-- execution, and one of a context that is no member.
#guard [flatRelease, nestedRelease, besideFlat].all (somePair fun a b _ => bothEnd a b)
#guard [cutBeside, nestedSiteReleases].any (somePair fun _ _ p => p == .inTurn true)
#guard [cutBeforeFirst, cutInCleanup, cutBeside].any (somePair fun _ b _ => b.events.any Event.ending)
#guard somePair (fun _ b _ => b.source.concerns == [0]) besideFlat

/-! ## What the forms refuse -/

-- Members that are handed handles of a shared object, which
-- `MembersEndNoOutsideShared` excludes: each may end the last.
#guard !everyOpen (fun u m => (memberPairs closesSee u m).all fun (a, b, p) => apartAt m a b p) closesSee takeAll
-- The site's own starter: its join depends on the member's last step.
#guard !everyOpen (fun u m => (memberPairs flatRelease u m (starter := true)).all fun (a, b, _) => spareAt a b)
  flatRelease takeAll

/-! ## A scope ended through a reference -/

/-- The root binds `x` and gives each of two members a reference to it. The
first writes `x`; the second ends the scope of `x`, a binding of the root's
activation and not of its own. No access shows the end, so the members' views
do not conflict. -/
def endsStartersScope : Script := ⟨[
  [ fun a => .write (v a "x") (.owned (u8 1)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (v a "x"))]), ((2, 0), [("r", .ref (v a "x"))])] [] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => writeThrough a (.owned (u8 2)) (1, 1),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .finish (.scopeExit [p.root] [] (2, 1))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

/-- The first member writes `x`, and the second accesses only its own binding. -/
def writesX : List (Member Path') := [{ accesses := [wr ["x"]] }, { accesses := [] }]

-- The premises hold of it, and `MemberStepsSpare` does not: the write begins a
-- new lifetime of the binding whose scope the other member ends.
#guard premisesHold pathJudges (oneSite writesX) endsStartersScope takeAll
#guard premisesOf (oneSite writesX) endsStartersScope
#guard everyOpen (fun u m => (memberPairs endsStartersScope u m).all fun (a, b, p) => apartAt m a b p)
  endsStartersScope takeAll
#guard !memberStepsHold endsStartersScope

end Probe.MemberPairs
