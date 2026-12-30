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

/-- Every site taken and every order open, the host terminating after one host
effect. -/
def hostAfterOne : Env :=
  { inputs := { hostOutcome := outcomes, termination := some (1, status 9) }, overlap := fun _ _ => true }

/-- An event of a host call. -/
def isHostEvent (e : Event) : Bool :=
  match e.kind with
  | .hostNow .. => true
  | _ => false

/-- Whether some pair of `c` is one `ok` admits. -/
def somePair (ok : DrainedLabel → DrainedLabel → Placed → Bool) (c : Script) (env : Env := takeAll) : Bool :=
  !everyOpen (fun u m => (memberPairs c u m).all fun (a, b, p) => !ok a b p) c env

/-- The scripts read with every site taken and no other choice of the
environment. -/
def takenScripts : List Script :=
  [flatRelease, nestedRelease, hostAfter, besideFlat, besideNested, cutBeforeFirst, cutBeforeJoin,
    cutInCleanup, cutBeside, sharesInside, sharesInsideStuck, sharesBesideStatement, sharedFirst, localWrite,
    reduction, nestedAccumulation, siteInStatement, stuckMember, twiceInside, nestedSiteReleases]

#guard takenScripts.all fun c => memberStepsHold c
#guard memberStepsHold twoHosts { secondFirstCovered with overlap := fun _ _ => true }
-- The host terminates after the first host effect, so neither member's call can
-- follow the other's and no execution holds both.
#guard memberStepsHold twoHosts hostAfterOne
#guard memberStepsHold hostBetween betweenCovered
#guard memberStepsHold hostAccumulate accumulateCovered

-- The pairs read are of every kind: both ends of one object's handles, the
-- later strand's own cleanup between the steps, a step outside that ends the
-- execution, and one of a context that is no member.
#guard [flatRelease, nestedRelease, besideFlat].all (somePair fun a b _ => bothEnd a b)
#guard [cutBeside, nestedSiteReleases].any (somePair fun _ _ p => p == .inTurn true)
#guard [cutBeforeFirst, cutInCleanup, cutBeside].any (somePair fun _ b _ => b.events.any Event.ending)
#guard somePair (fun _ b _ => b.source.concerns == [0]) besideFlat
#guard somePair (fun a b p => p == .together && a.events.any isHostEvent && b.events.any isHostEvent)
  twoHosts hostAfterOne
#guard !somePair (fun a b p => p != .together && a.events.any isHostEvent && b.events.any isHostEvent)
  twoHosts hostAfterOne

/-! ## The shared handles a member holds

A member may end a handle of a shared object only where it is not the last.
Its own handle was shared from one that stays outside it, or it created the
object and no step outside it can reach a handle. -/

/-- The paths to the handles in a value, to a bounded depth. -/
def handlePaths : Nat → Owned → List (Path × ObjId)
  | 0, _ => []
  | n + 1, v =>
    match v with
    | .handle o => [([], o)]
    | .agg _ _ ps => ps.toList.zipIdx.flatMap fun (w, i) =>
      match w with
      | some w => (handlePaths n w).map fun (p, o) => (i :: p, o)
      | none => []
    | .keyed s => (s.cells 0).flatMap fun (i, _) =>
      match s.get i with
      | some w => (handlePaths n w).map fun (p, o) => (i :: p, o)
      | none => []
    | _ => []

/-- The places that hold a handle of `o`. -/
def handlePlaces (m : Machine Pt) (o : ObjId) : List Place :=
  m.store.roots.flatMap fun (r, h) =>
    match h with
    | .owned v => (handlePaths 8 v).filterMap fun (p, o') => if o' == o then some ⟨r, p⟩ else none
    | _ => []

/-- An access `ok` admits, made from an origin under `z`, covers `p`. -/
def coveredFrom (m : Machine Pt) (z : StrandId) (ok : Access → Bool) (p : Place) : Bool :=
  m.trace.any fun e => z.isPrefixOf e.origin &&
    match e.kind with
    | .access a => ok a && a.place.covers p
    | _ => false

/-- Whether member `z` holds a handle of `o` in its own storage, or in the
result of a strand under it. -/
def holdsInside (m : Machine Pt) (z : StrandId) (o : ObjId) : Bool :=
  (handlePlaces m o).any (fun p => ownRootB z p.root) ||
    m.strands.any fun st => z.isPrefixOf st.id && m.joinsLater st.id &&
      st.result.any fun h => h.handleList.contains o

/-- A place outside `z` holds a handle of `o`, and an access of `z` covers
it. -/
def keptOutside (m : Machine Pt) (z : StrandId) (o : ObjId) : Bool :=
  (handlePlaces m o).any fun p => !ownRootB z p.root && coveredFrom m z (fun _ => true) p

/-- Every handle of `o` is in `z`'s storage or in the result of a strand under
it, or stands where `z` wrote, and no strand outside `z` holds one. -/
def knownInside (m : Machine Pt) (z : StrandId) (o : ObjId) : Bool :=
  (handlePlaces m o).all (fun p => ownRootB z p.root || coveredFrom m z Access.writes p) &&
    m.strands.all (fun st => z.isPrefixOf st.id ||
      !(st.holding.contains o || st.mode.begun o || st.result.any fun h => h.handleList.contains o)) &&
    !m.ended.any fun hs => (hs.flatMap Held.handleList).contains o

/-- `ok` of each taken member that has not completed and each live shared
object it holds a handle of or created. -/
def everyShared (ok : Machine Pt → StrandId → ObjId → Bool) (m : Machine Pt) : Bool :=
  m.members.all fun (z, k) => !k.taken || !(m.strand? z).any (!·.completed) ||
    m.objects.all fun (o, ob) => !ob.live || ob.kind != .shared ||
      !(holdsInside m z o || z.isPrefixOf o.1) || ok m z o

/-- The invariant on the shared handles of members, at one machine. -/
def sharedHandlesKept (m : Machine Pt) : Bool :=
  everyShared (fun m z o => if z.isPrefixOf o.1 then knownInside m z o else keptOutside m z o) m

/-- Two members each create a shared object, hand one handle out through the
reference they are given, and end the other. -/
def createsInside : Script :=
  let member := fun (n : Nat) => ([
    fun a => .finish (.create .shared Owned.handles (u8 7) (v a "o") (n, 1)),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "t") (n, 2))),
    fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .consume (v a "o") fun h => .write p h (.finish (.goto (n, 3)))
      | _ => .outside "not a reference",
    fun a => .finish (.scopeExit [] [(v a "t", Owned.handles)] (n, 4)),
    fun _ => .finish (.ret []) ] : List (ActId → Row Pt))
  ⟨[ [ fun a => .write (v a "x") (.owned (u8 0)) (.write (v a "y") (.owned (u8 0)) (.finish (.goto (0, 1)))),
       fun a => .finish (.overlap [((1, 0), [("r", .ref (v a "x"))]), ((2, 0), [("r", .ref (v a "y"))])] []
         (0, 2)),
       fun a => .finish (.scopeExit [] [(v a "x", Owned.handles), (v a "y", Owned.handles)] (0, 3)),
       fun _ => .finish (.ret [(statusOwned 0)]) ],
     member 1, member 2 ]⟩

/-- Each member of `createsInside` writes the binding it is given. -/
def writesEach : List (Member Path') := [{ accesses := [wr ["x"]] }, { accesses := [wr ["y"]] }]

#guard premisesHold pathJudges (oneSite writesEach) createsInside takeAll
#guard premisesOf (oneSite writesEach) createsInside && membersEndNoShared createsInside takeAll
#guard memberStepsHold createsInside
#guard (createsInside :: takenScripts).all fun c => everyOpen (fun _ m => sharedHandlesKept m) c takeAll
#guard everyOpen (fun _ m => sharedHandlesKept m) twoHosts { secondFirstCovered with overlap := fun _ _ => true }
#guard everyOpen (fun _ m => sharedHandlesKept m) twoHosts hostAfterOne
#guard everyOpen (fun _ m => sharedHandlesKept m) hostBetween betweenCovered
#guard everyOpen (fun _ m => sharedHandlesKept m) hostAccumulate accumulateCovered
-- Each case is reached, and neither serves for the other.
#guard [sharesInside, sharesInsideStuck, sharesBesideStatement].all fun c =>
  !everyOpen (fun _ m => everyShared (fun m z o => knownInside m z o) m) c takeAll
#guard !everyOpen (fun _ m => everyShared (fun m z o => keptOutside m z o) m) createsInside takeAll
-- Members that are handed the handles hold them in neither way.
#guard !everyOpen (fun _ m => sharedHandlesKept m) closesSee takeAll

/-! ## What the forms refuse -/

-- Members that are handed handles of a shared object, which
-- `MembersEndNoOutsideShared` excludes: each may end the last.
#guard !everyOpen (fun u m => (memberPairs closesSee u m).all fun (a, b, p) => apartAt m a b p) closesSee takeAll
-- The site's own starter: its join depends on the member's last step.
#guard !everyOpen (fun u m => (memberPairs flatRelease u m (starter := true)).all fun (a, b, _) => spareAt a b)
  flatRelease takeAll

/-! ## A scope end beside a write of the starter's binding -/

/-- The root binds `x` and gives each of two members a reference to it. The
first writes the root's `x`; the second ends the scope of an `x` of its own.
While a scope exit listed roots, the second could end the scope of the root's
`x` through its reference: no access shows a scope's end, so the premises held
and `MemberStepsSpare` failed (#1959). A scope exit names bindings of the
running activation, so no row can do that now. -/
def endsOwnScope : Script := ⟨[
  [ fun a => .write (v a "x") (.owned (u8 1)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (v a "x"))]), ((2, 0), [("r", .ref (v a "x"))])] [] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => writeThrough a (.owned (u8 2)) (1, 1),
    fun _ => .finish (.ret []) ],
  [ fun a => .write (v a "x") (.owned (u8 3)) (.finish (.scopeExit ["x"] [] (2, 1))),
    fun _ => .finish (.ret []) ]
]⟩

/-- The first member writes `x`, and the second accesses only its own binding. -/
def writesX : List (Member Path') := [{ accesses := [wr ["x"]] }, { accesses := [] }]

#guard premisesHold pathJudges (oneSite writesX) endsOwnScope takeAll
#guard premisesOf (oneSite writesX) endsOwnScope
#guard everyOpen (fun u m => (memberPairs endsOwnScope u m).all fun (a, b, p) => apartAt m a b p)
  endsOwnScope takeAll
#guard memberStepsHold endsOwnScope

end Probe.MemberPairs
