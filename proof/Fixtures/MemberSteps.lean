import Whitefoot.ConcurrencyProof.JoinLaunch
import Whitefoot.ConcurrencyProof.MemberJoin
import Whitefoot.ConcurrencyProof.MemberOtherSteps
import Whitefoot.ConcurrencyProof.MemberPlaces
import Whitefoot.ConcurrencyProof.MemberPrefixes
import Whitefoot.ConcurrencyProof.MemberPrefixInduction
import Whitefoot.ConcurrencyProof.MemberRestrict
import Fixtures.ConcurrencyLemmas

/-! # Premises of the taken-member statement on the executable machine

Each counterexample checks the premises separately and the exact failed step.
A Boolean failure of the implication alone would also count an unrelated
stuck member, and would repeat the search for the same isolated executions.
-/

namespace Probe.MemberSteps

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas

/-! ## Launches in the transfer and prefix statements -/

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : Place → Owned → Prop} {m n : Machine P} {y : StrandId} {k : MemberKey}
  {st : Strand P}

-- Each transfer must still give its original step result before the turn test.
example (ordinary : MemberStepTransfers) (facts : MemberFacts c env J V den T m)
    (member : (y, k) ∈ m.members) (taken : k.taken = true) (live : m.ended = none)
    {start : Machine P} (pos : MemberPosition c env m y k st start n) (running : st.completed = false)
    (agree : ∀ p, MemberNeeds c env n y p → PlaceAgrees m.store n.store p) :
    MemberStepResult c env m y (fun next => ∃ t, MemberComparison c env next y k t) :=
  (ordinary C P Q c env J V den T m facts y k st start n member taken live pos running agree).comparison

example (join : MemberJoinTransfers) (facts : MemberFacts c env J V den T m)
    (member : (y, k) ∈ m.members) (taken : k.taken = true) (live : m.ended = none)
    {b : MemberSite P} {ids : List StrandId} (wait : MemberWaiting c env m y k st b ids n)
    (running : st.completed = false) (ready : waitingAtJoin m ids = none)
    (safe : TargetsProtected c env m y b) :
    MemberStepResult c env m y (fun next =>
      ∃ t start u, MemberPosition c env next y k t start u ∧ t.completed = false ∧
        (∃ after, stepBy c env.solo n y = some after ∧
          StepsAlone c env.solo y (fun _ => True) after u) ∧
        ∃ f fs, t.frames = f :: fs ∧ f.point = b.next) :=
  (join C P Q c env J V den T m facts y k st b ids n member taken live wait running ready safe).resumed wait

-- Host production can write to the store between two member steps.
-- Both prefix obligations must apply without advancing the member's solo path.
example (births : MemberBirths) (other : MemberOtherSteps)
    (facts : MemberFacts c env J V den T m) (later : MemberFacts c env J V den T n)
    (live : m.ended = none) (still : n.ended = none)
    {s : StrandId} (produced : stepAt c env m (.host s) = some n)
    (member : (y, k) ∈ m.members) (taken : k.taken = true)
    {start solo : Machine P} (pos : MemberPosition c env m y k st start solo) :
    (y, k) ∈ n.members ∧ MemberPosition c env n y k st start solo := by
  constructor
  · exact (births C P Q c env J V den T m n (StepSource.host s) facts later live still produced).1
      (y, k) member
  · exact (other C P Q c env J V den T m n (StepSource.host s) facts later live still produced
      y k st member taken (by intro h; cases h) pos.strand).2 start solo pos

-- The parent needs this particular launch, even if the child has joined a site of its own.
example {birth : StrandId → MemberKey → Machine P} (family : MemberPrefixFamily c env m birth)
    (member : (y, k) ∈ m.members) (taken : k.taken = true)
    (current : m.strand? y = some st) (done : st.completed = true) :
    ∃ u, MemberPosition c env m y k st (birth y k) u :=
  family.completed member taken current done
end

-- The launch implication must supply the join for every paused position.
example (restrict : MemberFactsRestrict) (places : MemberPlacesStable)
    (available : MemberJoinAvailable) (reduce : MemberJoinReduce)
    (replay : MemberJoinReplay) (order : MemberJoinOrder) : MemberJoinTransfers :=
  memberJoinTransfers_of (memberJoinLaunch_of restrict places) available reduce replay order

-- The prefix induction is proved: no member is stuck once the two transfers hold.
example (ordinary : MemberStepTransfers) (join : MemberJoinTransfers) : TakenMemberStepsDefined :=
  takenMemberStepsDefined_of_transfers ordinary join

/-- Former cover, kept only to reproduce the failed implications. A private
view could witness a non-owned access and an unresolved view bypassed
the exclusion of other members' roots. -/
def oldMemberCover (S : Sites) (m : Machine Pt) (y : StrandId) (k : MemberKey) : Bool :=
  m.trace.toList.all fun e =>
    match e.kind with
    | .access a =>
      !y.isPrefixOf e.origin || ownRootB y a.place.root ||
        ((S.view k.origin k.site).member k.index).accesses.any fun u =>
          (!a.writes || u.use.writes) && pathCoversB S k u a.place &&
          (u.place.isNone || m.members.all fun (z, l) =>
             !(l.origin == k.origin && l.site == k.site) || !ownRootB z a.place.root)
    | _ => true

def oldCover (S : Sites) (m : Machine Pt) : Bool :=
  m.members.all fun (y, k) => oldMemberCover S m y k

/-- The former obligation kept the orders and checked only this view. -/
def oldObligations (J : Judges Path') (S : Sites) (c : Script) (env : Env) (n : Nat) : Bool :=
  (machinesOf c env n).all fun m₀ => (stepsFrom c env m₀).all fun (_, m₀') =>
    (m₀'.members.filter fun x => x.2.taken && !m₀.members.contains x).all fun (y, k) =>
      J.obligations ((S.view k.origin k.site).member k.index) != .proved ||
        (alone c env.inOrder y 30 m₀').all fun m₁ => !stuckB c env.inOrder m₁ y && oldMemberCover S m₁ y k

/-- Test the former execution premises on every prefix up to the exhibited machine,
including the cover at that machine even when it is not final. -/
def prefixesOk (J : Judges Path') (S : Sites) (c : Script) (env : Env) (n : Nat) : Bool :=
  (machinesOf c env n).all (fun m =>
    siteChecks (fun _ _ _ _ => true) J S c m && rowsStayLocalAt c env m && handlesCountedAt m &&
      cellsHoldAt c m && oldCover S m) &&
    oldObligations J S c env n

/-- Member `y` was taken and fails at this machine for the given reason. -/
def memberFails (c : Script) (env : Env) (m : Machine Pt) (y : StrandId) (why : String) : Bool :=
  m.members.any (fun (s, k) => s == y && k.taken) &&
    match stepStrand c env m y with
    | .stop (.stuck msg) => msg == why
    | _ => false

/-- The particular failed step, after the named successful steps. -/
def failsAt (c : Script) (env : Env) (sched : List StrandId) (y : StrandId) (why : String) : Bool :=
  (afterSteps c env sched).any fun m => memberFails c env m y why

def two : List (Member Path') := [{ accesses := [] }, { accesses := [] }]

/-- The first member loops. The second member owns C and uses its value
after an inner site. In order the inner writes leave 4. Overlapped, the
copies hold 3 and 4 and the join adds them to 0. -/
def innerWrites (body : ActId → Pt → Row Pt) (expected : Int) : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [("C", .owned (u8 0))])] [] (0, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.goto (1, 0)) ],
  [ fun a => .finish (.overlap
      [((3, 0), [("c", .ref (v a "C")), ("x", .owned (u8 3))]),
       ((3, 0), [("c", .ref (v a "C")), ("x", .owned (u8 4))])]
      [{ cell := v a "C", family := .op (u8 0) addCodes }] (2, 1)),
    fun a => .read (v a "C") fun x =>
      if heldSame (some x) (some (.owned (u8 expected))) then .finish (.ret [])
      else .outside "unexpected sum" ],
  [ fun a => body a (3, 1), fun _ => .finish (.ret []) ]
]⟩

def innerSites : Sites :=
  { view := fun o n =>
      if o.isEmpty && n == 0 then .run two
      else if o == [1] && n == 0 then .run [accumulatorView, accumulatorView]
      else .run [],
    place := fun o n _ q =>
      if o == [1] && n == 0 && q == ["C"] then some (v ([1], 0) "C") else none }

def addJudge := pathJudges (identities := ["add"])
def badSum := innerWrites overwrite 4
def goodSum := innerWrites (accumulateBy addCodes) 7
def toJoin : List StrandId := [[], [1], [1, 0], [1, 0], [1, 1], [1, 1], [1]]

#guard addJudge.runPermits [] && addJudge.runPermits two &&
  addJudge.runPermits [accumulatorView, accumulatorView]
#guard prefixesOk addJudge innerSites badSum takeAll 7
#guard failsAt badSum takeAll toJoin [1] "unexpected sum"
#guard (afterSteps badSum takeAll toJoin).any fun m =>
  heldSame (m.store.get? (v ([1], 0) "C")) (some (.owned (u8 7)))
#guard prefixesOk addJudge innerSites goodSum takeAll 7
#guard obligationsSoundB addJudge innerSites goodSum takeAll 7
#guard (afterSteps goodSum takeAll toJoin).any fun m => (stepBy goodSum takeAll m [1]).isSome
#guard takenMembersDefined addJudge innerSites goodSum takeAll 7

/-- The order lets the second member pass its nonwaiting host effect only
after the first member takes its own. Alone it cannot get to the next row. -/
def ordered : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [])] [] (0, 1)),
    fun _ => .finish (.ret []) ],
  [ fun a => .finish (.host "read" [] false (v a "x") [] (1, 1)), fun _ => .finish (.ret []) ],
  [ fun a => .finish (.host "read" [] false (v a "x") [] (2, 1)), fun _ => .outside "after host" ]
]⟩

def inTurnOrder : Env := { memberOrder with overlap := fun _ _ => true }
def privateSites : Sites := { oneSite two with place := fun _ _ _ _ => none }

#guard (pathJudges).runPermits two && (pathJudges).runPermits []
#guard prefixesOk pathJudges privateSites ordered inTurnOrder 3
#guard failsAt ordered inTurnOrder [[], [0], [1]] [1] "after host"
#guard !obligationsSoundB pathJudges privateSites ordered inTurnOrder.unordered 3

/-- C belongs to the starter. The first member changes it before the
second reads it. The failed row records no access. -/
def changed : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (v a "C"))]), ((2, 0), [("r", .ref (v a "C"))])] [] (0, 2)),
    fun _ => .finish (.ret []) ],
  [ fun a => writeThrough a (.owned (u8 1)) (1, 1), fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .read p fun x =>
        if heldSame (some x) (some (.owned (u8 0))) then .finish (.ret [])
        else .outside "changed C"
      | _ => .outside "not a reference" ]
]⟩

def common (own : Bool) : List (Member Path') :=
  [{ accesses := [{ wr ["C"] with own }] }, { accesses := [rd ["C"]] }]

def claimedPrivate : Sites :=
  { oneSite (common true) with
    place := fun _ _ _ q => if q == ["C"] then some (v ([], 0) "C") else none }

#guard (pathJudges).runPermits (common true) && !(pathJudges).runPermits (common false)
#guard prefixesOk pathJudges claimedPrivate changed takeAll 3
#guard failsAt changed takeAll [[], [], [0]] [1] "changed C"

-- The same classification also admits two recorded writes in different
-- members. The ordinary judgment denies the pair in the twoWriters fixture.
def writers : Sites :=
  { claimedPrivate with
    view := fun o n =>
      if o.isEmpty && n == 0 then
        .run [{ accesses := [{ wr ["C"] with own := true }] }, { accesses := [wr ["C"]] }]
      else .run [] }

#guard (writers.view [] 0).permits pathJudges
#guard prefixesOk pathJudges writers twoWriters takeAll 40
#guard (explore twoWriters takeAll 80 (Machine.start twoWriters)).map
  (fun ms => !ms.isEmpty && ms.all (oldCover writers)) == some true
#guard !raceFree twoWriters takeAll

-- With no view entries the pair judgment compares nothing. Both actual
-- members get the default view and neither has its obligations proved.
def noProof := pathJudges (unproved := fun _ => true)
def missing : Sites := { privateSites with view := fun _ _ => .run [] }

#guard noProof.runPermits [] && !noProof.runPermits two
#guard prefixesOk noProof missing lateStuck takeAll 1
#guard failsAt lateStuck takeAll [[]] [1]
  "a read of a place that does not exist, holds no value or does not admit it"

/-- A context receives x by value. The second member reads it by name.
Only its successful row alone reveals the foreign access. -/
def foreignRead : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [("x", .owned (u8 0))] none (0, 1)),
    fun _ => .finish (.overlap [((2, 0), []), ((3, 0), [])] [] (0, 2)),
    fun _ => .finish (.join (0, 3)), fun _ => .finish (.ret []) ],
  [ fun a => .finish (.host "read" [] false (v a "x") [] (1, 1)), fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ],
  [ fun a => .finish (.host "read" [] false (v a "a") [] (3, 1)),
    fun a => .read (v ([0], 0) "x") fun h =>
      if heldSame (some h) (some (.owned (u8 0))) then .finish (.host "read" [] false (v a "b") [] (3, 2))
      else .outside "foreign x",
    fun _ => .finish (.ret []) ]
]⟩

def foreignOrder : Env :=
  { inputs := { hostOutcome := outcomes, hostOrder := [[2], [0], [2]] }, overlap := fun _ _ => true }

def foreignSites : Sites :=
  { oneSite [{ accesses := [] }, { accesses := [rd ["x"]] }] with
    place := fun _ _ _ q => if q == ["x"] then some (v ([0], 0) "x") else none }

#guard (foreignSites.view [] 0).permits pathJudges
#guard prefixesOk pathJudges foreignSites foreignRead foreignOrder 4
#guard failsAt foreignRead foreignOrder [[], [], [2], [0]] [2] "foreign x"
#guard (afterSteps foreignRead foreignOrder [[], [], [2]]).any fun m =>
  let solo := foreignOrder.inOrder.unordered
  (stepBy foreignRead solo m [2]).isSome && !rowsStayLocalAt foreignRead solo m

/-! ## Private bindings and a nested join's target -/

def unresolvedWrite : Member Path' := { accesses := [{ use := .write, place := none }] }

/-- Only the first member's path differs from the resolved ownGap view. -/
def unresolvedGap : Sites :=
  { ownGapSites with view := fun _ _ => .run (unresolvedWrite :: ownGapViews.drop 1) }

#guard (unresolvedGap.view [] 0).permits pathJudges
#guard (afterSteps ownGap takeAll [[], [0], [1]]).any fun m =>
  sitesFaithfulAt pathJudges unresolvedGap ownGap m && !coveredInB ownGapSites m &&
    oldCover unresolvedGap m && oldMemberCover unresolvedGap m [0] rootFirst
-- This is the same racing execution checked by ownGap. Only the view
-- supplied to the two cover checks above has changed.

/-- The nested site accumulates C by addition. Its children contribute
nothing. The outer sibling can consume C between launch and reduction. -/
def noContribution (consume : Bool) : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 5)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (v a "C"))]), ((2, 0), [("r", .ref (v a "C"))])] [] (0, 2)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "r") fun h =>
      match h with
      | .ref p _ => .finish (.overlap [((3, 0), []), ((3, 0), [])]
          [{ cell := p, family := .op (u8 0) addCodes }] (1, 1))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ],
  [ fun a => if consume then
      .read (v a "r") fun h =>
        match h with
        | .ref p _ => .consume p fun _ => .finish (.ret [])
        | _ => .outside "not a reference"
    else .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

def joinSites (outer : List (Member Path')) : Sites :=
  { view := fun o n =>
      if o.isEmpty && n == 0 then .run outer
      else if o == [0] && n == 0 then .run [accumulatorView, accumulatorView]
      else .run [],
    place := fun _ _ _ q => if q == ["C"] then some (v ([], 0) "C") else none }

def lostTarget := noContribution true
def lostSites := joinSites [{ accesses := [] }, { accesses := [wr ["C"]] }]
def readyJoin : List StrandId := [[], [], [0], [1], [0, 0], [0, 1]]

#guard (lostSites.view [] 0).permits addJudge && (lostSites.view [0] 0).permits addJudge
-- Each machine on any path to this endpoint has a prefix of its trace.
-- Consuming C before the inner launch gives a different event order.
#guard (afterSteps lostTarget takeAll readyJoin).any fun last =>
  (machinesOf lostTarget takeAll readyJoin.length).all fun m =>
    !m.trace.toList.isPrefixOf last.trace.toList ||
      (sitesFaithfulAt addJudge lostSites lostTarget m && rowsStayLocalAt lostTarget takeAll m &&
        handlesCountedAt m && cellsHoldAt lostTarget m && coveredInB lostSites m)
#guard obligationsSoundB addJudge lostSites lostTarget takeAll readyJoin.length
#guard failsAt lostTarget takeAll readyJoin [0] "a reduced cell that holds no value"
-- Including the reduction write in the outer view denies that pair.
#guard !addJudge.runPermits [{ accesses := [wr ["C"]] }, { accesses := [wr ["C"]] }]

def keptTarget := noContribution false
def keptSites := joinSites [unresolvedWrite, { accesses := [] }]

#guard (keptSites.view [] 0).permits addJudge && (keptSites.view [0] 0).permits addJudge
#guard prefixesOk addJudge keptSites keptTarget takeAll 7
#guard obligationsSoundB addJudge keptSites keptTarget takeAll 7
#guard (afterSteps keptTarget takeAll (readyJoin ++ [[0]])).any fun m =>
  heldSame (m.store.get? (v ([], 0) "C")) (some (.owned (u8 5))) &&
    coveredInB keptSites m && memberCoveredB keptSites m [0] rootFirst &&
    !memberCoveredB lostSites m [0] rootFirst &&
    (stepBy keptTarget takeAll m [0]).isSome

/-! ## The cover, site and solo-step boundaries -/

#guard (afterSteps changed takeAll [[], [], [0]]).any fun m =>
  !coveredInB claimedPrivate m && !memberCoveredB claimedPrivate m [0] rootFirst
#guard !premisesHold pathJudges writers twoWriters takeAll
#guard (afterSteps ownGap takeAll [[], [0], [1]]).any fun m => !coveredInB unresolvedGap m
#guard (afterSteps ownGap takeAll [[], [0], [1]]).any fun m =>
  !memberCoveredB unresolvedGap m [0] rootFirst
#guard !sitesFaithfulAt noProof missing lateStuck (Machine.start lateStuck)
#guard !obligationsSoundB pathJudges privateSites ordered inTurnOrder 3
#guard !obligationsSoundB pathJudges foreignSites foreignRead foreignOrder 4

def launch (n : Nat) : Script := ⟨[
  [fun _ => .finish (.overlap (List.replicate n ((1, 0), [])) [] (0, 1)),
   fun _ => .finish (.ret [])],
  [fun _ => .finish (.ret [])]
]⟩

def fits (sv : SiteView Path') (n : Nat) : Bool :=
  sitesFaithfulAt pathJudges { privateSites with view := fun _ _ => sv } (launch n)
    (Machine.start (launch n))

-- A singleton statement has no partner. An iteration always uses the
-- loop's one view, independently of the number of iterations.
#guard !fits (.run [{ accesses := [] }]) 1
#guard !fits (.run two) 3
#guard fits (.run two) 2
#guard [0, 1, 3].all fun n =>
  fits (.loop { accesses := [] }) n &&
    fits (.certified { iteration := { accesses := [] }, steps := [], location := "loop" }) n

/-- The raw step is available even when the effect must wait. When its
turn arrives the successor includes the effect counts. -/
def nextAt (c : Script) (env : Env) (m : Machine Pt) (y : StrandId) (turn : Bool) : Bool :=
  match stepStrand c env m y with
  | .next n effects =>
    stepInTurn env m y effects == turn &&
      match stepBy c env m y with
      | none => !turn
      | some after => turn && Probe.Determinism.same after (commit n effects) &&
          after.hostDone == n.hostDone + effects.count .host
  | _ => false

#guard (afterSteps ordered inTurnOrder [[]]).any fun m =>
  nextAt ordered inTurnOrder m [1] false &&
    (stepBy ordered inTurnOrder.solo m [1]).any fun n =>
      heldSame (n.store.get? (v ([1], 0) "x")) (some (outcomes [1] 0))
#guard (afterSteps ordered inTurnOrder [[], [0]]).any fun m => nextAt ordered inTurnOrder m [1] true

/-- The host terminates once no host effect has taken effect. The member's
host call is then no strand's turn, but the member run alone still takes it:
the count the termination names also counts effects of strands that do not
run alone, and the places of that step are the ones to protect. -/
def terminatedOrder : Env :=
  { inTurnOrder with inputs := { inTurnOrder.inputs with termination := some (0, .owned .unit) } }

#guard (afterSteps ordered terminatedOrder [[]]).any fun m =>
  (stepBy ordered terminatedOrder m [0]).isNone && (stepBy ordered terminatedOrder.solo m [0]).isSome
def inputEnv : Env := { takeAll with inputs := { inputValue := byOrigin } }

#guard (afterSteps memberInput inputEnv [[], []]).any fun m =>
  (stepBy memberInput inputEnv.solo m [1]).any fun n =>
    heldSame (n.store.get? (at' ([], 0) "A" 1)) (some (byOrigin [1] 0))
#guard obligationsSoundB pathJudges (oneSite ownParts) memberInput inputEnv 2
#guard (afterSteps keptTarget takeAll [[], [], [0]]).any fun m =>
  match stepStrand keptTarget takeAll m [0] with
  | .stop (.waits (.join [0, 0])) => true
  | _ => false
#guard (afterSteps keptTarget takeAll readyJoin).any fun m =>
  nextAt keptTarget takeAll m [0] true &&
    (stepBy keptTarget takeAll m [0]).any fun n => nextAt keptTarget takeAll n [0] true
#guard (afterSteps lateRelease releaseCovered [[], [], [1]]).any fun m =>
  nextAt lateRelease releaseCovered m [1] true &&
    (stepBy lateRelease releaseCovered m [1]).any fun n =>
      (n.strand? [1]).any (fun st => !st.pending.isEmpty) && nextAt lateRelease releaseCovered n [1] true

/-! ## Two starts at the actual site and protection before a join -/

/-- Run the one-cell child from each copy start until its return. The
identity run determines the contribution. Compare the control, trace and
non-cell store as well as the returned copies. -/
def twoStarts (c : Script) (sched : List StrandId) (y : StrandId) (family : Family)
    (w : Option Held) (fuel : Nat := 4) (env : Env := takeAll) : Bool :=
  (afterSteps c env sched).any fun m =>
    let p := copyPlace (y, 0) 0
    let finish := fun (s : Machine Pt) =>
      (alone c env.solo y fuel s).find? fun x => (x.strand? y).any (·.completed)
    match finish m, finish { m with store := m.store.setRoot p.root w } with
    | some u, some v =>
      let a := u.store.get? p
      let b := v.store.get? p
      strandOptSame (u.strand? y) (v.strand? y) && u.trace == v.trace &&
        sameStoreTest (u.store.setRoot p.root none) (v.store.setRoot p.root none) &&
        match family, m.store.get? p with
        | .op identity combine, some (.owned z) =>
          heldSame (some (.owned z)) (some (.owned identity)) &&
            match a, w with
            | some (.owned d), some (.owned start) => heldSame b (some (.owned (combine start d)))
            | _, _ => false
        | .mark constant, none =>
          (heldSame a (some (.owned constant)) && heldSame b a) || (a.isNone && heldSame b w)
        | _, _ => false
    | _, _ => false

def innerAdds (c : Script) := twoStarts c [[], [1]] [1, 1] (.op (u8 0) addCodes) (some (.owned (u8 3)))

#guard !innerAdds badSum
#guard innerAdds goodSum
#guard twoStarts keptTarget [[], [], [0]] [0, 0] (.op (u8 0) addCodes) (some (.owned (u8 5)))
#guard twoStarts markRelease [[], []] [0] (.mark heapMark) (some (.owned heapMark))
#guard twoStarts markRelease [[], []] [1] (.mark heapMark) (some (.owned heapMark))

/-- The launch check at one actual row. Use an explicit expected target
and access kinds so a missing reduction cannot pass vacuously. -/
def targetAt (c : Script) (S : Sites) (sched : List StrandId) (y : StrandId)
    (p : Place) (kinds : List AccessKind) (env : Env := takeAll) : Bool :=
  (afterSteps c env sched).any fun m =>
    (m.strand? y).any fun st =>
      match st.frames with
      | f :: _ =>
        match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | .ok store _ (.overlap _ [cl] _) =>
          let uses := cl.reductionAccesses st.reach
          uses.map (·.kind) == kinds &&
            uses.all fun a =>
              a.place == p && localB [m.store] f.act st.reach.redirect p &&
              a.defined store (if a.writes then st.writes else st.reach.holding) &&
              m.members.all fun (z, k) =>
                !k.taken || !z.isPrefixOf f.origin || accessCoveredB S m z k a
        | _ => false
      | [] => false

def outerTarget (c : Script) (S : Sites) :=
  targetAt c S [[], []] [0] (v ([], 0) "C") [.read, .write]

#guard !outerTarget lostTarget lostSites
#guard outerTarget lostTarget keptSites
#guard outerTarget keptTarget keptSites
#guard targetAt nestedAccumulation nestedSites [[], []] [0] (copyPlace ([0], 0) 0) [.read, .write]
#guard targetAt markRelease (oneSite markReleaseViews) [[]] [] (v ([], 0) "M") [.write]
#guard !targetAt emptyCell (oneSite emptyCellViews) [[]] [] (v ([], 0) "C") [.read, .write]

-- Hold the launch and the sibling's view fixed. Only the strength of
-- the starter's access changes. Permission of the pair is separate.
def targetSites (u : FootAccess Path') :=
  joinSites [{ accesses := [u] }, { accesses := [wr ["C"]] }]

def readOnlyTarget := targetSites (rd ["C"])

def readOnlyCovers (kind : AccessKind) :=
  (afterSteps lostTarget takeAll [[], []]).any fun m =>
    accessCoveredB readOnlyTarget m [0] rootFirst { kind, place := v ([], 0) "C" }

#guard readOnlyCovers .read
#guard !readOnlyCovers .write
#guard !outerTarget lostTarget readOnlyTarget
#guard outerTarget lostTarget (targetSites (wr ["C"]))

/-- The family of `addCodesLawful`, expected at both sites. -/
def addFamily := Family.op (u8 0) addCodes

def nestedAdd := nestedAccumulationWith 7 addFamily (accumulateBy addCodes)

def addSites := joinSites [accumulatorView, accumulatorView]

#guard targetAt nestedAdd addSites [[], []] [0] (copyPlace ([0], 0) 0) [.read, .write]
-- In isolation the outer member takes six steps, running both children
-- in order. Use the sequential entry value of each member as its other start.
#guard twoStarts nestedAdd [[], []] [0] addFamily (some (.owned (u8 7))) 6
#guard twoStarts nestedAdd [[], []] [1] addFamily (some (.owned (u8 10)))
#guard twoStarts nestedAdd [[], [], [0]] [0, 0] addFamily (some (.owned (u8 7)))
#guard twoStarts nestedAdd [[], [], [0]] [0, 1] addFamily (some (.owned (u8 8)))

-- Inspect the inner join itself, before the sibling contributes 3.
#guard (afterSteps nestedAdd takeAll [[], [], [0], [0, 0], [0, 0], [0, 1], [0, 1]]).any fun m =>
  let copy := copyPlace ([0], 0) 0
  heldSame (m.store.get? copy) (some (.owned (u8 0))) &&
    (stepBy nestedAdd takeAll m [0]).any fun n =>
      (stepEvents m n).any (fun e => e.kind == .access { kind := .write, place := copy }) &&
      heldSame (n.store.get? copy) (some (.owned (u8 3))) &&
      heldSame (n.store.get? (v ([], 0) "C")) (some (.owned (u8 7)))
/-! ### The levels between the taken choice and the one that overlaps nothing

`nestedAdd` meets the premises of `ChoiceFaithful` at each choice between:
level 2 takes both sites, level 1 the outer one alone, and level 0 none. At
each taken site the join's accesses reach the target and a member run alone
adds one contribution to whatever its copy starts from. `nestedAccumulation`
combines with an operation that is not associative, so it meets neither the
cells' laws nor their contributions. -/

#guard [2, 1, 0].all fun L => premisesHold addJudge addSites nestedAdd (Env.below endsCovered L)
#guard levelMatched nestedAdd endsCovered 1
#guard levelMatched nestedAdd endsCovered 0
#guard [2, 1].all fun L =>
  targetAt nestedAdd addSites [[]] [] (v ([], 0) "C") [.read, .write] (Env.below takeAll L)
#guard targetAt nestedAdd addSites [[], []] [0] (copyPlace ([0], 0) 0) [.read, .write] (Env.below takeAll 2)
#guard [2, 1].all fun L =>
  twoStarts nestedAdd [[], []] [0] addFamily (some (.owned (u8 7))) 6 (Env.below takeAll L) &&
    twoStarts nestedAdd [[], []] [1] addFamily (some (.owned (u8 10))) 4 (Env.below takeAll L)
#guard ([(0, 7), (1, 8)] : List (Nat × Int)).all fun (i, w) =>
  twoStarts nestedAdd [[], [], [0]] [0, i] addFamily (some (.owned (u8 w))) 4 (Env.below takeAll 2)

#guard exitOf (run nestedAdd) == some 13
#guard exitOf (run nestedAdd takeAll) == some 13

/-! ## A cell containing a field already redirected by the starter -/

namespace NestedField

def whole := v ([], 0) "A"
def firstField := at' ([], 0) "A" 0
def outerCopy := copyPlace ([0], 0) 0
def mark : Cell := { cell := firstField, family := .mark (u8 1) }
def singleton : Cell := { cell := whole, family := .op (pair 1 1) (fun _ _ => pair 1 1) }

/-- The abstract operation has just one possible operand at this cell.
It exercises the quantifier over lawful families in the Lean statement. -/
theorem singletonLawful : singleton.family.Lawful (fun x => x = pair 1 1) := by
  exact ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ h => h.symm⟩

/-- The same write and following read with either inner cell. -/
def script (inner : Cell) : Script := ⟨[
  [ fun _ => .write whole (.owned (pair 1 1)) (.finish (.overlap
      [((1, 0), [("r", .ref whole)]), ((2, 0), [])] [mark] (0, 1))),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.overlap [((3, 0), [("r", .ref whole)]), ((2, 0), [])] [inner] (1, 1)),
    fun _ => .read firstField fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ],
  [ fun _ => .write firstField (.owned (u8 1)) (.finish (.ret [])) ]
]⟩

def judge := pathJudges (identities := ["singleton"])
def marking : FootAccess Path' := { use := .markWrite 0 "one" true, place := some ["A", "0"] }

def sites (inner : Cell) : Sites :=
  let innerUse : FootAccess Path' := if inner.cell == whole then
    { use := .opWrite 0 "singleton" true true, place := some ["A"] } else marking
  { view := fun o n =>
      if o == [] && n == 0 then .run [{ accesses := [marking, wr ["A"]] }, { accesses := [] }]
      else if o == [0] && n == 0 then .run [{ accesses := [innerUse] }, { accesses := [] }]
      else .run [],
    place := fun _ _ _ q =>
      if q == ["A"] then some whole else if q == ["A", "0"] then some firstField else none }

def ready : List StrandId := [[], [0], [0, 0], [0, 1]]

#guard [mark, singleton].all fun cl =>
  let c := script cl
  let S := sites cl
  (S.view [] 0).permits judge && (S.view [0] 0).permits judge && judge.runPermits [] &&
    targetAt c S [] [] firstField [.write] &&
    (if cl.cell == whole then targetAt c S [[]] [0] whole [.read, .write]
     else targetAt c S [[]] [0] outerCopy [.write]) &&
    (machinesOf c takeAll ready.length).all fun m =>
      sitesFaithfulAt judge S c m && rowsStayLocalAt c takeAll m && coveredInB S m &&
        cellsHoldAt c m && m.objects.isEmpty && m.strands.all (fun st => st.pending.isEmpty)

#guard [mark, singleton].all fun cl =>
  obligationsSoundB judge (sites cl) (script cl) takeAll ready.length

def sameOrigins (m n : Machine Pt) : Bool :=
  Probe.Determinism.listSame (fun (a b : StrandId × Counts) =>
    a.1 == b.1 && Probe.Determinism.countsSame a.2 b.2) m.origins n.origins

/-- At either cell the only legal value is its constant. Compare every
prefix with the one from the actual store, also after reinstalling the
initial value, which can change the order of the roots. -/
def starts (c : Script) (sched : List StrandId) (y : StrandId) (cl : Cell) : Bool :=
  (afterSteps c takeAll sched).any fun m =>
    let p := copyPlace (y, 0) 0
    let init := cl.family.initialCopy
    let value := some (Held.owned (if cl.cell == whole then pair 1 1 else u8 1))
    let paths := fun (s : Store) => alone c takeAll.solo y 4 { m with store := s }
    let base := paths m.store
    heldSame (m.store.get? p) init &&
      (base.getLast?.any fun u => (u.strand? y).any (·.completed)) &&
      [init, value].all fun w =>
        let vs := paths (m.store.setRoot p.root w)
        Probe.Determinism.listSame (fun (u t : Machine Pt) =>
          strandOptSame (u.strand? y) (t.strand? y) && u.trace == t.trace &&
          sameOrigins u t &&
          u.objects.isEmpty && t.objects.isEmpty && u.store.acts == t.store.acts &&
          sameStoreTest (u.store.setRoot p.root none) (t.store.setRoot p.root none) &&
          ((t.strand? y).any (soloLocations c takeAll.solo t)) &&
          ((u.trace.toList.drop m.trace.size).all fun e =>
            match e.kind with
            | .access a => !a.place.overlaps ((m.strand? y.dropLast).map
                (fun st => st.reached cl.cell) |>.getD cl.cell)
            | _ => true)) base vs &&
        twoStarts c sched y cl.family w

#guard [mark, singleton].all fun cl =>
  let c := script cl
  starts c [[]] [0] mark && starts c [[]] [1] mark &&
    starts c [[], [0]] [0, 0] cl && starts c [[], [0]] [0, 1] cl

def resumes (m : Machine Pt) : Bool :=
  (m.strand? [0]).any fun st =>
    !st.completed && (st.frames.map (·.point)) == [(1, 1)] &&
      match st.mode with
      | .run => true
      | _ => false

def joined := ready ++ [[0]]

#guard [mark, singleton].all fun cl =>
  let c := script cl
  (afterSteps c takeAll [[]]).any fun n =>
    let path := alone c takeAll.solo [0] 4 n
    (path.getLast?.any fun u => (u.strand? [0]).any (·.completed)) &&
      match path.filter resumes with
      | [u] => heldSame (u.store.get? outerCopy) (some (.owned (u8 1))) &&
          (stepBy c takeAll.solo u [0]).isSome
      | _ => false

#guard [mark, singleton].all fun cl =>
  (afterSteps (script cl) takeAll joined).any resumes

/- In the whole-pair case the first child replaces 1 with 1. Even
unconditional storage agreement with each completed child holds. -/
#guard
  let c := script singleton
  (afterSteps c takeAll [[], [0]]).any fun launch =>
    (afterSteps c takeAll ready).any fun m =>
      let ids : List StrandId := [[0, 0], [0, 1]]
      strandOptSame (launch.strand? [0]) (m.strand? [0]) &&
      (m.strand? [1]).any (fun st => st.steps == 0) && (waitingAtJoin m ids).isNone &&
      ids.all fun y =>
        (stepBy c takeAll.solo launch y).any fun u =>
          (u.strand? y).any (·.completed) && strandOptSame (m.strand? y) (u.strand? y) &&
            m.store.acts == u.store.acts && sameStoreTest m.store u.store &&
            sameOrigins m u

/-- For the actual child write, compare reaching the source operand on
the starter with replaying the suffix below the cell's reduction target. -/
def destinations (cl : Cell) : Option (Place × Place) := do
  let c := script cl
  let m ← afterSteps c takeAll [[], [0]]
  let st ← m.strand? [0]
  let n ← stepBy c takeAll.solo m [0, 0]
  let target := st.reached cl.cell
  (stepEvents m n).findSome? fun e =>
    match e.kind with
    | .access a =>
      if a.writes && a.place.root == (copyPlace ([0, 0], 0) 0).root then
        some (st.reached firstField, ⟨target.root, target.path ++ a.place.path⟩)
      else none
    | _ => none

def agrees (cl : Cell) : Bool :=
  (afterSteps (script cl) takeAll joined).any fun m =>
    heldSame (m.store.get? outerCopy) (some (.owned (u8 1)))

#guard destinations mark == some (outerCopy, outerCopy) && agrees mark
#guard (afterSteps (script mark) takeAll joined).any fun m => (stepBy (script mark) takeAll m [0]).isSome
#guard destinations singleton == some (outerCopy, firstField)
#guard (afterSteps (script singleton) takeAll joined).any fun m =>
  (m.store.get? outerCopy).isNone && heldSame (m.store.get? whole) (some (.owned (pair 1 1)))
#guard failsAt (script singleton) takeAll joined [0]
  "a read of a place that does not exist, holds no value or does not admit it"

/-- Both children must finish. Check the contribution premise on the
actual accesses of each isolated execution from the nested launch. -/
def copyAccesses (c : Script) (sched : List StrandId) (cl : Cell) : Bool :=
  (afterSteps c takeAll sched).any fun m =>
    (m.strand? [0]).any fun st =>
      [[0, 0], [0, 1]].all fun y =>
        (alone c takeAll.solo y 4 m).getLast?.any fun u =>
          (u.strand? y).any (·.completed) && (stepEvents m u).all fun e =>
            match e.kind with
            | .access a => cl.copyAccess st.reach y 0 a.place
            | _ => true

#guard !copyAccesses (script singleton) [[], [0]] singleton
#guard copyAccesses (script mark) [[], [0]] mark
#guard copyAccesses keptTarget [[], [], [0]] { cell := v ([], 0) "C", family := addFamily }
#guard copyAccesses nestedAdd [[], [], [0]] { cell := v ([], 0) "C", family := addFamily }

/-- Only field 0 is redirected on the starter. Compare the two field
accesses under copy 1 and the same path under a different copy. -/
def indexedReach : StrandReach := { redirect := [(firstField, outerCopy)] }

def indexedField (i d : Nat) : Place :=
  ⟨(copyPlace ([0, 0], 0) i).root, [d]⟩

#guard !singleton.copyAccess indexedReach [0, 0] 1 (indexedField 1 0)
#guard singleton.copyAccess indexedReach [0, 0] 1 (indexedField 1 1)
#guard singleton.copyAccess indexedReach [0, 0] 1 (indexedField 0 0)
#guard !singleton.copyAccess indexedReach [0, 0] 1 firstField

/-! ## An ordinary write beside a mark in one record (#1131) -/

def recordValue (first : Option Owned) (second : Int) : Held :=
  .owned (.agg false 0 (Parts.ofList [first, some (u8 second), some (u8 5)]))

def besideMark : Script := ⟨[
  [ fun _ => .write whole (recordValue none 4) (.finish (.overlap
      [((1, 0), [("r", .ref whole)]), ((2, 0), [])] [] (0, 1))),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.overlap [((3, 0), [("r", .ref whole)]),
      ((4, 0), [("r", .ref whole)])] [mark] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ],
  [ fun _ => .write firstField (.owned (u8 1))
      (.write (at' ([], 0) "A" 1) (.owned (u8 9)) (.finish (.ret []))) ],
  [ fun _ => .read (at' ([], 0) "A" 2) fun h =>
      if heldSame (some h) (some (.owned (u8 5))) then .finish (.ret [])
      else .outside "the sibling changed the field read" ]
]⟩

def besideSites (readField : String) : Sites :=
  { view := fun o _ =>
      if o.isEmpty then .run [{ accesses := [wr ["A"]] }, { accesses := [] }]
      else .run [{ accesses := [marking, wr ["A", "1"]] }, { accesses := [rd ["A", readField]] }]
    place := fun _ _ _ q => rootPlace q }

#guard ((besideSites "2").view [0] 0).permits pathJudges
#guard !((besideSites "1").view [0] 0).permits pathJudges
#guard obligationsSoundB pathJudges (besideSites "2") besideMark takeAll 1
#guard
  let S := besideSites "2"
  (S.view [] 0).permits pathJudges && targetAt besideMark S [[]] [0] firstField [.write] &&
    (machinesOf besideMark takeAll joined.length).all fun m =>
      sitesFaithfulAt pathJudges S besideMark m && rowsStayLocalAt besideMark takeAll m &&
        coveredInB S m

#guard (afterSteps besideMark takeAll ready).any fun m =>
  let absent := at' ([], 0) "A" 3
  m.store.placeExists firstField && !m.store.placeExists absent &&
    (m.store.get? firstField).isNone && (m.store.get? absent).isNone &&
    heldSame (m.store.get? whole) (some (recordValue none 9))

#guard
  let matchesRecord := fun (m : Machine Pt) =>
    resumes m && heldSame (m.store.get? whole) (some (recordValue (some (u8 1)) 9))
  (afterSteps besideMark takeAll joined).any matchesRecord &&
    (afterSteps besideMark takeAll [[]]).any fun n =>
      (alone besideMark takeAll.solo [0] 3 n).getLast?.any matchesRecord

end NestedField

/-! ## Returned copies in member order -/

example (w : Option Held) : Family.CopyChain u8Values addFamily [] w w := rfl

example : Family.CopyChain u8Values (.mark (u8 1)) [none, some (.owned (u8 1)), none]
    none (some (.owned (u8 1))) := by
  exact ⟨none, Or.inr ⟨rfl, rfl⟩, some (.owned (u8 1)), Or.inl ⟨rfl, rfl⟩,
    some (.owned (u8 1)), Or.inr ⟨rfl, rfl⟩, rfl⟩

example : Family.CopyChain u8Values addFamily [some (.owned (u8 1)), some (.owned (u8 2))]
    (some (.owned (u8 7))) (some (.owned (u8 10))) := by
  exact ⟨some (.owned (u8 8)), ⟨u8 1, ⟨1, rfl⟩, rfl, rfl⟩,
    some (.owned (u8 10)), ⟨u8 2, ⟨2, rfl⟩, rfl, rfl⟩, rfl⟩

example : ¬ Family.CopyChain u8Values (.mark (u8 1)) [none] none (some (.owned (u8 1))) := by
  simp [Family.CopyChain, Family.Leaves, Family.initialCopy]

example : ¬ Family.CopyChain u8Values addFamily [none] (some (.owned (u8 7))) (some (.owned (u8 7))) := by
  simp [Family.CopyChain, Family.Leaves, Family.initialCopy, addFamily]

/-! ## The launch used by a completed child -/

-- Compare lists in order, including the whole trace. Exclude function
-- fields (walks, pending releases, guards and cell operations) by checking
-- that the script has none at either endpoint.
open Probe.Determinism in
def sameEndpoint (left right : Option (Machine Pt)) : Bool :=
  let plain := fun (m : Machine Pt) =>
    m.walks.isEmpty && m.strands.all fun st =>
      st.pending.isEmpty && match st.mode with
      | .run => true
      | .joining _ cells _ => cells.isEmpty
      | _ => false
  match left, right with
  | some m, some n =>
    plain m && plain n && m.store.acts == n.store.acts &&
    listSame (fun a b => a.1 == b.1 && Probe.Determinism.heldSame a.2 b.2) m.store.roots n.store.roots &&
    listSame strandSame m.strands n.strands && m.trace == n.trace &&
    listSame (fun a b => a.1 == b.1 && countsSame a.2 b.2) m.origins n.origins &&
    m.objects == n.objects && m.members == n.members && m.record == n.record &&
    optHeldSame m.ended n.ended && m.endedByHost == n.endedByHost &&
    m.shared == n.shared && m.hostDone == n.hostDone && m.ends == n.ends
  | _, _ => false

/-- Strand [0] binds x without an event. Child [1,0] joins a site
before its last row. Only the negative control reads the other strand's x.
After returning, [0] visits an empty site so that both machines also
agree on the order of the records of origin counts. -/
def launchOrder (reads : Bool) (args : List (String × Held) := [("x", .owned (u8 1))]) : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [])] [] (0, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.goto (1, 1)),
    fun _ => .finish (.call (3, 0) args [] (1, 2)),
    fun _ => .finish (.overlap [] [] (1, 3)), fun _ => .finish (.goto (1, 3)) ],
  [ fun _ => .finish (.overlap [((4, 0), []), ((3, 0), [])] [] (2, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.overlap [((3, 0), []), ((3, 0), [])] [] (4, 1)),
    fun _ => if reads then .read (v ([0], 1) "x") fun _ => .finish (.ret [])
             else .finish (.ret []) ]
]⟩

-- Isolate the source of an identical end status with recording off.
#guard
  let m : Machine Pt := Machine.start (launchOrder false) false
  let terminal := { m with ended := some (.owned (u8 1)) }
  sameEndpoint (some terminal) (some terminal) &&
    !sameEndpoint (some terminal) (some { terminal with endedByHost := true })

def throughChild : List StrandId :=
  [[1, 0], [1, 0, 0], [1, 0, 1], [1, 0], [1, 0], [1, 1], [0], [0]]

def atParent (reads : Bool) (sched : List StrandId) :=
  afterSteps (launchOrder reads) takeAll (sched ++ throughChild)

-- Commute the goto, then the call. Different starts, identical endpoints.
#guard sameEndpoint (afterSteps (launchOrder false) takeAll [[], [1], [0]])
  (afterSteps (launchOrder false) takeAll [[], [0], [1]])
#guard !sameEndpoint (afterSteps (launchOrder false) takeAll [[], [1]])
  (afterSteps (launchOrder false) takeAll [[], [0], [1]])
#guard [false, true].all fun reads =>
  sameEndpoint (atParent reads [[], [0], [0], [1]]) (atParent reads [[], [0], [1], [0]])

-- Returning from an empty activation emits no event. The outside step
-- between one launch and the other changes existence even without a value.
#guard
  let c := launchOrder false []
  let p := v ([0], 1) "x"
  let before := afterSteps c takeAll [[], [0], [0], [1]]
  let after := afterSteps c takeAll [[], [0], [0], [0], [1]]
  sameEndpoint (before.bind fun m => stepBy c takeAll m [0]) after &&
    before.any (fun m => m.originOf [0] == [0] && m.store.placeExists p && !m.store.holds p) &&
    after.any fun m => !m.store.placeExists p && !m.store.holds p

def readyParent (reads : Bool) : Bool :=
  (atParent reads [[], [0], [0], [1]]).any fun m =>
    [[1, 0], [1, 1]].all (fun y => (m.strand? y).any (·.completed)) &&
    waitingAtJoin m [[1, 0], [1, 1]] == none && (stepBy (launchOrder reads) takeAll m [1]).isSome

def isolatedChild (reads : Bool) (sched : List StrandId) (steps : Nat) : Bool :=
  let c := launchOrder reads
  let y := [1, 0]
  (afterSteps c takeAll sched).any fun start =>
    (start.strand? [0]).any (·.steps == steps) &&
    start.store.placeExists (v ([0], 1) "x") == (steps == 2) &&
    (alone c takeAll.solo y 4 start).any fun m =>
      (m.strand? y).any (·.completed) && (m.strand? [0]).any (·.steps == steps)

#guard readyParent false && readyParent true
#guard isolatedChild false [[], [1]] 0
#guard isolatedChild false [[], [0], [1]] 1
#guard isolatedChild false [[], [0], [0], [1]] 2
#guard isolatedChild true [[], [0], [0], [1]] 2
-- The other strand's parameter exists only after its call. The actual
-- read succeeds on both schedules. In isolation it fails before the call,
-- and even the successful isolated read violates the row's locality.
#guard !isolatedChild true [[], [0], [1]] 1
#guard (afterSteps (launchOrder true) takeAll [[], [0], [1]]).any fun start =>
  (alone (launchOrder true) takeAll.solo [1, 0] 3 start).any fun m =>
    match stepStrand (launchOrder true) takeAll.solo m [1, 0] with
    | .stop (.stuck why) =>
      why == "a read of a place that does not exist, holds no value or does not admit it"
    | _ => false

#guard [false, true].all fun reads =>
  (afterSteps (launchOrder reads) takeAll [[], [0], [0], [1]]).any fun start =>
    (alone (launchOrder reads) takeAll.solo [1, 0] 3 start).any fun m =>
      (m.strand? [1, 0]).any fun st =>
        st.frames.head?.any (·.point == (4, 1)) &&
        soloLocations (launchOrder reads) takeAll.solo m st != reads

/-! ## A ready join after the members ended their first activations -/

/-- The first outer member launches a site with no cells. Each inner
member makes a tail transfer from its first frame, whose owed drop ends
the member's first activation before the member returns. The premise of
members' first frames excludes this script (below, `#1613`); the machine's
join is defined on it all the same. -/
def tailMembers : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), []), ((3, 0), [])] [] (0, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.overlap [((2, 0), []), ((2, 0), [])] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.tail (3, 0) [] []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

def tailSites : Sites :=
  { privateSites with view := fun o n =>
      if (o.isEmpty || o == [0]) && n == 0 then .run two else .run [] }

/-- Both launches, then each inner member's transfer, owed drop and return. -/
def tailReady : List StrandId :=
  [[], [0], [0, 0], [0, 0], [0, 0], [0, 1], [0, 1], [0, 1]]

/-- The starter can join both members, and neither first activation exists. -/
def joinsWithout (m : Machine Pt) : Bool :=
  let ids : List StrandId := [[0, 0], [0, 1]]
  waitingAtJoin m ids == none &&
    ((m.strand? [0]).any fun st => st.member && !st.completed && st.pending.isEmpty &&
      match st.mode with
      | .joining js [] _ => js == ids
      | _ => false) &&
    ids.all fun z => (m.strand? z).any (·.completed) && !m.store.acts.contains (z, 0)

#guard obligationsSoundB pathJudges tailSites tailMembers takeAll tailReady.length
#guard takenMembersDefined pathJudges tailSites tailMembers takeAll tailReady.length
-- `JoinAvailable.children` once required each `(z, 0)` to exist here.
#guard (afterSteps tailMembers takeAll tailReady).any joinsWithout
-- The join is defined without them and resumes the starter after the site.
#guard (afterSteps tailMembers takeAll tailReady).any fun m =>
  (stepBy tailMembers takeAll m [0]).any fun n =>
    (n.strand? [0]).any fun st => st.frames.head?.any (·.point == (1, 1))

/-- Whether neither inner member's replacement activation `(z, 1)`, which its
tail transfer began, exists in the store, a binding of it included. -/
def replacementsGone (m : Machine Pt) : Bool :=
  ([[0, 0], [0, 1]] : List StrandId).all fun z =>
    !m.store.acts.contains (z, 1) && !m.store.placeExists (Place.binding (z, 1) "x")

-- A member's last return ends the activation its tail transfer began, as a
-- return to a caller does, so after the actual join neither replacement
-- activation is in the store.
#guard (afterSteps tailMembers takeAll tailReady).any fun m =>
  (stepBy tailMembers takeAll m [0]).any replacementsGone
-- Run in order on the starter's stack from its own launch, each member's
-- return to the starter's frame drops its replacement activation, and the
-- starter resumes after the site with neither one.
#guard (afterSteps tailMembers takeAll [[]]).any fun start =>
  ((alone tailMembers takeAll.solo [0] 7 start).getLast?).any fun u =>
    (u.strand? [0]).any (fun st => st.frames.head?.any (·.point == (1, 1))) && replacementsGone u
-- Run alone from the inner launch to its return, each inner member keeps no
-- activation of its own but possibly its first.
#guard (afterSteps tailMembers takeAll [[], [0]]).any fun start =>
  ([[0, 0], [0, 1]] : List StrandId).all fun z =>
    ((alone tailMembers takeAll.solo z 3 start).getLast?).any fun u =>
      (u.strand? z).any (·.completed) && !u.store.acts.any fun a => a.1 == z && a.2 != 0

/-- The root context starts context `[0]`, whose first frame makes a tail
transfer and then returns; the root joins it. -/
def tailStarted : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)),
    fun _ => .finish (.join (0, 2)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.tail (2, 0) [] []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

-- The started context's last return ends the activation its transfer began,
-- and the join ends no other: after the join neither of its activations is
-- in the store, and the root runs on after the join.
#guard (afterSteps tailStarted takeAll [[], [0], [0], [0], [], []]).any fun m =>
  (m.strand? [0]).any (·.completed) &&
    (m.strand? []).any (fun st => st.frames.head?.any (·.point == (0, 2))) &&
    !m.store.acts.contains ([0], 0) && !m.store.acts.contains ([0], 1)

/-! ## A member's self-tail transfer from its first frame (#1613)

A transfer from a member's first frame drops the member's first activation
`(z, 0)` with its bindings, among them the member's copies of the cells it
accumulates [WAIT-2, FN-10]. PAR-1 gives no permission to a member one of
whose rows leaves it other than by its normal continuation, and a self-tail
transfer is the sole expression of a `return` statement. The premise of
members' first frames (`firstFrameChecks`) holds of a machine where such a
member's view says its row leaves; the scripts below show that it fails where
the view does not, and each other premise holds there, so the failure is the
first frames'. -/

/-- The first member writes the mark `M[0]` through its reference, then
transfers to a new activation of itself, which returns. In order the write
reaches `M[0]` and the entry exits with 1. Taken, the write reaches the
member's copy, a binding of its first activation, and the transfer's drop of
that activation removes the copy, so the join finds no mark and the entry
exits with 0. -/
def tailMark : Script := ⟨[
  [ fun a => .write (v a "M") (.owned (Owned.agg false 0 (.full (Owned.bool false) .nil)))
      (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("m", .ref ⟨.binding a "M", [0]⟩), ("x", .owned (u8 1))]), ((2, 0), [])]
      [{ cell := ⟨.binding a "M", [0]⟩, family := .mark (Owned.bool true) }] (0, 2)),
    fun a => .read ⟨.binding a "M", [0]⟩ fun y =>
      match y with
      | .owned w => .finish (.ret [(statusOwned (if w.isTrue then 1 else 0))])
      | _ => .outside "not a mark" ],
  [ fun a => .read (v a "x") fun x =>
      if heldSame (some x) (some (.owned (u8 1))) then
        .read (v a "m") fun r =>
          match r with
          | .ref p => .write p (.owned (Owned.bool true)) (.finish (.goto (1, 1)))
          | _ => .outside "not a reference"
      else .finish (.ret []),
    fun a => .read (v a "m") fun r => .finish (.tail (1, 0) [("m", r), ("x", .owned (u8 0))] []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

def tailMarkViews : List (Member Path') :=
  [{ accesses := [{ use := .markWrite 0 "true" true, place := some ["M", "0"] }] }, { accesses := [] }]

/-- The same views, the first member's saying that a row of it leaves it. -/
def tailMarkLeavingViews : List (Member Path') :=
  [{ accesses := [{ use := .markWrite 0 "true" true, place := some ["M", "0"] }], leaves := true },
   { accesses := [] }]

#guard (pathJudges).runPermits tailMarkViews
-- The two choices end differently: the machine loses the copy.
#guard (finals tailMark {}).map (·.ended) == [some (renderHeld (status 1))]
#guard (finals tailMark takeAll).map (·.ended) == [some (renderHeld (status 0))]
-- Every other premise holds of both choices; the first frames' fails of both,
-- the member in order on its starter's stack included.
#guard premisesBesideFirstFrames pathJudges (oneSite tailMarkViews) tailMark {}
#guard premisesBesideFirstFrames pathJudges (oneSite tailMarkViews) tailMark takeAll
#guard !firstFramesHold (oneSite tailMarkViews) tailMark {}
#guard !firstFramesHold (oneSite tailMarkViews) tailMark takeAll
#guard !premisesHold pathJudges (oneSite tailMarkViews) tailMark {}
#guard !premisesHold pathJudges (oneSite tailMarkViews) tailMark takeAll
-- A view that says the first member leaves is accepted by the premise and
-- refused by PAR-1: the member has no permission.
#guard firstFramesHold (oneSite tailMarkLeavingViews) tailMark takeAll
#guard !(pathJudges).runPermits tailMarkLeavingViews

/-- The first member calls a function that makes the self-tail transfer: the
transfer is from the callee's frame, which ends the callee's first
activation and not the member's, so both choices end alike. -/
def tailMarkNested : Script := ⟨[
  [ fun a => .write (v a "M") (.owned (Owned.agg false 0 (.full (Owned.bool false) .nil)))
      (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("m", .ref ⟨.binding a "M", [0]⟩)]), ((2, 0), [])]
      [{ cell := ⟨.binding a "M", [0]⟩, family := .mark (Owned.bool true) }] (0, 2)),
    fun a => .read ⟨.binding a "M", [0]⟩ fun y =>
      match y with
      | .owned w => .finish (.ret [(statusOwned (if w.isTrue then 1 else 0))])
      | _ => .outside "not a mark" ],
  [ fun a => .read (v a "m") fun r =>
      match r with
      | .ref p => .write p (.owned (Owned.bool true)) (.finish (.goto (1, 1)))
      | _ => .outside "not a reference",
    fun _ => .finish (.call (3, 0) [] [] (1, 2)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.tail (3, 1) [] []),
    fun _ => .finish (.ret []) ]
]⟩

#guard (finals tailMarkNested {}).map (·.ended) == [some (renderHeld (status 1))]
#guard (finals tailMarkNested takeAll).map (·.ended) == [some (renderHeld (status 1))]
#guard premisesHold pathJudges (oneSite tailMarkViews) tailMarkNested {}
#guard premisesHold pathJudges (oneSite tailMarkViews) tailMarkNested takeAll

/-- The first member only transfers, touching no cell, and the site
accumulates the operation cell `C[0]`. The transfer's drop removes the
member's copy of `C[0]`, so the join of the taken site reads a copy that is
not there and is stuck, though the member never touched the cell. -/
def tailNoTouch : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (Owned.agg false 0 (.full (u8 0) .nil))) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap [((1, 0), []), ((2, 0), [])]
      [{ cell := ⟨.binding a "C", [0]⟩, family := .op (u8 0) tens }] (0, 2)),
    fun a => .read ⟨.binding a "C", [0]⟩ fun x =>
      match x with
      | .owned (.int _ _ c) => .finish (.ret [(statusOwned c)])
      | _ => .outside "not a cell" ],
  [ fun _ => .finish (.tail (1, 1) [] []),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]
]⟩

def tailNoTouchViews : List (Member Path') :=
  [{ accesses := [{ use := .cellRead 0 true, place := some ["C", "0"] },
                  { use := .opWrite 0 "tens" true true, place := some ["C", "0"] }] },
   { accesses := [{ use := .cellRead 0 true, place := some ["C", "0"] },
                  { use := .opWrite 0 "tens" true true, place := some ["C", "0"] }] }]

#guard (pathJudges).runPermits tailNoTouchViews
#guard (finals tailNoTouch {}).map (·.ended) == [some (renderHeld (status 0))]
#guard (finals tailNoTouch takeAll).map (·.ended) == [none]
-- Both members have returned, the first one's copy is gone and the other's
-- is there, and the starter's join is stuck.
#guard (afterSteps tailNoTouch takeAll [[], [], [0], [0], [0], [1]]).any fun m =>
  ([[0], [1]] : List StrandId).all (fun z => (m.strand? z).any (·.completed)) &&
    !m.store.placeExists (copyPlace ([0], 0) 0) && m.store.placeExists (copyPlace ([1], 0) 0) &&
    stuckB tailNoTouch takeAll m []
#guard premisesBesideFirstFrames pathJudges (oneSite tailNoTouchViews) tailNoTouch takeAll
#guard !firstFramesHold (oneSite tailNoTouchViews) tailNoTouch takeAll
#guard !firstFramesHold (oneSite tailNoTouchViews) tailNoTouch {}

-- The members of `tailMembers`, which transfer from their first frames too,
-- are no more within the premise of members' first frames.
#guard premisesBesideFirstFrames pathJudges tailSites tailMembers takeAll
#guard !firstFramesHold tailSites tailMembers takeAll
#guard !premisesHold pathJudges tailSites tailMembers takeAll

end Probe.MemberSteps
