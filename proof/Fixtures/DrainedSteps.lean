import Whitefoot.CleanupTransfers
import Fixtures.CleanupTransfer

/-!
# Cleanup that moves between strands, decided on scripts

`Whitefoot/CleanupTransfers.lean` states how steps and drained steps answer
each other, and `Whitefoot/Concurrency.lean` the two premises on handles of
shared objects. Each has a form here or in `Whitefoot/PremiseForms.lean`, and
`#guard`s run it at every state that has not ended of every execution of a
script with every order open, one state of each class of `Machine.Alike`. A
script whose clauses are read meets `CleanupPremises`. The section on what the
exchange needs shows the form false under a comparison that sees who cleaned up,
where the last end of a shared object's handles exchanges, where a claim
exchanges with a read of another part of its word, and of a script with a race.
-/

namespace Probe.DrainedSteps

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.CleanupTransfer

variable {C P Q : Type} [Code C P] [BEq P]

/-! ## The states -/

/-- One of each class of `Machine.Alike`. -/
def distinctAlike (ms : List (Machine P)) : List (Machine P) :=
  ms.foldl (fun acc m => if acc.any (alikeB m) then acc else m :: acc) []

/-- The states every execution from `level` passes through, one of each class
at each length; `none` when one takes more than `fuel` steps. -/
def reachedFrom (c : C) (u : Env) : Nat → List (Machine P) → Option (List (Machine P))
  | _, [] => some []
  | 0, _ => none
  | n + 1, level =>
    (reachedFrom c u n (distinctAlike (level.flatMap fun m => (stepsFrom c u m).map (·.2)))).map (level ++ ·)

/-- The states of `c` with every order open; `[]` when an execution takes
more than 60 steps, which fails every form below. -/
def openStates (c : C) (env : Env) : List (Machine P) :=
  (reachedFrom c env.unordered 60 [Machine.start c]).getD []

/-! ## The premises -/

/-- `MembersEndNoOutsideShared` over the states of `c`. -/
def membersEndNoShared (c : C) (env : Env) : Bool :=
  let ms := openStates c env
  !ms.isEmpty && ms.all fun m => (stepsFrom c env.unordered m).all fun (s, m') =>
    membersEndNoOutsideSharedAt m m' s

/-- `CleanupPremises` over the states of `c`, but of its cleanups only that
the step a strand owes next is defined. -/
def cleanupPremisesAtHeadB (c : C) (env : Env) : Bool :=
  let u := env.unordered
  let ms := openStates c env
  !ms.isEmpty && ms.all fun m =>
    handlesCountedAt m && rowsStayLocalAt c u m && frozenHoldsNoSharedAt m &&
      (m.ended.isSome || m.strands.all fun st =>
        !m.cleansNext st.id || (stepAt c u m (.strand st.id)).isSome) &&
      (!Probe.Determinism.isFinal c u m || !races m.trace)

/-- `CleanupPremises` over the states of `c`, with the owed cleanup steps
defined, as they are where it holds (`CleanupPremises.defined`). -/
def cleanupPremisesB (c : C) (env : Env) : Bool :=
  cleanupPremisesAtHeadB c env && (openStates c env).all cleanupOwnedAt

/-- The premises a site's views give, over the states of `c`. -/
def viewsHold (J : Judges Q) (S : SitesOf Q) (c : C) (env : Env) : Bool :=
  let ms := openStates c env
  !ms.isEmpty && ms.all fun m => sitesAtChoice env J S c m && firstFrameChecks S c m && coveredInB S m

/-! ## The comparisons -/

/-- Two optional strands are the same but for their counts of steps. -/
def untimedSame (a b : Option (Strand P)) : Bool :=
  strandOptSame (a.map Strand.untimed) (b.map Strand.untimed)

/-- `Machine.AlikeButCleanup` decided; a walk is compared as `alikeB` compares
it. -/
def alikeButCleanupB (m n : Machine P) : Bool :=
  let ks := m.cleanupEvents
  let ks' := n.cleanupEvents
  sameStoreTest m.store n.store &&
    m.store.acts.all (n.store.acts.contains ·) && n.store.acts.all (m.store.acts.contains ·) &&
    m.endedBindings.all (n.endedBindings.contains ·) && n.endedBindings.all (m.endedBindings.contains ·) &&
    ((m.objects ++ n.objects).map (·.1)).all (fun o => m.obj? o == n.obj? o) &&
    ((m.walks ++ n.walks).map (·.1)).all (fun o => (m.walk? o).isSome == (n.walk? o).isSome) &&
    ((m.strands ++ n.strands).map (·.id)).all (fun s => untimedSame (m.strand? s) (n.strand? s)) &&
    ((m.origins ++ n.origins).map (·.1)).all (fun o =>
      Probe.Determinism.countsSame (m.counts o) (n.counts o)) &&
    m.members.all (n.members.contains ·) && n.members.all (m.members.contains ·) &&
    m.record == n.record && heldSame m.ended n.ended &&
    m.shared == n.shared && m.hostDone == n.hostDone && m.ends == n.ends &&
    ((m.trace.toList ++ n.trace.toList).map (·.strand)).all (fun s =>
      eventsAlikeB (m.ownEvents s) (n.ownEvents s)) &&
    (ks ++ ks').all fun k => ks.count k == ks'.count k

/-- `DrainedLabel.Alike` decided. -/
def drainedLabelAlikeB (x y : DrainedLabel) : Bool :=
  labelAlikeB x.toStepLabel y.toStepLabel && x.lastShared == y.lastShared

/-- `DrainedLabel.Apart` without its last clause, on the accesses of one word,
decided; it takes the condition on the last ends of shared objects' handles
when `last`. -/
def placesApartB (last : Bool) (x y : DrainedLabel) : Bool :=
  x.source.concerns != y.source.concerns &&
  x.events.all (fun e => y.events.all fun e' =>
    match e.kind, e'.kind with
    | .access a, .access b => !a.overlaps b || (!a.writes && !b.writes)
    | _, _ => true) &&
  x.events.all fun e => y.events.all fun e' =>
    match e.kind.objectUse, e'.kind.objectUse with
    | some (o, _), some (o', _) =>
      o != o' || (e.kind.useApart e'.kind &&
        (!last || (!x.lastShared.contains o && !y.lastShared.contains o)))
    | _, _ => true

/-- The last clause of `DrainedLabel.Apart` decided. -/
def wordsApartB (x y : DrainedLabel) : Bool :=
  x.events.all fun e => y.events.all fun e' =>
    match e.kind, e'.kind with
    | .access a, .access b =>
      match a.place.root with
      | .word w => b.place.root != .word w || (!a.claim && !b.claim)
      | _ => true
    | _, _ => true

/-- `DrainedLabel.MayExchange` decided but for the clause on the accesses of
one word; `last` as for `placesApartB`. -/
def placesMayExchangeB (last : Bool) (x y : DrainedLabel) : Bool :=
  placesApartB last x y && sparesB y.toStepLabel x.toStepLabel && sparesB x.toStepLabel y.toStepLabel

/-- `DrainedLabel.MayExchange` decided but for its condition on the last ends
of shared objects' handles, which it takes when `last`. -/
def mayExchangeB (last : Bool) (x y : DrainedLabel) : Bool :=
  placesMayExchangeB last x y && wordsApartB x y

/-- `DrainedLabel.MayPass` decided. -/
def mayPassB (x y : DrainedLabel) : Bool := mayExchangeB true x y.beforeEnd

/-- `Machine.Distinct` decided. -/
def distinctB (m : Machine P) : Bool :=
  (m.store.roots.map (·.1)).Nodup && m.store.acts.Nodup && (m.objects.map (·.1)).Nodup &&
    (m.strands.map (·.id)).Nodup

/-! ## The clauses -/

/-- The step of source `s` from `d` followed by `dr`, which is a drain but in
the guards that show what the forms reject, with its label. The host's
termination is one only where `host`, which no statement has. -/
def steppedFrom (dr : Machine P → Machine P) (c : C) (u : Env) (d : Machine P) (s : StepSource)
    (host : Bool := false) : Option (DrainedLabel × Machine P) :=
  if s == .terminate && !host then none
  else (stepAt c u d s).map fun d' => (drainedLabelOf d d' s, dr d')

/-- The drained step of source `s` from `d`, with its label. -/
def drainedFrom (c : C) (u : Env) (d : Machine P) (s : StepSource) (host : Bool := false) :
    Option (DrainedLabel × Machine P) :=
  steppedFrom Machine.drain c u d s host

/-- The drained steps from `d`. -/
def drainedSteps (c : C) (u : Env) (d : Machine P) (host : Bool := false) : List (DrainedLabel × Machine P) :=
  (Probe.Determinism.sources d).filterMap (drainedFrom c u d · host)

/-- The machine after strand `s`'s cleanup steps from `m`. -/
def cleanedBy (c : C) (u : Env) (s : StrandId) : Nat → Machine P → Machine P
  | 0, m => m
  | n + 1, m =>
    if m.cleansNext s then
      match stepAt c u m (.strand s) with
      | some m' => cleanedBy c u s n m'
      | none => m
    else m

/-- `Machine.QuietTo` decided. -/
def quietB (m m₁ : Machine P) : Bool :=
  history m₁.trace == history m.trace &&
    m.strands.all fun st => (m₁.strand? st.id).map (·.completed) == some st.completed

/-- `CleanupExpands` at one machine, from its own drained form. -/
def expandsAt (dr : Machine P → Machine P) (c : C) (u : Env) (m : Machine P) : Bool :=
  distinctB (dr m) && ((Probe.Determinism.sources m).filterMap (steppedFrom dr c u (dr m))).all fun (l, d') =>
    let m₁ := cleanedBy c u l.source.concerns 60 m
    distinctB d' && quietB m m₁ &&
      match steppedFrom dr c u m₁ l.source with
      | some (l', d'') => drainedLabelAlikeB l' l && alikeButCleanupB d'' d'
      | none => false

/-- `CleanupFinishes` at one machine. -/
def finishesAt (dr : Machine P → Machine P) (c : C) (u : Env) (m : Machine P) : Bool :=
  let d := dr m
  !d.strands.all (·.pending.isEmpty) ||
    let m₁ := m.strands.foldl (fun x st => cleanedBy c u st.id 60 x) m
    quietB m m₁ && m₁.strands.all (·.pending.isEmpty) && alikeButCleanupB d m₁

/-- `CleanupProjects` at one machine. -/
def projectsAt (dr : Machine P → Machine P) (c : C) (u : Env) (m : Machine P) (host : Bool := false) : Bool :=
  let d := dr m
  (stepsFrom c u m).all fun (s, m') =>
    if s == .terminate && !host then true
    else if m.sourceCleans s then alikeButCleanupB d (dr m')
    else
      match steppedFrom dr c u d s host with
      | some (l, d') => drainedLabelAlikeB l (drainedLabelOf m m' s) && alikeButCleanupB (dr m') d'
      | none => false

/-- `DrainedStepsRespect` at two equivalent machines. -/
def drainedRespectsAt (c : C) (u : Env) (d e : Machine P) : Bool :=
  (drainedSteps c u d).all fun (l, d') =>
    match drainedFrom c u e l.source with
    | some (l', e') => drainedLabelAlikeB l' l && distinctB e' && alikeButCleanupB d' e'
    | none => false

/-- `Machine.LeavesShared` decided. -/
def leavesSharedB (d : Machine P) (x y : DrainedLabel) : Bool :=
  d.objects.all fun (o, ob) =>
    ob.kind != .shared || x.endsOf o == 0 || y.endsOf o == 0 || x.endsOf o + y.endsOf o < ob.handles

/-- `DrainedStepsPass` at the drained form of one machine: the host's
termination counts as a step where `host`, and the second clause takes
`Machine.LeavesShared` where `shared`. -/
def passesAt (c : C) (u : Env) (m : Machine P) (host : Bool := false) (shared : Bool := true) : Bool :=
  let d := m.drain
  let answers := fun (x : Machine P) (b : DrainedLabel) (e : Machine P) =>
    match drainedFrom c u x b.source host with
    | some (b', e') => drainedLabelAlikeB b' b && heldSame e'.ended e.ended
    | none => false
  let mayEnd := fun (a b : DrainedLabel) =>
    (List.range ((a.events ++ b.events).countP Event.host)).any fun i => terminatesBy u (d.hostDone + i)
  let steps := drainedSteps c u d host
  steps.all fun (a, d₁) =>
    (drainedSteps c u d₁ host).all (fun (b, e) => !mayPassB a b || answers d b e) &&
    steps.all fun (b, e) =>
      !mayPassB a b || mayEnd a b || (shared && !leavesSharedB d a b) || answers d₁ b e

/-- `DrainedStepsExchange` at the drained form of one machine, for the pairs
of labels `ok` admits and the comparison `alike`, with
`DrainedStepsRespect` at the two machines it reaches. -/
def drainedExchangesAt (ok : DrainedLabel → DrainedLabel → Bool) (alike : Machine P → Machine P → Bool)
    (c : C) (u : Env) (m : Machine P) : Bool :=
  let d := m.drain
  (drainedSteps c u d).all fun (a, d₁) => (drainedSteps c u d₁).all fun (b, d₂) =>
    !ok a b ||
      match drainedFrom c u d b.source with
      | some (b', d₁') =>
        match drainedFrom c u d₁' a.source with
        | some (a', d₂') =>
          drainedLabelAlikeB b' b && drainedLabelAlikeB a' a && alike d₂ d₂' && drainedRespectsAt c u d₂ d₂'
        | none => false
      | none => false

/-- The six clauses of `CleanupTransfers` at every state of `c` that has not
ended, which is a script that meets their premises. No step leaves a state
that has. -/
def cleanupTransfersHold (c : C) (env : Env) : Bool :=
  let u := env.unordered
  cleanupPremisesB c env && (openStates c env).all fun m =>
    m.ended.isSome ||
      (expandsAt Machine.drain c u m && finishesAt Machine.drain c u m && projectsAt Machine.drain c u m &&
        drainedExchangesAt (mayExchangeB true) alikeButCleanupB c u m && passesAt c u m)

/-- Whether some two drained steps of `c` exchange that `ok` tells apart from
independent ones. -/
def exchangesBeyondIndependent (ok : DrainedLabel → DrainedLabel → Bool) (c : C) (env : Env) : Bool :=
  let u := env.unordered
  (openStates c env).any fun m => m.ended.isNone &&
    (drainedSteps c u m.drain).any fun (a, d₁) => (drainedSteps c u d₁).any fun (b, _) =>
      mayExchangeB true a b && ok a b && !independentB a.toStepLabel b.toStepLabel

/-! ## The clauses hold

Each script with members takes its site. -/

#guard cleanupTransfersHold flatRelease takeAll
#guard cleanupTransfersHold nestedRelease takeAll
#guard cleanupTransfersHold hostAfter takeAll
#guard cleanupTransfersHold besideFlat takeAll
#guard cleanupTransfersHold besideNested takeAll
#guard cleanupTransfersHold cutBeforeFirst takeAll
#guard cleanupTransfersHold cutBeforeJoin takeAll
#guard cleanupTransfersHold cutInCleanup takeAll
#guard cleanupTransfersHold cutBeside takeAll
#guard cleanupTransfersHold sharesInside takeAll
#guard cleanupTransfersHold sharesInsideStuck takeAll
#guard cleanupTransfersHold sharesBesideStatement takeAll
#guard cleanupTransfersHold sharedFirst takeAll
-- Two shared objects one of which holds the other: their cleanup stays with
-- its strand, and two ends exchange unless one is the last.
#guard cleanupTransfersHold nestedStuck takeAll
#guard cleanupTransfersHold closesSee takeAll
#guard cleanupTransfersHold frozenLastHandle {}
#guard cleanupTransfersHold closeDuringStatement {}
#guard cleanupTransfersHold twoHandlesInOne {}
#guard cleanupTransfersHold twoClaims {}
#guard cleanupTransfersHold (guardOnWord true) {}
#guard cleanupTransfersHold lateRelease takeAll
#guard cleanupTransfersHold lateBesideState takeAll
-- The other scripts of `ConcurrencyLemmas.lean`, most without an object.
#guard cleanupTransfersHold localWrite takeAll
#guard cleanupTransfersHold reduction takeAll
#guard cleanupTransfersHold nestedAccumulation takeAll
#guard cleanupTransfersHold siteInStatement takeAll
#guard cleanupTransfersHold stuckMember takeAll
#guard cleanupTransfersHold twoHosts { secondFirstCovered with overlap := fun _ _ => true }
#guard cleanupTransfersHold hostAccumulate accumulateCovered
#guard cleanupTransfersHold hostBetween betweenCovered
#guard cleanupTransfersHold consumer {}
#guard cleanupTransfersHold closeInStatement {}
#guard cleanupTransfersHold bindingJoin {}

/-- Two steps that both end a handle of one object. -/
def bothEnd (a b : DrainedLabel) : Bool :=
  a.events.any fun e => b.events.any fun e' =>
    match e.kind, e'.kind with
    | .handleEnd o, .handleEnd o' => o == o'
    | _, _ => false

-- The clauses are read of ends that `StepLabel.Independent` keeps in order:
-- of a frozen object's, and of a shared object's that are not the last.
#guard [flatRelease, nestedRelease, besideFlat, besideNested, sharesInside, sharesBesideStatement].all fun c =>
  exchangesBeyondIndependent bothEnd c takeAll

/-! ## The premises on shared handles -/

/-- The premises of the members' views and on shared handles, in every order
of effects. -/
def premisesOf (S : Sites) (c : Script) : Bool :=
  viewsHold pathJudges S c takeAll && membersEndNoShared c takeAll && (openStates c takeAll).all frozenHoldsNoSharedAt

#guard premisesOf (oneSite noAccess) flatRelease
#guard premisesOf (oneSite noAccess) nestedRelease
#guard premisesOf (oneSite noAccess) hostAfter
#guard premisesOf (oneSite noAccess) besideFlat
#guard premisesOf (oneSite noAccess) besideNested
#guard premisesOf (oneSite noAccess) sharedFirst
#guard premisesOf contextSite cutBeforeFirst
#guard premisesOf contextSite cutBeforeJoin
#guard premisesOf contextSite cutInCleanup
#guard premisesOf contextSite cutBeside
#guard premisesOf (oneSite readsShared) sharesInside
#guard premisesOf (oneSite readsShared) sharesInsideStuck
#guard premisesOf (oneSite readsShared) sharesBesideStatement
#guard (pathJudges).runPermits readsShared
#guard premisesOf (oneSite ownParts) localWrite
#guard premisesOf (oneSite reductionViews) reduction
#guard premisesOf (oneSite [{ accesses := [] }, { accesses := [wr ["A", "1"]] }]) stuckMember
-- The scripts whose members make host calls, under the outcomes their
-- premises are read at.
#guard membersEndNoShared twoHosts { secondFirstCovered with overlap := fun _ _ => true }
#guard membersEndNoShared hostBetween betweenCovered
#guard membersEndNoShared hostAccumulate accumulateCovered

-- A member that is handed a handle of a shared object is excluded: the
-- permission refuses its site once the release of such a handle is an access
-- of the member (`lateRelease`'s second member ends the last handle, so its
-- cleanup writes the state). Nothing else of the premises excludes `closesSee`.
-- A member of `nestedStuck` is stuck, which `ChoiceFaithful` excludes too.
#guard [closesSee, nestedStuck].all fun c =>
  viewsHold pathJudges (oneSite noAccess) c takeAll && (openStates c takeAll).all frozenHoldsNoSharedAt
#guard [closesSee, nestedStuck, lateRelease].all fun c => !membersEndNoShared c takeAll

/-- A member that releases what the reference it is handed reaches, a binding
of the root that holds a handle of a shared object. -/
def endsThrough : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "s") (0, 1)),
    fun a => .finish (.overlap [((1, 0), [("r", .ref (v a "s"))]), ((2, 0), [])] [] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .finish (.scopeExit [] [(p, Owned.handles)] (1, 1))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ] ]⟩

-- The second clause: the member's own bindings hold no such handle, and its
-- release consumes a place outside its storage that does.
#guard !membersEndNoShared endsThrough takeAll

/-- A frozen object holds the one handle of a shared object. -/
def frozenHoldsShared : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "s") (0, 1)),
    fun a => .consume (v a "s") fun h =>
      match h with
      | .owned x => .finish (.create .frozen Owned.handles x (v a "o") (0, 2))
      | _ => .outside "not a value",
    fun _ => .finish (.ret [(statusOwned 0)]) ] ]⟩

#guard !(openStates frozenHoldsShared {}).all frozenHoldsNoSharedAt

/-! ## What the exchange needs -/

/-- Whether the exchange holds at every state of `c` that has not ended. -/
def exchangeOver (ok : DrainedLabel → DrainedLabel → Bool) (alike : Machine Pt → Machine Pt → Bool)
    (c : Script) (env : Env := takeAll) : Bool :=
  (openStates c env).all fun m => m.ended.isSome || drainedExchangesAt ok alike c env.unordered m

-- Under `Machine.Alike` the two orders of two ends differ: the cleanup's
-- events are the other strand's.
#guard !exchangeOver (mayExchangeB true) alikeB flatRelease
#guard !exchangeOver (mayExchangeB true) alikeB nestedRelease
-- An end that is a shared object's last does not exchange with another: a
-- close that is the last receives the state, and one that is not does not.
#guard exchangeOver (mayExchangeB true) alikeButCleanupB closesSee
#guard !exchangeOver (mayExchangeB false) alikeButCleanupB closesSee
#guard !exchangeOver (mayExchangeB false) alikeButCleanupB closeDuringStatement {}
-- A read of a frozen root that nothing orders before the release: the last
-- end and the read are independent, and the read is not defined after the
-- drain. The script fails two premises, that of races and that a read of a
-- frozen root follows one of a live handle (`RowsStayLocalIn`), so it does not
-- show which of the two the exchange needs.
#guard (openStates racyRead {}).any fun m => races m.trace
#guard (openStates racyRead {}).any fun m => !rowsStayLocalAt racyRead (Env.unordered {}) m
#guard !exchangeOver (mayExchangeB true) alikeButCleanupB racyRead {}

/-- The root releases the last handle of a shared object, whose walk names no
object, and then that of a frozen one, which holds no handle but whose walk
names the first object, a frozen one that context `[0]` has the handle of. -/
def buriedCleanup : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 5) (v a "g") (0, 1)),
    fun a => .consume (v a "g") fun h => .finish (.start (1, 0) [("g", h)] none (0, 2)),
    fun a => .finish (.create .shared (fun _ => [([9], 9)]) (u8 8) (v a "s") (0, 3)),
    fun a => .finish (.create .frozen (fun _ => [inner]) (u8 7) (v a "f") (0, 4)),
    fun a => .consume (v a "s") fun h => .consume (v a "f") fun k =>
      match h, k with
      | .owned x, .owned y =>
        .write (v a "x") (.owned (Owned.agg false 0 (.full x (.full y .nil)))) (.finish (.goto (0, 5)))
      | _, _ => .outside "not values",
    fun a => .finish (.scopeExit [] [(v a "x", Owned.handles)] (0, 6)),
    fun _ => .finish (.join (0, 7)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "g") (handleOf fun o => .finish (.share o (v a "g2") (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "g", Owned.handles), (v a "g2", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ] ]⟩

-- The shared object's release is not defined, so the frozen one's cleanup is
-- never the root's next step and no premise on that step speaks of it. The
-- drain does it, ends the context's handle, and the context's share is no step
-- of the drained machine. `CleanupOwned` excludes the script.
#guard cleanupPremisesAtHeadB buriedCleanup {}
#guard (openStates buriedCleanup {}).any fun m =>
  m.ended.isNone && !projectsAt Machine.drain buriedCleanup (Env.unordered {}) m
#guard !(openStates buriedCleanup {}).all cleanupOwnedAt

/-- The root's guard reads one part of a word of two parts, and context `[0]`,
which has a handle of it too, claims the other. -/
def claimsOtherPart : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (pair 0 0) (v a "w") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 2)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w2") (0, 3))),
    fun a => .consume (v a "w2") fun h => .finish (.start (1, 0) [("w", h)] none (0, 4)),
    fun a => .read (v a "s") (handleOf fun o => .read (v a "w") (handleOf fun w =>
      .finish (.atomicBegin o { words := [⟨.word w, [1]⟩], test := fun _ => .result true } (0, 5)))),
    fun _ => .finish (.atomicEnd (0, 6)),
    fun _ => .finish (.join (0, 7)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, [0]⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ] ]⟩

-- The two places do not overlap, but the guard's read records the word's count
-- of claims, which the claim raises.
#guard cleanupTransfersHold claimsOtherPart {}
#guard !exchangeOver (placesMayExchangeB true) alikeButCleanupB claimsOtherPart {}

/-- Not a drain: the owed cleanup is taken off the queues and never done. -/
def forgets (m : Machine Pt) : Machine Pt :=
  { m with strands := m.strands.map fun st =>
      { st with pending := st.pending.filter fun p => !m.cleanupEntry p } }

-- With it the first three clauses fail, and the fourth form tells it from the
-- drained machine.
#guard (openStates flatRelease takeAll).any fun m =>
  m.ended.isNone && !expandsAt forgets flatRelease takeAll.unordered m
#guard (openStates flatRelease takeAll).any fun m =>
  m.ended.isNone && !finishesAt forgets flatRelease takeAll.unordered m
#guard (openStates flatRelease takeAll).any fun m =>
  m.ended.isNone && !projectsAt forgets flatRelease takeAll.unordered m
#guard (openStates flatRelease takeAll).any fun m =>
  m.ended.isNone && !drainedRespectsAt flatRelease takeAll.unordered m.drain (forgets m)

/-! ## The serial order of a taken site's members

`Confluence.Exchanges.rearrange` moves a step only past one that may be taken
in the other order. So the drained steps of an execution are brought to the
order in which each member takes its steps after the members before it, and
the late steps come last, exactly where the order of the steps that may not
exchange leaves room for it. -/

/-- A step of an execution: the strand it concerns, its number among that
strand's steps, and its label. -/
abbrev Taken := StrandId × Nat × DrainedLabel

/-- The drained steps of an execution, last first, with each pair, earlier
first, that may not exchange. -/
structure Ordered where
  last : Machine Pt
  steps : List Taken := []
  kept : List ((StrandId × Nat) × (StrandId × Nat)) := []

/-- `r` with one more step. -/
def Ordered.add (ok : DrainedLabel → DrainedLabel → Bool) (r : Ordered) (l : DrainedLabel)
    (d : Machine Pt) : Ordered :=
  let s := l.source.concerns
  let n := (r.steps.filter (·.1 == s)).length
  { last := d, steps := (s, n, l) :: r.steps,
    kept := (r.steps.filter fun x => !ok x.2.2 l).map (fun x => ((x.1, x.2.1), (s, n))) ++ r.kept }

/-- Two executions took the same steps and keep the same pairs in order, so
exchanges bring one to the other. -/
def Ordered.same (r t : Ordered) : Bool :=
  r.steps.length == t.steps.length && r.kept.length == t.kept.length &&
    r.steps.all (fun x => t.steps.any fun y => x.1 == y.1 && x.2.1 == y.2.1) && r.kept.all t.kept.contains

/-- The executions of drained steps from those of `level`, one of each class
of `Ordered.same`, without the step that ends one, which exchanges with none;
`none` when one takes more than `fuel` steps. -/
def orderedFrom (ok : DrainedLabel → DrainedLabel → Bool) (c : Script) (u : Env) :
    Nat → List Ordered → Option (List Ordered)
  | _, [] => some []
  | 0, _ => none
  | n + 1, level =>
    let next := level.flatMap fun r =>
      ((drainedSteps c u r.last).filter (·.2.ended.isNone)).map fun (l, d) => r.add ok l d
    (orderedFrom ok c u n (next.foldl (fun acc r => if acc.any r.same then acc else r :: acc) [])).map (level ++ ·)

/-- Whether the serial order takes a step of `p` before one of `q` at `m`:
they execute for an earlier and a later member of one taken site, or `q`'s is
late and `p`'s is not. -/
def serialBefore (m : Machine Pt) (p q : StrandId) : Bool :=
  (m.members.any fun (y, k) => k.taken && y.isPrefixOf p && m.members.any fun (z, l) =>
      l.origin == k.origin && l.site == k.site && k.index < l.index && z.isPrefixOf q) ||
    (!afterIncompleteB m p && afterIncompleteB m q)

/-- Whether some order of the steps `left` keeps each pair of `kept` and the
serial order: a step none of the rest must precede is taken off in turn. -/
def sorts (m : Machine Pt) (kept : List ((StrandId × Nat) × (StrandId × Nat))) :
    Nat → List (StrandId × Nat) → Bool
  | _, [] => true
  | 0, _ => false
  | n + 1, left =>
    match left.find? fun q => left.all fun p => p == q ||
        (!kept.contains (p, q) && !serialBefore m p.1 q.1) with
    | some q => sorts m kept n (left.filter (· != q))
    | none => false

/-- Every execution of drained steps of `c`, wherever it is cut short, is
brought to the serial order by the exchanges `ok` allows. -/
def serialByExchanges (ok : DrainedLabel → DrainedLabel → Bool) (c : Script) (env : Env := takeAll) : Bool :=
  match orderedFrom ok c env.unordered 60 [{ last := (Machine.start c).drain }] with
  | some rs => rs.all fun r => sorts r.last r.kept (r.steps.length + 1) (r.steps.map fun x => (x.1, x.2.1))
  | none => false

#guard [flatRelease, nestedRelease, hostAfter, besideFlat, besideNested, cutBeforeFirst, cutBeforeJoin,
  cutInCleanup, cutBeside, sharesInside, sharesInsideStuck, sharesBesideStatement, sharedFirst, localWrite,
  reduction, nestedAccumulation, siteInStatement, stuckMember].all fun c => serialByExchanges (mayExchangeB true) c
#guard serialByExchanges (mayExchangeB true) twoHosts { secondFirstCovered with overlap := fun _ _ => true }
#guard serialByExchanges (mayExchangeB true) hostBetween betweenCovered
#guard serialByExchanges (mayExchangeB true) hostAccumulate accumulateCovered
-- The scripts `MembersEndNoOutsideShared` excludes: the second member's end
-- comes before the first's, which is the last. No exchange brings those back.
#guard [closesSee, nestedStuck].all fun c => !serialByExchanges (mayExchangeB true) c

/-- `StepLabel.Independent` as a relation of drained labels. -/
def onlyIndependent (a b : DrainedLabel) : Bool := independentB a.toStepLabel b.toStepLabel

/-- As `mayExchangeB`, where two steps that use one object exchange only when
both of any two of their events that use it add a handle, or both end one. -/
def onlyEnds (a b : DrainedLabel) : Bool :=
  mayExchangeB true a b && a.events.all fun e => b.events.all fun e' =>
    match e.kind, e'.kind with
    | .handleEnd _, .handleEnd _ => true
    | k, k' =>
      match k.objectUse, k'.objectUse with
      | some (o, x), some (o', y) => o != o' || (x && y)
      | _, _ => true

-- Independent steps alone do not give the serial order of two members that
-- end handles of one object. The ends' exchanges give it, but not where the
-- members take further handles of it beside a close or a statement.
#guard [flatRelease, nestedRelease, sharesInside].all fun c => !serialByExchanges onlyIndependent c
#guard [flatRelease, nestedRelease, besideFlat].all fun c => serialByExchanges onlyEnds c
#guard [sharesInside, sharesBesideStatement].all fun c => !serialByExchanges onlyEnds c

/-! ## A drained machine no execution reaches -/

/-- Context `[0]` ended the last handles of both objects and owes the shared
one's cleanup before the frozen one's. -/
def sharedStandsFirst (m : Machine Pt) : Bool :=
  (m.strand? [0]).any fun st =>
    match st.pending with
    | [.endOfLife o _, .endOfLife o' _] => o == inner && o' == outer
    | _ => false

-- Draining does the frozen object's cleanup and leaves the shared one's,
-- which no execution does with that strand's steps, and the clauses hold
-- there (`cleanupTransfersHold`).
#guard
  let all := openStates sharedFirst takeAll
  let ms := all.filter sharedStandsFirst
  !ms.isEmpty && ms.all fun m =>
    let d := { m.drain with strands := m.drain.strands.map Strand.untimed }
    all.all fun n => !alikeB d { n with strands := n.strands.map Strand.untimed }


/-! ## Machines whose lists name a strand or a root twice

`Machine.AlikeButCleanup` compares a strand and a root by their first entries,
so a machine no step makes, with a further entry behind the first, is
equivalent to a drained one. The steps see that entry: an atomic statement's
point asks every strand in the list whether it holds the object, and the end
of an activation names every binding in the store's list. So
`DrainedStepsRespect` and `CleanupExpands` speak of machines that list no name
twice (`Machine.Distinct`). -/

/-- `d` with a further entry for context `[0]`, behind its own, that holds
the root context's first object. -/
def hiddenHolder (d : Machine Pt) : Machine Pt :=
  { d with strands := d.strands ++ [{ id := [0], frames := [], holding := [([], 0)] }] }

/-- `d` with each entry of the store listed twice. -/
def rootsTwice (d : Machine Pt) : Machine Pt :=
  { d with store := { d.store with roots := d.store.roots ++ d.store.roots } }

/-- `CleanupExpands` at `m`, for the drained steps from a machine `d`
equivalent to its drained form. -/
def expandsFrom (c : Script) (u : Env) (m d : Machine Pt) : Bool :=
  (drainedSteps c u d).all fun (l, d') =>
    let m₁ := cleanedBy c u l.source.concerns 60 m
    match steppedFrom Machine.drain c u m₁ l.source with
    | some (l', d'') => drainedLabelAlikeB l' l && alikeButCleanupB d'' d'
    | none => false

-- The script meets the premises. Where the root is about to take effect, its
-- step is defined at the drained machine and not at the equivalent one.
#guard cleanupPremisesB closeDuringStatement {}
#guard (openStates closeDuringStatement {}).any fun m =>
  let d := m.drain
  m.ended.isNone && (d.strand? [0]).isSome && alikeButCleanupB d (hiddenHolder d) &&
    distinctB d && !distinctB (hiddenHolder d) &&
    !drainedRespectsAt closeDuringStatement (Env.unordered {}) d (hiddenHolder d)
-- A join from the equivalent machine names the bindings of the context's
-- activation twice, which no step of the execution does.
#guard (openStates closeDuringStatement {}).any fun m =>
  let d := m.drain
  m.ended.isNone && alikeButCleanupB d (rootsTwice d) && distinctB d && !distinctB (rootsTwice d) &&
    expandsFrom closeDuringStatement (Env.unordered {}) m d &&
    !expandsFrom closeDuringStatement (Env.unordered {}) m (rootsTwice d)

end Probe.DrainedSteps
