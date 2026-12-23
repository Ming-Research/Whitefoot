import Whitefoot.CleanupTransfers
import Fixtures.CleanupTransfer

/-!
# Cleanup that moves between strands, decided on scripts

`Whitefoot/CleanupTransfers.lean` states how steps and drained steps answer
each other, and `Whitefoot/Concurrency.lean` the two premises on handles of
shared objects. Each has a form here or in `Whitefoot/PremiseForms.lean`, and
`#guard`s run it at every state that has not ended of every execution of a
script with every order open, one state of each class of `Machine.Alike`. A
script whose clauses are read meets `CleanupPremises`. The last section shows
each condition of the exchange needed: a comparison that sees who cleaned up,
an exchange with the last end of a shared object's handles, and a race each
make the form false.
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

/-- `CleanupPremises` over the states of `c`. -/
def cleanupPremisesB (c : C) (env : Env) : Bool :=
  let u := env.unordered
  let ms := openStates c env
  !ms.isEmpty && ms.all fun m =>
    handlesCountedAt m && rowsStayLocalAt c u m && frozenHoldsNoSharedAt m &&
      (m.ended.isSome || m.strands.all fun st =>
        !m.cleansNext st.id || (stepAt c u m (.strand st.id)).isSome) &&
      (!Probe.Determinism.isFinal c u m || !races m.trace)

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

/-- `DrainedLabel.MayExchange` decided but for its condition on the last ends
of shared objects' handles, which it takes when `last`. -/
def mayExchangeB (last : Bool) (x y : DrainedLabel) : Bool :=
  let ex := x.events.map Event.key
  let ey := y.events.map Event.key
  let sx := x.source.concerns
  let sy := y.source.concerns
  sx != sy &&
  ex.all (fun e => ey.all fun e' =>
    match e.kind, e'.kind with
    | .access a, .access b => !a.overlaps b || (!a.writes && !b.writes)
    | _, _ => true) &&
  ex.all (fun e => e.kind != .start sy && e.kind != .join sy && !e.ending) &&
  ey.all (fun e => e.kind != .start sx && e.kind != .join sx && !e.ending) &&
  ex.all (fun e => ey.all fun e' =>
    match e.kind.objectUse, e'.kind.objectUse with
    | some (o, _), some (o', _) =>
      o != o' || (e.kind.useApart e'.kind &&
        (!last || (!x.lastShared.contains o && !y.lastShared.contains o)))
    | _, _ => true) &&
  (!x.testsGuard || ey.all fun e =>
    match e.kind with
    | .access a => !a.claim
    | _ => true) &&
  (!y.testsGuard || ex.all fun e =>
    match e.kind with
    | .access a => !a.claim
    | _ => true)

/-! ## The clauses -/

/-- The drained step of source `s` from `d`, with its label. -/
def drainedFrom (c : C) (u : Env) (d : Machine P) (s : StepSource) : Option (DrainedLabel × Machine P) :=
  (stepAt c u d s).bind fun d' =>
    if d'.ended.isNone then some (drainedLabelOf d d' s, d'.drain) else none

/-- The drained steps from `d`. -/
def drainedSteps (c : C) (u : Env) (d : Machine P) : List (DrainedLabel × Machine P) :=
  (Probe.Determinism.sources d).filterMap (drainedFrom c u d)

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
def expandsAt (c : C) (u : Env) (m : Machine P) : Bool :=
  (drainedSteps c u m.drain).all fun (l, d') =>
    let m₁ := cleanedBy c u l.source.concerns 60 m
    quietB m m₁ &&
      match drainedFrom c u m₁ l.source with
      | some (l', d'') => drainedLabelAlikeB l' l && alikeButCleanupB d'' d'
      | none => false

/-- `CleanupFinishes` at one machine. -/
def finishesAt (c : C) (u : Env) (m : Machine P) : Bool :=
  let d := m.drain
  !d.strands.all (·.pending.isEmpty) ||
    let m₁ := m.strands.foldl (fun x st => cleanedBy c u st.id 60 x) m
    quietB m m₁ && m₁.strands.all (·.pending.isEmpty) && alikeButCleanupB d m₁

/-- `CleanupProjects` at one machine. -/
def projectsAt (c : C) (u : Env) (m : Machine P) : Bool :=
  let d := m.drain
  (stepsFrom c u m).all fun (s, m') =>
    if m'.ended.isSome then
      match stepAt c u d s with
      | some d' => heldSame d'.ended m'.ended && eventsAlikeB (stepEvents d d') (stepEvents m m')
      | none => false
    else if m.sourceCleans s then alikeButCleanupB d m'.drain
    else
      match drainedFrom c u d s with
      | some (l, d') => drainedLabelAlikeB l (drainedLabelOf m m' s) && alikeButCleanupB m'.drain d'
      | none => false

/-- `DrainedStepsRespect` at two equivalent machines. -/
def drainedRespectsAt (c : C) (u : Env) (d e : Machine P) : Bool :=
  (drainedSteps c u d).all fun (l, d') =>
    match drainedFrom c u e l.source with
    | some (l', e') => drainedLabelAlikeB l' l && alikeButCleanupB d' e'
    | none => false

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

/-- The five clauses of `CleanupTransfers` at every state of `c` that has not
ended, which is a script that meets their premises. -/
def cleanupTransfersHold (c : C) (env : Env) : Bool :=
  let u := env.unordered
  cleanupPremisesB c env && (openStates c env).all fun m =>
    m.ended.isSome ||
      (expandsAt c u m && finishesAt c u m && projectsAt c u m &&
        drainedExchangesAt (mayExchangeB true) alikeButCleanupB c u m)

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
-- cleanup writes the state). Nothing else of the premises excludes the first
-- two.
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
-- drain. Of the premises the script fails that of races.
#guard (openStates racyRead {}).any fun m => races m.trace
#guard !exchangeOver (mayExchangeB true) alikeButCleanupB racyRead {}

/-! ## A drained machine no execution reaches -/

/-- Context `[0]` ended the last handles of both objects and owes the shared
one's cleanup before the frozen one's. -/
def sharedStandsFirst (m : Machine Pt) : Bool :=
  match (m.strand? [0]).map (·.pending) with
  | some [.endOfLife o _, .endOfLife o' _] => o == inner && o' == outer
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

end Probe.DrainedSteps
