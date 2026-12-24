import Fixtures.DrainedSteps

/-!
# The moved cleanup, decided on further kinds of owed cleanup

The scripts of `DrainedSteps.lean` release handles from bindings at a scope's
exit. Here a cleanup comes from every other step that may owe one: the release
of a context's result no binding receives [WAIT-3], a tail transfer's releases
[FN-10], and the end of a shared object whose state holds a frozen handle, at
an atomic statement's completion [EXEC-2, EXEC-6]. Further objects are a
one-word cell inside a frozen object, claimed through it, and an allocated
value that holds two handles of one object [STOR-3]. The last script has a taken
site inside a taken site's member, both of whose members release handles of one
object.
-/

namespace Probe.DrainedStepsMore

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.CleanupTransfer Probe.DrainedSteps

/-- The root creates a frozen object, gives context `[0]`, function 1, one
handle and releases its own. -/
def besideRoot (result : Option (Owned → List ObjId)) : List (ActId → Row Pt) :=
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "o") (0, 1)),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (0, 2))),
    fun a => .consume (v a "o2") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3) result),
    fun a => .finish (.scopeExit [] [(v a "o", Owned.handles)] (0, 4)),
    fun _ => .finish (.join (0, 5)),
    fun _ => .finish (.ret [(statusOwned 0)]) ]

/-- The context returns its handle, which no binding receives. -/
def discardsResult : Script := ⟨[
  besideRoot (some Owned.handles),
  [ fun a => .consume (v a "h") fun h =>
      match h with
      | .owned x => .finish (.ret [x])
      | _ => .outside "not a value" ] ]⟩

/-- The context's tail transfer releases its handle. -/
def tailReleases : Script := ⟨[
  besideRoot none,
  [ fun a => .finish (.tail (1, 1) [] [(v a "h", Owned.handles)]),
    fun _ => .finish (.ret []) ] ]⟩

/-- A shared object's state holds a handle of a frozen one. The root releases
its handle of the shared object inside a statement on it, whose completion is
the last end, while context `[0]` releases the other frozen handle. -/
def statementEndsState : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "o") (0, 1)),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (0, 2))),
    fun a => .consume (v a "o") fun h =>
      match h with
      | .owned x => .finish (.create .shared Owned.handles x (v a "s") (0, 3))
      | _ => .outside "not a value",
    fun a => .consume (v a "o2") fun h => .finish (.start (1, 0) [("h", h)] none (0, 4)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (0, 5))),
    fun a => .finish (.scopeExit [] [(v a "s", Owned.handles)] (0, 6)),
    fun _ => .finish (.atomicEnd (0, 7)),
    fun _ => .finish (.join (0, 8)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  releases 1 ]⟩

/-- A frozen object holds a handle of a one-word cell. The root claims the word
through the frozen value and context `[0]` through a handle of its own; each
then releases what it holds. -/
def wordInFrozen : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w2") (0, 2))),
    fun a => .consume (v a "w") fun h =>
      match h with
      | .owned x => .finish (.create .frozen Owned.handles x (v a "o") (0, 3))
      | _ => .outside "not a value",
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (0, 4))),
    fun a => .consume (v a "o2") fun h => .consume (v a "w2") fun k =>
      .finish (.start (1, 0) [("h", h), ("w", k)] none (0, 5)),
    fun a => .read (v a "o") (handleOf fun o => .read ⟨.frozen o, []⟩ (handleOf fun w =>
      .claim ⟨.word w, []⟩ (claimWith 1) fun _ => .finish (.goto (0, 6)))),
    fun a => .finish (.scopeExit [] [(v a "o", Owned.handles)] (0, 7)),
    fun _ => .finish (.join (0, 8)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "w") (handleOf fun w =>
      .claim ⟨.word w, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles), (v a "h", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ] ]⟩

/-- An allocated value in the outer frozen object holds two handles of the
inner one; the members release the outer object's handles. -/
def twiceInside : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "p") (0, 1)),
    fun a => .read (v a "p") (handleOf fun o => .finish (.share o (v a "p2") (0, 2))),
    fun a => .consume (v a "p") fun h => .consume (v a "p2") fun k =>
      match h, k with
      | .owned x, .owned y =>
        .finish (.create .frozen Owned.handles (Owned.agg true 0 (.full x (.full y .nil))) (v a "o") (0, 3))
      | _, _ => .outside "not values",
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (0, 4))),
    fun a => .consume (v a "o") fun h => .consume (v a "o2") fun k =>
      .finish (.overlap [((1, 0), [("h", h)]), ((2, 0), [("h", k)])] [] (0, 5)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  releases 1, releases 2 ]⟩

#guard cleanupTransfersHold discardsResult {}
#guard cleanupTransfersHold tailReleases {}
#guard cleanupTransfersHold statementEndsState {}
#guard cleanupTransfersHold wordInFrozen {}
#guard cleanupTransfersHold twiceInside takeAll

-- In each, two strands' ends of one frozen object's handles exchange.
#guard [discardsResult, tailReleases, statementEndsState, wordInFrozen, twiceInside].all fun c =>
  exchangesBeyondIndependent bothEnd c takeAll
-- The comparison is not of a cleanup that always stays: under `Machine.Alike`
-- each fails.
#guard [discardsResult, tailReleases, statementEndsState, wordInFrozen, twiceInside].all fun c =>
  !exchangeOver (mayExchangeB true) alikeB c

-- The members' order is reached and the pieces hold where the first member ends
-- both inner handles in one step.
#guard serialByExchanges (mayExchangeB true) twiceInside
#guard piecesHoldOnce (oneSite noAccess) twiceInside (endsBy [[1], [0]] [[0], [0]])

/-! ## A taken site inside a member of a taken site -/

/-- The first member shares its handle of the frozen object and gives each of
two members of a site of its own one; these and the second member release
theirs, so the object's last handle may end at either level. -/
def nestedSiteReleases : Script := ⟨[
  nestedRoot .frozen,
  [ fun a => .read (v a "h") (handleOf fun o => .finish (.share o (v a "h2") (1, 1))),
    fun a => .consume (v a "h") fun h => .consume (v a "h2") fun k =>
      .finish (.overlap [((2, 0), [("h", h)]), ((2, 0), [("h", k)])] [] (1, 2)),
    fun _ => .finish (.ret []) ],
  releases 2 ]⟩

/-- The two sites, which the root and the first member reach. -/
def bothSites : Sites :=
  { view := fun o n => if (o.isEmpty || o == [0]) && n == 0 then .run noAccess else .run [],
    place := fun _ _ _ q => rootPlace q }

#guard premisesOf bothSites nestedSiteReleases
#guard cleanupTransfersHold nestedSiteReleases takeAll
#guard exchangesBeyondIndependent bothEnd nestedSiteReleases takeAll
#guard serialByExchanges (mayExchangeB true) nestedSiteReleases
#guard !serialByExchanges onlyIndependent nestedSiteReleases
-- The outer site's second member ends its handle before both inner members,
-- and between them, each time with the inner members' ends out of order; the
-- first inner member cleans up.
#guard piecesHoldOnce bothSites nestedSiteReleases (endsBy [[1], [0, 1], [0, 0]] [[0, 0]])
#guard piecesHoldOnce bothSites nestedSiteReleases (endsBy [[0, 1], [1], [0, 0]] [[0, 0]])

/-! ## Steps of the host beside a cleanup -/

/-- Context `[0]` releases its handle and then makes a host call that waits
[HOST-2], so the host produces its outcome, and the context resumes, while the
root may owe the cleanup. -/
def waitsForHost : Script := ⟨[
  besideRoot none,
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 1)),
    fun a => .finish (.host "read" [] true (v a "x") [] (1, 2)),
    fun _ => .finish (.ret []) ] ]⟩

/-- The host terminates the execution once it has had `n` host effects, at any
machine from there on. -/
def terminatedAfter (n : Nat) : Env :=
  { takeAll with inputs := { termination := some (n, .owned (statusOwned 7)) } }

/-- At some state of `c` a strand owes the cleanup of a frozen object and the
source `s` has a step. -/
def besideCleanup (c : Script) (env : Env) (s : StepSource) : Bool :=
  (openStates c env).any fun m => m.strands.any (fun st => st.pending.any m.cleanupEntry) &&
    (stepAt c env.unordered m s).isSome

#guard cleanupTransfersHold waitsForHost {}
#guard exchangesBeyondIndependent bothEnd waitsForHost {}
#guard besideCleanup waitsForHost {} (.host [0])

-- The termination may come at every step of a cleanup, which the drained
-- machine has behind it: the ends and their events agree (`CleanupProjects`).
#guard [flatRelease, nestedRelease].all fun c =>
  besideCleanup c (terminatedAfter 0) .terminate && cleanupTransfersHold c (terminatedAfter 0)
#guard besideCleanup waitsForHost (terminatedAfter 1) .terminate &&
  cleanupTransfersHold waitsForHost (terminatedAfter 1)

/-! ## Steps that end the execution, and steps that stay available

The clauses of `CleanupTransfers` are read here of every step but the host's
termination, one that ends the execution among them, and with them whether a
step stays available before and after another that it does not depend on. -/

/-- The step of source `s` from `d`, ending or not, followed by `dr`, with its
label. The host's termination is one only where `host`. -/
def anyStepFrom (host : Bool) (dr : Machine Pt → Machine Pt) (c : Script) (u : Env) (d : Machine Pt) (s : StepSource) :
    Option (DrainedLabel × Machine Pt) :=
  if s == .terminate && !host then none
  else (stepAt c u d s).map fun d' => (drainedLabelOf d d' s, dr d')

/-- Expansion at `m`, of every step. -/
def expandsAnyAt (host : Bool) (dr : Machine Pt → Machine Pt) (c : Script) (u : Env) (m : Machine Pt) : Bool :=
  ((Probe.Determinism.sources m).filterMap (anyStepFrom host dr c u (dr m))).all fun (l, d') =>
    let m₁ := cleanedBy c u l.source.concerns 60 m
    quietB m m₁ &&
      match anyStepFrom host dr c u m₁ l.source with
      | some (l', d'') => drainedLabelAlikeB l' l && alikeButCleanupB d'' d'
      | none => false

/-- Projection at `m`, of every step. -/
def projectsAnyAt (host : Bool) (dr : Machine Pt → Machine Pt) (c : Script) (u : Env) (m : Machine Pt) : Bool :=
  (stepsFrom c u m).all fun (s, m') =>
    if s == .terminate && !host then true
    else if m.sourceCleans s then alikeButCleanupB (dr m) (dr m')
    else
      match anyStepFrom host dr c u (dr m) s with
      | some (l, d') => drainedLabelAlikeB l (drainedLabelOf m m' s) && alikeButCleanupB (dr m') d'
      | none => false

/-- `DrainedLabel.MayExchange` but that `y` may end the execution, decided. -/
def mayPassB (x y : DrainedLabel) : Bool :=
  mayExchangeB true x { y with events := y.events.filter fun e => !e.ending }

/-- How many handles of object `o` a step ends. -/
def endsOf (x : DrainedLabel) (o : ObjId) : Nat := x.events.countP (·.kind == .handleEnd o)

/-- Of each shared object whose handles both steps end, the two leave one. -/
def leavesShared (d : Machine Pt) (x y : DrainedLabel) : Bool :=
  d.objects.all fun (o, ob) =>
    ob.kind != .shared || endsOf x o == 0 || endsOf y o == 0 || endsOf x o + endsOf y o < ob.handles

/-- The host's termination has come at none of the places of the order of
host effects the two steps take. -/
def noTermination (u : Env) (d : Machine Pt) (x y : DrainedLabel) : Bool :=
  (List.range ((x.events ++ y.events).countP Event.host)).all fun i => !terminatesBy u (d.hostDone + i)

/-- At the drained form of `m`: a step that may follow another without
depending on it is taken before it with the same label and end, and one taken
before it is taken after it. The host's termination is a step where `host`; the
second takes `leavesShared` where `shared`. -/
def passesAt (host shared : Bool) (c : Script) (u : Env) (m : Machine Pt) : Bool :=
  let d := m.drain
  let steps := fun x => (Probe.Determinism.sources x).filterMap (anyStepFrom host Machine.drain c u x)
  let answers := fun (x : Machine Pt) (b : DrainedLabel) (e : Machine Pt) =>
    match anyStepFrom host Machine.drain c u x b.source with
    | some (b', e') => drainedLabelAlikeB b' b && heldSame e'.ended e.ended
    | none => false
  (steps d).all fun (a, d₁) =>
    (steps d₁).all (fun (b, e) => !mayPassB a b || answers d b e) &&
    (steps d).all (fun (b, e) => !mayPassB a b || !noTermination u d a b ||
      (shared && !leavesShared d a b) || answers d₁ b e)

/-- `ok` at every state of `c` that has not ended. -/
def everyOpen (ok : Env → Machine Pt → Bool) (c : Script) (env : Env) : Bool :=
  (openStates c env).all fun m => m.ended.isSome || ok env.unordered m

def anyStepHolds (c : Script) (env : Env) : Bool :=
  everyOpen (fun u m => expandsAnyAt false Machine.drain c u m && projectsAnyAt false Machine.drain c u m &&
    passesAt false true c u m) c env

#guard [flatRelease, nestedRelease, hostAfter, besideFlat, besideNested, cutBeforeFirst, cutBeforeJoin].all
  (anyStepHolds · takeAll)
#guard [cutInCleanup, cutBeside, sharesInside, sharesInsideStuck, sharesBesideStatement, sharedFirst].all
  (anyStepHolds · takeAll)
#guard [closesSee, nestedStuck, lateRelease, lateBesideState, stuckMember, nestedSiteReleases, twiceInside].all
  (anyStepHolds · takeAll)
#guard [frozenLastHandle, closeDuringStatement, twoHandlesInOne, twoClaims, guardOnWord true, waitsForHost,
  discardsResult, tailReleases, statementEndsState, wordInFrozen, claimsOtherPart].all (anyStepHolds · {})
#guard anyStepHolds waitsForHost (terminatedAfter 1)
#guard [flatRelease, nestedRelease].all (anyStepHolds · (terminatedAfter 0))

-- A strand ends the execution where another owes a cleanup.
#guard (openStates cutInCleanup takeAll).any fun m =>
  m.strands.any (fun st => st.pending.any m.cleanupEntry) &&
    (stepsFrom cutInCleanup takeAll.unordered m).any fun (s, m') => s != .terminate && m'.ended.isSome

-- Two steps of one machine that each end a handle of a shared object which has
-- two: neither is the last there, and the one taken second is.
#guard !everyOpen (passesAt false false closesSee) closesSee takeAll
-- The host may terminate after a host effect and not before it.
#guard !everyOpen (passesAt true true waitsForHost) waitsForHost (terminatedAfter 1)
-- The label of a termination names the root's running activation where the
-- root owes nothing, so it differs at a machine that owes a cleanup.
#guard !everyOpen (projectsAnyAt true Machine.drain waitsForHost) waitsForHost (terminatedAfter 1)
#guard !everyOpen (expandsAnyAt false forgets flatRelease) flatRelease takeAll

end Probe.DrainedStepsMore
