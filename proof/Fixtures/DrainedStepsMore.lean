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

-- The termination may come at every step of a cleanup. It is no drained step,
-- and the other steps of the same machines meet the clauses.
#guard [flatRelease, nestedRelease].all fun c =>
  besideCleanup c (terminatedAfter 0) .terminate && cleanupTransfersHold c (terminatedAfter 0)
#guard besideCleanup waitsForHost (terminatedAfter 1) .terminate &&
  cleanupTransfersHold waitsForHost (terminatedAfter 1)

/-! ## Steps that end the execution, and steps that stay available -/

/-- `ok` at every state of `c` that has not ended. -/
def everyOpen (ok : Env → Machine Pt → Bool) (c : Script) (env : Env) : Bool :=
  (openStates c env).all fun m => m.ended.isSome || ok env.unordered m

/-- At some state of `c` a strand's step ends the execution where a strand
owes the cleanup of a frozen object. -/
def endsOwing (c : Script) (env : Env) : Bool :=
  (openStates c env).any fun m => m.strands.any (fun st => st.pending.any m.cleanupEntry) &&
    (stepsFrom c env.unordered m).any fun (s, m') => s != .terminate && m'.ended.isSome

-- `cleanupTransfersHold` reads these steps, and finds the expansion wrong
-- where the cleanup is dropped and not done.
#guard endsOwing cutInCleanup takeAll
#guard (openStates cutInCleanup takeAll).any fun m =>
  let ends := (stepsFrom cutInCleanup takeAll.unordered m).any fun (s, m') => s != .terminate && m'.ended.isSome
  m.ended.isNone && ends &&
    !expandsAt forgets cutInCleanup takeAll.unordered m

/-- `DrainedStepsRespect` between the drained forms of any two states of `c`
that are equivalent and are not equivalent before the drain, where one such
pair has a step that ends the execution. -/
def respectsAcross (c : Script) (env : Env) : Bool :=
  let ms := (openStates c env).filter (·.ended.isNone)
  let pairs := ms.flatMap fun m => (ms.filter fun n =>
    !alikeButCleanupB m n && alikeButCleanupB m.drain n.drain).map fun n => (m.drain, n.drain)
  pairs.all (fun (d, e) => drainedRespectsAt c env.unordered d e) &&
    pairs.any fun (d, _) => (drainedSteps c env.unordered d).any (·.2.ended.isSome)

#guard respectsAcross cutInCleanup takeAll

-- Two steps of one machine that each end a handle of a shared object which has
-- two: neither is the last there, and the one taken second is.
#guard !everyOpen (fun u m => passesAt closesSee u m (shared := false)) closesSee takeAll
-- The host may terminate after a host effect and not before it.
#guard !everyOpen (fun u m => passesAt waitsForHost u m (host := true)) waitsForHost (terminatedAfter 1)
-- The label of a termination names the root's running activation where the
-- root owes nothing, so it differs at a machine that owes a cleanup.
#guard !everyOpen (fun u m => projectsAt Machine.drain waitsForHost u m (host := true)) waitsForHost
  (terminatedAfter 1)

end Probe.DrainedStepsMore
