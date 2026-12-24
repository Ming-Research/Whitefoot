import Fixtures.ConcurrencyLemmas

/-!
# Members that end handles of one object, against the simulation's statements

The strand that ends an object's last handle owes the object's end of life and
release [EXEC-2, EXEC-6], and the release ends the handles the value holds.
When two members of a taken site each end a handle of one object, the member
that ends the last one in the taken execution need not be the one that does in
order, so the owed cleanup moves to another strand and its nested handle ends
to another origin. Each instance below but `nestedStuck` meets the premises
of the simulation's pieces (`takenFaithfulB`); `nestedStuck` has a member
with no defined step, which `ChoiceFaithful` excludes, and meets the others.
Of the frozen objects (`flatRelease`, `nestedRelease`, `hostAfter`) the
pieces hold: `MemberReordering` leaves the order in which a frozen object's
handles end free, `Rearranged` compares whole machines only where no strand
owes a step, and `NonCompletingIteration` speaks of no final execution an
order stopped in a cleanup. Of the shared objects (`nestedStuck`,
`closesSee`) a conclusion of `Whitefoot/Concurrency.lean` fails for every
environment `MemberReordering` admits: two members each end a handle of one
shared object, which the statements' premises do not exclude (#834).
-/

namespace Probe.CleanupTransfer

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas

/-- The final states of `c` under `env`, one of each; `[]` when some
execution takes more than 40 steps. -/
def finalsOf (c : Script) (env : Env) : List (Machine Pt) :=
  let levels := Probe.Determinism.levels c env 41 [Machine.start c]
  if (levels.getLast?.getD []).isEmpty then
    levels.flatMap fun ms => ms.filter (Probe.Determinism.isFinal c env)
  else []

/-- Whether there is a final and `ok` holds of each. -/
def everyFinal (c : Script) (env : Env) (ok : Machine Pt → Bool) : Bool :=
  let ms := finalsOf c env
  !ms.isEmpty && ms.all ok

/-- The inner object, created first, and the one that holds its handle. -/
def inner : ObjId := ([], 0)
def outer : ObjId := ([], 1)

/-- The orders of the ends of handles of the two objects, every site taken. -/
def endsBy (outerEnds innerEnds : List StrandId) (host : List StrandId := [[]])
    (ends : List StrandId := [[]]) : Env :=
  { inputs := {
      hostOrder := host, firstEnd := ends,
      handleEndOrder := fun o => if o == outer then outerEnds else if o == inner then innerEnds else [] },
    overlap := fun _ _ => true }

/-- The views of two members that make no program access outside storage of
their own; an object's cleanup is no program access (`objectReleaseAt`). -/
def noAccess : List (Member Path') := [{ accesses := [] }, { accesses := [] }]

/-- The root puts a handle of one object in another of kind `kind`, and gives
each of two members a handle of the outer one; the members are functions 1
and 2. -/
def nestedRoot (kind : ObjKind) : List (ActId → Row Pt) :=
  [ fun a => .finish (.create kind Owned.handles (u8 7) (v a "p") (0, 1)),
    fun a => .consume (v a "p") fun h =>
      match h with
      | .owned x => .finish (.create kind Owned.handles x (v a "o") (0, 2))
      | _ => .outside "not a value",
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (0, 3))),
    fun a => .consume (v a "o") fun h => .consume (v a "o2") fun k =>
      .finish (.overlap [((1, 0), [("h", h)]), ((2, 0), [("h", k)])] [] (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ]

/-- A member, function `n`, that releases its handle and returns. -/
def releases (n : Nat) : List (ActId → Row Pt) :=
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (n, 1)),
    fun _ => .finish (.ret []) ]

/-! ## The control: one object, no nested handle -/

/-- Two members each release a handle of one frozen object. -/
def flatRelease : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "o") (0, 1)),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (0, 2))),
    fun a => .consume (v a "o") fun h => .consume (v a "o2") fun k =>
      .finish (.overlap [((1, 0), [("h", h)]), ((2, 0), [("h", k)])] [] (0, 3)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  releases 1, releases 2 ]⟩

#guard piecesHold pathJudges (oneSite noAccess) flatRelease (endsBy [] [[1], [0]])
#guard piecesHold pathJudges (oneSite noAccess) flatRelease (endsBy [] [[0], [1]])

/-! ## A nested handle ended by the other member (`MemberReordering`) -/

def nestedRelease : Script := ⟨[nestedRoot .frozen, releases 1, releases 2]⟩

/-- The second member ends its handle first, so the first cleans up. -/
def secondFirst' : Env := endsBy [[1], [0]] [[0]]

-- The taken choice ends, all members complete, and the premises hold.
#guard (pathJudges).runPermits noAccess
#guard everyFinal nestedRelease secondFirst' fun m =>
  m.ended.isSome && membersCompleteTest m && takenFaithfulB pathJudges (oneSite noAccess) nestedRelease secondFirst' m
-- An exchange of entries keeps which origins an order names, so the inner
-- object's order would still name the first member alone; in order the second
-- member ends that handle, and under such orders no execution ends.
#guard [endsBy [[1], [0]] [[0]], endsBy [[0], [1]] [[0]]].all fun env' =>
  everyFinal nestedRelease env'.inOrder fun m => m.ended.isNone
-- `MemberReordering` leaves the order of a frozen object free.
#guard piecesHold pathJudges (oneSite noAccess) nestedRelease secondFirst'
-- With the inner object's order naming the member that cleans up in order, an
-- execution that overlaps nothing ends alike with the same store.
#guard everyFinal nestedRelease secondFirst' fun m =>
  everyFinal nestedRelease (endsBy [[0], [1]] [[1]]).inOrder fun n =>
    n.ended.isSome && heldSame m.ended n.ended && sameStoreTest m.store n.store &&
      (history m.trace).map Event.proj == (history n.trace).map Event.proj

/-! ## A state released by a cleanup that moved (`NonCompletingIteration`) -/

/-- The first member releases its handle and then has no defined step. -/
def nestedStuck : Script := ⟨[
  nestedRoot .shared,
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 1)),
    fun a => .read (v a "missing") fun _ => .finish (.ret []) ],
  releases 2 ]⟩

def stuckEnv : Env := endsBy [[1], [0]] [[0]] [] []

-- The first member's cleanup released the inner state, which no late origin
-- touched as `UntouchedLate` reads it; in order the outer object keeps a
-- handle and the inner state stays.
#guard everyFinal nestedStuck stuckEnv fun m =>
  finalFaithfulB stuckEnv m && untouchedLateB m inner &&
    (m.store.root? (.state inner)).isNone
#guard factsHoldB pathJudges (oneSite noAccess) nestedStuck stuckEnv && !neverStuck nestedStuck stuckEnv
#guard [endsBy [[1], [0]] [[0]] [] [], endsBy [[0], [1]] [[0]] [] []].all fun env' =>
  everyFinal nestedStuck env'.inOrder fun m => (m.store.root? (.state inner)).isSome

/-! ## A close that sees two members' ends (`HostEffectsFollowSharedState`) -/

/-- A context closes a handle of each of two shared objects and hands what the
closes gave it to the host; the first member releases a handle of the second
object and the second member one of the first. -/
def closesSee : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "a") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 8) (v a "b") (0, 2)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "a2") (0, 3))),
    fun a => .read (v a "b") (handleOf fun o => .finish (.share o (v a "b2") (0, 4))),
    fun a => .consume (v a "a2") fun h => .consume (v a "b2") fun k =>
      .finish (.start (3, 0) [("a", h), ("b", k)] none (0, 5)),
    fun a => .consume (v a "b") fun k => .consume (v a "a") fun h =>
      .finish (.overlap [((1, 0), [("h", k)]), ((2, 0), [("h", h)])] [] (0, 6)),
    fun _ => .finish (.join (0, 7)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  releases 1, releases 2,
  [ fun a => .write (v a "x") (.owned (u8 0)) (.write (v a "y") (.owned (u8 0)) (.finish (.goto (3, 1)))),
    fun a => .finish (.close (v a "a") (v a "x") (3, 2)),
    fun a => .finish (.close (v a "b") (v a "y") (3, 3)),
    fun a => .read (v a "x") fun x => .read (v a "y") fun y =>
      match x, y with
      | .owned p, .owned q => .finish (.host "write" [p, q] false (v a "z") [] (3, 4))
      | _, _ => .outside "not values",
    fun _ => .finish (.ret []) ] ]⟩

/-- The second member's end, the context's two closes, the first member's
end. The context is `[0]` and the members `[1]` and `[2]`. -/
def closesEnv : Env :=
  { inputs := {
      sharedOrder := [[0], [0]], hostOrder := [[0], []], firstEnd := [[]],
      handleEndOrder := fun o => if o == inner then [[2], [0]] else if o == outer then [[0], [1]] else [] },
    overlap := fun _ _ => true }

/-- The arguments of the host calls of a machine's history. -/
def hostArgs (m : Machine Pt) : List (List String) :=
  (history m.trace).filterMap fun e =>
    match e.kind with
    | .hostNow _ args _ _ _ _ => some (args.map renderOwned)
    | _ => none

/-- The first close gave the state and the second did not. -/
def firstOnly : List (List String) := [[renderOwned (u8 7), renderOwned (u8 0)]]

-- Taken, the host sees the first object's state and not the second's. No
-- execution that overlaps nothing shows that, whatever its orders: the first
-- member's end comes before the second's, so a close that sees the second
-- member's end sees the first's. The permission changes an observable.
#guard everyFinal closesSee closesEnv fun m =>
  m.ended.isSome && membersCompleteTest m && hostArgs m == firstOnly &&
    takenFaithfulB pathJudges (oneSite noAccess) closesSee closesEnv m
#guard everyFinal closesSee closesEnv.unordered.inOrder fun m => m.ended.isSome && hostArgs m != firstOnly

/-! ## A machine in the middle of a cleanup (`TakenReordersToSerial`) -/

/-- The first member's strand owes a step, and the second has completed. -/
def midCleanup (m : Machine Pt) : Bool :=
  (m.strand? [0]).any (fun st => !st.pending.isEmpty) && (m.strand? [1]).any (·.completed) &&
    (m.obj? outer).any (!·.live)

-- At such a machine no serial execution followed by late steps holds what it
-- holds: the second member, which then owes the cleanup, completes only once
-- all of it is done.
#guard
  let ms := (machinesOf nestedRelease secondFirst').filter midCleanup
  let rs := (Probe.Determinism.distinct ms).map fun m => (m, rearrangements nestedRelease secondFirst' m 40)
  !ms.isEmpty && rs.all fun (m, r) =>
    takenFaithfulB pathJudges (oneSite noAccess) nestedRelease secondFirst' m && !owesNothingB m &&
      r.all fun (_, _, _, _, m₂) => !matchesB m₂ m
-- `Rearranged` asks for one only where no strand owes a step: the pieces hold.
#guard ((Probe.Determinism.distinct ((machinesOf nestedRelease secondFirst').filter midCleanup))).all fun m =>
  piecesAt nestedRelease secondFirst' m 40

/-! ## A final whose cleanup an order blocks (`NonCompletingIteration`) -/

/-- The first member makes a host call after its release. -/
def hostAfter : Script := ⟨[
  nestedRoot .frozen,
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 1)),
    fun a => .finish (.host "write" [] false (v a "y") [] (1, 2)),
    fun _ => .finish (.ret []) ],
  releases 2 ]⟩

/-- The inner object's order names an origin that ends none of its handles. -/
def blockedEnv : Env := endsBy [[1], [0]] [[9]] [] []

-- The first member stops at its cleanup, before its host call. In order the
-- cleanup is the second member's and the first makes its call, which is in no
-- history of the taken execution.
#guard everyFinal hostAfter blockedEnv fun m =>
  takenFaithfulB pathJudges (oneSite noAccess) hostAfter blockedEnv m && (hostArgs m).isEmpty &&
    m.strands.any fun st => !st.pending.isEmpty
#guard everyFinal hostAfter (endsBy [[0], [1]] [[9]] [] []).inOrder fun m => hostArgs m == [[]]
-- Under the order not exchanged, the first member's own release is out of
-- turn, and the execution stops before the second member starts.
#guard everyFinal hostAfter (endsBy [[1], [0]] [[9]] [] []).inOrder fun m =>
  (hostArgs m).isEmpty && m.strands.any fun st => !st.pending.isEmpty
-- `NonCompletingIteration` speaks of a final that ended or in which no strand
-- owes a step; the pieces and `HostEffectsFollowSharedState` hold of this one.
#guard everyFinal hostAfter blockedEnv fun m => !endsComparedB m
#guard piecesHold pathJudges (oneSite noAccess) hostAfter blockedEnv

/-! ## An end by another strand while a site's members run

The root starts context `[0]`, which reaches a taken site, and ends the
execution. That end is no host termination (`HostTerminated`), and it cuts
the site short at any machine. The pieces and the three statements hold of
every final: the late steps come before the step that ends the execution
(`LateAside`), and the stores are compared only past the site's join
(`Machine.Settled`). -/

/-- The root starts function 1 and ends the execution. -/
def endsBeside (fns : List (List (ActId → Row Pt))) : Script := ⟨
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)),
    fun _ => .finish (.endExecution "exit_now" [] (status 3)) ] :: fns⟩

/-- The one site, which context `[0]` reaches. -/
def contextSite : Sites :=
  { view := fun o n => if o == [0] && n == 0 then .run noAccess else .run [],
    place := fun _ _ _ q => rootPlace q }

/-- The finals of `c` that meet the premises of the pieces and `ok`. -/
def cutFinals (c : Script) (env : Env) (ok : Machine Pt → Bool) : List (Machine Pt) :=
  (finalsOf c env).filter fun m => m.ended.isSome && ok m && takenFaithfulB pathJudges contextSite c env m

/-- Whether strand `s` has completed. -/
def completedB (m : Machine Pt) (s : StrandId) : Bool := (m.strand? s).any (·.completed)

/-- What an execution cut short still has of one that overlaps nothing: some
final of the latter ends alike, holds the state of every shared object no late
step touched, and has the history without the effects of late origins. -/
def cutMatched (c : Script) (env : Env) (m : Machine Pt) : Bool :=
  (finalsOf c env.unordered.inOrder).any fun n =>
    heldSame n.ended m.ended &&
      (m.objects.map (·.1)).all (fun o =>
        !untouchedLateB m o || heldSame (n.store.root? (.state o)) (m.store.root? (.state o))) &&
      (history n.trace).map Event.proj ==
        ((history m.trace).filter fun e => !afterIncompleteB m e.origin).map Event.proj

/-- The second member makes a host call; the first only returns. -/
def cutBeforeFirst : Script := endsBeside [
  [ fun _ => .finish (.overlap [((2, 0), []), ((3, 0), [])] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ],
  [ fun a => .finish (.host "write" [] false (v a "y") [] (3, 1)),
    fun _ => .finish (.ret []) ] ]

def cutBeforeFirstEnv : Env :=
  { inputs := { hostOrder := [[0, 1], [], []], firstEnd := [[]] }, overlap := fun _ _ => true }

-- The second member completed, the first took no step, and the root ended the
-- execution. The second member's steps are late and the end is not, so the end
-- lies in the serial part, and no late step can follow it.
#guard
  let ms := cutFinals cutBeforeFirst cutBeforeFirstEnv fun m => !completedB m [0, 0] && completedB m [0, 1]
  !ms.isEmpty && ms.all (cutMatched cutBeforeFirst cutBeforeFirstEnv)
#guard piecesHold pathJudges contextSite cutBeforeFirst cutBeforeFirstEnv

/-- Each member writes a binding of its own and returns. -/
def cutBeforeJoin : Script :=
  let member (n : Nat) : List (ActId → Row Pt) :=
    [ fun a => .write (v a "x") (.owned (u8 1)) (.finish (.goto (n, 1))), fun _ => .finish (.ret []) ]
  endsBeside [
    [ fun _ => .finish (.overlap [((2, 0), []), ((3, 0), [])] [] (1, 1)),
      fun _ => .finish (.ret []) ],
    member 2, member 3 ]

def cutEnv (outerEnds : List StrandId) : Env :=
  { inputs := {
      hostOrder := [[], []], firstEnd := [[]],
      handleEndOrder := fun o => if o == ([0], 0) then outerEnds else [] },
    overlap := fun _ _ => true }

-- Both members completed and the root ended the execution before the join, so
-- both members' bindings are in the store. In order the first member's leave
-- it at its return, before the second's is written: no execution that overlaps
-- nothing has the store (`PermissionKeepsInOrder` (b)).
#guard
  let ms := cutFinals cutBeforeJoin (cutEnv []) fun m =>
    membersCompleteTest m && completedB m [0, 1] && (m.strand? [0]).any fun st => joiningMode st.mode
  !ms.isEmpty && ms.all fun m =>
    ((finalsOf cutBeforeJoin (cutEnv []).unordered.inOrder).all fun n => !sameStoreTest m.store n.store) &&
      cutMatched cutBeforeJoin (cutEnv []) m
#guard piecesHold pathJudges contextSite cutBeforeJoin (cutEnv [])
#guard serialsMatched cutBeforeJoin (cutEnv [])
-- Past the join the stores agree.
#guard
  let ms := cutFinals cutBeforeJoin (cutEnv []) fun m =>
    membersCompleteTest m && completedB m [0, 1] && !(m.strand? [0]).any fun st => joiningMode st.mode
  !ms.isEmpty && ms.all fun m =>
    (finalsOf cutBeforeJoin (cutEnv []).unordered.inOrder).any fun n =>
      sameStoreTest m.store n.store && heldSame n.ended m.ended

/-- Context `[0]` gives each of two members a handle of one frozen object. -/
def cutInCleanup : Script := endsBeside [
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "o") (1, 1)),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (1, 2))),
    fun a => .consume (v a "o") fun h => .consume (v a "o2") fun k =>
      .finish (.overlap [((2, 0), [("h", h)]), ((3, 0), [("h", k)])] [] (1, 3)),
    fun _ => .finish (.ret []) ],
  releases 2, releases 3 ]

-- The second member ended its handle and completed, the first ended the last
-- one, and the root ended the execution while the first owed the object's
-- cleanup. In serial order the cleanup is the second member's, which completes
-- only after it, so the comparison of whole machines fails at an ended machine
-- too.
#guard
  let env := cutEnv [[0, 1], [0, 0]]
  let ms := cutFinals cutInCleanup env fun m => completedB m [0, 1] &&
    (m.strand? [0, 0]).any fun st => st.pending.any fun p => p matches .endOfLife _ _
  !ms.isEmpty && ms.all fun m =>
    (rearrangements cutInCleanup env m 40).all (fun (_, _, _, _, m₂) => !matchesB m₂ m) &&
      cutMatched cutInCleanup env m
#guard piecesHold pathJudges contextSite cutInCleanup (cutEnv [[0, 1], [0, 0]])

end Probe.CleanupTransfer
