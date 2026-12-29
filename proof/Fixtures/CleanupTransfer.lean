import Fixtures.ConcurrencyLemmas

/-!
# Members that end handles of one object, against the simulation's statements

The strand that ends an object's last handle owes the object's end of life and
release [EXEC-2, EXEC-6], and the release ends the handles the value holds.
When two members of a taken site each end a handle of one object, the member
that ends the last one in the taken execution need not be the one that does in
order, so the owed cleanup moves to another strand and its nested handle ends
to another origin. Each instance of frozen objects below meets the premises of
the simulation's pieces (`takenFaithfulB`). Of these (`flatRelease`,
`nestedRelease`, `hostAfter`) the pieces hold: `MemberReordering` leaves the
order in which a frozen object's handles end free, `Rearranged` compares whole
machines only where no strand owes a step, and `NonCompletingIteration`
speaks of no final execution an order stopped in a cleanup. Of the shared
objects (`nestedStuck`, `closesSee`) a conclusion of
`Whitefoot/Concurrency.lean` fails for every environment `MemberReordering`
admits: two members each end a handle of a shared object they were given,
which `HandlesFaithful` excludes by `MembersEndNoOutsideShared`. It is the one
premise `closesSee` misses; `nestedStuck` also has a member with no defined
step, which `ChoiceFaithful` excludes.
-/

namespace Probe.CleanupTransfer

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas

/-- The premises of the pieces but the one on handles (`HandlesFaithful`). -/
def faithfulButHandlesB (S : Sites) (c : Script) (env : Env) (m : Machine Pt) : Bool :=
  finalFaithfulB env m && choiceHoldsB pathJudges S c env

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
#guard !handlesHoldB nestedStuck stuckEnv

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

/-- The first close gave the state, as `Some` of it, and the second did not. -/
def firstOnly : List (List String) := [[renderOwned (.agg false 1 (.full (u8 7) .nil)), renderOwned (u8 0)]]

-- Taken, the host sees the first object's state and not the second's. No
-- execution that overlaps nothing shows that, whatever its orders: the first
-- member's end comes before the second's, so a close that sees the second
-- member's end sees the first's. The permission changes an observable.
#guard everyFinal closesSee closesEnv fun m =>
  m.ended.isSome && membersCompleteTest m && hostArgs m == firstOnly &&
    faithfulButHandlesB (oneSite noAccess) closesSee closesEnv m
#guard everyFinal closesSee closesEnv.unordered.inOrder fun m => m.ended.isSome && hostArgs m != firstOnly
#guard !handlesHoldB closesSee closesEnv
-- Piece 2 by itself fails there: no serial execution comes to that history.
-- Where the context closes both handles first, it holds of the same script.
#guard everyFinal closesSee closesEnv fun m => (reorderingsAt closesSee closesEnv m 40).isEmpty
#guard
  let env := { closesEnv with inputs := { closesEnv.inputs with
    handleEndOrder := fun o => if o == inner then [[0], [2]] else if o == outer then [[0], [1]] else [] } }
  everyFinal closesSee env fun m => m.ended.isSome && !(reorderingsAt closesSee env m 40).isEmpty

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

/-! ## Late steps that change what `LateStepsLeave` keeps -/

/-- The first member has no defined step and the second makes a host call,
which is late. The root holds a shared object that no step touches. -/
def lateBesideState : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "s") (0, 1)),
    fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [])] [] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "missing") fun _ => .finish (.ret []) ],
  [ fun a => .finish (.host "write" [] false (v a "y") [] (2, 1)),
    fun _ => .finish (.ret []) ] ]⟩

def lateHost : Env := endsBy [] [] [[1]] []

#guard piecesHoldStuck pathJudges (oneSite noAccess) lateBesideState lateHost
-- Piece 3 holds of the late steps taken. It refuses late steps that change the
-- state of the object, and a host event after the serial part that is of the
-- root's origin.
#guard everyFinal lateBesideState lateHost fun m =>
  let rs := reorderingsAt lateBesideState lateHost m 40
  !rs.isEmpty && rs.all fun (_, _, m₁, _, m₂) =>
    lateLeaveB m m₁ m₂ && !(history m₂.trace).isEmpty &&
      !lateLeaveB m m₁ { m₂ with store := m₂.store.setRoot (.state inner) (some (.owned (u8 9))) } &&
      !lateLeaveB m m₁ { m₂ with trace := m₂.trace.map fun e => if e.host then { e with origin := [] } else e }

-- What the rearrangement keeps of the taken execution refuses a member lost
-- and an end of a shared object's handle that the taken execution lacks.
#guard everyFinal lateBesideState lateHost fun m =>
  let ends := fun (m₂ : Machine Pt) => { m₂ with trace := m₂.trace.push ⟨[1], .handleEnd inner, [1], false⟩ }
  let rs := reorderingsAt lateBesideState lateHost m 40
  !rs.isEmpty && rs.all fun (_, _, _, _, m₂) =>
    sourcesKeptB m m₂ && !sourcesKeptB m { m₂ with members := m₂.members.drop 1 } &&
      (m₂.obj? inner).any (·.kind == .shared) && !sourcesKeptB m (ends m₂) && sourcesKeptB (ends m) (ends m₂)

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
-- After the late steps the root's step ends the execution alike, and the
-- comparison refuses another end and an event of another origin.
#guard
  let u := cutBeforeFirstEnv.unordered
  let ms := cutFinals cutBeforeFirst cutBeforeFirstEnv fun m => !completedB m [0, 0] && completedB m [0, 1]
  !ms.isEmpty && ms.all fun m =>
    let rs := rearrangements cutBeforeFirst cutBeforeFirstEnv m 40
    !rs.isEmpty && (rs.take 1).all fun (_, w, m₁, _, _) =>
      match w.getLast?, afterSources cutBeforeFirst u w.dropLast with
      | some s, some u₁ =>
        let late := (pathsBy cutBeforeFirst u (lateOk m) 40 u₁).filterMap fun (l, u₂) =>
          if l.isEmpty then none else (stepAt cutBeforeFirst u u₂ s).map fun m₂ => (u₂, m₂)
        !late.isEmpty && late.all fun (u₂, m₂) =>
          let moved := (m₂.trace.back?.map fun e => { e with origin := [0, 1] }).toList
          endsAlikeB u₁ m₁ u₂ m₂ && !endsAlikeB u₁ m₁ u₂ { m₂ with ended := some (.owned (u8 9)) } &&
            !endsAlikeB u₁ m₁ u₂ { m₂ with trace := m₂.trace.pop ++ moved }
      | _, _ => false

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

/-! ## An outside context that ends a handle of the members' object

`DrainedSteps.lean` reads the scripts below in every order of effects. -/

/-- Context `[0]` releases a handle of the frozen object whose other handles
the members release. -/
def besideFlat : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "o") (0, 1)),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (0, 2))),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o3") (0, 3))),
    fun a => .consume (v a "o3") fun h => .finish (.start (3, 0) [("h", h)] none (0, 4)),
    fun a => .consume (v a "o") fun h => .consume (v a "o2") fun k =>
      .finish (.overlap [((1, 0), [("h", h)]), ((2, 0), [("h", k)])] [] (0, 5)),
    fun _ => .finish (.join (0, 6)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  releases 1, releases 2, releases 3 ]⟩

/-- The pieces and the three statements at one of each final state of `c`,
whose strands beside the site give many schedules of one. -/
def piecesConcludeOnce (c : Script) (env : Env) (ok : Machine Pt → Bool := fun _ => true) : Bool :=
  let ms := (finalsOf c env).filter fun m => finalFaithfulB env m && ok m
  !ms.isEmpty && ms.all fun m => piecesAt c env m 40 && simulationAt c env m 40

/-- `piecesHold` at one of each final state of `c`. -/
def piecesHoldOnce (S : Sites) (c : Script) (env : Env) (ok : Machine Pt → Bool := fun _ => true) : Bool :=
  choiceHoldsB pathJudges S c env && handlesHoldB c env && piecesConcludeOnce c env ok

-- The second member's end comes before the first's, and the context's in each
-- place of the order.
#guard piecesHoldOnce (oneSite noAccess) besideFlat (endsBy [] [[0], [2], [1]])
#guard piecesHoldOnce (oneSite noAccess) besideFlat (endsBy [] [[2], [0], [1]])
#guard piecesHoldOnce (oneSite noAccess) besideFlat (endsBy [] [[2], [1], [0]])

/-- As `besideFlat`, the object holding a handle of an inner one of which the
context holds a handle too, so that the context ends its handle of the inner
object also while a member cleans up the outer one. -/
def besideNested : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "p") (0, 1)),
    fun a => .read (v a "p") (handleOf fun o => .finish (.share o (v a "p2") (0, 2))),
    fun a => .consume (v a "p") fun h =>
      match h with
      | .owned x => .finish (.create .frozen Owned.handles x (v a "o") (0, 3))
      | _ => .outside "not a value",
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (0, 4))),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o3") (0, 5))),
    fun a => .consume (v a "o3") fun h => .consume (v a "p2") fun k =>
      .finish (.start (3, 0) [("h", h), ("k", k)] none (0, 6)),
    fun a => .consume (v a "o") fun h => .consume (v a "o2") fun k =>
      .finish (.overlap [((1, 0), [("h", h)]), ((2, 0), [("h", k)])] [] (0, 7)),
    fun _ => .finish (.join (0, 8)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  releases 1, releases 2,
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles), (v a "k", Owned.handles)] (3, 1)),
    fun _ => .finish (.ret []) ] ]⟩

-- The first member cleans up the outer object, and the context ends its handle
-- of the inner one before that cleanup does.
#guard piecesHoldOnce (oneSite noAccess) besideNested (endsBy [[0], [2], [1]] [[0], [1]])
-- The context's end comes between the members', and its end of the inner
-- object's handle after the cleanup's.
#guard piecesHoldOnce (oneSite noAccess) besideNested (endsBy [[2], [0], [1]] [[1], [0]])
-- The context cleans up both objects.
#guard piecesHoldOnce (oneSite noAccess) besideNested (endsBy [[2], [1], [0]] [[0], [0]])

/-- Context `[0]` reaches the members' site and starts context `[0, 0]`,
which releases a further handle of their object; the root ends the execution
at any point, also while one of them owes the object's cleanup. -/
def cutBeside : Script := endsBeside [
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "o") (1, 1)),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (1, 2))),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o3") (1, 3))),
    fun a => .consume (v a "o3") fun h => .finish (.start (4, 0) [("h", h)] none (1, 4)),
    fun a => .consume (v a "o") fun h => .consume (v a "o2") fun k =>
      .finish (.overlap [((2, 0), [("h", h)]), ((3, 0), [("h", k)])] [] (1, 5)),
    fun _ => .finish (.join (1, 6)),
    fun _ => .finish (.ret []) ],
  releases 2, releases 3, releases 4 ]

/-- The execution ended before the members' join while context `[0, 0]` owed
the object's end of life. -/
def cutOwing (m : Machine Pt) : Bool :=
  m.ended.isSome && membersCompleteTest m && ((m.strand? [0]).any fun st => joiningMode st.mode) &&
    (m.strand? [0, 0]).any fun st => st.pending.any fun p => p matches .endOfLife _ _

#guard piecesHoldOnce contextSite cutBeside (cutEnv [[0, 2], [0, 1], [0, 0]]) cutOwing

/-! ## Members that take a further handle and end it -/

/-- A member, function `n`, that takes a further handle of the object whose
handle the reference `r` reaches and releases it; then it goes on with
`rest`. -/
def sharesAndEnds (n : Nat) (rest : ActId → Row Pt) : List (ActId → Row Pt) :=
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .read p (handleOf fun o => .finish (.share o (v a "t") (n, 1)))
      | _ => .outside "not a reference",
    fun a => .finish (.scopeExit [] [(v a "t", Owned.handles)] (n, 2)),
    rest ]

/-- The root keeps a handle of a shared object, which each of two members
reads through a reference, and gives context `[0]`, function 3, another. -/
def sharedRoot : List (ActId → Row Pt) :=
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "s") (0, 1)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.share o (v a "s2") (0, 2))),
    fun a => .consume (v a "s2") fun h => .finish (.start (3, 0) [("h", h)] none (0, 3)),
    fun a => .finish (.overlap [((1, 0), [("r", .ref (v a "s"))]), ((2, 0), [("r", .ref (v a "s"))])] []
      (0, 4)),
    fun _ => .finish (.join (0, 5)),
    fun _ => .finish (.ret [(statusOwned 0)]) ]

/-- Context `[0]` closes its handle. -/
def closesHandle : List (ActId → Row Pt) :=
  [ fun a => .finish (.close (v a "h") (v a "x") (3, 1)),
    fun _ => .finish (.ret []) ]

/-- The members' ends are never the last, since the root's handle outlives
them. -/
def sharesInside : Script := ⟨[
  sharedRoot, sharesAndEnds 1 fun _ => .finish (.ret []), sharesAndEnds 2 fun _ => .finish (.ret []),
  closesHandle ]⟩

/-- The view of a member that reads the root's binding `s`. -/
def readsShared : List (Member Path') := [{ accesses := [rd ["s"]] }, { accesses := [rd ["s"]] }]

/-- The order of the ends of the shared object's handles; the context's one
or two shared effects. -/
def sharedEnds (ends : List StrandId) (last : List StrandId := [[]]) : Env :=
  { inputs := { sharedOrder := [[0]], hostOrder := last, firstEnd := last,
                handleEndOrder := fun o => if o == inner then ends else [] },
    overlap := fun _ _ => true }

-- The second member's end comes before the first's, with the close between
-- them, and before or after both.
#guard piecesHoldOnce (oneSite readsShared) sharesInside (sharedEnds [[2], [0], [1]])
#guard piecesHoldOnce (oneSite readsShared) sharesInside (sharedEnds [[0], [2], [1]])
#guard piecesHoldOnce (oneSite readsShared) sharesInside (sharedEnds [[2], [1], [0]])

/-- The first member has no defined step after its end. -/
def sharesInsideStuck : Script := ⟨[
  sharedRoot, sharesAndEnds 1 fun a => .read (v a "missing") fun _ => .finish (.ret []),
  sharesAndEnds 2 fun _ => .finish (.ret []), closesHandle ]⟩

-- The first member never completes, and the second, whose steps are late, ended
-- a handle of the object (`UntouchedLate`).
-- `ChoiceFaithful` excludes the stuck member; the other premises hold.
#guard factsHoldB pathJudges (oneSite readsShared) sharesInsideStuck (sharedEnds [[2], [0], [1]] []) &&
  !neverStuck sharesInsideStuck (sharedEnds [[2], [0], [1]] []) &&
  handlesHoldB sharesInsideStuck (sharedEnds [[2], [0], [1]] [])
#guard piecesConcludeOnce sharesInsideStuck (sharedEnds [[2], [0], [1]] [])
  fun m => m.ended.isNone && !untouchedLateB m inner

/-- The context runs an atomic statement on the object in place of the
close. -/
def sharesBesideStatement : Script := ⟨[
  sharedRoot, sharesAndEnds 1 fun _ => .finish (.ret []), sharesAndEnds 2 fun _ => .finish (.ret []),
  [ fun a => .read (v a "h") (handleOf fun o => .finish (.atomicBegin o {} (3, 1))),
    fun _ => .finish (.atomicEnd (3, 2)),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (3, 3)),
    fun _ => .finish (.ret []) ] ]⟩

-- The statement's own handle ends with it, and then the context's.
#guard piecesHoldOnce (oneSite readsShared) sharesBesideStatement (sharedEnds [[2], [0], [1], [0]])

/-! ## A queue that holds the cleanup of a shared object first -/

/-- The first member and context `[0]` each hold a handle of one frozen
object, the context's in a value that holds the last handle of a shared
object before it. -/
def sharedFirst : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 8) (v a "s") (0, 1)),
    fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "o") (0, 2)),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (0, 3))),
    fun a => .consume (v a "s") fun h => .consume (v a "o2") fun k =>
      match h, k with
      | .owned x, .owned y =>
        .finish (.start (3, 0) [("h", .owned (Owned.agg false 0 (.full x (.full y .nil))))] none (0, 4))
      | _, _ => .outside "not values",
    fun a => .consume (v a "o") fun h =>
      .finish (.overlap [((1, 0), [("h", h)]), ((2, 0), [])] [] (0, 5)),
    fun _ => .finish (.join (0, 6)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  releases 1, [ fun _ => .finish (.ret []) ], releases 3 ]⟩

#guard piecesHoldOnce (oneSite noAccess) sharedFirst (endsBy [[1], [0]] [[0]])
#guard piecesHoldOnce (oneSite noAccess) sharedFirst (endsBy [[0], [1]] [[0]])

/-! ## A read of a frozen root that races with its release -/

/-- Context `[0]` reads a frozen root and holds no handle of the object,
whose last handle the root context releases. -/
def racyRead : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "o") (0, 1)),
    fun _ => .finish (.start (1, 0) [] none (0, 2)),
    fun a => .finish (.scopeExit [] [(v a "o", Owned.handles)] (0, 3)),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .read ⟨.frozen ([], 0), []⟩ fun _ => .finish (.goto (1, 1)),
    fun _ => .finish (.ret []) ] ]⟩

end Probe.CleanupTransfer
