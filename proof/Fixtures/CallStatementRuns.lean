import Fixtures.CallStops
import Fixtures.RowsRealized
import Whitefoot.CallProof.Forwarding
import Whitefoot.CallProof.Points
import Whitefoot.CallProof.Progress

/-!
# Chapter 9's execution statements on runs of programs

What `CompletesByReturn`, `WaitingOnlyUnderWaiting`, `ForwardedFailureReturned`
and `CallStepsProgress` conclude is computed at every machine a run passes
through, and beside each stands a code for which the same computation gives
the other answer. The programs are the source the front end reads in
`Fixtures/RowsRealized.lean`, whose failure path the run takes, and the
overlapped members of `Fixtures/MemberEnds.lean` under both choices at their
site. The last commands print the axioms the theorems rest on.
-/

namespace Probe.CallStatementRuns

open Kernel Probe Probe.Calls Probe.Dedup Probe.MemberEnds

section
variable {C P : Type} [Code C P]

/-- The machines a run passes through, at most `n`. -/
def visited (c : C) (env : Env) : Nat → Machine P → List (Machine P)
  | 0, _ => []
  | n + 1, m => m :: match pick c env m with
    | some next => visited c env n next
    | none => []

/-- The machines of a run from its start. -/
def machines (c : C) (env : Env := {}) : List (Machine P) := visited c env 1000 (Machine.start c)

/-- Whether the run came to the execution's end. -/
def finished (ms : List (Machine P)) : Bool := ms.getLast?.any (·.ended.isSome)

/-- The function, body and node a frame's point is at. -/
def nodeOf (prog : Prog FTy Clause) (r : Realization FTy P) (f : Frame P) :
    Option (Fn FTy Clause × BodyView FTy × Nat) := do
  let (fn, i) ← r.site f.point
  let g ← prog.fn? fn
  let b ← g.body
  pure (g, b, i)

/-- FN-11: no frame is at its body's normal exit. -/
def noneAtExit (prog : Prog FTy Clause) (r : Realization FTy P) (ms : List (Machine P)) : Bool :=
  ms.all fun m => m.strands.all fun st => st.frames.all fun f =>
    (nodeOf prog r f).all fun (_, b, i) => i != b.normalExit

/-- ERR-2, ERR-3, FN-1: no strand is stuck for a reason of chapter 9. -/
def noneStuck (c : C) (env : Env) (ms : List (Machine P)) : Bool :=
  ms.all fun m => m.strands.all fun st =>
    match stepStrand c env m st.id with
    | .stop (.stuck why) => !l6Reasons.contains why
    | _ => true

/-- The machines at which a strand waits for the host, each with whether every
function of that strand's frames waits, and the frames' number [WAIT-1]. -/
def hostWaits (prog : Prog FTy Clause) (r : Realization FTy P) (c : C) (env : Env) (ms : List (Machine P)) :
    List (Bool × Nat) :=
  ms.flatMap fun m => m.strands.filterMap fun st =>
    match stepStrand c env m st.id with
    | .stop (.waits .host) =>
      some (st.frames.all fun f => (nodeOf prog r f).all (·.1.boundary.waits), st.frames.length)
    | _ => none

end

/-! ## A body completes by a return, and no strand is stuck -/

#guard finished (machines RowsRealized.code)
#guard noneAtExit RowsRealized.prog RowsRealized.real (machines RowsRealized.code)
#guard noneStuck RowsRealized.code {} (machines RowsRealized.code)

#guard [({} : Env), taken].all fun env =>
  let ms := machines stepsFirst env
  finished ms && noneAtExit progT realT ms && noneStuck stepsFirst env ms

/-- `main`'s one statement goes on at the body's normal exit. -/
def fallsThrough : Rows := Rows.ofFns [[fun _ => .finish (.goto (0, 1)), fun _ => .outside whyNormalExit]]

def bodyF : BodyView FTy := bodyWith [.other] [[2]]
def progF : Prog FTy Clause := [{ name := "main", boundary := bnd [] [] (results := [.record]), body := some bodyF }]
def realF : Realization FTy Pt := realOf [((0, 0), "main", 0), ((0, 1), "main", 2)] (entryIn [("main", (0, 0))])

-- A body that falls through is refused, and its run arrives at the exit.
#guard fn11Check bodyF == some .normalExitReachable
#guard !noneAtExit progF realF (machines fallsThrough)
#guard !noneStuck fallsThrough {} (machines fallsThrough)

-- A member that starts at the exit arrives there under each choice.
#guard [({} : Env), taken].all fun env =>
  let ms := machines exitMember env
  !noneAtExit progU (realMembers layoutE [("main", (0, 0))] "main" [(0, 1)] []) ms && !noneStuck exitMember env ms

-- The guard and the match of `Fixtures/CallStops.lean`.
#guard !noneStuck (CallStops.guarded (.outside whyNoArm)) {} (machines (CallStops.guarded (.outside whyNoArm)))
#guard noneStuck (CallStops.guarded (.result true)) {} (machines (CallStops.guarded (.result true)))
#guard !noneStuck (CallStops.matched CallStops.lateNoArm) {} (machines (CallStops.matched CallStops.lateNoArm))

/-! ## A strand waits for the host under waiting functions alone -/

/-- `main` calls `f`, `f` calls `g`, and `g` waits for the host. -/
def nested : Rows := Rows.ofFns [
  [ fun a => .finish (.call (1, 0) [] [v a "r"] (0, 1)), fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .finish (.call (2, 0) [] [v a "r"] (1, 1)), fun a => .read (v a "r") retOne ],
  [ fun a => .finish (.host "read" [] true (v a "got") [] (2, 1)), fun a => .read (v a "got") retOne ] ]

/-- Its program, `f` declared waiting or not. -/
def progN (waits : Bool) : Prog FTy Clause := [
  { name := "main", boundary := bnd [] [] (waits := true) (results := [.record]),
    body := some (bodyOf [callOf "f", retStatus]) },
  { name := "f", boundary := bnd [] [] (waits := waits) (results := [.u8]), body := some (bodyOf [callOf "g", retU8]) },
  { name := "g", boundary := bnd [] [] (waits := true) (results := [.u8]),
    body := some (bodyOf [callOf "read", retU8]) },
  { name := "read", boundary := bnd [] [] (waits := true) (results := [.u8]), body := none, host := true } ]

def realN : Realization FTy Pt :=
  realOf [((0, 0), "main", 0), ((0, 1), "main", 1), ((1, 0), "f", 0), ((1, 1), "f", 1), ((2, 0), "g", 0),
    ((2, 1), "g", 1)] (entryIn [("main", (0, 0)), ("f", (1, 0)), ("g", (2, 0))])

/-- What chapter 9 says of the calls of `f`'s program. -/
def judged (waits : Bool) : List (Option (L6Fail FTy)) :=
  (progN waits).map fun f => fnCheck (progN waits) (fun _ => overlapAt []) f

#guard finished (machines nested readGives9)
#guard hostWaits (progN true) realN nested readGives9 (machines nested readGives9) == [(true, 3)]
#guard (judged true).all (·.isNone)
-- `f` not declared waiting: its call of `g` is refused, and the wait is under it.
#guard hostWaits (progN false) realN nested readGives9 (machines nested readGives9) == [(false, 3)]
#guard match judged false with
  | [none, some (.wait1 0 _), none, none] => true
  | _ => false

/-! ## A forwarded failure is returned unchanged -/

/-- The operand at `run`'s forwarding construct in the source's run, and what
`main` receives. -/
def forwarded : Option (Option Held × Option Held) := do
  let before ← RowsRealized.firstAt ⟨"run", [0], 1, none⟩ 200 (Machine.start RowsRealized.code)
  let after ← RowsRealized.afterRun
  pure (before.store.get? (Place.binding ([], 1) (hiddenName "result" [0])),
    after.store.get? (Place.binding ([], 0) (hiddenName "result" [1])))

#guard match forwarded with
  | some (some sent, received) => received == some sent
  | _ => false

-- With cleanup between the construct and the return, and with a strand that
-- overwrites the sink's place in that interval.
#guard CallTesting.Forwarding.delivered "%ret" CallTesting.Forwarding.forwarded ==
  some (CallTesting.Forwarding.errorValue 7)
#guard CallTesting.Forwarding.delivered "%ret" (CallTesting.Forwarding.forwarded ++ [[0]]) !=
  some (CallTesting.Forwarding.errorValue 7)

/-! ## The axioms -/

#print axioms CallProof.completesByReturn
#print axioms CallProof.waitingOnlyUnderWaiting
#print axioms CallProof.forwardedFailureReturned
#print axioms CallProof.callStepsProgress

end Probe.CallStatementRuns
