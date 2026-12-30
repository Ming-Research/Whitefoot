import Fixtures.Examples
import Whitefoot.ReadyArrivals

/-!
# Executions with the host's steps

An execution takes the steps of every source (`Execution`, `stepAt`): a
strand's, the host's production of a waiting call's outcome, and the host's
termination. A code whose started context makes a waiting host call while the
root context still runs has an execution with the host's production in it,
after which the root context is still ready to execute a row; and an
execution the host terminates has no ready strand and no further step.
-/

namespace Probe.HostSteps

open Kernel Probe

/-- The root context starts context `[0]`, writes `y` and joins it; context
`[0]` writes `z`, makes a waiting host call whose outcome goes to `z`, and
returns. -/
def hostWhileRoot : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)),
    fun a => .write (v a "y") (.owned (u8 7)) (.finish (.goto (0, 2))),
    fun _ => .finish (.join (0, 3)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .write (v a "z") (.owned (u8 0)) (.finish (.goto (1, 1))),
    fun a => .finish (.host "read" [] true (v a "z") [] (1, 2)),
    fun _ => .finish (.ret []) ]
]⟩

/-- The host's outcome of every waiting call is 3, in no prescribed order. -/
def outcomeThree : Env := ({ inputs := { hostOutcome := fun _ _ => .owned (u8 3) } } : Env).unordered

/-- The host terminates the execution with status 9 before any host
effect. -/
def terminateFirst : Env := ({ inputs := { termination := some (0, status 9) } } : Env).unordered

/-- The machines of the steps `srcs` taken from the newest machine of `ms`,
newest first; none where a step is not allowed. -/
def alongFrom (c : Script) (env : Env) : List StepSource → List (Machine Pt) → Option (List (Machine Pt))
  | [], ms => some ms
  | src :: rest, m :: ms =>
    match stepAt c env m src with
    | some m' => alongFrom c env rest (m' :: m :: ms)
    | none => none
  | _ :: _, [] => none

theorem alongFrom_execution {c : Script} {env : Env} :
    ∀ (srcs : List StepSource) (ms ms' : List (Machine Pt)), Execution c env ms →
      alongFrom c env srcs ms = some ms' → Execution c env ms'
  | [], ms, ms', ex, h => by
    simp only [alongFrom, Option.some.injEq] at h
    subst h
    exact ex
  | _ :: _, [], _, ex, _ => (ex : False).elim
  | src :: rest, m :: ms, ms', ex, h => by
    simp only [alongFrom] at h
    split at h
    · rename_i m' hs
      exact alongFrom_execution rest (m' :: m :: ms) ms'
        (show (∃ src, stepAt c env m src = some m') ∧ Execution c env (m :: ms) from ⟨⟨src, hs⟩, ex⟩) h
    · cases h

theorem some_getD {α : Type} {o : Option α} {d : α} (h : o.isSome = true) : o = some (o.getD d) := by
  cases o
  · cases h
  · rfl

theorem start_execution (c : Script) (env : Env) : Execution c env [Machine.start c] :=
  show Machine.start c = Machine.start c from rfl

/-- The root context starts `[0]`; `[0]` writes `z` and makes its waiting
call; the host produces its outcome; the root context writes `y`. -/
def hostSchedule : List StepSource :=
  [.strand [], .strand [0], .strand [0], .host [0], .strand []]

/-- The machines of `hostSchedule`, newest first. -/
def hostRun : List (Machine Pt) :=
  (alongFrom hostWhileRoot outcomeThree hostSchedule [Machine.start hostWhileRoot]).getD []

theorem hostRun_execution : Execution hostWhileRoot outcomeThree hostRun :=
  alongFrom_execution hostSchedule _ _ (start_execution _ _) (some_getD (by decide +kernel))

/-- The root context starts `[0]`, then the host terminates the execution. -/
def terminateSchedule : List StepSource := [.strand [], .terminate]

/-- The machines of `terminateSchedule`, newest first. -/
def terminateRun : List (Machine Pt) :=
  (alongFrom hostWhileRoot terminateFirst terminateSchedule [Machine.start hostWhileRoot]).getD []

theorem terminateRun_execution : Execution hostWhileRoot terminateFirst terminateRun :=
  alongFrom_execution terminateSchedule _ _ (start_execution _ _) (some_getD (by decide +kernel))

/-- Every source's step that a machine allows. -/
def sourcesOf (m : Machine Pt) : List StepSource :=
  m.strands.flatMap (fun st => [StepSource.strand st.id, StepSource.host st.id]) ++ [StepSource.terminate]

-- Every step of `hostSchedule` is taken: six machines, the fifth the host's
-- production for `[0]`.
#guard hostRun.length == 6
-- After the host's production the root context executes a row next and
-- `[0]`, its outcome produced, waits at its host call.
#guard match (fromStart hostRun)[4]? with
  | some m => (readyOf m).map (·.1) == [[]] &&
      (m.strand? [0]).any fun st => match st.mode with
        | .host _ _ _ _ (some _) => true
        | _ => false
  | none => false
-- The root context's step after the production is an arrival of the
-- execution.
#guard match (fromStart hostRun)[4]?, (fromStart hostRun)[5]? with
  | some m, some m' => (stepArrivals m m').map (·.strand) == [[]]
  | _, _ => false
-- The host's termination ends the execution: no strand is ready and no
-- source takes a step.
#guard terminateRun.length == 3
#guard match terminateRun.head? with
  | some m => m.ended.isSome && (readyOf m).isEmpty &&
      (sourcesOf m).all fun src => (stepAt hostWhileRoot terminateFirst m src).isNone
  | none => false

end Probe.HostSteps
