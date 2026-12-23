import Lean
import Whitefoot.FirstCaseProbe

/-!
# A measurement for item #1175's research, not a check

`SafeRuns` and `FirstCaseProgress` speak of `env.unordered` for every `env`.
This file has the kernel follow every interleaving of the first concurrent
case with the environment a variable: the walk reduces to `true` only where
no step reads what `env.unordered` keeps of `env`. It reports the clock
around the theorem as error messages, so that one run of the proof check
returns the kernel's cost. The question, the comparison and the criterion are
in `research/investigations/places-and-progress/FIRST-CASE-PROOF.md`, where
the file is kept once its results are in.
-/

namespace EnvVariableProbe

open Kernel

/-- Fail with a text and the clock, so that the check's summary shows it. -/
def stamp (tag : String) : IO Unit := do
  throw (IO.userError s!"{tag} at {← IO.monoMsNow} ms")

/-- Whether a strand of the machine is stuck. -/
def stuckAt (c : SourceCodeK) (env : Env) (m : Machine SourcePt) : Bool :=
  m.strands.any fun st =>
    match stepStrand c env m st.id with
    | .stop (.stuck _) => true
    | _ => false

/-- Whether a machine ended with status 0. -/
def endedZero (m : Machine SourcePt) : Bool :=
  match m.ended with
  | some h => h == .owned (exitStatusValue 0)
  | none => false

/-- Whether every machine of every interleaving from `m` passes `node`, and
every machine at which no strand steps passes `leaf`, within `fuel` steps. -/
def walkWith (c : SourceCodeK) (env : Env) (node leaf : Machine SourcePt → Bool) :
    Nat → Machine SourcePt → Bool
  | 0, _ => false
  | fuel + 1, m =>
    node m &&
      (let next := m.strands.filterMap fun st => stepBy c env m st.id
       if next.isEmpty then leaf m else next.all fun m' => walkWith c env node leaf fuel m')

/-- The check where no strand steps: the execution ended with status 0 after
the events in their order. -/
def doneLeaf (m : Machine SourcePt) : Bool :=
  endedZero m && eventsInOrder m.trace.toList firstCaseOrder

open Lean Elab Tactic in
/-- Close a goal `b = true` with `Eq.refl true` and no check by the
elaborator, so that the kernel alone judges it when the theorem is added.
`decide +kernel` refuses a goal with a variable. -/
elab "kernel_refl_true" : tactic => do
  let g ← getMainGoal
  g.assign (mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Bool) (mkConst ``Bool.true))
  replaceMainGoal []

-- The walk holds natively under the empty environment.
#guard walkWith firstCaseCode firstCaseEnv (fun m => !stuckAt firstCaseCode firstCaseEnv m) doneLeaf 40
  (Machine.start firstCaseCode)

set_option Elab.async false

#eval stamp "E0 start"

-- The control: a Boolean that reads the environment must be refused.
theorem readsTheEnvironment (env : Env) :
    (env.unordered.inputs.hostOutcome [] 0 == .owned .unit) = true := by
  kernel_refl_true

#eval stamp "E1 after the control, which the kernel must have refused"

theorem walkAnyEnv (env : Env) :
    walkWith firstCaseCode env.unordered (fun m => !stuckAt firstCaseCode env.unordered m) doneLeaf 40
      (Machine.start firstCaseCode) = true := by
  kernel_refl_true

#eval stamp "E2 after the walk with the environment a variable"

end EnvVariableProbe
