import Whitefoot.FirstCase

namespace FirstCaseProbe

open Kernel

/-- The machines an execution passes through as `run` picks its steps, from
`m`, at most `fuel` steps. -/
def picked {C P : Type} [Code C P] (c : C) (env : Env) : Nat → Machine P → List (Machine P)
  | 0, m => [m]
  | n + 1, m =>
    match m.ended with
    | some _ => [m]
    | none =>
      match pick c env m with
      | some m' => m :: picked c env n m'
      | none => [m]

/-- A point of a function. -/
def sp (fn : String) (pos : List Nat) (phase : Nat := 0) : SourcePt := { fn, pos, phase }

/-- The machines of the first case's execution. -/
def firstMachines : List (Machine SourcePt) :=
  picked firstCaseCode firstCaseEnv 2000 (Machine.start firstCaseCode)

end FirstCaseProbe
