import Whitefoot.FirstCase
import Whitefoot.Front
import Whitefoot.GuardRetry

/-! Shared source, execution and diagnostic helpers for the concurrent and linked call fixtures. -/

namespace FirstCaseCorners

open Kernel

/-- A program's text from its lines, each followed by its LF. -/
def textOf (ls : List String) : String := String.join (ls.map (· ++ "\n"))

/-- The derivation tree of a program's text. -/
def treeOf (text : String) : Option Tree :=
  match judgeRecord .source (bytesOf text) with
  | .derived t _ => some t
  | _ => none

/-- The derivation tree of a program's text, read as a source. -/
def sourceOf (text : String) : Option Source := (treeOf text).map readSource

/-- A point of a function. -/
def sp (fn : String) (pos : List Nat) (phase : Nat := 0) : SourcePt := { fn, pos, phase }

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

/-- The next step of an execution with retried guards, chosen as `pick`
chooses: a false guard's evaluation is taken back, then a step without an
ordered effect is taken, then one whose turn it is, then the host's. A strand
that waits for its guard's states to change takes none. -/
def nextSource {C P : Type} [Code C P] (c : C) (env : Env) (w : Running P) : Option StepSource :=
  let m := w.machine
  if terminates env m then some .terminate
  else
    match m.strands.find? fun st => m.atFalseGuard c env st.id with
    | some st => some (.strand st.id)
    | none =>
      let steps := m.strands.filterMap fun st =>
        if w.waits st.id then none
        else match stepStrand c env m st.id with
          | .next _ e => some (st.id, e)
          | _ => none
      match steps.find? fun (_, e) => e.all (· == .inner) with
      | some (s, _) => some (.strand s)
      | none =>
        match steps.find? fun (s, e) => stepInTurn env m s e with
        | some (s, _) => some (.strand s)
        | none => (m.strands.find? fun st => (stepAt c env m (.host st.id)).isSome).map fun st => .host st.id

/-- The moments of an execution with retried guards, from `w`, at most `fuel`
steps, those of evaluations that are taken back among them. -/
def retried {C P : Type} [Code C P] (c : C) (env : Env) : Nat → Running P → List (Running P)
  | 0, w => [w]
  | n + 1, w =>
    if w.machine.ended.isSome then [w]
    else
      match (nextSource c env w).bind (w.step c env) with
      | some u => w :: retried c env n u
      | none => [w]

/-- Fails the module's build with `what` and each problem, unless there is
none. -/
def expectNone (what : String) (problems : List String) : IO Unit :=
  if problems.isEmpty then pure () else throw (IO.userError s!"{what}: {problems}")

/-- The problem a check names when `ok` fails. -/
def problem (ok : Bool) (what : String) : List String := if ok then [] else [what]

/-- The first case's typing, with `u8`, `u16` and `u64` as the primitive
type 0. -/
def viewTyping : SourceTyping :=
  { firstCaseTyping with
    typeOf := fun t => if t == "u8" || t == "u16" || t == "u64" then 0 else 2 }

end FirstCaseCorners
