import Whitefoot.FirstCase
import Whitefoot.Front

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
