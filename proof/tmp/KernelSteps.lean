import Lean
import Whitefoot.OverlapCase
open Lean Meta Elab in
def hwm : IO String := do
  let s ← IO.FS.readFile "/proc/self/status"
  let xs := (s.splitOn "\n").filter fun l => l.startsWith "VmHWM" || l.startsWith "VmRSS"
  return " ".intercalate (xs.map fun l => String.ofList (l.toList.filter fun c => c != ' ' && c != '\t'))

open Lean Meta Elab in
def kernelTime (label : String) (e : Expr) : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let r ← match Lean.Kernel.whnf (← getEnv) {} e with
    | .ok r => pure (toString (← ppExpr r))
    | .error _ => pure "kernel error"
  let t1 ← IO.monoMsNow
  IO.println s!"KTIME {label}: {t1 - t0} ms = {r.take 60} [{← hwm}]"
  (← IO.getStdout).flush

open Lean Meta Elab in
elab "#ktime " label:str t:term : command => Command.liftTermElabM do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  kernelTime label.getString (← instantiateMVars e)

open Lean Meta Elab in
elab "#ksteps " label:str f:ident a:num b:num : command => Command.liftTermElabM do
  let e ← Term.elabTerm f none
  for i in [a.getNat : b.getNat + 1] do
    kernelTime s!"{label.getString} {i}" (mkApp e (mkRawNatLit i))
open Kernel
def tag : Outcome SourcePt → Nat
  | .outOfFuel m => 1 + m.strands.length
  | .ended _ _ => 1000
  | .stopped _ _ => 2000
def ov (n : Nat) : Nat := tag (runFrom overlapCaseCode ({} : Env) n (Machine.start overlapCaseCode))
def fc (n : Nat) : Nat := tag (runFrom firstCaseCode ({} : Env) n (Machine.start firstCaseCode))
#ksteps "overlap" ov 1 30
#ksteps "first" fc 1 40
