import Lean
import Whitefoot.FirstCaseProof.WalkTest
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
def top : Bool := walkTop firstCaseCode ({} : Env).unordered firstCaseNode firstCasePhase firstCaseEndsWell
  firstCaseFrontier firstCaseSplit [] 0 (Machine.start firstCaseCode)
def realizedOnly (k : Nat) : Bool :=
  walkSlice firstCaseCode ({} : Env).unordered firstCaseRealized (fun _ _ => ()) (fun _ _ => true) 22 ()
    (Machine.start firstCaseCode) firstCaseFrontier (k * 16) 16
def checkedOnly (k : Nat) : Bool :=
  walkSlice firstCaseCode ({} : Env).unordered (checked firstCaseCode) (fun _ _ => ()) (fun _ _ => true) 22 ()
    (Machine.start firstCaseCode) firstCaseFrontier (k * 16) 16
def endsOnly (k : Nat) : Bool :=
  walkSlice firstCaseCode ({} : Env).unordered (fun _ => true) firstCasePhase firstCaseEndsWell 22 0
    (Machine.start firstCaseCode) firstCaseFrontier (k * 16) 16
#ktime "top" top
#ktime "checked only" checkedOnly 1
#ktime "ends only" endsOnly 1
#ktime "realized only" realizedOnly 1
#ksteps "slice" firstCaseSlice 0 3
