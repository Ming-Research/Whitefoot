module

public import Whitefoot.BindingJudgment
public import Whitefoot.ObligationProblem.Derives
public import Whitefoot.ReadProgram.StateInputs

/-!
# The bindings of a program (FN-2, FN-3, FN-4, REL-6)

Each binding that `bindingsWritten` lists is read as REL-6 judges it: the
formal's entry and contract and the actual's declaration, all in the setting
of the program, which names the formals and the bound functions beside the
functions that are called (`builtOf`).
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (DeclRef Inst Site DeclView TyW)
open ReadRecords (child? nodeSpan)

/-- A formal is no function whose definition the build supplies, though the
source has no body of it: each actual owes its type invariants [REL-3]. -/
def owing {σ : StateSetting} (d : DeclaredFn σ) : DeclaredFn σ := { d with ctx := { d.ctx with supplied := false } }

/-- A binding as REL-6 judges it, in the setting of the program. -/
def BoundAt.actual (b : Built) (o : Outer) (σ : StateSetting) (toTy : MT → Option σ.Ty) (site : String)
    (x : BoundAt) : Option (BoundActual σ) := do
  let (f, a) ← x.pair
  let whole (name : String) : Option Callable :=
    (b.callable? name).filter fun c => (c.unread ++ c.unreadContract).isEmpty
  let c ← whole f.name
  let sig ← signatureOf b o σ toTy c
  let given := owing (← declaredOf b o σ toTy c)
  let (actual, declared) ← match a with
    | .formal y => (whole y.name).bind fun c => (declaredOf b o σ toTy c).map fun d => (c.name, owing d)
    | .declared i => (whole (b.parts.name i)).bind fun c => (declaredOf b o σ toTy c).map (c.name, ·)
    | .supplied n a => (suppliedAt b.parts n a).bind fun (a, s) => (suppliedOf σ toTy a s).map (a.id, ·)
  return { site, formal := { sig with ctx := given.ctx }, given, actual, declared }

/-- A place of a record as a rejection names it. -/
def siteName (s : Site) : String := "/".intercalate (s.file.1 ++ [s.file.2]) ++ ":" ++ toString s.start

/-- The bindings of a program, each at its place, in the program's setting. -/
def bindingsOf (b : Built) (o : Outer) (prm : RowParams) :
    List (String × Option (BoundActual (chapterInput b o prm).chapterSetting)) :=
  (bindingsWritten b).map fun x =>
    (siteName x.site, x.actual b o (chapterInput b o prm).chapterSetting
      (some : MT → Option (chapterInput b o prm).chapterSetting.Ty) (siteName x.site))

end Kernel.ReadProgram
