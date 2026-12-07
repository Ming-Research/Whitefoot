import Fixtures.Examples

/-!
A copy of section 4's script of `Scripts.lean` whose `#guard` names the end
code of the other schedule. The check of this file must fail: it shows that a
wrong outcome of a script fails the check.
-/

namespace Probe.Fault

open Kernel

def after (c : Script) (env : Env) (sched : List StrandId) : Option (Machine Pt) :=
  sched.foldlM (fun m s => stepBy c env m s) (Machine.start c)

def endCode (m : Machine Pt) : Option Int :=
  match m.ended with
  | some (.owned (.agg _ _ (.full (.int _ _ c) .nil))) => some c
  | _ => none

def silentBind : Script := ⟨[
  [ fun _ => .write (Place.binding ([1], 0) "p") (.owned (u8 1)) (.finish (.goto (0, 1))),
    fun _ => .finish (.start (1, 0) [] (0, 2)),
    fun _ => .finish (.start (2, 0) [("p", .owned (u8 7))] (0, 3)),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret (some (status 0))) ],
  [ fun _ => .read (Place.binding ([1], 0) "p") fun x =>
      match x with
      | .owned (.int _ _ n) => .finish (.endExecution (status n))
      | _ => .outside "not a u8" ],
  [ fun _ => .finish (.ret none) ]
]⟩

def contextEnds : Env := { inputs := { hostOrder := [[0]], firstEnd := [[0]] } }

-- The machine gives 7 here.
#guard (after silentBind contextEnds [[], [], [], [0]]).any fun m => endCode m == some 1

end Probe.Fault
