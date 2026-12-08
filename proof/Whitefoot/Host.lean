import Whitefoot.Interpreter
import Whitefoot.Boundary

/-!
# The host call layer (HOST-2, HOST-3, appendix B)

The model has one host call layer: a host function is called through its
boundary like any function; its outcome and what it writes through its
arguments are inputs of the execution (`Inputs.hostOutcome`,
`Inputs.hostWrites`); and the host's own steps produce outcomes and
terminate the execution (`produceStep`, `terminateStep`). Which histories each host module of
appendix B permits is not modeled function by function: a statement whose
truth depends on the outcomes or histories the host produces takes the
permitted histories as a parameter (`HostPermits`), so it holds of every
host that meets the appendix, and a statement that holds for every input
takes none.
-/

namespace Kernel

/-- Whether a list of host execution events has HOST-2's shape, read in
order, given the calls already started (`called`), the outcomes already
produced (`produced`) and the resumes taken (`resumed`), each by origin and
call count, and whether the execution has ended (`over`): no event follows
an end; a call starts once; an outcome is produced once, for a started call,
since an outcome once produced does not change; and a context resumes once,
with a produced outcome. A call that does not wait is one event, which
starts it, produces its outcome and resumes it at once. -/
def wellFormedFrom (called produced resumed : List (StrandId × Nat)) (over : Bool) :
    List Event → Bool
  | [] => true
  | e :: rest =>
    !over &&
      (match e.kind with
       | .hostCall _ _ k =>
         !called.contains (e.origin, k) &&
           wellFormedFrom ((e.origin, k) :: called) produced resumed false rest
       | .hostProduce k _ _ =>
         called.contains (e.origin, k) && !produced.contains (e.origin, k) &&
           wellFormedFrom called ((e.origin, k) :: produced) resumed false rest
       | .hostResume k =>
         produced.contains (e.origin, k) && !resumed.contains (e.origin, k) &&
           wellFormedFrom called produced ((e.origin, k) :: resumed) false rest
       | .hostNow _ _ k _ _ _ =>
         !called.contains (e.origin, k) &&
           wellFormedFrom ((e.origin, k) :: called) produced resumed false rest
       | .ended => wellFormedFrom called produced resumed true rest
       | .hostTermination _ => wellFormedFrom called produced resumed true rest
       | _ => wellFormedFrom called produced resumed false rest)

/-- A history has HOST-2's shape (`wellFormedFrom`). -/
def WellFormedHistory (h : List Event) : Prop :=
  wellFormedFrom [] [] [] false h = true

-- spec PRE-2 e2aa98a1588aedbe
-- spec HOST-3 1600037b1a95cdca
/-- The histories of host execution events a host permits. Each function a
host module of appendix B declares is a host function [HOST-3] and a call of
one is a host call; what the appendix states of a host function is the
outcomes the host may produce for its calls and the histories the module
permits, and a host that meets the appendix gives no other history. A host
call's outcome and what it writes through its arguments are inputs of the
execution, constrained only by its contract [REL-1] and by these histories,
and it promises no type invariant [REL-3]. The model states no host module's
permitted histories: a statement whose truth depends on the outcomes or
histories the host produces holds for every `HostPermits`, the trusted base
giving the one a real host meets. -/
abbrev HostPermits := List Event → Prop

/-- The inputs of executions of code give histories a host permits: every
machine an execution reaches has a permitted history so far. -/
def InputsPermitted {C P : Type} [Code C P] (permits : HostPermits) (c : C) (env : Env) : Prop :=
  ∀ m : Machine P, Reaches c env (Machine.start c) m → permits (history m.trace)

-- spec HOST-3 66b5f4bb91d5c5b0
/-- The places a host call may write through its arguments: the places of
the write entries of its substituted row (`Boundary.substRow` in `Effects.lean`), each
path's machine places at the calling step (`places`, part L4's through
`OverlapAt.places`), several for a range. A host function reads and writes
only through its arguments, within its row [EFF-5], and the machine's host
step writes only the places its `Control.host` names (`produce`), which a
realization takes from here at each step (`DestinationsRealized`). -/
def hostWritePlaces (places : CodePath → List Place) (effects : List PathAccess) : List Place :=
  (effects.filter (·.write)).flatMap fun a => places a.path

end Kernel
