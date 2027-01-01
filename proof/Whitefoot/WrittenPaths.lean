module

public import Whitefoot.ViewsAgree

/-!
# The paths a call's control writes

A call's results and what a host writes through its arguments are written
after the calling row, at the places of paths of the call's node
(`DestinationsRealized`). That these places lie under the caller's declared
row (`WrittenBackCoveredAt`) is judged on the paths, by EFF-2. It asks two
things of them: that each names, cut short, a place over the one it names
(`writtenPathsResolve`), a condition on chapter 9's view of the program; and
that the reference a loop-header summary stands for selects storage under the
summary's known prefix (`CoverTargetsStoredAt`), a condition on the machine.
-/

@[expose] public section


namespace Kernel

variable {T K C P : Type}

/-- The paths a call node's control writes after its row [OP-12, HOST-3]: those
the node writes itself, an update's target, and, where the callee is a host
function, the write entries of its row substituted at the call. No other
node's control writes one. -/
def controlWritten (prog : Prog T K) (b : BodyView T) (i : Nat) : List CodePath :=
  match b.node i with
  | .call site _ =>
    b.written i ++
      match prog.fn? site.callee with
      | some g =>
        if g.host then
          (((g.boundary.substRow site.args).map (·.access)).filter (·.write)).map (·.path)
        else []
      | none => []
  | _ => []

/-- Whether a step goes on in the storage of the place it steps from: it names
no measure and follows no referent or frozen handle. -/
def StepR.inStorage : StepR T → Bool
  | .measure _ | .deref | .content => false
  | _ => true

/-- Whether every step of a location, the ones a loop-header summary stands for
included, goes on in the storage of the location's root. -/
def Loc.storageOnly : Loc T → Bool
  | .path p => p.steps.all StepR.inStorage
  | .cover a _ suffix crossed => !crossed.measure && !crossed.content && (a.steps ++ suffix).all StepR.inStorage

/-- Whether a path a control writes, where it resolves, does so as such a path
must. It resolves step by step (`OverlapAt.stepwise`). At a root in the state
of an object, the state is one an atomic statement of the function opens
(`OverlapAt.opened`). And its location stays in storage (`Loc.storageOnly`): a
target names no measure [TYPE-2], and neither does the row of any host
function appendix B declares. A path with no resolution names no place. -/
def OverlapAt.writable [DecidableEq T] (o : OverlapAt T) (a : CodePath) : Bool :=
  match o.resolve a with
  | none => true
  | some l =>
    o.stepwise a &&
      (match a.root with
       | .state x => o.openedNames.contains x
       | _ => true) && l.storageOnly

/-- Owed by the reading of a program (#762), as `ViewsAgree` is: every path the
control of a node of a body writes is `OverlapAt.writable` there. -/
def writtenPathsResolve [DecidableEq T] (prog : Prog T K) (states : String → Nat → OverlapAt T) : Bool :=
  prog.all fun f => f.body.all fun b => (List.range b.nodes.length).all fun i =>
    (controlWritten prog b i).all (states f.name i).writable

/-- Whether the current target of the reference a loop-header summary stands
for selects storage a write under the summary's known prefix may reach
(`Loc.stored`). An exact path stands for no reference. -/
def Loc.targetStored [DecidableEq T] (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) : Loc T → Bool
  | .path _ => true
  | .cover a t suffix measured =>
    (((targets t).map Sel.places).getD []).all ((Loc.cover a t suffix measured).stored tc val st act)

/-- Owed by part L4's frame invariant (#814), as `CoverTargetsHeldAt` is: at
machine `m`, each loop-header summary that a running frame's control writes
through, where it stays in storage, has its current target in storage under its
known prefix (`Loc.targetStored`). `Loc.targetHeld` does not give this: it
admits a target at the number of a map's selected entries, which lies under
none of the entries the prefix selects. -/
def CoverTargetsStoredAt [DecidableEq T] [Code C P] [PointReading P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P)
    (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K)
    (b : BodyView T) (a : CodePath) (l : Loc T),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    a ∈ controlWritten prog b i → (r.states fn i).resolve a = some l → l.storageOnly = true →
    l.targetStored (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) = true

end Kernel
