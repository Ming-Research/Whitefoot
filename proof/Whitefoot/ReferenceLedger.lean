module

public import Whitefoot.SourceSites
public import Whitefoot.OwnProofs.Common

/-!
# What the reference variables of an execution were last bound to (REF-1)

A machine's store holds the places a reference refers to, and not how it came
to: which statement bound the variable, and what the offsets that statement
evaluated were then. This file follows an execution and keeps both, for each
variable of each activation (`Ledger`): the target the variable has in the
words of `ReferenceFlow.lean`, and the number of each offset at its formation.
It also keeps what a variable referred to as control last arrived at the header
of a loop that rebinds it, whose iterations have one description of it. A
description leaves steps out, and the header that gave it may be reached again
while a variable still has a target below it, so the ledger keeps the whole path
of each variable beside its target, with the numbers of all its offsets.

The first frame of a member finds each variable as the frame that launched it
does. Nothing else hands a reference from one activation to another under its
name: a callee's parameter is what it is given.

No step of the machine reads a ledger. `Followed` says which ledgers an
execution to a machine leaves; `ledgerAt` is one of them.
-/

@[expose] public section


namespace Kernel

/-- What a reference variable was last bound to: its target, and the number each
offset of the target's place had at the formation that evaluated it, none for
one that was no `u64` then. `whole` is the path the variable names from its root
down, no header's description of it, each offset the literal of its number. -/
structure LastBound where
  target : BoundTarget
  values : List (Option Nat) := []
  whole : Option TargetPlace := none

/-- The number the variable keeps of what `root` held where the statement at
`formed` formed a reference. -/
def LastBound.offset (e : LastBound) (root : String) (formed : SPos) : Option Nat :=
  e.target.place.bind fun q =>
    (q.offsets.findIdx? fun
      | .captured root' formed' _ => root' == root && formed' == formed
      | _ => false).bind fun i => e.values[i]?.join

/-- For each activation, what its reference variables were last bound to since
it began, and what each referred to at the last arrival at a loop's header, by
the name of that target (`targetName`). -/
structure Ledger where
  refs : ActId → String → Option LastBound := fun _ _ => none
  headers : ActId → String → Option LastBound := fun _ _ => none
  /-- State roots at the most recent successful entry, before any rebindings. -/
  opened : ActId → List (String × Place) := fun _ => []

instance : Nonempty Ledger := ⟨{}⟩

/-- What a variable refers to in an activation: what it was last bound to, or
what it has on entry. -/
def Ledger.now (L : Ledger) (c : FnReads) (act : ActId) (r : String) : LastBound :=
  (L.refs act r).getD { target := c.atEntry r, whole := (c.atEntry r).place }

/-- The place of the binding `r` that a frame of a member names. -/
def memberBinding (g : Frame SourcePt) (r : String) : Place :=
  match g.point.caller with
  | some (.call act) => Place.binding act r
  | some (.member w) => Place.binding (w.home g.act r) r
  | _ => Place.binding g.act r

/-- The number a binding that a frame names holds in a store, a `u64`. -/
def countIn (st : Store) (f : Frame SourcePt) (r : String) : Option Nat :=
  match st.get? (memberBinding f r) with
  | some (.owned (.int 64 false n)) => some n.toNat
  | _ => none

/-- A place with the number of each offset for the offset, where a frame's
statement evaluates those not yet numbers. -/
def TargetPlace.counted (q : TargetPlace) (st : Store) (f : Frame SourcePt) : Option TargetPlace :=
  let number : SiteOffset → Option Nat := fun
    | .lit n => some n
    | .value root _ => countIn st f root
    | _ => none
  (q.offsets.mapM number).map fun ns => { q with offsets := ns.map SiteOffset.lit }

namespace RefFlow

variable (w : RefFlow)

/-- What a variable refers to once control goes on from a node: what it did, in
the words of the header passed, if one is. -/
def leaves (n : FlowNode) (now : String → LastBound) (r : String) : LastBound :=
  let x := (w.reads.stepAt w.names n).passed r (w.at_ n r) (now r).target
  { target := x, values := (now r).values.take ((x.place.map (·.offsets.length)).getD 0), whole := (now r).whole }

/-- What a variable refers to after the row of a frame at a node, in a store
where the statement there begins. -/
def binds (n : FlowNode) (st : Store) (f : Frame SourcePt) (now : String → LastBound) (r : String) : LastBound :=
  let i := w.reads.stepAt w.names n
  match i.forms.lookup r with
  | some t =>
    let base := (t.base?.bind (through? w.reads.f n.1)).map (w.leaves n now)
    let place := base.bind (·.target.place)
    let kept := (base.map (·.values)).getD []
    let written := ((w.reads.selection n.1 r t place).map (·.offsets.drop kept.length)).getD []
    { target := w.reads.formed n.1 r t place
      values := kept ++ written.map fun
        | .lit n => some n
        | .value root _ => countIn st f root
        | _ => none
      whole := (w.reads.selection n.1 r t (base.bind (·.whole))).bind (·.toTargetPlace.counted st f) }
  | none => w.leaves n now r

/-- The variable whose target at the header that a node passes has a name. -/
def arrives (n : FlowNode) (now : String → LastBound) (key : String) : Option LastBound :=
  (w.reads.stepAt w.names n).header.bind fun (loop, rs) =>
    (rs.find? fun r => targetName loop r == key).bind fun r =>
      if (now r).target.loop = some loop then none else some (now r)

end RefFlow

/-- The frame whose row a step executes, if it executes one. -/
def rowFrame? {P : Type} (m : Machine P) : StepSource → Option (Frame P)
  | .strand s => (m.strand? s).bind fun st =>
    match st.pending, st.mode with
    | [], .run => st.frames.head?
    | _, _ => none
  | _ => none

/-- What a function's references may refer to, for the frames that run it. -/
def flowOf (prm : RowParams) (src : Source) (pt : SourcePt) : Option RefFlow :=
  (src.fn? pt.fn).map fun f => .of (.of prm src f)

/-- The node a frame stands at. -/
def RefFlow.nodeAt (w : RefFlow) (pt : SourcePt) : FlowNode := w.reads.node pt.pos pt.phase

/-- A ledger once the row of a frame has gone on from where it stands, before
that row binds a variable. -/
def Ledger.leave (L : Ledger) (w : RefFlow) (f : Frame SourcePt) : Ledger :=
  let n := w.nodeAt f.point
  let now := L.now w.reads f.act
  { L with
    refs := fun act r => if act = f.act then some (w.leaves n now r) else L.refs act r
    headers := fun act key => if act = f.act then (w.arrives n now key).or (L.headers act key) else L.headers act key }

/-- Whether an activation is the first of one of the members `ms`. -/
def firstAmong (ms : List (StrandId × MemberKey)) (act : ActId) : Bool := act.2 == 0 && ms.any (·.1 == act.1)

/-- Only the successful guard step enters the block. Read all its bindings
together from the entered store, as in arrivalStep. A new entry replaces the
previous one even when a binding fails to select a whole object. -/
def Ledger.entered (L : Ledger) (flow : SourcePt → Option RefFlow)
    (m : Machine SourcePt) (s : StepSource) (n : Machine SourcePt) (act : ActId) : List (String × Place) :=
  let old := L.opened act
  match s with
  | .strand id =>
    match m.strand? id, n.strand? id with
    | some before, some after =>
      match before.mode, after.mode, before.frames with
      | .atomic _ _ _ _, .run, f :: _ =>
        if act != f.readAct then old else
        let pairs := ((flow f.point).bind fun w => stmtAt w.reads.f.body f.point.pos).toList.flatMap fun t =>
          (atomicBindings t.stmt f.point.pos).map fun (_, b) => (referentName b, b)
        openedAfter n.store act pairs []
      | _, _, _ => old
    | _, _ => old
  | _ => old

/-- The frame that executes a launch can belong to an in-order member
on its parent's strand. Transfer its references before binding the row. -/
def Ledger.stepFrame (flow : SourcePt → Option RefFlow) (m : Machine SourcePt) (f : Frame SourcePt)
    (n : Machine SourcePt) (L : Ledger) : Ledger :=
  match flow f.point with
  | none =>
    { opened := fun act => if act ∈ m.store.acts then L.opened act else []
      refs := fun act r => if act ∈ m.store.acts then L.refs act r else none
      headers := fun act key => if act ∈ m.store.acts then L.headers act key else none }
  | some w =>
    let left := L.leave w f
    { opened := fun act =>
        if act ∈ m.store.acts then L.opened act
        else if firstAmong (n.members.drop m.members.length) act then L.opened f.act
        else []
      refs := fun act r =>
        if act ∈ m.store.acts then
          if act = f.act then some (w.binds (w.nodeAt f.point) m.store f (L.now w.reads f.act) r) else L.refs act r
        else if firstAmong (n.members.drop m.members.length) act then left.refs f.act r
        else none
      headers := fun act key =>
        if act ∈ m.store.acts then left.headers act key
        else if firstAmong (n.members.drop m.members.length) act then left.headers f.act key
        else none }

/-- A ledger after a step of `m` that gives `n`, whose members after those of
`m` are the ones the step began, where `flow` gives what the references of a
point's function may refer to. -/
def Ledger.stepIn (flow : SourcePt → Option RefFlow) (m : Machine SourcePt) (s : StepSource) (n : Machine SourcePt)
    (L : Ledger) : Ledger :=
  match rowFrame? m s with
  | none => { L with opened := L.entered flow m s n }
  | some f => L.stepFrame flow m f n

theorem Ledger.stepFrame_eq {flow : SourcePt → Option RefFlow} {m n : Machine SourcePt}
    {s : StepSource} {f : Frame SourcePt} {L : Ledger} (frame : rowFrame? m s = some f) :
    L.stepFrame flow m f n = L.stepIn flow m s n := by
  unfold Ledger.stepIn
  rw [frame]

theorem Ledger.inherited {flow : SourcePt → Option RefFlow} {m n : Machine SourcePt}
    {f : Frame SourcePt} {L : Ledger} {w : RefFlow} {act : ActId}
    (read : flow f.point = some w) (fresh : act ∉ m.store.acts)
    (child : firstAmong (n.members.drop m.members.length) act = true) :
    (∀ r, (L.stepFrame flow m f n).refs act r = (L.leave w f).refs f.act r) ∧
    (∀ key, (L.stepFrame flow m f n).headers act key = (L.leave w f).headers f.act key) := by
  constructor <;> intro name <;> simp only [Ledger.stepFrame, read, ite_eq_right fresh, child, ↓reduceIte]

/-- The initial record of a member, using the frame in MemberStarts. -/
def Ledger.handoff (prm : RowParams) (src : Source) (m : Machine SourcePt) (f : Frame SourcePt)
    (n : Machine SourcePt) (L : Ledger) : Ledger := L.stepFrame (flowOf prm src) m f n

/-- A ledger after a step of a source's code. -/
def Ledger.step (prm : RowParams) (src : Source) (m : Machine SourcePt) (s : StepSource) (n : Machine SourcePt)
    (L : Ledger) : Ledger := L.stepIn (flowOf prm src) m s n

/-- The ledgers that the executions to a machine leave. The entry's references
are what it has on entry, whatever it receives. -/
inductive Followed (c : Started SiteCode) (env : Env) : Machine SourcePt → Ledger → Prop
  | start : Followed c env (Machine.start c) {}
  | step {m n : Machine SourcePt} {L : Ledger} {s : StepSource} :
      Followed c env m L → stepAt c env m s = some n →
      Followed c env n (L.step c.code.base.params c.code.base.source m s n)

theorem followed_of_reaches {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    (reach : Reaches c env (Machine.start c) m) : ∃ L, Followed c env m L := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c) (fun m => ∃ L, Followed c env m L)
    ⟨_, .start⟩ ?_ reach
  rintro m n s _ ⟨L, h⟩ step
  exact ⟨_, .step h step⟩

/-- A ledger of a machine: one an execution to it leaves. -/
noncomputable def ledgerAt (c : Started SiteCode) (env : Env) (m : Machine SourcePt) : Ledger :=
  Classical.epsilon (Followed c env m)

theorem ledgerAt_followed {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    (reach : Reaches c env (Machine.start c) m) : Followed c env m (ledgerAt c env m) :=
  Classical.epsilon_spec (followed_of_reaches reach)

/-- A ledger as the members of a site that a frame launches find it. -/
def Ledger.atLaunch (L : Ledger) (prm : RowParams) (src : Source) (f : Frame SourcePt) : Ledger :=
  match flowOf prm src f.point with
  | some w => L.leave w f
  | none => L

end Kernel
