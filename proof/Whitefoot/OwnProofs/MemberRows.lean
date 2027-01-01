module

public import Whitefoot.OwnProofs.MemberFrames
public import Whitefoot.Unrecorded
public import Whitefoot.OwnProofs.Runs

/-!
# Reading a member as a row of the activation that launched it

The ownership induction sees one frame per activation of a function. A
member runs in the starter's frame, using its own machine activation to
look up its row. The row executes the same operations and keeps the same
record even at a cut inside an event. Only the final control changes.
-/

@[expose] public section


namespace Kernel.InOrder

variable {C P Q Ty : Type}

/-- The points used by the induction. A member saves its activation and
the frames below it down to and including the starter at its continuation.
A return waits at the input state of the next statement. The other two
points are internal to the reading of a launch or a return. The first turn
of a launch keeps its point, which with the machine there gives back the
machine it started from. A later turn keeps that machine and the values its
frame had there. -/
inductive Point (P : Type) where
  | own (pt : P)
  | member (pt : P) (act : ActId) (below : List (Frame P))
  | returning (pt : P) (act : ActId) (below : List (Frame P))
  | launching (launch entry : P)
  | moving (pt : P) (start : Machine P) (value : Valuation)

/-- At a return there is no row of the source. The following statement
supplies the state of the waiting frame. -/
def nodes (n : NodeMap P Ty) : NodeMap (Point P) Ty where
  node
    | .own p | .member p _ _ | .launching _ p | .moving p _ _ => n p
    | .returning p _ _ => n.memberEnd p
  supplied
    | .own p | .member p _ _ => n.supplied p
    | .returning .. | .launching .. | .moving .. => none
  caller := n.caller
  object := n.object

/-- The ordinary controls retain their continuations. A launch goes to
the first member before its bindings are installed. A member's call leaves
the starter waiting at the member's empty return. -/
def control (pt : P) (atMember : Option (ActId × List (Frame P))) : Control P → Control (Point P)
  | .goto p => .goto (.own p)
  | .call entry args dests resume =>
    .call (.own entry) args dests (match atMember with
      | none => .own resume
      | some (a, fs) => .returning resume a fs)
  | .ret rs => .ret rs
  | .tail entry args rel => .tail (.own entry) args rel
  | .start entry args dest next walk => .start (.own entry) args dest (.own next) walk
  | .join p => .join (.own p)
  | .joinOne dest p => .joinOne dest (.own p)
  | .overlap [] cells p => .overlap [] cells (.own p)
  | .overlap ((entry, _) :: _) _ _ => .goto (.launching pt entry)
  | .create kind walk val dest p => .create kind walk val dest (.own p)
  | .share o dest p => .share o dest (.own p)
  | .close handle dest p => .close handle dest (.own p)
  | .scopeExit ends rel p => .scopeExit ends rel (.own p)
  | .atomicBegin o header p => .atomicBegin o header (.own p)
  | .atomicEnd p => .atomicEnd (.own p)
  | .host name args waits dest writes p => .host name args waits dest writes (.own p)
  | .input dest p => .input dest (.own p)
  | .endExecution name args status dest => .endExecution name args status dest

/-- Change a row's control, leaving its operations intact. -/
def row (k : Control P → Control Q) : Row P → Row Q
  | .read p next => .read p fun h => row k (next h)
  | .consume p next mark => .consume p (fun h => row k (next h)) mark
  | .write p v next => .write p v (row k next)
  | .claim p update next => .claim p update fun h => row k (next h)
  | .outside why => .outside why
  | .finish ctl => .finish (k ctl)

def result (k : Control P → Control Q) : RowResult P → RowResult Q
  | .ok t es ctl => .ok t es (k ctl)
  | .stuck why => .stuck why

/-- Both defined execution and the reason for an undefined row survive
the change of control. In particular, no access or binding event is lost. -/
theorem exec (k : Control P → Control Q) (r : StrandReach) (start : Row P) (s : Store) (acc : List RowEvent) :
    execRow r (row k start) s acc = result k (execRow r start s acc) := by
  induction start generalizing s acc with
  | finish | outside => rfl
  | read p next ih | consume p next _ ih | write p _ next ih | claim p _ next ih =>
    simp only [row, execRow]
    repeat' split
    all_goals first | rfl | apply ih

/-- The store reached before an access does not depend on either the
continuation of the whole row or the dummy continuation at the cut. -/
def storeOf : RowResult P → Option Store
  | .ok t _ _ => some t
  | .stuck _ => none

theorem cut (k : Control P → Control Q) (r : StrandReach) (p : P) (q : Q)
    (n : Nat) (start : Row P) (s : Store) (acc : List RowEvent) :
    storeOf (execRow r (Row.beforeAccess q n (row k start)) s acc) =
      storeOf (execRow r (Row.beforeAccess p n start) s acc) := by
  induction n generalizing start s acc with
  | zero => rfl
  | succ n ih =>
    cases start with
    | finish | outside => rfl
    | _ =>
      simp only [row, Row.beforeAccess, execRow]
      repeat' split
      all_goals first | rfl | apply ih

/-- The machine still runs the code at the original point and activation.
The projected point records enough to recover both for a member. -/
structure Program (C : Type) where
  code : C

variable [Code C P]

instance : Code (Program C) (Point P) where
  entry c := .own (Code.entry c.code)
  consts c := Code.consts c.code
  consts_static c := Code.consts_static c.code
  consts_names c := Code.consts_names c.code
  entryStart c := Code.entryStart c.code
  entryStart_formed c := Code.entryStart_formed c.code
  rowAt c pt a :=
    match pt with
    | .own p => row (control p none) (Code.rowAt c.code p a)
    | .member p x fs => row (control p (some (x, fs))) (Code.rowAt c.code p x)
    | .returning .. | .launching .. | .moving .. => .outside SeqRun.whyIdle

/-- The points of the run name no supplied window operation. -/
instance : RecordFree (Program C) (Point P) := ⟨fun _ _ _ => rfl⟩

/-- Store agreement at each access, including the reads and consumptions
that precede the call of a member. -/
theorem before (c : C) (m : Machine P) (n : Machine (Point P)) (st : Strand P) (t : Strand (Point P))
    (f : Frame P) (g : Frame (Point P)) (store : n.store = m.store) (reach : t.reach = st.reach)
    (k : Control P → Control (Point P))
    (same : Code.rowAt (Program.mk c) g.point g.act = row k (Code.rowAt c f.point f.act)) :
    rowStoreBefore (Program.mk c) n t g = rowStoreBefore c m st f := by
  funext i
  unfold rowStoreBefore
  rw [store, reach, same]
  split
  · rfl
  · exact cut k st.reach f.point g.point i (Code.rowAt c f.point f.act) m.store []

end Kernel.InOrder
