module

public import Whitefoot.OwnProofs.MemberJoins
public import Whitefoot.RowPrefix
public import Whitefoot.StampedRow
public import Whitefoot.Unrecorded

/-!
# The operations before a row's final control

The two machines record the same events and count the same claims.
Only the frames and the numbering of turns differ.
-/

@[expose] public section


namespace Kernel.InOrder

variable {P Ty : Type} [PointReading P] (clock : Numbering) (n : NodeMap P Ty)

local notation "projected" => project clock n

theorem project_claims (m : Machine P) (xs : List Access) :
    (projected m).noteClaims xs = projected (m.noteClaims xs) := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, List.foldl_cons]
    have obj : (projected m).obj? = m.obj? := rfl
    rw [obj]
    split
    · split
      · rw [← ih]
        rfl
      · exact ih m
    · exact ih m

theorem project_afterRow (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    (projected m).afterRow s store evs = projected (m.afterRow s store evs) := by
  unfold Machine.afterRow
  rw [show { projected m with store } = projected { m with store } from rfl,
    project_emit, project_claims]

/-- A row's control goes on from the row's events alone where it cannot end a
window operation, or where it is in no call of one and nothing is recorded. -/
theorem row_control {Q D : Type} [Code D Q] {code : D} {env : Env} {m : Machine Q}
    {st : Strand Q} {f : Frame Q} {rest : List (Frame Q)} {store evs ctl}
    (frames : st.frames = f :: rest) (plain : ctl.endsWindow = false ∨ RowUnapplied code m st f rest)
    (ran : execRow st.reach (Code.rowAt code f.point f.act) m.store [] = .ok store evs ctl) :
    rowStep code env m st =
      applyControl env (m.afterRow st.id store evs) st f rest ctl (RowEvent.accesses evs)
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
  rcases plain with plain | ⟨members, own, named⟩
  · simp only [rowStep, frames, ran, rowStamp_plain code m store st f rest plain,
      windowStrand_plain st rest _ plain, WindowStamp.kinds_none, Machine.afterRow]
  · exact rowStep_unapplied code env members own named frames ran

local notation "mapped" => strand Point.own (stack n) clock.number

/-- Use the original row even when the projected frame speaks for a
member. The store, events and access list are identical at the control. -/
theorem projected_control {C : Type} [Code C P] {code : C} (env : Env) {m : Machine P}
    {st : Strand P} {f : Frame P} {rest : List (Frame P)} {store evs ctl}
    (frames : st.frames = f :: rest) (plain : RowUnapplied code m st f rest) (top : speaks n f rest)
    (ran : execRow st.reach (Code.rowAt code f.point f.act) m.store [] = .ok store evs ctl) :
    ∃ g gs, (mapped st).frames = g :: gs ∧ original g = f ∧ g.act = f.readAct ∧
      rowStep (Program.mk code) (environment clock env) (projected m) (mapped st) =
        applyControl (environment clock env) (projected (m.afterRow st.id store evs)) (mapped st)
          g gs (control f.point (saved n f rest) ctl) (RowEvent.accesses evs)
          (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
  obtain ⟨g, gs, shape, orig, act, _, codeEq⟩ := speaking_head code top
  have stackEq : (mapped st).frames = g :: gs := (congrArg (stack n) frames).trans shape
  refine ⟨g, gs, stackEq, orig, act, ?_⟩
  have res : execRow (mapped st).reach (Code.rowAt (Program.mk code) g.point g.act)
      (projected m).store [] = .ok store evs (control f.point (saved n f rest) ctl) := by
    rw [codeEq, exec, strand_reach, show (projected m).store = m.store from rfl, ran]
    rfl
  rw [row_control stackEq (.inr ⟨plain.1, plain.2.1, appliesNoWindow_free _ _ _⟩) res, project_afterRow]
  rfl

/-- The obligation for a control that takes one turn in both executions.
The stack equation fixes the frame representing the original statement. -/
def SameControl (env : Env) (m : Machine P) (st : Strand P) (f : Frame P)
    (rest : List (Frame P)) (ctl : Control P) (accs : List Access) (eff : List Effect) : Prop :=
  ∀ g gs, stack n (f :: rest) = g :: gs →
    applyControl (environment clock env) (projected m) (mapped st) g gs
      (control f.point (saved n f rest) ctl) accs eff =
    projectStep clock n (applyControl env m st f rest ctl accs eff)

theorem same_goto (env : Env) (m : Machine P) (st : Strand P) (f : Frame P)
    (rest : List (Frame P)) (next : P) (accs : List Access) (eff : List Effect)
    (here : f.readAct = f.act) (there : ({ f with point := next } : Frame P).readAct = f.act) :
    SameControl clock n env m st f rest (.goto next) accs eff := by
  intro g gs shape
  have old : stack n (f :: rest) = own f :: stack n rest := own_push n _ _ here
  have new : stack n ({ f with point := next } :: rest) =
      own { f with point := next } :: stack n rest := own_push n { f with point := next } _ there
  obtain ⟨rfl, rfl⟩ := List.cons.inj (shape.symm.trans old)
  simp only [control, applyControl, projectStep, project_set, strand, new]
  rfl

open Numbering

variable {C : Type} [Code C P] {c : C} {env : Env} {extra : Extra} {m w : Machine P}
  {s : StrandId} {st : Strand P}

local notation "view" => project (ofExtra extra) n
local notation "readSt" => strand Point.own (stack n) (boundary extra) st

/-- A successful row with no extra turns projects to the scheduled
step once its control does. -/
theorem row_scheduled (timed : Timed c env extra m (.strand s) w)
    {f : Frame P} {rest : List (Frame P)} {store evs ctl}
    (runs : RunningFrame c env m s st f) (frames : st.frames = f :: rest) (plain : RowUnapplied c m st f rest)
    (active : st.completed = false) (ready : m.exhausted env = false)
    (top : speaks n f rest)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl)
    (one : extraSteps c m st = 0)
    (same : SameControl (ofExtra extra) n env (m.afterRow st.id store evs)
      { st with steps := st.steps + 1 } f rest ctl (RowEvent.accesses evs)
      (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared)) :
    stepAt (Program.mk c) (environment (ofExtra extra) env) (view m) (.strand s) = some (view w) := by
  obtain ⟨_, live, found, empty, md, _⟩ := runs
  have look : (view m).strand? s = some (readSt) := by
    unfold project
    rw [lookup, found]
    rfl
  have idEq : st.id = s := by simpa using List.find?_some found
  have zero := (timed.2 s rfl st found).trans one
  let t := { st with steps := st.steps + 1 }
  have tick : { readSt with steps := (readSt).steps + 1 } =
      strand Point.own (stack n) (ofExtra extra).number t := by
    simp only [t, strand, ofExtra, boundary, idEq, zero, Nat.add_zero]
  have modeEq : (readSt).mode = .run := by
    change mode Point.own st.mode = _
    rw [md]; rfl
  have step : stepBy c env m s = some w := timed.1
  rw [stepAt, project_scheduled (ofExtra extra) n, step]
  · rfl
  · rw [running_at live found active ready empty md,
      running_at (show (view m).ended = none from live) look
        (show (readSt).completed = false from active) ((exhausted_project _ _ _ _).trans ready)
        (show (readSt).pending = [] from empty) modeEq, tick]
    have fs : t.frames = f :: rest := frames
    have ok : execRow t.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl := ran
    obtain ⟨g, gs, stackEq, _, _, projectedRow⟩ := projected_control (ofExtra extra) n env fs plain top ok
    rw [projectedRow, row_control (st := t) fs (.inr plain) ok]
    exact same g gs ((congrArg (stack n) fs).symm.trans stackEq)

end Kernel.InOrder
