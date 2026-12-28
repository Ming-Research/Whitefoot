import Whitefoot.OwnProofs.MemberJoins
import Whitefoot.RowPrefix

/-!
# The operations before a row's final control

The two machines record the same events and count the same claims.
Only the frames and the numbering of turns differ.
-/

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
      · exact ih _
      · exact ih m
    · exact ih m

theorem project_afterRow (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    (projected m).afterRow s store evs = projected (m.afterRow s store evs) := by
  unfold Machine.afterRow
  rw [show { projected m with store } = projected { m with store } from rfl,
    project_emit, project_claims]

theorem row_control {Q D : Type} [Code D Q] {code : D} {env : Env} {m : Machine Q}
    {st : Strand Q} {f : Frame Q} {rest : List (Frame Q)} {store evs ctl}
    (frames : st.frames = f :: rest)
    (ran : execRow st.reach (Code.rowAt code f.point f.act) m.store [] = .ok store evs ctl) :
    rowStep code env m st =
      applyControl env (m.afterRow st.id store evs) st f rest ctl (RowEvent.accesses evs)
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
  simp only [rowStep, frames, ran, Machine.afterRow]

local notation "mapped" => strand Point.own (stack n) clock.number

/-- Use the original row even when the projected frame speaks for a
member. The store, events and access list are identical at the control. -/
theorem projected_control {C : Type} [Code C P] {code : C} (env : Env) {m : Machine P}
    {st : Strand P} {f : Frame P} {rest : List (Frame P)} {store evs ctl}
    (frames : st.frames = f :: rest) (top : speaks n f rest)
    (ran : execRow st.reach (Code.rowAt code f.point f.act) m.store [] = .ok store evs ctl) :
    ∃ g gs, (mapped st).frames = g :: gs ∧ original g = f ∧ g.act = f.readAct ∧
      rowStep (Program.mk code) (environment clock env) (projected m) (mapped st) =
        applyControl (environment clock env) (projected (m.afterRow st.id store evs)) (mapped st)
          g gs (control (saved n f rest) ctl) (RowEvent.accesses evs)
          (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
  obtain ⟨g, gs, shape, orig, act, _, codeEq⟩ := speaking_head code top
  have stackEq : (mapped st).frames = g :: gs := (congrArg (stack n) frames).trans shape
  refine ⟨g, gs, stackEq, orig, act, ?_⟩
  have res : execRow (mapped st).reach (Code.rowAt (Program.mk code) g.point g.act)
      (projected m).store [] = .ok store evs (control (saved n f rest) ctl) := by
    rw [codeEq, exec, strand_reach, show (projected m).store = m.store from rfl, ran]
    rfl
  rw [row_control stackEq res, project_afterRow]
  rfl

end Kernel.InOrder
