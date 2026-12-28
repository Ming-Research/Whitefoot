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
  rw [rowStep, frames]
  simp only [ran, Machine.afterRow]

end Kernel.InOrder
