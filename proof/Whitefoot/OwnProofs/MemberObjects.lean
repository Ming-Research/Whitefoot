import Whitefoot.OwnProofs.MemberActions

/-!
# Object operations during an in-order group

A callee can change handles, including those held until the end of an
atomic statement. Projection keeps the object list and the order of the
pending releases produced by these operations.
-/

namespace Kernel.InOrder

variable {P Ty : Type} [PointReading P] (clock : Numbering) (n : NodeMap P Ty)

local notation "projected" => project clock n

theorem project_create (m : Machine P) (s : StrandId) (holding : List ObjId) (o : ObjId)
    (kind : ObjKind) (walk : Owned → List ObjId) (value : Owned) (dest : Place) :
    create (projected m) s holding o kind walk value dest =
      (create m s holding o kind walk value dest).map (projected) := by
  let root : Place := ⟨kind.root o, []⟩
  let u : Machine P := { m with
    store := m.store.setRoot root.root (some (.owned value))
    objects := m.objects ++ [(o, { kind, handles := 1 })]
    walks := m.walks ++ [(o, walk)] }
  let es := [EvKind.create o, .access { kind := .write, place := root }]
  change lifecycleWrite ((projected u).emit s es) s holding dest (.owned (.handle o)) =
    (lifecycleWrite (u.emit s es) s holding dest (.owned (.handle o))).map (projected)
  rw [project_emit, project_write]

theorem project_share (m : Machine P) (s : StrandId) (holding : List ObjId) (o : ObjId) (dest : Place) :
    share (projected m) s holding o dest = (share m s holding o dest).map (projected) := by
  have set : ∀ ob, (projected m).setObj o ob = projected (m.setObj o ob) := fun _ => rfl
  simp only [share, show (projected m).obj? o = m.obj? o from rfl, set, project_emit, project_write]
  cases m.obj? o with
  | none => rfl
  | some ob =>
    dsimp only
    split <;> rfl

theorem project_close (m : Machine P) (s : StrandId) (holding : List ObjId) (handle dest : Place) :
    close (projected m) s holding handle dest =
      (close m s holding handle dest).map (withPending clock n) := by
  have storeEq (store : Store) : { projected m with store } = projected { m with store } := rfl
  simp only [close, show (projected m).store = m.store from rfl, storeEq, project_emit, project_endHandle]
  split <;> rfl

theorem project_begin (m : Machine P) (s : StrandId) (o : ObjId) :
    beginStatement (projected m) s o = (beginStatement m s o).map (projected) := by
  have set : ∀ ob, (projected m).setObj o ob = projected (m.setObj o ob) := fun _ => rfl
  simp only [beginStatement, show (projected m).obj? o = m.obj? o from rfl, set, project_emit]
  cases m.obj? o with
  | none => rfl
  | some ob =>
    dsimp only
    split <;> rfl

theorem project_begins (m : Machine P) (s : StrandId) (os : List ObjId) :
    beginStatements (projected m) s os = (beginStatements m s os).map (projected) := by
  induction os generalizing m with
  | nil => rfl
  | cons o os ih =>
    rw [beginStatements, beginStatements, project_begin]
    cases beginStatement m s o with
    | error => rfl
    | ok u => exact ih u

theorem project_complete (m : Machine P) (s : StrandId) (os : List ObjId) :
    completeStatement (projected m) s os =
      (completeStatement m s os).map (withPending clock n) := by
  induction os generalizing m with
  | nil => rfl
  | cons o os ih =>
    rw [completeStatement, completeStatement, project_emit, project_endHandle]
    cases endHandle (m.emit s [.atomicEnd o]) s o none with
    | error => rfl
    | ok pair =>
      rcases pair with ⟨u, ps⟩
      simp only [Except.map, withPending, ih]
      cases completeStatement u s os with
      | error => rfl
      | ok pair => cases pair; rfl

end Kernel.InOrder
