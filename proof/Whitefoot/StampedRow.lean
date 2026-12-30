import Whitefoot.Interpreter
import Whitefoot.RowPrefix

/-! # Events passed from a completed row to its control -/

namespace Kernel

variable {P : Type}

theorem WindowStamp.kinds_none (waiting : List Root) (evs : List RowEvent) :
    (WindowStamp.mk none waiting).kinds evs = evs.map RowEvent.toEvKind := by
  have same : (WindowStamp.mk none waiting).kind = RowEvent.toEvKind := by
    funext e
    cases e with
    | refBind => rfl
    | access a v =>
      obtain ⟨kind, place, claim, update, deferred⟩ := a
      cases kind <;> rfl
  simp [WindowStamp.kinds, same]

/-- The control receives the row's physical claims and its attributed events.
For a row without a boundary this reduces to the ordinary row machine. -/
def Machine.afterStampedRow (m : Machine P) (s : StrandId) (store : Store)
    (evs : List RowEvent) (w : WindowStamp) : Machine P :=
  match w.boundary with
  | none => m.afterRow s store evs
  | some _ => (({ m with store } : Machine P).emit s (w.kinds evs)).noteClaims (RowEvent.accesses evs)

theorem Machine.afterStampedRow_eq (m : Machine P) (s : StrandId) (store : Store)
    (evs : List RowEvent) (w : WindowStamp) :
    m.afterStampedRow s store evs w =
      (({ m with store } : Machine P).emit s (w.kinds evs)).noteClaims (RowEvent.accesses evs) := by
  obtain ⟨boundary, waiting⟩ := w
  cases boundary with
  | some => rfl
  | none => rw [WindowStamp.kinds_none]; rfl

end Kernel
