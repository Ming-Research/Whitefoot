import Whitefoot.OwnProofs.RowSelection
import Whitefoot.OwnProofs.SharesKept
import Whitefoot.OwnProofs.StatementBindingsTyped
import Whitefoot.OwnProofs.StepSharesWaits

/-!
# The binding a statement's row begins it by, and its declared type (#2011)

The row that begins an atomic statement has one access that is not a read: it
writes the reference to the object's state into the statement's binding
(`RowShares.begin_write`). So the place a row wrote names the binding of
chapter 7's body, and the body declares it a reference to the type of each
creation that made the object (`ContentsFit.beginType`, `beginAtType`)
[SHARE-2, OWN-1].
-/

namespace Kernel
namespace AtomicBegins

open ExitFacts

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}

/-- The binding a row that begins an atomic statement writes is one chapter 7's body
declares a reference to the type of each creation that made the object. -/
theorem declared (reach : R.Reached m) (agreed : R.AgreedRun m) (run : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: callers) {o : ObjId} {hd : Atomic} {n : P}
    (res : R.result m st f = .ok store evs (.atomicBegin o hd n)) {p : Place}
    (written : ∃ a ∈ RowEvent.accesses evs, a.kind ≠ .read ∧ a.place = p) :
    ∃ fn j b x, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ p = Place.binding f.act x ∧
      (∃ w, (o, w) ∈ m.walks) ∧ (∃ t, CreatedAs R.code R.env R.prog R.nodeOf m o t) ∧
      ∀ t, CreatedAs R.code R.env R.prog R.nodeOf m o t → b.decl? x = some (t, .ref) := by
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of reach run res
  obtain ⟨x, h, gd, last, _⟩ := Hold.begin_ctl at'.control
  have ordinary := SharesKept.ordinary_of reach at' fun callee i eq => by rw [last] at eq; cases eq
  have only : node.evs = [.atomicBegin x h gd] := StepShares.single_of at'.formed last rfl
  let d : RowDone C P Ty := SharesKept.contextOf reach agreed run stack res at' ordinary
  have only' : d.node.evs = [.atomicBegin x h gd] := only
  obtain ⟨ac, mem, nonread, place⟩ := written
  obtain ⟨y, rfl⟩ := SelectionKept.access_of d.toRowRun (show ac ∈ RowEvent.accesses d.toRowRun.events from mem)
  have written := (RowShares.begin_write d.toRowContext only' y nonread).1
  have capture : beginCapture R.code m st = some (f, store, o) := by
    have ran : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs (.atomicBegin o hd n) := res
    unfold beginCapture
    rw [run.2.2.2.1, run.2.2.2.2.1, stack]
    simp only [ran]
  obtain ⟨walks, typed⟩ := reach.known.contents.beginType run.2.1 st (List.mem_of_find?_eq_some run.2.2.1) f store o capture
  obtain ⟨⟨o', walk⟩, mem, named⟩ := List.any_eq_true.mp walks
  have same : o' = o := by simpa using named
  obtain ⟨t, created, _⟩ := WalkOrder.objects reach.1 reach.2.2.1 o walk (same ▸ mem)
  have stmt : statementAt R.prog R.nodeOf f = some (b, x, h) := by
    simp [statementAt, at'.point, at'.body, at'.atNode, only]
  refine ⟨fn, j, b, x, at'.point, at'.body, place.symm.trans written, ⟨walk, same ▸ mem⟩, ⟨t, created⟩, fun t' created' => ?_⟩
  have check := typed t' created'
  unfold beginAtType at check
  rw [stmt] at check
  simp only [Bool.and_eq_true, beq_iff_eq] at check
  exact check.1.2

end AtomicBegins
end Kernel
