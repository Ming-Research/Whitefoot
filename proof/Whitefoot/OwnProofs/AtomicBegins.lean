import Whitefoot.OwnProofs.SharesKept
import Whitefoot.OwnProofs.StatementBindingsTyped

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

/-- The row `start`, run from `initial` to the end given, writes or consumes at
the place `p` on its way. -/
def WritesTo {P : Type} (r : StrandReach) (start : Row P) (initial store : Store) (evs : List RowEvent)
    (ctl : Control P) (p : Place) : Prop :=
  ∃ row s acc a added next t, RowPrefix r start initial row s acc ∧ RowAdvance r row s a added next t ∧
    execRow r next t (acc ++ added) = .ok store evs ctl ∧ a.kind ≠ .read ∧ a.place = p

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}

/-- The binding a row that begins an atomic statement writes is one chapter 7's body
declares a reference to the type of each creation that made the object. -/
theorem declared (reach : R.Reached m) (agreed : R.AgreedRun m) (run : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: callers) {o : ObjId} {hd : Atomic} {n : P}
    (res : R.result m st f = .ok store evs (.atomicBegin o hd n)) {p : Place}
    (writes : WritesTo st.reach (Code.rowAt R.code f.point f.act) m.store store evs (.atomicBegin o hd n) p) :
    ∃ fn j b x, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ p = Place.binding f.act x ∧
      (∃ t, CreatedAs R.code R.env R.prog R.nodeOf m o t) ∧
      ∀ t, CreatedAs R.code R.env R.prog R.nodeOf m o t → b.decl? x = some (t, .ref) := by
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of reach run res
  have ordinary : node.transfers = false := by
    cases tr : node.transfers with
    | false => rfl
    | true =>
      obtain ⟨_, ⟨_, eq⟩, _⟩ := Suspended.transfer_row reach run res at'.point at'.body at'.atNode tr
      cases eq
  obtain ⟨x, h, gd, last, _⟩ := Hold.begin_ctl at'.control
  let d : RowDone C P Ty := SharesKept.contextOf reach agreed run stack res at' ordinary
  have only : node.evs = [.atomicBegin x h gd] :=
    d.toRowRun.atomic_only (show Ev.atomicBegin x h gd ∈ d.node.evs from Ev.mem_of_getLast? last)
  have only' : d.node.evs = [.atomicBegin x h gd] := only
  obtain ⟨row, s0, acc, ac, added, next, t0, pre, move, rest, kind, place⟩ := writes
  have written := (RowShares.begin_write d.toRowContext only'
    { row, before := s0, prior := acc, access := ac, added, next, after := t0, path := pre, advance := move, rest } kind).1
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
  refine ⟨fn, j, b, x, at'.point, at'.body, place.symm.trans written, ⟨t, created⟩, fun t' created' => ?_⟩
  have check := typed t' created'
  unfold beginAtType at check
  rw [stmt] at check
  simp only [Bool.and_eq_true, beq_iff_eq] at check
  exact check.1.2

end AtomicBegins
end Kernel
