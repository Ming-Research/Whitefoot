module

public import Whitefoot.ConcurrencyProof.EntryRoutes
public import Whitefoot.OwnProofs.CallerWrites
public import Whitefoot.OwnProofs.MemberConclusions

/-! # An entry's borrows while members run in order [PROG-3, REF-2, SHARE-1]

An execution that has taken no permission is read as a run whose rows realize
the ownership program, members in order included (`MemberConclusions.lean`).
That run's machine has the store and the trace of the execution's, so what it
may write in the storage of the entry's caller (`CallerWrites.caller_events`)
bounds the execution too. The handles of the entry's routes are therefore in
place at its machine, and each keeps its object alive.
-/

@[expose] public section


namespace Kernel.FrozenBorrow

open _root_.Kernel.InOrder _root_.Kernel.InOrder.Numbering

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty} {sizes : Extra}
  {m : Machine P} {b : Body Ty}

/-- An execution that has taken no permission writes the bindings of the
entry's caller only under the places the entry's `writes` entries select. -/
theorem serial_writes (reach : (inOrder R sizes m).Reached (InOrder.project (ofExtra sizes) R.nodeOf m))
    (body : R.prog[0]? = some b) (lent : (Code.entryStart (P := P) R.code).caller ≠ []) :
    ∀ e ∈ stepEvents (Machine.start R.code) m,
      CallerWritesUnder (startWrites b (Code.entryStart (P := P) R.code)) e := by
  obtain ⟨new, grows, all⟩ := CallerWrites.caller_events (b := b) reach body ⟨rfl, lent⟩
  have same : m.trace = (Machine.start R.code : Machine P).trace ++ new.toArray := grows
  have events : stepEvents (Machine.start R.code) m = new := by
    unfold stepEvents
    rw [same, Array.toList_append, List.toList_toArray,
      show (Machine.start R.code : Machine P).trace.size = (Machine.start R.code : Machine P).trace.toList.length by simp,
      List.drop_left]
  intro e he a kind writes x root
  rw [events] at he
  exact (all e he).writes a kind (fun read => by simp [Access.writes, read] at writes) x root

/-- Through a parameter the entry's row names, each frozen object the argument
reaches has a route that keeps it alive for a strand in the root's context, at
every machine such an execution reaches. -/
theorem EntryPaths.retaining {env : Env} {actor : StrandId}
    (paths : EntryPaths b (Code.entryStart (P := P) R.code))
    (path : Reaches R.code env (Machine.start R.code) m)
    (reach : (inOrder R sizes m).Reached (InOrder.project (ofExtra sizes) R.nodeOf m))
    (body : R.prog[0]? = some b) (stored : StoredHandlesLive m) (same : Ordinary.Same m actor [])
    {x : String} {t : Ty} {h : Held} (param : (x, t, BindMode.ref) ∈ b.params)
    (arg : (x, h) ∈ (Code.entryStart (P := P) R.code).args) (named : b.row.any (·.path.param == x) = true)
    {p : Place} (at_ : p ∈ h.targets.getD [] ∨ p ∈ h.support.places) {o : ObjId} (root : p.root = .frozen o) :
    Order.Keeps m actor o := by
  obtain ⟨ls, chain⟩ := paths x t h param arg p at_ o root
  rw [named, ite_eq_left rfl] at chain
  exact ⟨ls, chain.retaining path (serial_writes reach body chain.lent) stored same⟩

end Kernel.FrozenBorrow
