module

public import Whitefoot.OwnProofs.RowWrites
public import Whitefoot.OwnProofs.RowSelection
public import Whitefoot.OwnProofs.SharesKept
public import Whitefoot.OwnProofs.StatementBindingsTyped
public import Whitefoot.OwnProofs.StepSharesWaits
public import Whitefoot.OwnProofs.WholeRuns

/-!
# The binding a statement's row begins it by, and its declared type (#2011)

The row that begins an atomic statement has a write for each binding.
Each write names the state of one object the statement holds
(`RowShares.begin_write`). So the place a row wrote names the binding of
chapter 7's body, and the body declares it a reference to the type of each
creation that made the object (`ContentsFit.beginType`, `beginAtType`)
[SHARE-2, OWN-1].
-/

@[expose] public section


namespace Kernel
namespace AtomicBegins

open ExitFacts

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}

/-- The binding a row that begins an atomic statement writes is one chapter 7's body
declares a reference to the type of each creation that made the object. -/
theorem declared (reach : R.run.Reached m) (agreed : R.run.AgreedRun m) (run : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: callers) {o : ObjId} {hd : Atomic} {n : P}
    (res : R.result m st f = .ok store evs (.atomicBegin o hd n)) {p : Place}
    (written : ∃ a ∈ RowEvent.accesses evs, a.kind ≠ .read ∧ a.place = p) :
    ∃ fn j b x i, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ p = Place.binding f.act x ∧
      i ∈ hd.held o ∧ store.root? (.binding f.act x) = some (.ref ⟨.state i, []⟩) ∧
      (∃ w, (i, w) ∈ m.walks) ∧ (∃ t, CreatedAs R.code R.env R.prog R.nodeOf m i t ∧ ∃ h, R.tc.state h = some t) ∧
      ∀ t, CreatedAs R.code R.env R.prog R.nodeOf m i t → b.decl? x = some (t, .ref) := by
  have runs := Realized.run_running.mpr run
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of_outside reach runs res
  obtain ⟨x, h, gd, last, names⟩ := ExitFacts.begin_ctl at'.control
  have only : node.evs = [.atomicBegin x h gd] := StepShares.single_of at'.formed last rfl
  let d : RowDone C P Ty := SharesKept.contextOf reach agreed runs stack res at'
  have only' : d.node.evs = [.atomicBegin x h gd] := only
  obtain ⟨ac, mem, nonread, place⟩ := written
  obtain ⟨y, rfl⟩ := SelectionKept.access_of d.toRowRun (show ac ∈ RowEvent.accesses d.toRowRun.events from mem)
  obtain ⟨z, begun, written, _⟩ := (RowShares.begin_write d.toRowContext.toInput only' y nonread).1
  obtain ⟨i, held, bound⟩ := names.each z begun
  have capture : beginCapture R.code m st = some (f, store, hd.held o) := by
    have ran : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs (.atomicBegin o hd n) := res
    unfold beginCapture
    rw [run.2.2.2.1, run.2.2.2.2.1, stack]
    simp only [ran]
  obtain ⟨walks, typed⟩ := reach.known.contents.beginType run.2.1 Realized.run_calm st (List.mem_of_find?_eq_some run.2.2.1) f store _ capture i held
  obtain ⟨⟨i', walk⟩, mem, named⟩ := List.any_eq_true.mp walks
  have same : i' = i := by simpa using named
  obtain ⟨t, created, _⟩ := WalkOrder.objects reach.1 reach.2.2.1 i walk (same ▸ mem)
  have created := Realized.run_createdAs.mp created
  have binder : z ∈ b.atomicBinders :=
    RowBegins.binder_of_begun d.toRowRun (e := .atomicBegin x h gd) (by rw [only']; exact List.mem_cons_self) begun
  refine ⟨fn, j, b, z, i, at'.point, at'.body, place.symm.trans written, held, bound,
    ⟨walk, same ▸ mem⟩, ⟨t, created, ?_⟩, fun t' created' => ?_⟩
  · have check := typed t (Realized.run_createdAs.mpr created)
    unfold beginAtType at check
    cases stmt : statementAt R.run.prog R.run.nodeOf f with
    | none => simp [stmt] at check
    | some pair =>
      obtain ⟨body, targets⟩ := pair
      simp only [stmt, Bool.and_eq_true] at check
      obtain ⟨⟨name, path⟩, member, points⟩ := List.any_eq_true.mp check.1.1
      have points : boundState store f.act name = some ⟨.state i, []⟩ := by simpa using points
      have target := List.all_eq_true.mp check.1.2 _ member
      simp only [points, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at target
      obtain ⟨handle, _, state⟩ := Option.bind_eq_some_iff.1 target.1
      exact ⟨handle, state⟩
  exact StatementBindings.begin_decl (R := R.run) (typed t' (Realized.run_createdAs.mpr created')) (g := f)
    (by rw [stack]; exact List.mem_cons_self) at'.point at'.body binder bound

/-- Each distinct object has a binding written by this row. Several
bindings may still name the same object. -/
theorem written_for (reach : R.run.Reached m) (agreed : R.run.AgreedRun m) (run : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: callers) {o : ObjId} {hd : Atomic} {n : P}
    (res : R.result m st f = .ok store evs (.atomicBegin o hd n)) {i : ObjId} (held : i ∈ hd.held o) :
    ∃ a ∈ RowEvent.accesses evs, a.kind = .write ∧
      store.get? a.place = some (.ref ⟨.state i, []⟩) := by
  have runs := Realized.run_running.mpr run
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of_outside reach runs res
  obtain ⟨x, h, gd, last, names⟩ := ExitFacts.begin_ctl at'.control
  obtain ⟨z, begun, bound⟩ := names.all i held
  let d : RowDone C P Ty := SharesKept.contextOf reach agreed runs stack res at'
  have only : d.node.evs = [.atomicBegin x h gd] := StepShares.single_of at'.formed last rfl
  obtain ⟨v, _, place, ts, base, record⟩ := RowBegins.begin_access (d := d.toRowContext.toInput) only begun
  refine ⟨v.access, List.mem_of_getElem? v.access_get, (v.advance.binding_write record).1, ?_⟩
  rw [place]
  exact bound

end AtomicBegins
end Kernel
