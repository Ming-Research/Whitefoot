import Whitefoot.OwnProofs.Arrivals
import Whitefoot.OwnProofs.OpenStateShaped

/-!
# Shared state between atomic statements

The creation list that types the handles also indexes the contents of each
live shared object outside all holding lists. A close may leave its delivery
queued while other strands run. The queue identifies the receiver and the
object remains live until the delivery step.
-/

namespace Kernel.WholeSharedStates

open HandleTypes StrandCount

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
  {H : List (ObjId × ObjKind × Ty)} {m : Machine P}

/-- A statement that has merely begun does not hold its objects yet. -/
def Whole (R : SeqRun C P Ty) (m : Machine P) (H : List (ObjId × ObjKind × Ty)) : Prop :=
  ∀ o t, (o, .shared, t) ∈ H → HeldLive.Alive m o →
    (∀ y ∈ m.strands, o ∉ y.holding) →
    holdsFitExcept R.tc m.store t ⟨.state o, []⟩ [] = true

theorem initial (start : R.EntryChecks) : Whole R (Machine.start R.code) (startCreations R) := by
  intro o t listed _ _
  have made : StartedAs R.code R.nodeOf o t := (mem_startCreations.mp listed).2
  obtain ⟨i, x, rfl, get, ty⟩ := made
  obtain ⟨kind, u, atT, fit, _⟩ := start.arguments.objects i x get
  obtain rfl := Option.some.inj (ty.symm.trans atT)
  have root : (Machine.start R.code : Machine P).store.root? (x.kind.root ([], i)) = some (.owned x.value) :=
    Machine.start_root?_of_holds (.object get)
  rw [kind] at root
  exact FitEdit.fit_of_get (m := x.value.size + 1) root fit

/-- A receiver in the queue still has the state at the type listed for it.
The machine's pending-end invariant gives life independently of the count. -/
theorem Whole.queued (whole : Whole R m H) (at_ : R.At m) (count : Count R (fun _ => 0) m (some H))
    {y : Strand P} (mem : y ∈ m.strands) {o : ObjId} {d : Place}
    (due : Pending.endOfLife o (some d) ∈ y.pending) {t : Ty} (listed : (o, .shared, t) ∈ H)
    {ob : Obj} (look : m.obj? o = some ob) :
    holdsFitExcept R.tc m.store t ⟨ob.kind.root o, []⟩ [] = true := by
  obtain ⟨b, found, _, live⟩ := at_.wellFormed.2.2.2.2.2.2 y mem o _ due
  have item := (count.queue y mem).items _ due
  have spent : HandleMoves.Spent m o := item.2
  have free := count.free spent.2
  obtain ⟨c, known, kind⟩ := item.1 (by simp)
  obtain rfl := Option.some.inj (look.symm.trans known)
  rw [kind]
  exact whole o t listed ⟨b, found, live⟩ free

/-- The declared option payload of the queued receiver is the type of the
state. The receiver's node comes from the typed creation history. -/
theorem Whole.closeFit (whole : Whole R m H) (at_ : R.At m) (count : Count R (fun _ => 0) m (some H))
    (y : Strand P) (mem : y ∈ m.strands) : deliveredStateFit R.tc R.prog R.nodeOf m y = true := by
  unfold deliveredStateFit
  split
  · rename_i o a x more g gs pending shape
    have head : Pending.endOfLife o (some ⟨.binding a x, []⟩) ∈ y.pending := by
      rw [pending]
      exact List.mem_cons_self
    obtain ⟨f, rest, z, fn, j, body, tx, t, frames, dest, point, prog, decl, result, listed⟩ :=
      (count.typed H rfl).delivers y mem _ _ head
    rw [shape] at frames
    obtain ⟨rfl, rfl⟩ := List.cons.inj frames
    simp only [Place.binding, Place.mk.injEq, Root.binding.injEq] at dest
    simp only [point, Option.bind_some, prog, dest.1.2, decl]
    simp only [closeResult, Bool.and_eq_true, beq_iff_eq] at result
    rw [result.1.1.1.1.1]
    cases h : m.obj? o with
    | none => rfl
    | some ob => exact whole.queued at_ count mem head listed h
  · rfl

end Kernel.WholeSharedStates
