import Whitefoot.OwnProofs.OpenStateShaped
import Whitefoot.OwnProofs.TypedRoots

namespace Kernel.StateFitProbe

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}

example {o : ObjId} {s u : Store} {T U : Ty} {w : Place} {v : Owned} {rt : Root → Option Ty}
    (law : LawfulCells R.tc) (old : holdsFitExcept R.tc s T ⟨.state o, []⟩ [] = true)
    (root : RowEdit.addressTy R.tc s rt ⟨.state o, []⟩ = some T)
    (atW : RowEdit.addressTy R.tc s rt w = some U) (occ : ∃ x, s.get? w = some (.owned x))
    (put : s.put w (some (.owned v)) = some u) (val : fitsTy R.tc U v = true) :
    holdsFitExcept R.tc u T ⟨.state o, []⟩ [] = true :=
  (FitEdit.put_fit (m := v.size + 1) law put old root atW occ val (fun _ => Nat.zero_le _)).1

example {o : ObjId} {a b : Machine P} {s : Store} {T U : Ty} {d : Place} {v : Owned}
    {rt : Root → Option Ty} {sid : StrandId} {held : List ObjId}
    (old : holdsFitExcept R.tc s T ⟨.state o, []⟩ [] = true)
    (root : rt (.state o) = some T) (typed : typedAt R.tc s rt U d = true)
    (nc : ∀ c, d.root ≠ .constant c) (take : s.put d none = some a.store)
    (pos : pendingPosition R.tc a.store rt U d = true) (val : fitsTy R.tc U v = true)
    (put : writePairs a sid held [(d, .owned v)] = .ok b) :
    holdsFitExcept R.tc a.store T ⟨.state o, []⟩ [d] = true ∧
    holdsFitExcept R.tc b.store T ⟨.state o, []⟩ [] = true := by
  have edit : RowKept.Edit s a.store d := .inr ⟨none, take⟩
  have hole : holdsFitExcept R.tc a.store T ⟨.state o, []⟩ [d] = true :=
    edit.fit nc (fun _ => ⟨d, List.mem_cons_self, ov_covers_refl d, U, typed⟩)
      (placeTyped_of_typed (OpenStates.typed_root root)) (holdsFit_mono (by simp) old)
  refine ⟨hole, OpenStates.writes_fill (R := R) (x := .state o) (fun _ h => nomatch h) root
    [d] [v] put rfl (by simp) ?_ hole⟩
  intro w mem
  have eq : w = (d, v) := List.mem_singleton.mp mem
  subst w
  exact ⟨U, pos, val⟩

example {H : List (ObjId × ObjKind × Ty)} {m : Machine P} {y : Strand P}
    (deliver : HandleTypes.Delivers R H y)
    (whole : ∀ o d, Pending.endOfLife o (some d) ∈ y.pending → ∀ t, (o, .shared, t) ∈ H →
      ∀ ob, m.obj? o = some ob → holdsFitExcept R.tc m.store t ⟨ob.kind.root o, []⟩ [] = true) :
    deliveredStateFit R.tc R.prog R.nodeOf m y = true := by
  unfold deliveredStateFit
  split
  · rename_i o a x more g gs pending shape
    have first {a : Pending} {as : List Pending} (e : y.pending = a :: as) : a ∈ y.pending := by
      rw [e]
      exact List.mem_cons_self
    have head := first pending
    obtain ⟨f, rest, z, fn, j, body, tx, t, frames, dest, point, prog, decl, result, listed⟩ :=
      deliver _ _ head
    rw [shape] at frames
    obtain ⟨rfl, rfl⟩ := List.cons.inj frames
    simp only [Place.binding, Place.mk.injEq, Root.binding.injEq] at dest
    simp only [point, Option.bind_some, prog, dest.1.2, decl]
    simp only [closeResult, Bool.and_eq_true, beq_iff_eq] at result
    rw [result.1.1.1.1.1]
    cases h : m.obj? o with
    | none => rfl
    | some ob => exact whole _ _ head _ listed ob h
  · rfl

example {o : ObjId} {T : Ty} (start : R.EntryChecks) (made : StartedAs R.code R.nodeOf o T) :
    holdsFitExcept R.tc (Machine.start R.code : Machine P).store T ⟨.state o, []⟩ [] = true := by
  obtain ⟨i, x, rfl, get, ty⟩ := made
  obtain ⟨kind, t, atT, fit, _⟩ := start.arguments.objects i x get
  obtain rfl := Option.some.inj (ty.symm.trans atT)
  have root : (Machine.start R.code : Machine P).store.root? (x.kind.root ([], i)) = some (.owned x.value) :=
    Machine.start_root?_of_holds (.object get)
  rw [kind] at root
  exact FitEdit.fit_of_get (m := x.value.size + 1) root fit

end Kernel.StateFitProbe
