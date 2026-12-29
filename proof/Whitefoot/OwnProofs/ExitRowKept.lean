import Whitefoot.OwnProofs.ExitWholeNames
import Whitefoot.OwnProofs.ExitRootKept
import Whitefoot.OwnProofs.RowKept

/-!
# Which roots a row writes (#1584)

Each write or consumption of a row is of a whole binding of the running
activation that one of the node's events writes whole
(`WholeNames.allWhole_event`), or of a root the stack types (`rootTy`): a
written place is at a typed address of the place's type or at the length word
of a storage whose parent is one (`RowEdit.editTyped`). A claim writes the word
of a decision cell. So a root that is no cell's word, that no event of the node
writes whole, and that the stack gives no type, holds what it held when the row
ends (`root_same`).
-/

namespace Kernel
namespace RowRoots

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A write or consumption at a written place is of a root the stack types. -/
theorem placed_root {d : RowWhole C P Ty} (x : RowAccess d.toRowRun) (nr : x.access.kind ≠ .read) {sa : SAccess Ty}
    {p : RPlace Ty} (hp : sa.place = some p)
    (hheld : accessHeld (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) (d.R.val d.m d.f) d.m.store x.before
      (d.R.rootTy d.st.frames x.before) d.f.act x.prior x.access sa = true) :
    d.R.rootTy d.st.frames x.before x.access.place.root ≠ none := by
  simp only [accessHeld, hp] at hheld
  split at hheld
  · rename_i sel hsel
    obtain ⟨⟨mem, typed⟩, _⟩ := (Bool.and_eq_true_iff.mp hheld).imp_left Bool.and_eq_true_iff.mp
    have nread : (x.access.kind == .read) = false :=
      Bool.eq_false_iff.mpr fun e => nr (beq_iff_eq.mp e)
    simp only [RowEdit.editTyped, nread, Bool.false_eq_true, ↓reduceIte] at typed
    split at typed
    · rename_i i hlast
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
      obtain ⟨root, steps⟩ := p
      dsimp only at hys
      subst hys
      rcases RowKept.fresh_measure hsel with ⟨q, fits, rfl⟩ | ⟨q, len, rfl⟩
      rotate_left
      · obtain ⟨b, n, t, rfl, storage, _⟩ := lengthPlace_iff.mp len
        obtain ⟨ht, _⟩ := RowEdit.storage_facts storage
        have place : x.access.place = b.below [Layout.lengths, n] := by
          simpa [Sel.places] using List.contains_iff_mem.mp mem
        rw [place]
        intro hn
        have hn : d.R.rootTy d.st.frames x.before b.root = none := hn
        simp [RowEdit.addressTy, hn] at ht
      obtain ⟨t, ht, _⟩ := measure_word fits
      have place : x.access.place = q.below [i] := by
        simpa [Sel.places] using List.contains_iff_mem.mp mem
      have hrt : d.R.rootTy d.st.frames x.before q.root ≠ none := by
        intro hn
        simp [RowEdit.addressTy, hn] at ht
      rw [place]
      exact hrt
    · obtain ⟨t, _, ht⟩ := any_witness typed
      intro hn
      simp [RowEdit.addressTy, hn] at ht
  · contradiction

/-- Each write or consumption of a row that realizes an access of storage is of
a whole binding of the running activation that an event of the node writes
whole, or of a root the stack types. -/
theorem root_class_of {d : RowWhole C P Ty} (x : RowAccess d.toRowRun) (nr : x.access.kind ≠ .read)
    {pre post : List (Ev Ty)} {e : Ev Ty} {left right : List (SAccess Ty)} {sa : SAccess Ty}
    (hevs : d.node.evs = pre ++ e :: post)
    (hacc : evAccesses d.widths (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j)
      (pre.foldl (fun s ev => (evStep (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) s ev).1) d.input) pre.length e =
        left ++ sa :: right)
    (hmatch : accessMatches d.R.tc (d.R.val d.m d.f) d.m.store x.before d.f.act d.ctl.pendingDest x.access sa = true)
    (hheld : accessHeld (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) (d.R.val d.m d.f) d.m.store x.before
      (d.R.rootTy d.st.frames x.before) d.f.act x.prior x.access sa = true) (plain : sa.isWord = false) :
    (∃ e ∈ d.node.evs, ∃ y, x.access.place = Place.binding d.f.act y ∧
      WholeNames.Ev.WholeName e y) ∨
    d.R.rootTy d.st.frames x.before x.access.place.root ≠ none := by
  have hee : e ∈ d.node.evs := by simp [hevs]
  cases hp : sa.place with
  | none =>
    left
    refine ⟨e, hee, ?_⟩
    have mem : sa ∈ left ++ sa :: right := by simp
    rw [← hacc] at mem
    have hk := (matched_kind hmatch).1
    have found := matched_storage hmatch plain
    simp only [Bool.and_eq_true, List.any_eq_true] at found
    obtain ⟨l, hl, hcon, _⟩ := found
    have hk' : sa.kind ≠ .read := fun h => nr (hk.trans h)
    obtain ⟨y, rfl, hy⟩ := WholeNames.allWhole_event _ _ _ e sa mem hp hk' l hl
    refine ⟨y, ?_, hy⟩
    simp [concretizesB, bindingLoc, concretize, rootSel, Sel.places, Loc.known,
      formationStore] at hcon
    first | exact hcon | exact hcon.symm
  | some p =>
    right
    simp only [accessHeld, hp] at hheld
    split at hheld
    · rename_i sel hsel
      obtain ⟨⟨mem, typed⟩, _⟩ := (Bool.and_eq_true_iff.mp hheld).imp_left Bool.and_eq_true_iff.mp
      have nread : (x.access.kind == .read) = false :=
        Bool.eq_false_iff.mpr fun e => nr (beq_iff_eq.mp e)
      simp only [RowEdit.editTyped, nread, Bool.false_eq_true, ↓reduceIte] at typed
      split at typed
      · rename_i i hlast
        obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
        obtain ⟨root, steps⟩ := p
        dsimp only at hys
        subst hys
        rcases RowKept.fresh_measure hsel with ⟨q, fits, rfl⟩ | ⟨q, len, rfl⟩
        rotate_left
        · obtain ⟨b, n, t, rfl, storage, _⟩ := lengthPlace_iff.mp len
          obtain ⟨ht, _⟩ := RowEdit.storage_facts storage
          have ht := x.typed_under nr (p := ⟨root, ys ++ [(StepR.measure i : StepR Ty)]⟩)
            (show b.root = x.access.place.root by
              rw [show x.access.place = b.below [Layout.lengths, n] by
                simpa [Sel.places] using List.contains_iff_mem.mp mem]
              rfl) ht
          have place : x.access.place = b.below [Layout.lengths, n] := by
            simpa [Sel.places] using List.contains_iff_mem.mp mem
          rw [place]
          intro hn
          have hn : d.R.rootTy d.st.frames x.before b.root = none := hn
          simp [RowEdit.addressTy, hn] at ht
        obtain ⟨t, ht, _⟩ := measure_word fits
        have place : x.access.place = q.below [i] := by
          simpa [Sel.places] using List.contains_iff_mem.mp mem
        have ht := x.typed_under nr (p := ⟨root, ys ++ [(StepR.measure i : StepR Ty)]⟩)
          (show q.root = x.access.place.root by rw [place]; rfl) ht
        have hrt : d.R.rootTy d.st.frames x.before q.root ≠ none := by
          intro hn
          simp [RowEdit.addressTy, hn] at ht
        rw [place]
        exact hrt
      · obtain ⟨t, _, ht⟩ := any_witness typed
        have ht := x.typed_under nr (p := p) rfl (beq_iff_eq.mp ht)
        intro hn
        simp [RowEdit.addressTy, hn] at ht
    · contradiction

/-- `root_class_of` an access that is not of a cell's word. -/
theorem root_class {d : RowWhole C P Ty} (x : RowAccess d.toRowRun) (nr : x.access.kind ≠ .read)
    (off : x.access.atWord = false) :
    (∃ e ∈ d.node.evs, ∃ y, x.access.place = Place.binding d.f.act y ∧
      WholeNames.Ev.WholeName e y) ∨
    d.R.rootTy d.st.frames x.before x.access.place.root ≠ none := by
  obtain ⟨_, _, _, _, _, _, hevs, hacc, _, hmatch, hheld⟩ := x.matched
  exact root_class_of x nr hevs hacc hmatch hheld (matched_off hmatch off)

/-- A row keeps a root that is no cell's word, that no event of its node writes
whole and that the stack gives no type. -/
theorem root_same (d : RowWhole C P Ty) (r0 : Root) (off : ∀ o, r0 ≠ .word o)
    (hwhole : ∀ e ∈ d.node.evs, ∀ y, WholeNames.Ev.WholeName e y →
      r0 ≠ Root.binding d.f.act y)
    (hty : ∀ s, d.R.rootTy d.st.frames s r0 = none) : RootKept.Same r0 d.m.store d.store := by
  refine execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result (fun s _ => RootKept.Same r0 d.m.store s)
    (RootKept.Same.refl _ _) ?_
  intro row s acc a added next t pre move run ih
  rcases move.storeEffect with ⟨rfl, _⟩ | ⟨v, hput, nr, _⟩
  · exact ih
  · let x : RowAccess d.toRowRun := ⟨row, s, acc, a, added, next, t, pre, move, run⟩
    have hne : a.place.root ≠ r0 := by
      intro h
      rcases root_class x nr (Access.off_word fun o eq => off o (h.symm.trans eq)) with ⟨e, he, y, hpl, hy⟩ | hty'
      · have h1 : a.place.root = Root.binding d.f.act y := congrArg Place.root hpl
        exact hwhole e he y hy (h.symm.trans h1)
      · have h2 : d.R.rootTy d.st.frames s a.place.root = none := by
          rw [h]
          exact hty s
        exact hty' h2
    exact ih.trans (RootKept.put_same hput hne)

end RowRoots
end Kernel
