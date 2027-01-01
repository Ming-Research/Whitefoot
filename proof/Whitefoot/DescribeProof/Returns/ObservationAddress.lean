module

public import Whitefoot.DescribeProof.Returns.ObservationOrigin
public import Whitefoot.OwnProofs.CallFill
public import Whitefoot.OwnProofs.RowHeldFit
public import Whitefoot.OwnProofs.OpenBelow
public import Whitefoot.DescribeProof.Returns.ObservationWindow

/-!
# Entry addresses of written reference parameters

A written parameter cannot use the descriptor exception. Its saved
target has a typed address, and its contents fit without holes. For
a target that predates the activation the lower stack gives the same
root type, including when a waiting frame opened shared state.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open CallWrites StateProof StateProof.PlacesAgree

variable {C P T : Type} [Code C P] [DecidableEq T] {R : Realized C P T}
  {m n : Machine P} {w : Ongoing R.run} {base : Place}

/-- The current frame cannot supply an older binding or reopen a
state while a caller has an atomic statement open. -/
theorem lower_root (during : w.At m) (reach : R.run.Reached m) {st : Strand P} {f : Frame P}
    (run : RunningFrame R.code R.env m w.call.strand st f) (act : f.act = w.call.act)
    (stack : st.frames = f :: w.below) {j : Nat} (point : R.run.nodeOf f.point = some (w.call.fn, j))
    {r : Root} (old : w.Old r) : R.run.rootTy w.below m.store r = R.run.rootTy st.frames m.store r := by
  rw [stack]
  cases r with
  | binding a x =>
    have ne : (f.act == a) = false := by
      refine beq_false_of_ne fun eq => ?_
      have lt : a.2 < w.call.act.2 := old.2
      rw [← eq, act] at lt
      exact Nat.lt_irrefl _ lt
    simp only [SeqRun.rootTy, stackRootTy, List.find?_cons, ne]
  | state o =>
    obtain ⟨_, k, mem, opened⟩ := old
    have no : (w.body.atomicBinders.find? fun x =>
        m.store.root? (.binding f.act x) == some (.ref ⟨.state o, []⟩)) = none := by
      refine List.find?_eq_none.mpr fun y hy is => ?_
      exact OpenBelow.callers_closed reach (Realized.run_running.mpr run) stack point during.body hy
        (r := .state o) ⟨_, _, beq_iff_eq.mp is, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩ k mem opened
    simp only [SeqRun.rootTy, stackRootTy, List.findSome?_cons, point, Option.bind_some, during.body, no,
      Option.bind_none]
  | _ => rfl

theorem ObservationOrigin.entry_facts (origin : ObservationOrigin w m n base)
    (reach : R.run.Reached m) (agree : R.run.AllAgree m) :
    ∃ rt, entriesTyped R.tc m.store rt w.body w.call.act = true ∧
      entryTargetsFit R.tc m.store w.body w.call.act [] = true ∧
      R.run.rootTy w.below m.store base.root = rt base.root := by
  obtain ⟨st, f, run, act⟩ := origin.running
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  obtain ⟨above, g, shape, here, ⟨j, point⟩, _⟩ := origin.during.parts run.2.2.1
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
  rw [stack] at shape order
  obtain ⟨_, _, _, only⟩ := front_order shape order
  obtain ⟨rfl, rfl⟩ := only (act.trans here.symm)
  obtain ⟨_, rfl⟩ := List.cons.inj shape
  obtain ⟨i, k, _, _, _, loc, _, state, _⟩ :=
    stateAt_running (R := R.run) reach.1 (Realized.run_running.mpr run) (fun _ => .inr ⟨trivial, rfl⟩)
  rw [point] at loc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj loc)
  have top := (SharesKept.agrees_top agree (Realized.run_running.mpr run) stack point origin.during.body state).1
  rw [act] at top
  simp only [frameAgrees, refsTyped, fitsIn, Bool.and_eq_true] at top
  exact ⟨_, top.1.2.1.2.1, top.1.1.1.2, lower_root origin.during reach run act stack point origin.old⟩

section
variable {tc : TypeCells T} {s : Store} {rt : Root → Option T} {b : Body T}
  {a : ActId} {x : String} {t : T} {e : RowEntry}

theorem written_binding (typed : entriesTyped tc s rt b a = true) (fit : entryTargetsFit tc s b a [] = true)
    (param : (x, t, .ref) ∈ b.params) (member : e ∈ b.row) (root : e.path.param = x)
    (writes : e.cat = .writes) :
    bindingTyped tc s rt a t (entryName x) = true ∧ selFitsExcept tc s [] t (rootSel s a (.refParam x)) = true := by
  have listed : b.inRow x = true := List.any_eq_true.mpr ⟨e, member, beq_iff_eq.mpr root⟩
  have wr : b.writesParam x = true := List.any_eq_true.mpr ⟨e, member, by simp [root, writes]⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp param
  unfold entriesTyped at typed
  have one := List.all_eq_true.mp typed i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
  unfold entryTargetsFit at fit
  have holds := List.all_eq_true.mp fit _ param
  exact ⟨by simpa [hi, listed, argTyped, wr] using one, by simpa [listed] using holds⟩

omit [DecidableEq T] in
theorem fits_below_address (law : LawfulCells tc) (fit : holdsFitExcept tc s t base [] = true)
    (addr : RowEdit.addressTy tc s rt base = some t) : FitsBelow tc s rt base := by
  intro c v value covered typed present
  have holds : ∀ p : Place, p.covers c = true → s.holds p = true := by
    intro p over
    obtain ⟨rest, rfl⟩ := covers_split over
    rw [ownedAt_suffix] at present
    obtain ⟨_, there, _⟩ := Option.bind_eq_some_iff.mp present
    simp [Store.holds, held_of_owned there]
  have atChild := RowHeldFit.project law fit addr typed covered
    (fun _ _ => holds _ (ov_covers_iff.mpr ⟨rfl, List.take_prefix _ _⟩)) (.inl (holds c (ov_covers_refl c)))
  exact ⟨value.size + 1, by simpa [holdsFitExcept, exemptUnder, held_of_owned present, fitsTyExcept] using atChild⟩

end

theorem ObservationOrigin.written_address (origin : ObservationOrigin w m n base)
    (reach : R.run.Reached m) (agree : R.run.AllAgree m) (law : LawfulCells R.tc)
    {x : String} {t : T} {e : RowEntry} {ks : List Place}
    (param : (x, t, .ref) ∈ w.body.params) (member : e ∈ w.body.row)
    (root : e.path.param = x) (writes : e.cat = .writes)
    (held : m.store.root? (.binding w.call.act (entryName x)) = some (.ref base ks))
    (fixed : ∀ y, base.root ≠ .constant y) :
    RowEdit.addressTy R.tc m.store (R.run.rootTy w.below m.store) base = some t ∧
      FitsBelow R.tc m.store (R.run.rootTy w.below m.store) base := by
  obtain ⟨rt, typed, fits, same⟩ := origin.entry_facts reach agree
  obtain ⟨binding, fit⟩ := written_binding typed fits param member root writes
  have here : typedAt R.tc m.store rt t base = true := by simpa only [bindingTyped, held] using binding
  have addr : RowEdit.addressTy R.tc m.store rt base = some t :=
    CallFill.address_of_typed fixed (RowEdit.typedAt_some fixed (Ongoing.old_unfrozen origin.old) here) here
  have lower : RowEdit.addressTy R.tc m.store (R.run.rootTy w.below m.store) base = some t :=
    (RowOperands.addressTy_congr rfl same).trans addr
  exact ⟨lower, fits_below_address law (by simpa only [rootSel, held, selFitsExcept] using fit) lower⟩

end Kernel.ReferentVersions
