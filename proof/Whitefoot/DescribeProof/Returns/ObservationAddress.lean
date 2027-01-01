module

public import Whitefoot.DescribeProof.Returns.ObservationOrigin
public import Whitefoot.OwnProofs.CallFill
public import Whitefoot.OwnProofs.RowHeldFit
public import Whitefoot.OwnProofs.OpenBelow
public import Whitefoot.DescribeProof.Returns.ObservationWindow
public import Whitefoot.OwnProofs.WriteSource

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
      have lt : R.run.order.rank a < R.run.order.rank w.call.act := Nat.lt_of_lt_of_le old.2 w.first.property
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

omit [DecidableEq T] in
theorem written_param (member : e ∈ b.row) (root : e.path.param = x) (writes : e.cat = .writes) :
    b.writesParam x = true :=
  List.any_eq_true.mpr ⟨e, member, by simp [root, writes]⟩

omit [DecidableEq T] in
theorem written_fit (fit : entryTargetsFit tc s b a [] = true) (param : (x, t, .ref) ∈ b.params)
    (member : e ∈ b.row) (root : e.path.param = x) :
    selFitsExcept tc s [] t (rootSel s a (.refParam x)) = true := by
  have listed : b.inRow x = true := List.any_eq_true.mpr ⟨e, member, beq_iff_eq.mpr root⟩
  unfold entryTargetsFit at fit
  have holds := List.all_eq_true.mp fit _ param
  simpa [listed] using holds

theorem written_binding (typed : entriesTyped tc s rt b a = true) (fit : entryTargetsFit tc s b a [] = true)
    (param : (x, t, .ref) ∈ b.params) (member : e ∈ b.row) (root : e.path.param = x)
    (writes : e.cat = .writes) :
    bindingTyped tc s rt a t (entryName x) = true ∧ selFitsExcept tc s [] t (rootSel s a (.refParam x)) = true := by
  have listed : b.inRow x = true := List.any_eq_true.mpr ⟨e, member, beq_iff_eq.mpr root⟩
  have wr := written_param member root writes
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp param
  unfold entriesTyped at typed
  have one := List.all_eq_true.mp typed i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
  exact ⟨by simpa [hi, listed, argTyped, wr] using one, written_fit fit param member root⟩

/-- The addresses of what each written reference parameter holds: its
target, or the elements of its range that the row lists. The root can be
a named constant, whose storage the row reaches and does not write. -/
def WrittenAddresses (tc : TypeCells T) (s : Store) (rt : Root → Option T) (b : Body T) (a : ActId) : Prop :=
  ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.writesParam x = true →
    ∀ held, s.root? (.binding a (entryName x)) = some held →
      match held with
      | .owned _ => True
      | .ref p _ => RowEdit.addressTy tc s rt p = some t
      | .range _ es _ => ∃ u, tc.elem t = some u ∧ ∀ q ∈ es, q ∈ writeEntryPlaces s b a →
          RowEdit.addressTy tc s rt q = some u

/-- An element of a typed range selection has an address of the element's type. -/
theorem selected_element {run : RunBase} {es : List Place} {q : Place} {u : T}
    (typed : RowEdit.selectionTyped tc s rt t (.elems run es) = true) (elem : tc.elem t = some u)
    (mem : q ∈ es) : RowEdit.addressTy tc s rt q = some u := by
  obtain ⟨storage, slots⟩ := Bool.and_eq_true_iff.mp typed
  obtain ⟨k, rfl⟩ := (ov_range_ok slots).1 q mem
  obtain ⟨v, base, same⟩ := (Option.any_eq_true _ _).mp storage
  obtain ⟨address, leaf, c, el⟩ := RowEdit.storage_facts base
  have agree := eq_of_beq (Bool.and_eq_true_iff.mp same).1
  rw [el] at agree
  have eq := Option.some.inj (elem.symm.trans (EntriesTyped.elem_of_rangeElem agree.symm))
  rw [eq]
  exact RowHeldFit.addressTy_below address (RowHeldFit.route_slot leaf el)

/-- The position test says nothing of a place under a named constant. There
the call's test of the selection gives the type, and both stores and both
root types agree at a constant. Neither test says anything in a frozen
value, so the row must list no place there (`ordinary`). -/
theorem written_addresses {s0 : Store} {rt0 : Root → Option T}
    (typed : entriesTyped tc s rt b a = true) (fit : entryTargetsFit tc s b a [] = true)
    (ranges : rangesWellFormed s = true)
    (ordinary : ∀ q ∈ writeEntryPlaces s b a, q.root.isFrozen = false)
    (given : ∀ x t held, (x, t, BindMode.ref) ∈ b.params → s.root? (.binding a (entryName x)) = some held →
      ∃ z, held.sel? = some z ∧ argPlaced tc s0 rt0 b x t z = true)
    (constants : ∀ y, s.root? (.constant y) = s0.root? (.constant y))
    (types : ∀ y, rt (.constant y) = rt0 (.constant y)) : WrittenAddresses tc s rt b a := by
  intro x t param writes held saved
  obtain ⟨e, member, both⟩ := List.any_eq_true.mp writes
  obtain ⟨root, cat⟩ := Bool.and_eq_true_iff.mp both
  have binding := (written_binding typed fit param member (beq_iff_eq.mp root) (beq_iff_eq.mp cat)).1
  obtain ⟨z, sel, placed⟩ := given x t held param saved
  have constant : ∀ y, RowShares.selRoot z = .constant y → RowEdit.selectionTyped tc s rt t z = true := by
    intro y at_
    have base : z.storage.root = .constant y := by cases z <;> exact at_
    simp only [argPlaced, argSelection, base, Root.isFrozen, writes, Bool.not_true, Bool.false_and, Bool.or_false,
      Bool.false_or] at placed
    have stores : s.root? (RowOperands.anchor z).root = s0.root? (RowOperands.anchor z).root := by
      have eq : (RowOperands.anchor z).root = .constant y := by cases z <;> exact at_
      rw [eq]
      exact constants y
    exact (RowOperands.typed_congr stores).trans
      ((RowShares.selectionTyped_rt (by rw [at_]; exact types y) t).trans placed)
  cases held with
  | owned v => trivial
  | ref p ks =>
    change some (Sel.one p) = some z at sel
    obtain rfl := Option.some.inj sel
    show RowEdit.addressTy tc s rt p = some t
    by_cases h : ∃ y, p.root = .constant y
    · obtain ⟨y, at_⟩ := h
      simpa only [RowEdit.selectionTyped, beq_iff_eq] using constant y at_
    · have fixed : ∀ y, p.root ≠ .constant y := fun y eq => h ⟨y, eq⟩
      have outside : p.root.isFrozen = false :=
        ordinary (p.below e.path.below) (WriteSource.entry_place member (beq_iff_eq.mp cat) (by
          rw [beq_iff_eq.mp root, saved, heldRowPlaces_ref]
          exact List.mem_singleton_self _))
      have here : typedAt tc s rt t p = true := by simpa only [bindingTyped, saved] using binding
      exact CallFill.address_of_typed fixed (RowEdit.typedAt_some fixed outside here) here
  | range run es ks =>
    change some (Sel.elems run es) = some z at sel
    obtain rfl := Option.some.inj sel
    simp only [bindingTyped, saved] at binding
    obtain ⟨u, elem⟩ : ∃ u, tc.elem t = some u := by
      cases elem : tc.elem t with
      | none => rw [elem] at binding; cases binding
      | some u => exact ⟨u, rfl⟩
    rw [elem] at binding
    refine ⟨u, elem, fun q mem listed => ?_⟩
    by_cases h : ∃ y, q.root = .constant y
    · obtain ⟨y, at_⟩ := h
      obtain ⟨k, eq⟩ := (ov_root_range ranges saved).1 q mem
      exact selected_element (constant y (by rw [eq] at at_; exact at_)) elem mem
    · have fixed : ∀ y, q.root ≠ .constant y := fun y eq => h ⟨y, eq⟩
      have here := List.all_eq_true.mp binding q mem
      exact CallFill.address_of_typed fixed (RowEdit.typedAt_some fixed (ordinary q listed) here) here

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
