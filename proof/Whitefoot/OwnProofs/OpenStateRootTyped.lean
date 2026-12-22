import Whitefoot.OwnProofs.RowEntriesTyped
import Whitefoot.OwnProofs.RowEditShares

/-!
# Part L4, block D, part 6c2d (#1648): the type of the open state at a row's end

`OpenStateRootTyped` says that, at a row's end, the declared type the stack
gives the object whose state the statement open on entry holds is that
statement binding's declared type. Two facts of the row give it:

* the statement's binding is a valid reference variable of the analysis's state
  on entry, so the entry agreement (`frameAgrees`) types its state: the
  declared type the stack gives the object at the row's start is the binding's
  (`entry_type`);
* the row writes no statement binding of the running activation, so the
  stack's search for the binding that names the object finds the same
  binding at the row's end (`binders_kept`), and the other frames' bindings
  are kept as in `EntriesTyped.stateTy_kept`.

The first fact is not the analysis's for every accepted, formed body, for two
reasons. A forward predecessor that no forward label reaches has no binding,
so the join into a node inside the statement holds it invalid
(`Fixtures/OpenBinderDeadPredecessor.lean`). And with every node forward
reachable, a structural write through another reference parameter inside the
statement ends the binding's validity, as the analysis judges the parameter's
target possibly an ancestor of the state (`Fixtures/OpenBinderWriteThroughParam.lean`).
The theorem therefore takes the validity as a hypothesis of the row, and
`OpenStateRootTyped` is not derived from the analysis's validity.
-/

namespace Kernel
namespace OpenStateRootTyped

section Places

variable {Ty : Type} [DecidableEq Ty]

/-- A state binding's whole place has the declared type of its root if it is
typed at all (`typedAt`). -/
theorem rootTy_of_typedAt {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {want : Ty}
    {o : ObjId} (h : typedAt tc s rt want ⟨.state o, []⟩ = true) : rt (.state o) = some want := by
  cases hr : rt (.state o) with
  | none => simp [typedAt, hr] at h
  | some u =>
    have eq : typeUnder tc s u ⟨.state o, []⟩ ⟨.state o, []⟩ = some u := by
      unfold typeUnder
      simp [ov_covers_refl]
    simp [typedAt, hr, eq] at h
    first | rw [h] | rw [hr, h]

omit [DecidableEq Ty] in
/-- A typed address has a root with a declared type. -/
theorem addressTy_root {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {q : Place} {t : Ty}
    (h : RowEdit.addressTy tc s rt q = some t) : ∃ u, rt q.root = some u := by
  unfold RowEdit.addressTy at h
  obtain ⟨u, hu, _⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨u, hu⟩

omit [DecidableEq Ty] in
/-- A storage at a place has the place's root typed. -/
theorem storageAt_root {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {q : Place} {t : Ty}
    (h : RowEdit.storageAt tc s rt q = some t) : ∃ u, rt q.root = some u := by
  unfold RowEdit.storageAt at h
  obtain ⟨a, ha, _⟩ := Option.bind_eq_some_iff.mp h
  exact addressTy_root ha

/-- The binding a statement's state is bound to is the whole state. -/
theorem boundState_eq {s : Store} {act : ActId} {x : String} {q : Place}
    (h : boundState s act x = some q) :
    ∃ o, q = ⟨.state o, []⟩ ∧ s.root? (.binding act x) = some (.ref q) := by
  unfold boundState at h
  split at h
  · rename_i o heq
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨o, rfl, heq⟩
  · cases h

end Places

section Row

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A valid reference variable of the entry state that holds the whole state of an
object, in the store the row starts from, excludes a begin from the row's node. -/
theorem no_begin (d : RowContext C P Ty) {h : Holder Ty} {q : Place} {o : ObjId}
    (mem : h ∈ d.input.holders) (valid : h.invalid = none)
    (saved : d.m.store.root? (.binding d.f.act h.name) = some (.ref q))
    (root : q.root = .state o) : d.node.beginsAtomic = false := by
  cases hb : d.node.beginsAtomic with
  | false => rfl
  | true =>
    exact absurd root (atomicSources_holder d.toRowRun.atomic_sources hb mem valid saved
      (Or.inl (by simp [Held.targets])) o)

/-- The declared type the stack gives a state's object at the row's start is the declared
type of a valid reference variable that holds the object's whole state: the
entry agreement types the place the variable selects. -/
theorem entry_type (d : RowContext C P Ty) {h : Holder Ty} {x : String} {t : Ty} {q : Place}
    (mem : h ∈ d.input.holders) (valid : h.invalid = none) (hname : h.name = x)
    (decl : d.b.decl? x = some (t, .ref)) (hs : boundState d.m.store d.f.act x = some q) :
    d.R.rootTy d.st.frames d.m.store q.root = some t := by
  obtain ⟨o, hq, saved⟩ := boundState_eq hs
  have agree := d.agrees
  simp only [frameAgrees, refsTyped, Bool.and_eq_true] at agree
  have holders := List.all_eq_true.mp agree.1.2.1.2.2 h mem
  simp only [valid, Option.isSome_none, Bool.false_or, holderTyped, hname, decl, bindingTyped, saved] at holders
  subst hq
  exact rootTy_of_typedAt holders

/-- No access of the row that writes or consumes is at a root of a statement binding of the
running activation, when the row begins no statement. -/
theorem access_apart (d : RowContext C P Ty) (noBegin : d.node.beginsAtomic = false)
    (x : RowAccess d.toRowRun) (nr : x.access.kind ≠ .read) {y : String} (hy : y ∈ d.b.atomicBinders) :
    x.access.place.root ≠ Root.binding d.f.act y := by
  intro eq
  obtain ⟨ty, ref⟩ := RowEditEvents.atomic_ref d.toRowRun hy
  have nonown : ∀ t', d.b.decl? y ≠ some (t', .own) := by
    intro t' hd
    rw [ref] at hd
    cases hd
  have untyped : d.R.rootTy d.st.frames x.before x.access.place.root = none := by
    rw [eq]
    exact RowEditAccess.rootTy_none d x.before nonown
  obtain ⟨pre, e, post, left, sa, right, hsplit, hacc, _, hmatch, hheld⟩ := x.matched
  have nread : (x.access.kind == .read) = false := Bool.eq_false_iff.mpr fun e => nr (beq_iff_eq.mp e)
  cases hp : sa.place with
  | none =>
    have mem : sa ∈ left ++ sa :: right := by simp
    rw [← hacc] at mem
    simp only [accessMatches, Bool.and_eq_true, List.any_eq_true] at hmatch
    obtain ⟨⟨⟨hkind, _⟩, _⟩, l, hl, hcon, _⟩ := hmatch
    have kind : x.access.kind = sa.kind := beq_iff_eq.mp hkind
    obtain ⟨y', rfl⟩ := RowKept.bound_event _ _ _ e sa mem hp l hl
    have place : x.access.place = Place.binding d.f.act y' := by
      simp [concretizesB, bindingLoc, concretize, rootSel, Sel.places, Loc.known,
        formationStore] at hcon
      first | exact hcon | exact hcon.symm
    have same : y' = y := by
      have root : x.access.place.root = .binding d.f.act y' := by rw [place]; rfl
      exact (Root.binding.inj (root.symm.trans eq)).2
    have hy' : y' ∈ d.b.atomicBinders := by rw [same]; exact hy
    have ref' : d.b.decl? y' = some (ty, .ref) := by rw [same]; exact ref
    have he : e ∈ d.node.evs := by rw [hsplit]; simp
    have cap : (d.captures pre).input = pre.foldl (fun st e => (evStep d.context st e).1) d.input :=
      (d.capturePositions pre).2.2.1
    have facts : RowEditEvents.EvFacts d.context
        (pre.foldl (fun st e => (evStep d.context st e).1) d.input) e := by
      rw [← cap]
      exact RowEditEvents.ev_facts d hsplit
    have clean := event_not_rejected d.reached.1.1 (RowEditEvents.node_at d.toRowRun) pre e post hsplit
    have notTransfer : ∀ f n, e ≠ .transfer f n := by
      have no := List.any_eq_false.mp d.ordinary e he
      intro f n h
      rw [h] at no
      exact no (by simp [Ev.isTransfer])
    obtain ⟨evs, _, ans⟩ := RowEditEvents.cert_event d.context _ pre.length e facts clean notTransfer
    have answers := ans sa mem (fun _ _ _ => Or.inr hp) (bindingLoc y') hl
    have write := answers.2.2.1 (fun h => nr (kind.trans h)) y' hp rfl
    rcases write with bound | ⟨p, g, hbeg⟩ | ⟨t, hd⟩ | ⟨hd, _⟩
    · exact RowBinding.binder_not_atomic (d := d) he bound hy'
    · have beginning : d.node.beginsAtomic = true := by
        unfold Node.beginsAtomic
        exact List.any_eq_true.mpr ⟨e, he, by simp [hbeg]⟩
      rw [noBegin] at beginning
      cases beginning
    · have hd' : d.b.decl? y' = some (t, .own) := hd
      rw [ref'] at hd'
      cases hd'
    · have hd' : d.b.decl? y' = none := hd
      rw [ref'] at hd'
      cases hd'
  | some p =>
    simp only [accessHeld, hp] at hheld
    split at hheld
    · rename_i sel hsel
      obtain ⟨mem, typed⟩ := Bool.and_eq_true_iff.mp hheld
      simp only [RowEdit.editTyped, nread, Bool.false_eq_true, ↓reduceIte] at typed
      split at typed
      · rename_i i hlast
        obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
        obtain ⟨root, steps⟩ := p
        dsimp only at hys
        subst hys
        obtain ⟨q, fits, rfl⟩ := RowKept.fresh_measure hsel
        simp only [RowEdit.parentFits, Bool.and_eq_true] at fits
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp fits.1
        obtain ⟨u, hu⟩ := storageAt_root ht
        have place : x.access.place = q.below [i] := by
          simpa [Sel.places] using List.contains_iff_mem.mp mem
        rw [place] at untyped
        have : (q.below [i]).root = q.root := rfl
        rw [this, hu] at untyped
        cases untyped
      · obtain ⟨t, _, ht⟩ := any_witness typed
        obtain ⟨u, hu⟩ := addressTy_root (beq_iff_eq.mp ht)
        rw [hu] at untyped
        cases untyped
    · cases hheld

/-- No statement binding of the running activation changes over the row, when the row begins
no statement. -/
theorem binders_kept (d : RowContext C P Ty) (noBegin : d.node.beginsAtomic = false) {y : String}
    (hy : y ∈ d.b.atomicBinders) :
    d.store.root? (.binding d.f.act y) = d.m.store.root? (.binding d.f.act y) := by
  refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store
    d.store d.events d.ctl d.result
    (fun s _ => s.root? (.binding d.f.act y) = d.m.store.root? (.binding d.f.act y)) rfl ?_
  intro row s acc a added next t path step rest ih
  rcases RowKept.edit_of_advance step with eq | ⟨wr, edit, _⟩
  · rw [← eq]; exact ih
  · have nr : a.kind ≠ .read := by
      intro h
      simp [Access.writes, h] at wr
    have apart := access_apart d noBegin ⟨row, s, acc, a, added, next, t, path, step, rest⟩ nr hy
    rw [EntriesTyped.root_edit edit (fun e => apart e.symm)]
    exact ih

/-- The declared type of a state's object at the row's end is its type at the row's
start, when the row begins no statement. -/
theorem state_type_kept (d : RowContext C P Ty) (noBegin : d.node.beginsAtomic = false) (o : ObjId) :
    d.R.rootTy d.st.frames d.store (.state o) = d.R.rootTy d.st.frames d.m.store (.state o) := by
  simp only [Realized.rootTy, stackRootTy]
  refine EntriesTyped.findSome?_congr fun g hg => ?_
  by_cases ha : g.act = d.f.act
  · obtain rfl := framesDistinct C P Ty d.R d.m d.strand d.st d.f d.reached d.running g hg ha
    have eq : d.b.atomicBinders.find?
          (fun y => d.store.root? (.binding d.f.act y) == some (.ref ⟨.state o, []⟩)) =
        d.b.atomicBinders.find?
          (fun y => d.m.store.root? (.binding d.f.act y) == some (.ref ⟨.state o, []⟩)) :=
      EntriesTyped.find?_congr fun y hy => by simp only [binders_kept d noBegin hy]
    simp only [d.point, d.body, Option.bind_some, eq]
  · cases hn : d.R.nodeOf g.point with
    | none => simp
    | some nj =>
      obtain ⟨fn, j⟩ := nj
      cases hb : d.R.prog[fn]? with
      | none => simp [hb]
      | some bg =>
        have hf := EntriesTyped.find?_congr (l := bg.atomicBinders)
          (p := fun x => d.store.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩))
          (q := fun x => d.m.store.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩))
          (fun x hx => by simp only [EntriesTyped.binder_kept d hg ha hn hb hx])
        simp only [Option.bind_some, hb, hf]

/-- The declared type the stack gives the object of the state a valid reference variable of
the entry state holds, at the row's end, is the variable's declared type. -/
theorem open_state_type_of_valid_entry (d : RowContext C P Ty) {h : Holder Ty} {x : String} {t : Ty}
    {q : Place} (mem : h ∈ d.input.holders) (valid : h.invalid = none) (hname : h.name = x)
    (decl : d.b.decl? x = some (t, .ref)) (hs : boundState d.m.store d.f.act x = some q) :
    d.R.rootTy d.st.frames d.store q.root = some t := by
  obtain ⟨o, hq, saved⟩ := boundState_eq hs
  have root : q.root = .state o := by rw [hq]
  have noBegin := no_begin d mem valid (by rw [hname]; exact saved) root
  rw [root, state_type_kept d noBegin o, ← root]
  exact entry_type d mem valid hname decl hs

end Row

end OpenStateRootTyped
end Kernel
