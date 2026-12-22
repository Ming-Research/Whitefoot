import Whitefoot.OwnProofs.RowEntriesTyped
import Whitefoot.OwnProofs.RowEditShares
import Whitefoot.OwnProofs.StatementBindingsTyped

/-!
# Part L4, block D, part 6c2d (#1648, #1620): the type of the open state at a row's end

`OpenStateRootTyped` says that, at a row's end, the declared type the stack
gives the object whose state the statement open on entry holds is that
statement binding's declared type. Two facts give it:

* the row begins no statement, since its node is inside one, and writes no
  statement binding of the running activation, so the stack's search for the
  binding that names the object finds the same binding at the row's end
  (`binders_kept`), and the other frames' bindings are kept as in
  `EntriesTyped.stateTy_kept` (`state_type_kept`);
* at the row's start, every statement binding on the stack that names the
  object is declared alike (`StatementBindings.bindersTyped_reached`), so the
  first one the search finds is declared as the open statement's binding.

The second fact is one of the whole run, not of the row: the analysis's state on
entry need not hold the open statement's binding valid, for two reasons, and
the entry agreement then says nothing of its type. A forward predecessor that
no forward label reaches has no binding, so the join into a node inside the
statement holds it invalid (`Fixtures/OpenBinderDeadPredecessor.lean`). And
with every node forward reachable, a structural write through another reference
parameter inside the statement ends the binding's validity, as the analysis
judges the parameter's target possibly an ancestor of the state
(`Fixtures/OpenBinderWriteThroughParam.lean`).
-/

namespace Kernel
namespace OpenStateRootTyped

section Places

variable {Ty : Type} [DecidableEq Ty]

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

/-- The node of a row inside an open statement begins none. -/
theorem open_no_begin (d : RowContext C P Ty) {x : String}
    (label : (d.b.opensOnEntry[d.j]?).bind id = some (some x)) : d.node.beginsAtomic = false := by
  have formed := nodeFormed_of_programFormed d.reached.1.2.1 (RowEditEvents.node_at d.toRowRun)
  have quiet := Guards.open_label (Hold.closed_of_form d.reached.1.2.1 d.body) d.atNode label formed
  cases hb : d.node.beginsAtomic with
  | false => rfl
  | true =>
    unfold Node.beginsAtomic at hb
    obtain ⟨e, he, hbe⟩ := List.any_eq_true.mp hb
    cases e
    case atomicBegin y h g => exact ((quiet _ he).1 y h g rfl).elim
    all_goals simp at hbe

end Row

end OpenStateRootTyped

open OpenStateRootTyped in
/-- At a row's end, the declared type the stack gives the object whose state the statement
open on entry holds is that statement binding's declared type. -/
theorem openStateRootTyped : OpenStateRootTyped := by
  intro C P Ty _ _ d x t q hopen hdecl hs
  obtain ⟨o, hq, saved⟩ := boundState_eq hs
  subst hq
  have label : (d.b.opensOnEntry[d.j]?).bind id = some (some x) := by
    unfold Body.openBinder at hopen
    revert hopen
    cases d.b.opensOnEntry[d.j]? with
    | none => simp
    | some l =>
      cases l with
      | none => simp
      | some l' => cases l' <;> simp
  have hxb : x ∈ d.b.atomicBinders := BinderSet.label_binder d.j (Pr.label_lt label) x label
  show d.R.rootTy d.st.frames d.store (.state o) = some t
  rw [state_type_kept d (open_no_begin d label) o]
  have inv := StatementBindings.bindersTyped_reached d.reached
  have hmem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  obtain ⟨rest, hfr⟩ := d.running.2.2.2.2.2
  have hfm : d.f ∈ d.st.frames := by rw [hfr]; exact List.mem_cons_self
  have binder : ∀ {y : String}, y ∈ d.b.atomicBinders → BinderSet.Binder d.R d.m d.f d.b y :=
    fun hy => ⟨d.st, hmem, hfm, d.fn, d.j, d.point, d.body, hy⟩
  have hnx : StatementBindings.BinderNames d.R d.m o (some (t, .ref)) :=
    ⟨d.f, d.b, x, binder hxb, saved, hdecl⟩
  simp only [Realized.rootTy, stackRootTy, hfr, List.findSome?_cons, d.point, d.body, Option.bind_some]
  cases hfind : d.b.atomicBinders.find?
      (fun y => d.m.store.root? (.binding d.f.act y) == some (.ref ⟨.state o, []⟩)) with
  | none =>
    have := List.find?_eq_none.mp hfind x hxb
    simp [saved] at this
  | some y =>
    have hy := List.mem_of_find?_eq_some hfind
    have hyv : d.m.store.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩) := by
      simpa using List.find?_some hfind
    have hny : StatementBindings.BinderNames d.R d.m o (d.b.decl? y) := ⟨d.f, d.b, y, binder hy, hyv, rfl⟩
    have e := inv.agree o _ _ hny hnx
    simp [e]

end Kernel
