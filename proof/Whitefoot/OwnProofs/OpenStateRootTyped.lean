import Whitefoot.OwnProofs.RowShares

/-!
# Part L4, block D, part 6c2d (#1648): the type of the open state at a row's end

`OpenStateRootTyped` says that, at a row's end, the declared type the stack
gives the object whose state the statement open on entry holds is that
statement binding's declared type. Two facts of the row give it:

* the statement's binding is a valid reference variable of the analysis's state
  on entry, so the entry agreement (`frameAgrees`) types its state: the
  declared type the stack gives the object at the row's start is the binding's
  (`entry_type`);
* the row begins no statement, so it writes no statement binding of any frame
  and the stack's search for the binding that names the object finds the same
  binding at the row's end (`RowShares.boundary_types`).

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

/-- The declared type the stack gives the object of the state a valid reference variable of
the entry state holds, at the row's end, is the variable's declared type. -/
theorem open_state_type_of_valid_entry (d : RowContext C P Ty) {h : Holder Ty} {x : String} {t : Ty}
    {q : Place} (mem : h ∈ d.input.holders) (valid : h.invalid = none) (hname : h.name = x)
    (decl : d.b.decl? x = some (t, .ref)) (hs : boundState d.m.store d.f.act x = some q) :
    d.R.rootTy d.st.frames d.store q.root = some t := by
  obtain ⟨o, hq, saved⟩ := boundState_eq hs
  have root : q.root = .state o := by rw [hq]
  have noBegin := no_begin d mem valid (by rw [hname]; exact saved) root
  exact (congrFun (RowShares.boundary_types d noBegin d.finalBoundary) q.root).trans
    (entry_type d mem valid hname decl hs)

end Row

end OpenStateRootTyped
end Kernel
