module

public import Whitefoot.OwnProofs.RowShares
public import Whitefoot.OwnProofs.StatementBindingsTyped

/-!
# Part L4, block D, part 6c2d (#1648, #1620): the type of the open state at a row's end

`OpenStateRootTyped` says that, at a row's end, the declared type the stack
gives the object whose state the statement open on entry holds is that
statement binding's declared type. Two facts give it:

* the row begins no statement, since its node is inside one, so it writes no
  statement binding of any frame and the stack's search for the binding that
  names the object finds the same binding at the row's end
  (`RowShares.boundary_types`);
* at the row's start, every statement binding on the stack that names the
  object is declared alike (`StatementBindings.bindersTyped_reached`), so the
  first one the search finds is declared as the open statement's binding.

The second fact is one of the whole run, not of the row: the analysis's state on
entry need not hold the open statement's binding valid, and
the entry agreement then says nothing of its type. A forward predecessor that
no forward label reaches has no binding, so the join into a node inside the
statement holds it invalid (`Fixtures/OpenBinderDeadPredecessor.lean`).
-/

@[expose] public section


namespace Kernel
namespace OpenStateRootTyped

section Places

variable {Ty : Type} [DecidableEq Ty]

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

omit [DecidableEq Ty] in
/-- The statement open on entry to a node is the one the pass labels it with. -/
theorem label_of_open {b : Body Ty} {j : Nat} {x : String} (hopen : b.openBinder j = some x) :
    (b.opensOnEntry[j]?).bind id = some (some x) := by
  unfold Body.openBinder at hopen
  revert hopen
  cases b.opensOnEntry[j]? with
  | none => simp
  | some l =>
    cases l with
    | none => simp
    | some l' => cases l' <;> simp

omit [DecidableEq Ty] in
/-- A binding open on entry to a node is one of the statement the pass labels the node with. -/
theorem label_of_opened {b : Body Ty} {j : Nat} {x : String} (hopen : x ∈ b.openBinders j) :
    ∃ y, (b.opensOnEntry[j]?).bind id = some (some y) ∧ x ∈ b.statementBinders y := by
  unfold Body.openBinders at hopen
  split at hopen
  · rename_i y opens
    exact ⟨y, label_of_open opens, hopen⟩
  · cases hopen

end Places

section Row

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The node of a row inside an open statement begins none. -/
theorem open_no_begin (d : RowInput C P Ty) {x : String}
    (label : (d.b.opensOnEntry[d.j]?).bind id = some (some x)) : d.node.beginsAtomic = false := by
  have formed := nodeFormed_of_programFormed d.reached.1.2.1 d.nodeAtRow
  have quiet := Guards.open_label (Hold.closed_of_form d.reached.1.2.1 d.body) d.atWhole label formed
  cases hb : d.node.beginsAtomic with
  | false => rfl
  | true =>
    unfold Node.beginsAtomic at hb
    obtain ⟨e, he, hbe⟩ := List.any_eq_true.mp hb
    cases e
    case atomicBegin y h g => exact ((quiet _ (d.mem_whole he)).1 y h g rfl).elim
    all_goals simp at hbe

/-- A state open on entry to the running frame's node is the whole state of the
object a statement binding of the body references. -/
theorem opened_binding (d : RowRun C P Ty) {l : Place} (mem : l ∈ d.b.openState d.j d.m.store d.f.act) :
    ∃ x o, x ∈ d.b.openBinders d.j ∧ x ∈ d.b.atomicBinders ∧ boundState d.m.store d.f.act x = some l ∧
      l = ⟨.state o, []⟩ ∧ d.m.store.root? (.binding d.f.act x) = some (.ref ⟨.state o, []⟩) := by
  obtain ⟨x, hx, bound, o, eq, saved⟩ := Body.mem_openState mem
  obtain ⟨z, label, hz⟩ := label_of_opened hx
  exact ⟨x, o, hx, Body.statementBinders_atomic (BinderSet.label_binder d.j (Pr.label_lt label) z label) hz,
    bound, eq, saved⟩

end Row

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The binding types on arrival need the facts at the source of the
incoming step. The destination's row supplies no binding type here. -/
theorem bindingTypes {R : SeqRun C P Ty} {m : Machine P} (here : R.At m)
    (past : ∀ u, R.StrictlyBefore m u → R.Reached u) :
    StatementBindings.BindersTyped R m := by
  rcases here.last with rfl | ⟨u, src, earlier, step⟩
  · exact StatementBindings.typed_start
  · have reached := past u ⟨earlier, m, src, step, .refl _⟩
    exact StatementBindings.typed_step reached (StatementBindings.bindersTyped_reached reached) step

end OpenStateRootTyped

open OpenStateRootTyped in
/-- At a row's end, the declared type the stack gives the object whose state the statement
open on entry holds is that statement binding's declared type. -/
theorem openStateRootTypedFromInput :
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowInput C P Ty) (x : String) (t : Ty) (q : Place),
    x ∈ d.b.openBinders d.j → d.b.decl? x = some (t, .ref) → boundState d.m.store d.f.act x = some q →
    d.R.rootTy d.st.frames d.store q.root = some t := by
  intro C P Ty _ _ d x t q hopen hdecl hs
  obtain ⟨o, hq, saved⟩ := boundState_eq hs
  subst hq
  obtain ⟨z, label, hz⟩ := label_of_opened hopen
  have hxb : x ∈ d.b.atomicBinders :=
    Body.statementBinders_atomic (BinderSet.label_binder d.j (Pr.label_lt label) z label) hz
  show d.R.rootTy d.st.frames d.store (.state o) = some t
  refine (congrFun (RowShares.boundary_types d (open_no_begin d label) d.finalBoundary) (.state o)).trans ?_
  have inv := bindingTypes d.runs.2.2.1 d.past
  have hmem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  obtain ⟨rest, hfr⟩ := d.running.2.2.2.2.2
  have hfm : d.f ∈ d.st.frames := by rw [hfr]; exact List.mem_cons_self
  have binder : ∀ {y : String}, y ∈ d.b.atomicBinders → BinderSet.Binder d.R d.m d.f d.b y :=
    fun hy => ⟨d.st, hmem, hfm, d.fn, d.j, d.point, d.body, hy⟩
  have hnx : StatementBindings.BinderNames d.R d.m o (some (t, .ref)) :=
    ⟨d.f, d.b, x, binder hxb, ⟨[], saved⟩, hdecl⟩
  simp only [SeqRun.rootTy, stackRootTy, hfr, List.findSome?_cons, d.point, d.body, Option.bind_some]
  cases hfind : d.b.atomicBinders.find?
      (fun y => d.m.store.root? (.binding d.f.act y) == some (.ref ⟨.state o, []⟩)) with
  | none =>
    have := List.find?_eq_none.mp hfind x hxb
    simp [saved] at this
  | some y =>
    have hy := List.mem_of_find?_eq_some hfind
    have hyv : d.m.store.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩) := by
      simpa using List.find?_some hfind
    have hny : StatementBindings.BinderNames d.R d.m o (d.b.decl? y) := ⟨d.f, d.b, y, binder hy, ⟨[], hyv⟩, rfl⟩
    have e := inv.agree o _ _ hny hnx
    simp [e]

theorem openStateRootTyped : OpenStateRootTyped := by
  intro C P Ty _ _ d
  exact openStateRootTypedFromInput C P Ty d.toInput

end Kernel
