import Whitefoot.OwnProofs.OpenStateShaped
import Whitefoot.OwnProofs.RowControl

/-!
# Shared state at the boundary of a realized row

The row starts with the fit carried by the incoming step. Its own
`StatesFitAt.openFit` is unavailable while checking what the row leaves.
-/

namespace Kernel.OpenStateRow

open SeqRun
open Hold

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Every saved statement binding of the running frame names a whole state
of its declared type on entry, including the bindings beside the target. -/
theorem entry (d : RowWhole C P Ty) (fit : d.R.OpenFit d.m)
    (types : StatementBindings.BindersTyped d.R d.m) {x : String}
    (hx : x ∈ d.b.openBinders d.j) :
    ∃ t o, d.b.decl? x = some (t, .ref) ∧
      boundState d.m.store d.f.act x = some ⟨.state o, []⟩ ∧
      holdsFitExcept d.R.tc d.m.store t ⟨.state o, []⟩ [] = true := by
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  have head : d.f ∈ d.st.frames := by rw [stack]; exact List.mem_cons_self
  obtain ⟨y, label, member⟩ := OpenStateRootTyped.label_of_opened hx
  have binder := Body.statementBinders_atomic
    (BinderSet.label_binder d.j (Pr.label_lt label) y label) member
  have held := (hold_inv d.runs).sh d.st mem
  rw [stack] at held
  obtain ⟨o, ho, saved⟩ := (OpenStates.holding_split [] held d.point d.body label).1.each x member
  have opened : d.R.OpenIn d.f d.b y :=
    ⟨d.fn, d.j, d.point, d.body, StateLanding.atomic_of_binder binder, label⟩
  have atHead := (fit d.st mem).1
  rw [Strand.awaited_run d.running.2.2.2.2.1] at atHead
  obtain ⟨t, named, whole⟩ := atHead [] d.f callers stack ⟨d.b, y, opened⟩ o ho
  have binding : StatementBindings.BinderNames d.R d.m o (d.b.decl? x) :=
    ⟨d.f, d.b, x, ⟨d.st, mem, head, d.fn, d.j, d.point, d.body, binder⟩, ⟨[], saved⟩, rfl⟩
  exact ⟨t, o, types.agree o _ _ binding named.names, by simp [boundState, saved], whole⟩

/-- The binding types on arrival need the facts at the source of the
incoming step. The destination's row supplies no binding type here. -/
theorem bindingTypes {R : SeqRun C P Ty} {m : Machine P} (here : R.At m)
    (past : ∀ u, R.StrictlyBefore m u → R.Reached u) :
    StatementBindings.BindersTyped R m := by
  rcases here.last with rfl | ⟨u, src, earlier, step⟩
  · exact StatementBindings.typed_start
  · have reached := past u ⟨earlier, m, src, step, .refl _⟩
    exact StatementBindings.typed_step reached (StatementBindings.bindersTyped_reached reached) step

/-- The stack lookup for an open state agrees with the saved declaration,
even when an earlier binding in the search names the same object. -/
theorem rootType (d : RowWhole C P Ty) (types : StatementBindings.BindersTyped d.R d.m)
    {x : String} {t : Ty} {o : ObjId} (hx : x ∈ d.b.openBinders d.j)
    (decl : d.b.decl? x = some (t, .ref))
    (bound : boundState d.m.store d.f.act x = some ⟨.state o, []⟩) :
    d.R.rootTy d.st.frames d.m.store (.state o) = some t := by
  obtain ⟨y, label, member⟩ := OpenStateRootTyped.label_of_opened hx
  have binder := Body.statementBinders_atomic
    (BinderSet.label_binder d.j (Pr.label_lt label) y label) member
  obtain ⟨_, _, saved⟩ := OpenStateRootTyped.boundState_eq bound
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  have head := RowShares.frame_mem d.toRowRun
  have named : StatementBindings.BinderNames d.R d.m o (some (t, .ref)) :=
    ⟨d.f, d.b, x, ⟨d.st, mem, head, d.fn, d.j, d.point, d.body, binder⟩, ⟨[], saved⟩, decl⟩
  cases lookup : d.R.rootTy d.st.frames d.m.store (.state o) with
  | some u =>
    have found := WaitingKept.named_binder (R := d.R) mem (fun _ h => h) lookup
    exact congrArg some (Prod.mk.inj (Option.some.inj (types.agree o _ _ found named))).1
  | none =>
    exfalso
    simp only [SeqRun.rootTy, stackRootTy] at lookup
    have gives := List.findSome?_eq_none_iff.mp lookup d.f head
    simp only [d.point, d.body, Option.bind_some] at gives
    cases found : d.b.atomicBinders.find?
        (fun name => d.m.store.root? (.binding d.f.act name) == some (.ref ⟨.state o, []⟩)) with
    | none =>
      have off := List.find?_eq_none.mp found x binder
      simp [saved] at off
    | some z =>
      have savedZ : d.m.store.root? (.binding d.f.act z) = some (.ref ⟨.state o, []⟩) := by
        simpa using List.find?_some found
      have namedZ : StatementBindings.BinderNames d.R d.m o (d.b.decl? z) :=
        ⟨d.f, d.b, z, ⟨d.st, mem, head, d.fn, d.j, d.point, d.body, List.mem_of_find?_eq_some found⟩,
          ⟨[], savedZ⟩, rfl⟩
      simp [found, types.agree o _ _ namedZ named] at gives

/-- The address checks at an access use the same root types as the row
entry while a statement is open. -/
theorem accessRootTypes (d : RowRun C P Ty) (noBegin : d.node.beginsAtomic = false)
    (x : RowAccess d) : d.R.rootTy d.st.frames x.before = d.R.rootTy d.st.frames d.m.store :=
  d.prefix_invariant (Q := fun u => d.R.rootTy d.st.frames u = d.R.rootTy d.st.frames d.m.store) rfl
    (fun y old => (RowShares.access_types_run d noBegin y).trans old) _
    (Nat.le_of_lt (RowFormedStep.access_index d x)) x.path rfl

/-- An actual handback has a statement open on entry. -/
private theorem handback_label (d : RowWhole C P Ty) {next : P} (ends : d.ctl = .atomicEnd next) :
    ∃ x, d.b.openBinder d.j = some x ∧ d.node.evs.getLast? = some (.atomicEnd x) := by
  obtain ⟨fn, j, b, node, row⟩ := row_facts d.runs d.running d.ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (d.point.symm.trans row.point))
  obtain rfl := Option.some.inj (d.body.symm.trans row.body)
  obtain rfl := Option.some.inj (d.atNode.symm.trans row.hn)
  have edge := row.edge
  rw [ends] at edge
  obtain ⟨⟨k, _, successor⟩, x, last⟩ := edge
  have atomic := hasAtomic_of_end d.atNode last
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  have held := (hold_inv d.runs).sh d.st mem
  rw [stack] at held
  obtain ⟨label, hl⟩ := label_of_sh held d.point d.body atomic
  have open_ := (end_labels row.closed row.edges atomic d.atNode hl row.steps last successor).1
  rw [open_] at hl
  exact ⟨x, congrArg Option.join hl, last⟩

/-- Atomic handback has no accesses of its own and leaves every saved state
binding's content whole. The incoming fit supplies all of that content. -/
theorem handback (d : RowWhole C P Ty) (fit : d.R.OpenFit d.m)
    (types : StatementBindings.BindersTyped d.R d.m) {next : P} (ends : d.ctl = .atomicEnd next) :
    openStateFit d.context d.m.store d.store d.f.act d.node d.ctl = true := by
  obtain ⟨x, opened, last⟩ := handback_label d ends
  have only : d.node.evs = [.atomicEnd x] := StateLanding.alone d (Ev.mem_of_getLast? last) rfl
  have count := d.access_count
  rw [only] at count
  have quiet : RowEvent.accesses d.events = [] := List.length_eq_zero_iff.mp count
  have same := (RowControl.silent_row d.result quiet).1
  unfold openStateFit
  simp only [RowRun.context, ctxAt, opened, last, ends]
  apply List.all_eq_true.mpr
  intro y hy
  have mem : y ∈ d.b.openBinders d.j := by simpa only [Body.openBinders, opened] using hy
  obtain ⟨t, o, decl, bound, whole⟩ := entry d fit types mem
  simpa only [decl, bound, same] using whole

/-- An access outside a state root, or a read of that root, preserves its
contents through the actual row, including its last access. -/
theorem unchanged (d : RowRun C P Ty) (o : ObjId)
    (outside : ∀ x : RowAccess d, x.access.kind ≠ .read → x.access.place.root ≠ .state o) :
    d.store.root? (.state o) = d.m.store.root? (.state o) :=
  d.boundary_invariant (Q := fun u => u.root? (.state o) = d.m.store.root? (.state o)) rfl
    (fun x old => (RowOperands.advance_root x.advance _ (outside x)).trans old) d.finalBoundary

end Kernel.OpenStateRow
