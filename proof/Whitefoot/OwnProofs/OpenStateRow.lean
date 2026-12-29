import Whitefoot.OwnProofs.OpenStateShaped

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
