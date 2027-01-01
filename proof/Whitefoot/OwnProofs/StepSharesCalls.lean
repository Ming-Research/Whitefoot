module

public import Whitefoot.OwnProofs.StepSharesBinds

/-!
# The shared targets across a call

A call's row leaves its arguments bound in a new activation above the frame
that called. The callee starts at its function's first node, where each
reference parameter and its entry copy hold the argument's reference, whose
selection has the parameter's type (`rowCallArguments`,
`SharesKept.entry_shares`). The caller waits at the node it resumes at, and
the frames below it wait as before: no reference of theirs names a root of the
new activation, so each root they name keeps its content and its type in the
taller stack (`taller_types`).
-/

@[expose] public section


namespace Kernel
namespace StepShares

open RowShares SharesKept

section Named
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P} {st : Strand P}
  {v : Valuation} {u : Store} {frames : List (Frame P)} {g : Frame P}

/-- A root a lower part of a reached stack types has that type in the whole
stack. -/
theorem taller_types {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m)
    (binders : StatementBindings.BindersTyped R m) (mem : st ∈ m.strands) (suf : frames <:+ st.frames) {r : Root}
    (typed : ∃ T, R.rootTy frames m.store r = some T) :
    R.rootTy st.frames m.store r = R.rootTy frames m.store r := by
  obtain ⟨T, typed⟩ := typed
  rw [typed]
  exact WaitingKept.root_suffix_of_typed reach binders mem suf typed

/-- A frame keeps its shared targets in a taller reached stack. -/
theorem taller {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m)
    (binders : StatementBindings.BindersTyped R m) (mem : st ∈ m.strands) (suf : frames <:+ st.frames)
    (wf : rangesWellFormed m.store = true) (keeps : Keeps R v m.store frames g) :
    Keeps R v m.store st.frames g :=
  keeps.kept reach wf (.of_same fun _ => rfl) (.of_all fun _ => rfl) (fun _ _ _ => rfl) fun _ _ typed => taller_types reach binders mem suf typed

end Named

/-- A row that calls. -/
theorem _root_.Kernel.callEntryShares : CallEntryShares := by
  intro C P Ty _ _ R m m' s st f callers store evs entry args dests resume hfrom hp hm hfr hres ended
  suffices all : R.AllShare m' from all ended
  have reach := hfrom.1
  have live := live_of hfrom
  have hs := hfrom.2.2.1
  have shares := hfrom.2.2.2.2.1
  have run := running_of hfrom hp hm hfr
  have sid := ExitOthers.strand_id hs
  have reached := hfrom.next_reached
  have binders := StatementBindings.typed_step (src := .strand s) reach
    (StatementBindings.bindersTyped_reached reach) hfrom.goes
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  have stored := call_store step
  have strands := Strands.call_strands step
  rw [Machine.afterRow_strands, Machine.afterRow_counts] at strands
  rw [Machine.afterRow_store, Machine.afterRow_counts] at stored
  obtain ⟨A, actEq⟩ : ∃ A : ActId, A = (f.origin, (m.counts f.origin).acts) := ⟨_, rfl⟩
  rw [← actEq] at strands stored
  have stored : (commit m1 e).store = bindArgs store A args := stored
  obtain ⟨callee, calleeEq⟩ : ∃ c : Frame P, c = { point := entry, act := A, dests, origin := f.origin } := ⟨_, rfl⟩
  obtain ⟨caller, callerEq⟩ : ∃ c : Frame P, c = { f with point := resume } := ⟨_, rfl⟩
  obtain ⟨X, strands, id, holding, pending, mode, stack⟩ : ∃ X : Strand P,
      (commit m1 e).strands = Strands.setL m.strands X ∧ X.id = s ∧ X.holding = st.holding ∧ X.pending = [] ∧
        X.mode = .run ∧ X.frames = callee :: caller :: callers := by
    rw [calleeEq, callerEq]
    exact ⟨_, strands, sid, rfl, hp, hm, rfl⟩
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of_outside reach run hres
  obtain ⟨_, _, ev, _, _, _, _, last, calls, _⟩ :=
    callEdge (R := R) (m := m) (f := f) at'.atNode at'.control
  let row : RowDone C P Ty := contextOf reach hfrom.2.2.2.2.2.1 run hfr hres at'
  have outside : StackOrder.ArgumentsOutside A args := by
    rw [actEq]
    exact StackOrder.arguments row.toRowWhole
  obtain ⟨k, fa, cb, next, edge, enter, body, _, nodup, whole, refs⟩ := rowCallArguments row rfl
  have next : R.nodeOf resume = some (fn, k) := next
  have edge : k ∈ node.succ ∨ node.back = some k := edge
  have enter : R.nodeOf entry = some (fa, 0) := enter
  have body : R.prog[fa]? = some cb := body
  have refs : ∀ x t, (x, t, BindMode.ref) ∈ cb.params → ∃ v z, (x, v) ∈ args ∧ (entryName x, v) ∈ args ∧
      v.sel? = some z ∧ argPlaced R.tc store (R.rootTy st.frames store) cb x t z = true := refs
  have after := after_row reach hfrom.2.2.2.2.2.1 run hfr hres at'
    (at'.unbegun fun _ _ _ eq => by cases eq)
  have here : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have head : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have lt := StackOrder.above reach here head
  have fid : R.order.home f.act.1 = s :=
    (ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some hs) f
      (by rw [hfr]; exact List.mem_cons_self)).trans sid
  have own := own_strand hfrom strands id
  have memX : X ∈ (commit m1 e).strands := List.mem_of_find?_eq_some own
  have unread : ∀ r, (∀ x, r ≠ .binding A x) → (commit m1 e).store.root? r = store.root? r := by
    intro r free
    rw [stored]
    exact bindArgs_other _ _ _ _ free
  have above : ∀ r, ExitFacts.accessible R.order f.act r → ∀ x, r ≠ .binding A x := by
    intro r acc x eq
    subst eq
    have low : R.order.rank A ≤ R.order.rank f.act := acc.le
    rw [actEq] at low
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt low lt)
  have wf : rangesWellFormed (commit m1 e).store = true := by
    rw [stored]
    refine List.all_eq_true.mpr fun z hz => ?_
    rcases bindArgs_roots store _ args z hz with old | ⟨x, held, hx, rfl⟩
    · exact List.all_eq_true.mp after.ranges z old
    · exact whole _ hx _
  have callerPoint : R.nodeOf caller.point = some (fn, k) := by rw [callerEq]; exact next
  have callerAct : caller.act = f.act := by rw [callerEq]
  obtain ⟨G, tops, apart, keeps, _⟩ := across_row (k := k) hfrom hp hm hfr hres at'
    (fun _ _ _ eq => by cases eq) own holding
    (by rw [stack]; exact List.mem_cons_of_mem _ List.mem_cons_self) callerAct callerPoint ended
    (u := (commit m1 e).store) (fun r _ acc _ => unread r (above r acc)) (fun _ => rfl) (by
      intro y held ts root _
      exact (unread (.binding f.act y) (above (.binding f.act y) ExitFacts.accessible.self)).trans root)
  have low : R.rootTy (caller :: callers) = R.rootTy st.frames := by
    rw [hfr]
    exact rootTy_top callerAct at'.point callerPoint
  have suf : (caller :: callers) <:+ X.frames := by rw [stack]; exact List.suffix_cons _ _
  have tall : ∀ r, (∃ T, R.rootTy st.frames (commit m1 e).store r = some T) →
      R.rootTy X.frames (commit m1 e).store r = R.rootTy st.frames (commit m1 e).store r := by
    intro r typed
    rw [← low] at typed ⊢
    exact taller_types reached binders memX suf typed
  refine allShare_step hfrom strands id wf (fun t o ne ho _ r reads => ?_)
    (fun t o _ before => FrozenFrames.step_kept hfrom t o before) fun g mem => ?_
  · refine (unread r fun x eq => ?_).trans ((row_unread reach hfrom.2.1 run hfr hres ne ho).root r reads)
    subst eq
    have mine : R.order.home A.1 = t := reads
    rw [actEq] at mine
    exact ne (mine.symm.trans ((StackOrder.frameOrigin reach here f head).trans fid))
  rw [stack] at mem
  rcases List.mem_cons.mp mem with eq | mem
  · -- the callee, at its function's first node
    rw [eq]
    have calleePoint : R.nodeOf callee.point = some (fa, 0) := by rw [calleeEq]; exact enter
    have calleeAct : callee.act = A := by rw [calleeEq]
    have start := hfrom.entryNodes ended own pending mode stack calleePoint body
    have types : R.rootTy st.frames (commit m1 e).store = R.rootTy st.frames store := by
      refine rootTy_same fun g hg n => ?_
      refine unread _ (above _ ?_)
      have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some hs)
      rw [hfr] at order hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ExitFacts.accessible.self
      · have lower := (List.pairwise_cons.mp order).1 g hg
        exact ⟨lower.1, .inr lower.2⟩
    obtain ⟨a', G', state, shared⟩ := entry_shares (v := R.val (commit m1 e) callee)
      (rt := R.rootTy X.frames (commit m1 e).store) (act := callee.act) (SeqRun.bodyChecks_of_realizes reached.1) body start wf (by
        intro x t param
        obtain ⟨v, z, one, two, sel, typed⟩ := refs x t param
        refine ⟨v, z, ?_, ?_, sel, ?_⟩
        · rw [stored, calleeAct]
          exact bindArgs_root nodup one
        · rw [stored, calleeAct]
          exact bindArgs_root nodup two
        · obtain ⟨ts, targets⟩ := sel_targets sel
          have far := outside _ one ts targets
          have away : ∀ q : Place, outsideAct A q = true → ∀ x, q.root ≠ .binding A x := by
            intro q out x eq
            simp [outsideAct, eq] at out
          have selects := sel_selects targets sel
          have free : ∀ x, selRoot z ≠ .binding A x := by
            exact of_points (Z := fun r => ∀ x, r ≠ .binding A x)
              ⟨fun q hq => away q (List.all_eq_true.mp far.1 q hq),
                fun q hq => away q (List.all_eq_true.mp far.2 q hq)⟩ (.inl selects)
          have now : argPlaced R.tc (commit m1 e).store (R.rootTy st.frames (commit m1 e).store) cb x t z = true := by
            rw [types]
            exact (arg_moved rfl (unread _ free)).trans typed
          cases side : z.storage.root.isFrozen with
          | true => exact Bool.or_eq_true_iff.mpr (.inl side)
          | false => exact (arg_moved (tall _ (selects_typed targets sel (arg_placed side now) selects)) rfl).trans now) (by
        rw [stored, calleeAct]
        have free : ∀ x v, (Root.binding A x, v) ∉ store.roots := by
          intro x v old
          have none : store.root? (.binding A x) = none := StatementBindings.fresh_root reach hres (fun inside => by
            rw [actEq] at inside
            exact Nat.lt_irrefl _ (reach.2.2.1.placed.2.2.number _ inside)) x
          unfold Store.root? at none
          have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp none) _ old
          simp at no
        exact row.calleeKeysApart rfl enter body free outside)
    exact ⟨fa, 0, cb, a', G', calleePoint, body, state, shared⟩
  rcases List.mem_cons.mp mem with eq | hg
  · -- the caller, at the node it resumes at
    rw [eq]
    refine edge_lands (G := G) reach hfrom.carries hfrom.goes hfrom.goes_on hs own hfr
      (.inr ⟨callee, _, stack, List.mem_cons_self⟩) callerAct at'.body at'.atNode at'.left callerPoint edge wf
      (fun a' state y hy valid kept => ?_) apart
    exact (tops y hy valid ⟨a', state, kept⟩).kept (fun _ => rfl) (output_paths row at'.output y hy) wf
      (.of_same fun _ => rfl) (.of_all fun _ => rfl) (fun _ _ _ => rfl) fun r _ typed => tall r typed
  · refine waiting_lands hfrom hfr own stack hg (List.mem_cons_of_mem _ hg) wf ?_
    have small : Keeps R (R.val m g) (commit m1 e).store (caller :: callers) g :=
      (keeps g hg).types (congrFun low _)
    exact taller reached binders memX suf wf small

end StepShares
end Kernel
