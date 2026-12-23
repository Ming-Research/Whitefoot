import Whitefoot.OwnProofs.StepSharesBinds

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

namespace Kernel
namespace StepShares

open RowShares SharesKept

section Named
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {st : Strand P}
  {v : Valuation} {u : Store} {frames : List (Frame P)} {g : Frame P}

/-- A root a typed selection's reference selects has a declared type. -/
theorem selects_typed {tc : TypeCells Ty} {rt : Root → Option Ty} {t : Ty} {h : Held} {ts : List Place} {z : Sel}
    {r : Root} (targets : h.targets = some ts) (sel : h.sel? = some z)
    (typed : RowEdit.selectionTyped tc u rt t z = true) (at' : ExitHistory.Selects ts h.base r) :
    ∃ T, rt r = some T := by
  cases h with
  | owned _ => cases targets
  | ref q =>
    cases targets
    cases sel
    rcases at' with ⟨p, mem, rfl⟩ | ⟨p, eq, _⟩
    · rw [List.mem_singleton.mp mem]
      have address : RowEdit.addressTy tc u rt q = some t := beq_iff_eq.mp typed
      obtain ⟨T, eq, _⟩ := Option.bind_eq_some_iff.mp address
      exact ⟨T, eq⟩
    · cases eq
  | range b es =>
    cases targets
    cases sel
    obtain ⟨_, _, base, _, _, _, elems⟩ := RowEdit.range_types typed
    rcases at' with ⟨p, mem, rfl⟩ | ⟨p, eq, rfl⟩
    · obtain ⟨T, eq, _⟩ := Option.bind_eq_some_iff.mp (elems p mem)
      exact ⟨T, eq⟩
    · have eq : b = p := Option.some.inj eq
      subst p
      obtain ⟨_, address, _⟩ := Option.bind_eq_some_iff.mp base
      obtain ⟨T, eq, _⟩ := Option.bind_eq_some_iff.mp address
      exact ⟨T, eq⟩

omit [Code C P] in
/-- A root one of a frame's references names has a declared type. -/
theorem named_typed (keeps : Keeps R v u frames g) {r : Root} (named : Named R u g r) :
    ∃ T, R.rootTy frames u r = some T := by
  obtain ⟨⟨fn, j, b, a, G, point, body, state, held⟩, prepared⟩ := keeps
  obtain ⟨x, h, ts, root, targets, sel, fn', j', b', a', point', body', state', reads⟩ := named
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  rw [body] at body'
  obtain rfl := Option.some.inj body'
  rw [state] at state'
  obtain rfl := Option.some.inj state'
  obtain ⟨z, hz⟩ := targets_sel targets
  rcases reads with ⟨y, hy, valid, rfl⟩ | ⟨i, y, t, param, rfl⟩
  · obtain ⟨w, hw⟩ := witness_of_shared held hy valid
    have eq : w.held = h := Option.some.inj (hw.1.1.symm.trans root)
    obtain ⟨t, z', _, sel', typed⟩ := RowLastBinding.qualified_parts hw.1.2.2.2.2.1
    rw [eq, hz] at sel'
    have same : z = z' := Option.some.inj sel'
    subst z'
    exact selects_typed targets hz typed sel
  · exact selects_typed targets hz (prepared fn j b point body i y t param h z root hz) sel

/-- A root a lower part of a reached stack types has that type in the whole
stack. -/
theorem taller_types (reach : R.Reached m) (mem : st ∈ m.strands) (suf : frames <:+ st.frames) {r : Root}
    (typed : ∃ T, R.rootTy frames m.store r = some T) :
    R.rootTy st.frames m.store r = R.rootTy frames m.store r := by
  obtain ⟨T, typed⟩ := typed
  rw [typed]
  exact WaitingKept.root_suffix reach mem suf typed

/-- A frame keeps its shared targets in a taller reached stack. -/
theorem taller (reach : R.Reached m) (mem : st ∈ m.strands) (suf : frames <:+ st.frames)
    (wf : rangesWellFormed m.store = true) (keeps : Keeps R v m.store frames g) :
    Keeps R v m.store st.frames g :=
  keeps.kept reach wf (.of_same fun _ => rfl) (fun _ _ => rfl)
    fun _ named => taller_types reach mem suf (named_typed keeps named)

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
  have reached : R.Reached m' :=
    ⟨reach.1, reach.2.1, Reaches.tail (s := StepSource.strand s) reach.2.2.1 hfrom.2.2.2.1, reach.2.2.2⟩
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
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of reach run hres
  obtain ⟨_, _, ev, _, _, _, _, last, calls, _⟩ :=
    callEdge (R := R) (m := m) (f := f) at'.atNode at'.control
  have ordinary := ordinary_of reach at' fun callee i eq => by
    rw [last] at eq
    rw [Option.some.inj eq] at calls
    simp [Ev.callee] at calls
  let row : RowContext C P Ty := contextOf reach hfrom.2.2.2.2.2 run hfr hres at' ordinary
  have outside : StackOrder.ArgumentsOutside A args := by
    rw [actEq]
    exact StackOrder.arguments row.toRowRun
  obtain ⟨k, fa, cb, next, edge, enter, body, quiet, nodup, plain, whole, refs⟩ := rowCallArguments row rfl
  have next : R.nodeOf resume = some (fn, k) := next
  have edge : k ∈ node.succ ∨ node.back = some k := edge
  have enter : R.nodeOf entry = some (fa, 0) := enter
  have body : R.prog[fa]? = some cb := body
  have quiet : node.evs.any Ev.isTailCall = false := quiet
  have refs : ∀ x t, (x, t, BindMode.ref) ∈ cb.params → ∃ v z, (x, v) ∈ args ∧ (entryName x, v) ∈ args ∧
      v.sel? = some z ∧ RowEdit.selectionTyped R.tc store (R.rootTy st.frames store) t z = true := refs
  have after := after_row reach hfrom.2.2.2.2.2 run hfr hres at' ordinary
  have top := StateRuns.top_frame reach run
  have fid : f.act.1 = s :=
    (ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some hs) f
      (by rw [hfr]; exact List.mem_cons_self)).trans sid
  have own := own_strand hfrom strands id
  have memX : X ∈ (commit m1 e).strands := List.mem_of_find?_eq_some own
  have unread : ∀ r, (∀ x, r ≠ .binding A x) → (commit m1 e).store.root? r = store.root? r := by
    intro r free
    rw [stored]
    exact bindArgs_other _ _ _ _ free
  have above : ∀ r, ExitFacts.accessible f.act r → ∀ x, r ≠ .binding A x := by
    intro r acc x eq
    subst eq
    have low : A.2 ≤ f.act.2 := acc.2
    have lt := top.2.2
    rw [top.1] at lt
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
  obtain ⟨G, tops, prepared, keeps, _⟩ := across_row (k := k) hfrom hp hm hfr hres at' ordinary quiet own holding
    (by rw [stack]; exact List.mem_cons_of_mem _ List.mem_cons_self) callerAct callerPoint ended
    (u := (commit m1 e).store) (fun r acc _ => unread r (above r acc)) (by
      intro y held ts root _
      exact (unread (.binding f.act y) (above (.binding f.act y) ⟨rfl, Nat.le_refl _⟩)).trans root)
  have low : R.rootTy (caller :: callers) = R.rootTy st.frames := by
    rw [hfr]
    exact rootTy_top callerAct at'.point callerPoint
  have suf : (caller :: callers) <:+ X.frames := by rw [stack]; exact List.suffix_cons _ _
  have tall : ∀ r, (∃ T, R.rootTy st.frames (commit m1 e).store r = some T) →
      R.rootTy X.frames (commit m1 e).store r = R.rootTy st.frames (commit m1 e).store r := by
    intro r typed
    rw [← low] at typed ⊢
    exact taller_types reached memX suf typed
  refine allShare_step hfrom strands id wf (fun t o ne ho _ r reads => ?_) fun g mem => ?_
  · refine (unread r fun x eq => ?_).trans ((row_unread reach hfrom.2.1 run hfr hres ne ho).root r reads)
    subst eq
    have mine : A.1 = t := reads
    rw [actEq] at mine
    exact ne (mine.symm.trans (top.1.symm.trans fid))
  rw [stack] at mem
  rcases List.mem_cons.mp mem with eq | mem
  · -- the callee, at its function's first node
    rw [eq]
    have calleePoint : R.nodeOf callee.point = some (fa, 0) := by rw [calleeEq]; exact enter
    have calleeAct : callee.act = A := by rw [calleeEq]
    have start := entry_node reached ⟨reached.2.2.1, ended, own, pending, mode, _, stack⟩ calleePoint body
    have types : R.rootTy st.frames (commit m1 e).store = R.rootTy st.frames store := by
      refine rootTy_same fun g hg n => ?_
      refine unread _ (above _ ?_)
      have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some hs)
      rw [hfr] at order hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨rfl, Nat.le_refl _⟩
      · have lower := (List.pairwise_cons.mp order).1 g hg
        exact ⟨lower.1, Nat.le_of_lt lower.2⟩
    obtain ⟨a', G', state, shared⟩ := entry_shares (v := R.val (commit m1 e) callee)
      (rt := R.rootTy X.frames (commit m1 e).store) (act := callee.act) reached body start wf (by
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
            refine of_selects (Z := fun r => ∀ x, r ≠ .binding A x) ⟨fun q hq => ?_, fun q hq => ?_⟩ selects
            · exact away q (List.all_eq_true.mp far.1 q hq)
            · have base : v.base.all (outsideAct A) = true := far.2
              rw [hq] at base
              exact away q base
          have now : RowEdit.selectionTyped R.tc (commit m1 e).store (R.rootTy st.frames (commit m1 e).store) t z =
              true := by
            rw [types]
            exact (RowTail.typed_congr (by cases z <;> exact unread _ free)).trans typed
          exact (selectionTyped_rt (tall _ (selects_typed targets sel now selects)) t).trans now)
    refine ⟨⟨fa, 0, cb, a', G', calleePoint, body, state, shared⟩, ?_⟩
    intro fn' j' b' point' body' i x t param v z root sel
    obtain ⟨ts, targets⟩ := sel_targets sel
    have ne : A ≠ f.act := fun eq => above (.binding A "") (by rw [eq]; exact ⟨rfl, Nat.le_refl _⟩) "" rfl
    have unnamed : tempName "arg" i ∉ args.map Prod.fst := by
      intro mem
      obtain ⟨y, hy, name⟩ := List.mem_map.mp mem
      have no := plain y hy
      rw [name] at no
      have yes : (tempName "arg" i).startsWith "$arg" = true := Creation.argument_name i
      rw [yes] at no
      cases no
    rw [stored, calleeAct] at root
    exact (StateRuns.unbound reach run hres ne (by rw [actEq]; exact StateRuns.fresh_call reach f.origin) unnamed
      ⟨v, ts, root, targets, sel_selects targets sel⟩).elim
  rcases List.mem_cons.mp mem with eq | hg
  · -- the caller, at the node it resumes at
    rw [eq]
    refine ⟨edge_lands (G := G) reach hfrom.2.2.2.1 hs own hfr
      (.inr ⟨callee, _, stack, List.mem_cons_self⟩) callerAct at'.body at'.atNode at'.left callerPoint edge wf
      fun a' state y hy valid kept => ?_, ?_⟩
    · refine shared_of_witnesses fun y' mem' _ => ?_
      rw [List.mem_singleton.mp mem']
      obtain ⟨w, hw⟩ := tops y hy valid ⟨a', state, kept⟩
      have path := output_paths row at'.output y hy w.loc hw.1.2.2.1
      obtain ⟨t, z, _, sel, typed⟩ := RowLastBinding.qualified_parts hw.1.2.2.2.2.1
      refine ⟨w, witness_kept hw path.1 path.2 wf (.of_same fun _ => rfl) (fun _ _ => rfl) fun q hq => ?_⟩
      exact tall _ (selects_typed hw.1.2.1 sel typed
        (hq.elim (fun mem => .inl ⟨q, mem, rfl⟩) fun eq => .inr ⟨q, eq, rfl⟩))
    · have idle : Idle (commit m1 e).store f.act :=
        (Idle.of_empty (row.noPreparedRefs_of_noTail quiet)).kept
          (.of_same fun n => unread _ (above _ ⟨rfl, Nat.le_refl _⟩))
      rw [← callerAct] at idle
      exact idle.prepared
  · refine waiting_lands hfrom hfr own stack hg (List.mem_cons_of_mem _ hg) wf ?_
    have small : Keeps R (R.val m g) (commit m1 e).store (caller :: callers) g :=
      (keeps g hg).types (congrFun low _)
    exact taller reached memX suf wf small

end StepShares
end Kernel
