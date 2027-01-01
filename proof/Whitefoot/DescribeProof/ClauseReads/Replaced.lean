module

public import Whitefoot.ViewsProof.ReadApart
public import Whitefoot.DescribeProof.ClauseReads.Begins
public import Whitefoot.DescribeProof.EntryReceived
public import Whitefoot.OwnProofs.StartBegun
public import Whitefoot.OwnProofs.TailSteps

/-!
# The first running frame after a self transfer

The replacing activation has a write selection of its own, read from its
entry copies. Cleanup may separate that reading from the row that checked
the arguments. The caller's original write boundary continues to be tracked
separately by `Ongoing.At.along`.
-/

@[expose] public section


namespace Kernel.CallWrites

variable {C P Ty : Type} [Code C P] {R : Realized C P Ty}

/-- Track the activation starting at readiness, with the actual waiting
frames and held objects. -/
def replacing (R : Realized C P Ty) (m : Machine P) (s : StrandId) (st : Strand P) (g : Frame P)
    (below : List (Frame P)) (fn : Nat) (b : Body Ty) : Ongoing R.run where
  call := ⟨s, below.length, g.act, fn⟩
  rising := fun _ _ _ lt => lt
  body := b
  chosen := fun c => c ∈ writeEntryPlaces m.store b g.act
  held := st.holding
  below := below

variable [DecidableEq Ty]

theorem replacing_at {m : Machine P} {s : StrandId} {st : Strand P} {g : Frame P}
    {below : List (Frame P)} {fn : Nat} {b : Body Ty}
    (reach : R.run.Reached m) (run : RunningFrame R.code R.env m s st g)
    (stack : st.frames = g :: below) (point : R.nodeOf g.point = some (fn, 0))
    (body : R.prog[fn]? = some b) :
    (replacing R m s st g below fn b).At m := by
  have found := run.2.2.1
  have mem := List.mem_of_find?_eq_some found
  refine ⟨body, ⟨within_writes, ⟨st, found, [], g, below, stack, rfl, fun _ h => (by cases h),
    ?_, rfl, 0, point⟩, ?_⟩, rfl, Ongoing.drops_empty found run.2.2.2.1,
    st, [], g, found, stack, rfl, fun _ h => (by cases h), fun _ => rfl, ?_⟩
  · intro f hf eq
    have order := StackOrder.activationOrder reach mem
    rw [stack] at order
    have lt := ((List.pairwise_cons.mp order).1 f hf).2
    change f.act = g.act at eq
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  · intro y hy ne f hf eq
    have id := ExitHistory.frame_ids reach run.2.1 hy f hf
    change f.act = g.act at eq
    rw [eq, ExitHistory.frame_ids reach run.2.1 mem g (by rw [stack]; simp), ExitOthers.strand_id found] at id
    exact ne id.symm
  · intro k d ws p v mode
    rw [run.2.2.2.2.1] at mode
    cases mode

/-- The call can be followed by scope exits. Compare the reads at its own
boundary, then transport the selections across those exits. -/
theorem tail_apart {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowDone C P Ty)
    {entry : P} {bindings : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (ctl : d.ctl = .tail entry bindings rel)
    {j : Nat} {x : String} {t : Ty} {v : Held} {ts : List Place}
    (param : d.b.params[j]? = some (x, t, .ref))
    (passed : (entryName x, v) ∈ bindings) (ht : v.targets = some ts)
    (compare : ∀ pre post ws dest args, d.node.evs = pre ++ .call d.fn args ws dest true :: post →
      (∀ (i : Nat) (a : RPlace Ty), args[i]? = some (.ref a) → ∃ r, r ∈ resolve (d.captures pre).input a) →
      ReadApart d.context (d.captures pre).input d.b args 0 j) :
    ∀ f ∈ d.b.row, f.cat = .writes → ∀ u, (entryName f.path.param, u) ∈ bindings →
      ∀ c ∈ heldRowPlaces f.path (some u),
        (∀ q ∈ ts, machineRel.properPrefix c q = false) ∧ ∀ q ∈ v.support.places, c.covers q = false := by
  obtain ⟨pre, post, ws, dest, eargs, events, exits, _, call, _⟩ := d.checkedTail ctl
  let act := (d.f.origin, (d.m.counts d.f.origin).acts)
  have outside := StackOrder.arguments d.toRowWhole
  rw [ctl] at outside
  have fresh : ∀ y u, (Root.binding act y, u) ∉ d.store.roots := by
    intro y u old
    have none : d.store.root? (.binding act y) = none :=
      StatementBindings.fresh_root d.reached d.ran (fun inside =>
        Nat.lt_irrefl _ (d.reached.2.2.1.placed.2.2.number _ inside)) y
    unfold Store.root? at none
    have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp none) _ old
    simp at no
  have bind := TailSteps.entry_bindings (d := d) ctl fresh
  have whole := d.tailRanges ctl
  obtain ⟨G, sh⟩ := d.shared
  have hp : pre <+: d.node.evs := ⟨_, events.symm⟩
  obtain ⟨before, prior, cut⟩ := d.toRowRun.boundary_exists pre hp
  obtain ⟨facts, roots⟩ := d.comparisonAt cut
  have good := RowEdit.prefix_good (d := d.toRowRun) hp
  have shared := d.sharedAt sh.1 cut
  have located : ∀ (i : Nat) (a : RPlace Ty), eargs[i]? = some (.ref a) → ∃ r, r ∈ resolve (d.captures pre).input a := by
    intro i a actual
    obtain ⟨x, t, param⟩ : ∃ x t, d.b.params[i + 0]? = some (x, t, .ref) := by
      have typed := call.typed
      simp only [argsTyped, Bool.and_eq_true, beq_iff_eq] at typed
      have here := List.all_eq_true.mp typed.2 i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp actual).1)
      rw [actual] at here
      cases p : d.b.params[i + 0]? with
      | none =>
        rw [p] at here
        cases here
      | some z =>
        obtain ⟨x, t, mode⟩ := z
        cases mode with
        | own =>
          rw [p] at here
          cases here
        | ref => exact ⟨x, t, rfl⟩
    obtain ⟨_, _, k, a', eq, actual', _, arg, _⟩ := call.atParam bind param
    obtain rfl : i = k := by omega
    obtain rfl : a = a' := Arg.ref.inj (Option.some.inj (actual.symm.trans actual'))
    obtain ⟨_, r, _, hr, _⟩ := arg.location
    exact ⟨r, hr⟩
  have read := compare pre post ws dest eargs events located
  obtain ⟨v', hm, i, a, eq, actual, typed, arg, _⟩ := call.atParam bind param
  obtain rfl : j = i := by omega
  obtain ⟨w, one, two, _⟩ := entry_pair bind.names bind.copies (List.mem_of_getElem? param)
  obtain rfl : v = w := Option.some.inj ((bind.lookup passed).symm.trans (bind.lookup two))
  obtain rfl : v = v' := Option.some.inj ((bind.lookup one).symm.trans (bind.lookup hm))
  obtain ⟨nd, valid⟩ := (call.origin actual typed arg).ready good
  obtain ⟨z, hz, _⟩ := arg.walk.concrete
  have final := arg.formed.trans hz
  have away := d.tailAway ctl hm hz
  have cross : CrossesOutside d a := fun q hq => d.tailSelectors ctl hm hz q (by
    rw [arg.keys]
    exact List.mem_append_right _ hq)
  have formed := ((call.origin actual typed arg).outer final away cross).formedAt (d.tailAgree events exits cut)
    final away cross
  have wf := RowBinding.boundary_ranges (d := d.toRowContext.toInput) cut
  obtain ⟨sibs, located⟩ := RowComparison.operand (c := d.context) good shared wf nd valid formed
  have sel : ts = z.places ∧ v.base = z.base? := by
    have parts := RowFormedStep.held_parts hz
    exact ⟨Option.some.inj (ht.symm.trans parts.1), parts.2⟩
  have keys := TailSteps.keys_apart (d := d) ctl bind outside
  intro f inRow cat w₀ copied c hc
  obtain ⟨k, a', w, row, copy, _⟩ :=
    call.rowActual (e := f) bind (rowParameter (reached_rows d.reached) (List.mem_of_getElem? d.body) inRow)
  obtain rfl : w₀ = w := Option.some.inj ((bind.lookup copied).symm.trans copy)
  have written := row.substituted inRow
  rw [cat] at written
  obtain ⟨t₂, param₂, typed₂⟩ := row.param
  suffices both : (∀ q ∈ ts, machineRel.properPrefix c q = false) ∧
      ∀ b, v.base = some b → c.covers b = false by
    refine ⟨both.1, fun q hq => ?_⟩
    rcases List.mem_append.mp hq with base | key
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp base
      exact both.2 b (Option.mem_toList.mp hb)
    · exact (keys q ⟨(x, t, .ref), List.mem_of_getElem? param, v, bind.lookup passed, key⟩).2 f inRow cat c
        (by rw [copy]; exact hc)
  by_cases eq : k = j
  · subst eq
    have name := (Prod.mk.inj (Option.some.inj (param₂.symm.trans param))).1
    rw [name] at copy
    have same : w₀ = v := Option.some.inj (copy.symm.trans (bind.lookup passed))
    rw [same] at hc
    exact below_passed (fun r => whole _ passed r) ht hc
  · have plain := TailSteps.write_unfrozen (d := d) ctl bind inRow cat (by rw [bind.lookup copied]; exact hc)
    cases side : z.inFrozen with
    | true =>
      -- What the row writes lies in no frozen value.
      have proper := RowComparison.noProper (RowComparison.beside_frozen plain sibs side)
      exact ⟨fun q hq => ov_unfrozen plain (proper.1 c (List.mem_singleton_self _) q (sel.1 ▸ hq)),
        fun b hb => ov_unfrozen plain (proper.2 c (List.mem_singleton_self _) b (sel.2.symm.trans hb))⟩
    | false =>
    obtain ⟨r, hr, right⟩ := located side
    have dr := RowComparison.argumentSuffix (c := d.context) good nd hr
    obtain ⟨l, hl, y, hy, left⟩ := row.operand call good shared wf
      (TailSteps.formed_before (d := d) ctl events exits bind call cut f k a' w₀ row) hc plain
    obtain ⟨nd', _⟩ := (call.origin row.actual typed₂ row.selection).ready good
    have dl := RowComparison.extendSuffix (RowComparison.argumentSuffix (c := d.context) good nd' hl) f.path.steps
    obtain ⟨extra, judged⟩ := read.judged k _ a written eq actual (l.extend (f.path.steps.map RowStep.toStepR))
      (by rw [RowComparison.resolve_row_subst]; exact List.mem_map_of_mem hl) r hr
    have proper := RowComparison.cutNoProper (c := d.context) facts roots (fun p q answer => d.grounded p q answer)
      (StatesApart.at_boundary d.toRowContext.toInput cut) read.order left right dl dr judged
    exact ⟨fun q hq => ov_unfrozen plain (proper.1 c hy q (sel.1 ▸ hq)),
      fun b hb => ov_unfrozen plain (proper.2 c hy b (sel.2.symm.trans hb))⟩

end Kernel.CallWrites

namespace Kernel.ViewsProof

/-- Recover the callee from the marked event itself. Its argument and row
checks are independent of the mark, but the source node must be a tail. -/
theorem tail_read_apart {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}
    {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap}
    (va : ViewsAgree tc pr bodies prog states vm) (limit : coarseCallsOk prog states = true)
    {fn j : Nat} {b : Body T} {node : Node T} (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node)
    {st : AState T} {args : List (Arg T)} {ws : List (RPlace T)} {dest : List String}
    (he : Ev.call fn args ws dest true ∈ node.evs)
    (arg : argumentsAt tc bodies prog states vm fn (ctxAt tc (pr fn) b j) st (.call fn args ws dest true) = true)
    {callee : Boundary T K} (calls : boundaryOf prog (vm.name fn) = some callee)
    (appends : ∀ f v n o, viewAt prog states vm fn j = some (f, v, n, o) →
      ∀ (a : CodePath) (ss : List RStep) l, ss.any RStep.isBelow = false →
        o.resolve { a with steps := a.steps ++ ss } = some l →
        ∃ l' ts, o.resolve a = some l' ∧ l = l'.extend ts ∧ ts.length = ss.length)
    (written : callee.NamesNoSummary)
    (located : ∀ (i : Nat) (p : RPlace T), args[i]? = some (.ref p) → ∃ r, r ∈ resolve st p)
    {rd : ContractRead} (hrd : rd ∈ callee.contractReads)
    (physical : rd.read.isCapturedLength callee.params = false) {i : Nat} (idx : callee.params.findIdx? (·.name == rd.read.param) = some i) :
    CallWrites.ReadApart (ctxAt tc (pr fn) b j) st b args 0 i := by
  obtain ⟨f, v, n, o, site, boundary, ca⟩ := call_at arg (g := fn) (args := args) (off := 0) rfl
  have view : viewAt prog states vm fn j = some (f, v, n, o) := ca.1.view
  have same := same_node (clauses va.program).nodes hb hn he view
  have named : site.callee = vm.name fn := by
    have makes := ca.1.makes
    cases at' : v.node n with
    | tail s facts =>
      rw [at'] at same makes
      obtain rfl : s = site := Option.some.inj makes
      unfold sameNode at same
      dsimp only at same
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp same).1).1).2
    | call s dests => rw [at'] at same; cases same
    | _ => rw [at'] at makes; cases makes
  have checked : argumentsAt tc bodies prog states vm fn (ctxAt tc (pr fn) b j) st
      (.call fn args ws dest false) = true := arg
  exact readApart_of_views (callee := callee) (e := .call fn args ws dest false) (fa := fn) (ws := ws) (j₀ := i)
    va limit hb hn checked rfl hb view ca.1.makes (by rw [named]; exact calls)
    (appends f v n o view) written located (.inr ⟨rd, hrd, physical, rfl⟩) idx

end Kernel.ViewsProof

namespace Kernel.ClauseReads

open DescribeProof CallWrites

/-- A self-tail row supplies the same argument and row checks used for
a physical return. The reference roots used for the write selection come
from the first ready machine, after all pending work. -/
theorem replacement_checked {C Ty : Type} [Code C SourcePt] [DecidableEq Ty] {A : Realized C SourcePt Ty}
    {made m : Machine SourcePt} {s : StrandId} {st y : Strand SourcePt} {f g : Frame SourcePt}
    {callers below : List (Frame SourcePt)} {store : Store} {events : List RowEvent}
    {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (before : A.run.Reached made) (history : A.run.AgreedRun made)
    (row : RanRow A.code made s st f callers store events (.tail g.point args rel))
    (after : A.run.Reached m) (running : RunningFrame A.code A.env m s y g)
    (stack : y.frames = g :: below)
    (received : EntryRows.Received m store g.act args) :
    ∃ fn b, A.prog[fn]? = some b ∧ A.nodeOf g.point = some (fn, 0) ∧
      ReadyArgs (replacing A m s y g below fn b) m store args ∧
      Checked (replacing A m s y g below fn b) store args (A.run.rootTy st.frames store) := by
  obtain ⟨live, z, found, _, pending, mode, _⟩ := row.ready
  obtain rfl := Option.some.inj (row.found.symm.trans found)
  have run : A.run.Running made s st f :=
    ⟨⟨before.2.2.1, rfl, Realized.run_calm⟩, live, row.found, pending, mode, callers, row.frames⟩
  have ran : A.run.result made st f = .ok store events (.tail g.point args rel) := row.ran
  obtain ⟨fn, j, b, node, a, left, at'⟩ := SharesKept.at_of before run ran
  let d := SharesKept.contextOf before history run row.frames ran at'
  have ctl : d.ctl = .tail g.point args rel := rfl
  have enter : A.nodeOf g.point = some (fn, 0) := TailSteps.enters (d := d) ctl
  have under := replacing_at after running stack enter at'.body
  have ready := received.readyArgs under rfl after running rfl
  have free : ∀ x v, (Root.binding g.act x, v) ∉ store.roots := by
    intro x v old
    have none := received.bindings.fresh x
    unfold Store.root? at none
    have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp none) _ old
    simp at no
  have bind := TailSteps.entry_bindings (d := d) ctl free
  have values := (d.tailValues rowBoundarySelected ctl).1
  have outside : StackOrder.ArgumentsOutside g.act args := by
    intro z mem ts targets
    have named : z.1 ∈ d.b.boundNames := by rw [← bind.names]; exact List.mem_map.2 ⟨_, mem, rfl⟩
    obtain ⟨name, copy⟩ : ∃ name, (entryName name, z.2) ∈ args := by
      rcases bound_name_cases named with ⟨t, param⟩ | ⟨name, t, param, eq⟩
      · obtain ⟨v, owned, _⟩ := values.owned _ t param
        rw [Option.some.inj ((bind.lookup (show (z.1, z.2) ∈ args from mem)).symm.trans (bind.lookup owned))] at targets
        cases targets
      · obtain ⟨v, one, two, _⟩ := entry_pair bind.names bind.copies param
        have held : (z.1, v) ∈ args := eq.elim (fun eq => eq.symm ▸ one) (fun eq => eq.symm ▸ two)
        have same := Option.some.inj ((bind.lookup (show (z.1, z.2) ∈ args from mem)).symm.trans (bind.lookup held))
        exact ⟨name, by rw [same]; exact two⟩
    obtain ⟨_, _, run', act'⟩ := ready.running
    have old := ready.under.passed_old ready.first ready.reached run' act' (ready.root copy) targets
    have away : ∀ q : Place, q.root.isFrozen = true ∨ (replacing A m s y g below fn b).Old q.root →
        outsideAct g.act q = true := by
      intro q older
      refine outsideAct_of_free fun n eq => ?_
      rw [eq] at older
      exact Ongoing.young (w := replacing A m s y g below fn b) (a := g.act) (x := n) (Nat.le_refl _)
        (older.resolve_left (by simp [Root.isFrozen]))
    exact ⟨List.all_eq_true.mpr fun q hq => away q (old.1 q hq), List.all_eq_true.mpr fun q hq => away q (old.2 q hq)⟩
  refine ⟨fn, b, at'.body, enter, ready, bind, d.tailRanges ctl,
    TailSteps.rows_apart (d := d) ctl bind,
    ⟨values.owned, values.reference, fun x t p v a => .inl (values.selectors x t p v a), values.parts⟩,
    TailSteps.keys_apart (d := d) ctl bind outside, ?_⟩
  intro c chosen
  change c ∈ writeEntryPlaces m.store b g.act at chosen
  unfold writeEntryPlaces at chosen
  obtain ⟨e, inRow, hc⟩ := List.mem_flatMap.mp chosen
  split at hc
  · rename_i cat
    obtain ⟨T, param⟩ := rowParameter (reached_rows before) (List.mem_of_getElem? at'.body) inRow
    obtain ⟨u, _, copy, _⟩ := entry_pair bind.names bind.copies param
    rw [received.bindings.placed _ _ copy] at hc
    exact ⟨e, inRow, beq_iff_eq.mp cat, u, copy, hc⟩
  · cases hc

/-- Where no reference leads into a frozen value, what an argument selects and
depends on is older than the activation it was handed to. -/
theorem ready_old {C P Ty : Type} [Code C P] [DecidableEq Ty] {A : Realized C P Ty} {w : Ongoing A.run}
    {m : Machine P} {before : Store} {args : List (String × Held)} (h : ReadyArgs w m before args)
    (plain : ReferencesOrdinary m.store) {x : String} {v : Held} {ts : List Place}
    (given : (entryName x, v) ∈ args) (targets : v.targets = some ts) :
    (∀ q ∈ ts, w.Old q.root) ∧ ∀ q ∈ v.support.places, w.Old q.root := by
  obtain ⟨_, _, run, act⟩ := h.running
  have old := h.under.passed_old h.first h.reached run act (h.root given) targets
  have ordinary := plain.roots (h.root given) targets
  exact ⟨fun q hq => (old.1 q hq).resolve_left (by rw [ordinary.1 q hq]; exact Bool.false_ne_true),
    fun q hq => (old.2 q hq).resolve_left (by rw [ordinary.2 q hq]; exact Bool.false_ne_true)⟩

/-- Identify the actual handoff and the first ready history on the same
execution. The argument typing is still relative to the transferring row. -/
theorem clearing_checked {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {y : Strand SourcePt} {g : Frame SourcePt}
    (h : RunsAt w permits src env start received m)
    (ex : Execution (R.started src start received) env (m :: prior))
    (path : Clearing (R.started src start received) env g m prior y) (ready : Ready m y.id g) :
    let A := w.realized src env start received
    Begins (m :: prior) y.id g.act m prior ∧
    ∃ made earlier st f callers store events args rel below fn b,
      (made :: earlier) <:+ prior ∧
      RanRow A.code made y.id st f callers store events (.tail g.point args rel) ∧
      g.dests = f.dests ∧ y.frames = g :: below ∧
      A.prog[fn]? = some b ∧ A.nodeOf g.point = some (fn, 0) ∧
      ReadyArgs (replacing A m y.id y g below fn b) m store args ∧
      Checked (replacing A m y.id y g below fn b) store args (A.run.rootTy st.frames store) := by
  let A := w.realized src env start received
  refine ⟨begins_after_clearing path ex (List.suffix_refl _) ready, ?_⟩
  obtain ⟨made, earlier, _, st, f, callers, store, events, args, rel, _, before, row, dests, _, _, bound⟩ :=
    EntryRows.clearing_received path h.toLandsAt ex ready.1 (h.frozenUnread _ h.reaches).1
  obtain ⟨mem, below, frames⟩ := EntryRecords.clearing_top path
  have here := strand?_of_nodup (strandIds_nodup (newest_reached ex)) mem
  obtain ⟨live, z, found, _, pending, mode, _⟩ := ready
  obtain rfl := Option.some.inj (here.symm.trans found)
  have running : RunningFrame A.code A.env m y.id y g := ⟨h.reaches, live, here, pending, mode, below, frames⟩
  have runs := h.toLandsAt.earlier ex before
  obtain ⟨fn, b, body, point, begun, checked⟩ :=
    replacement_checked (A := A) runs.source runs.owned.2 row h.source running frames bound
  exact ⟨made, earlier, st, f, callers, store, events, args, rel, below, fn, b,
    before, row, dests, frames, body, point, begun, checked⟩

end Kernel.ClauseReads
