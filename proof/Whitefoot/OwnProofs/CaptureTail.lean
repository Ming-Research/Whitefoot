module

public import Whitefoot.OwnProofs.CaptureHostNow
public import Whitefoot.OwnProofs.TailSteps

/-! # A self-tail call replaces one frame before dropping its activation -/

@[expose] public section


namespace Kernel.CaptureArrival

open SharesKept StepShares TailSteps UpdateReturn CapturePrefix

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty}
  {rest : List (Frame P)} {entry : P} {args : List (String × Held)}
  {rel : List (Place × (Owned → List ObjId))} {n : Machine P}

private theorem tail_fresh (d : RowDone C P Ty) :
    TailSteps.fresh d = (d.f.origin, (d.m.counts d.f.origin).acts) := by
  unfold TailSteps.fresh RowControl.rowMachine
  rw [Machine.afterRow_counts]

private theorem tail_bindings (ctl : d.ctl = .tail entry args rel) :
    EntryBindings d.b d.store (TailSteps.fresh d) args := by
  have unused : TailSteps.fresh d ∉ d.m.store.acts := by
    rw [tail_fresh]
    intro mem
    have lt : (d.m.counts d.f.origin).acts < (d.m.counts d.f.origin).acts :=
      d.reached.2.2.1.placed.2.2.number _ mem
    exact Nat.lt_irrefl _ lt
  refine TailSteps.entry_bindings ctl ?_
  intro x v mem
  have absent := StatementBindings.fresh_root d.reached d.ran unused x
  simp only [Store.root?, Option.map_eq_none_iff, List.find?_eq_none] at absent
  exact absent _ mem (by simp)

private theorem tail_low (stack : d.st.frames = d.f :: rest) :
    ∀ g ∈ rest, d.R.order.rank g.act < d.R.order.rank (TailSteps.fresh d) := by
  intro g hg
  rw [tail_fresh]
  exact StackOrder.below_next d.reached (List.mem_of_find?_eq_some d.running.2.2.1) stack
    (by rw [stack]; exact List.mem_cons_of_mem _ hg)

/-- Keep the release queue in the actual strand. The old activation is
still in the store but no longer occupies the head of the stack. -/
theorem tail_control (stack : d.st.frames = d.f :: rest) (ctl : d.ctl = .tail entry args rel)
    (step : stepBy d.R.code d.R.env d.m d.strand = some n) :
    n.store = bindArgs d.store (TailSteps.fresh d) args ∧
    ∃ y, n.strands = Strands.setL d.m.strands y ∧ y.id = d.strand ∧ y.mode = .run ∧
      y.frames = TailSteps.next d entry :: rest ∧
      y.pending = (rel.map fun x => (d.st.reached x.1, x.2)).map
        (fun x => Pending.release x.1 x.2) ++ [Pending.drop d.f.act] := by
  obtain ⟨u, e, control, rfl⟩ := actual_control d stack step
  rw [ctl] at control
  have strands := Strands.tail_strands control
  have store := Strands.tail_store control
  rw [Machine.afterRow_strands] at strands
  rw [Machine.afterRow_store] at store
  refine ⟨store, _, strands, ExitOthers.strand_id (st := d.st) d.running.2.2.1, d.running.2.2.2.2.1, rfl, ?_⟩
  change d.st.pending ++ _ ++ _ = _
  rw [d.running.2.2.2.1, List.nil_append]
  rfl

theorem tail_paths (stack : d.st.frames = d.f :: rest) (ctl : d.ctl = .tail entry args rel)
    (stored : n.store = bindArgs d.store (TailSteps.fresh d) args)
    (plain : PlainArguments n.store) (v : Valuation) :
    ∃ a, d.R.stateAt d.fn 0 = some a ∧ Paths (FromArgument d.b n.store (TailSteps.fresh d))
      d.R.tc v n.store (d.R.rootTy (TailSteps.next d entry :: rest) n.store) (TailSteps.fresh d)
      (TargetIdentities.renew 0 n.store (TailSteps.fresh d) (fun _ => none)) d.b a := by
  have bind := tail_bindings ctl
  have low := tail_low stack
  have enter := TailSteps.enters ctl
  have outside : StackOrder.ArgumentsOutside (TailSteps.fresh d) args := by
    have passed := StackOrder.arguments d.toRowWhole
    rw [ctl] at passed
    rw [tail_fresh]
    exact passed
  refine entry_paths (SeqRun.bodyChecks_of_realizes d.reached.1) d.body
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp d.atNode).1)
    (by rw [stored]; exact TailSteps.ranges ctl) v ?_ (fun _ _ _ held h => plain _ _ held h)
  intro x t param
  obtain ⟨held, one, two, _⟩ := entry_pair bind.names bind.copies param
  obtain ⟨z, sel, typed⟩ := (d.tailValues rowBoundarySelected ctl).2 x t param held one
  obtain ⟨ts, targets⟩ := sel_targets sel
  have selects := sel_selects targets sel
  have far := outside _ one ts targets
  have away : ∀ x, RowShares.selRoot z ≠ .binding (TailSteps.fresh d) x :=
    of_points (Z := fun r => ∀ x, r ≠ .binding (TailSteps.fresh d) x)
      ⟨fun q hq => outside_root (List.all_eq_true.mp far.1 q hq),
        fun q hq => outside_root (List.all_eq_true.mp far.2 q hq)⟩ (.inl selects)
  rw [stored]
  have types := TailSteps.entered_types (d := d) (g := TailSteps.next d entry) rfl rfl enter bind low away
  exact ⟨held, z, bind.lookup one, bind.lookup two, sel,
    (arg_moved (types.trans (TailSteps.passed_type stack ctl one targets selects))
      (bindArgs_other _ _ _ _ away)).trans typed⟩

theorem Paths.tail_lower {g : Frame P} {fn j : Nat} {b : Body Ty} {a : AState Ty}
    {prior : Holder Ty → Loc Ty → Prop} {G : TargetMap}
    (stack : d.st.frames = d.f :: rest) (ctl : d.ctl = .tail entry args rel)
    (stored : n.store = bindArgs d.store (TailSteps.fresh d) args)
    (mem : g ∈ rest) (pos : d.R.nodeOf g.point = some (fn, j)) (body : d.R.prog[fn]? = some b)
    (state : d.R.stateAt fn j = some a)
    (paths : Paths prior d.R.tc (d.R.val d.m g) d.m.store (d.R.rootTy d.st.frames d.m.store) g.act G b a) :
    Paths prior d.R.tc (d.R.val d.m g) n.store (d.R.rootTy (TailSteps.next d entry :: rest) n.store)
      g.act G b a := by
  have ran := d.ran
  rw [ctl] at ran
  obtain ⟨_, _, _, _, _, _, atRow⟩ := at_of d.reached d.running ran
  have after := after_row d.reached d.history d.running stack ran atRow
    (atRow.unbegun fun _ _ _ eq => by cases eq)
  have out := Paths.through_row d stack mem pos body state paths
  have low := tail_low stack
  have lt := low g mem
  have away (r : Root) (acc : ExitFacts.accessible d.R.order g.act r) :
      ∀ x, r ≠ .binding (TailSteps.fresh d) x := by
    intro x eq
    subst r
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt acc.le lt)
  have old (h : Holder Ty) (hm : h ∈ a.holders) (valid : h.invalid = none)
      (r : Root) (hit : ExitHistory.RootPoints d.store g.act h.name r) : Named d.R d.m.store g r := by
    obtain ⟨held, ts, root, targets, sel⟩ := hit
    exact named_back d.running.2.1 d.history.share d.running.2.2.1 stack after mem
      ⟨h.name, held, ts, root, targets, sel, fn, j, b, a, pos, body, state, h, hm, valid, rfl⟩
  have free (r : Root) (named : Named d.R d.m.store g r) :=
    away r (named_at d.reached d.running.2.1 d.running.2.2.1
      (by rw [stack]; exact List.mem_cons_of_mem _ mem) named).1
  rw [stored]
  refine out.kept (fun _ => rfl) (ranges_after d) (.of_same fun _ => bindArgs_other _ _ _ _ (away _ ExitFacts.accessible.self))
    (fun h hm ok r _ hit => bindArgs_other _ _ _ _ (free r (old h hm ok r hit))) ?_
  intro h hm valid r hit _
  have named := old h hm valid r hit
  refine (TailSteps.entered_types (d := d) (g := TailSteps.next d entry) rfl rfl (TailSteps.enters ctl)
    (tail_bindings ctl) low (free r named)).trans ?_
  have types : d.R.rootTy rest d.store = d.R.rootTy rest d.m.store := row_types (d := d) stack fun _ hx => hx
  rw [types, RowShares.boundary_types d.toRowContext.toInput (TailSteps.quiet ctl) d.finalBoundary]
  exact shorter_types d.reached d.running stack d.point d.body mem named

/-- The new activation starts from the argument copies. Every caller
keeps the valuation it had before the transfer, including unused symbols. -/
theorem tail_frames [PointReading P] {y : Strand P}
    {past future : ActId → List (Nat × Nat)} {old : ActId → Valuation}
    {origins : ActId → Holder Ty → Loc Ty → Prop}
    (accounts : ∀ act, Account d.R.toRealized d.m act (origins act) (past act) (old act))
    (values : ∀ g ∈ d.st.frames, d.R.val d.m g = old g.act)
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (stack : d.st.frames = d.f :: rest) (ctl : d.ctl = .tail entry args rel)
    (step : stepBy d.R.code d.R.env d.m d.strand = some n)
    (found : n.strand? d.strand = some y)
    (same : ∀ act i z w, (i, z) ∈ future act → (i, w) ∈ future act → z = w)
    (silent : ∀ act ∈ waitingActs n, future act = []) (arguments : PlainArguments n.store) :
    ∀ g ∈ y.frames, ∃ v origin, Landing d.R.toRealized d.m n (.strand d.strand) g.act
      (old g.act) (origins g.act) (future g.act) v origin := by
  obtain ⟨stored, z, strands, id, mode, frames, _⟩ := tail_control stack ctl step
  have equal : y = z := (strand_after strands id found).elim And.right (fun bad => (bad.1 rfl).elim)
  subst z
  have after := before.tail (s := .strand d.strand) step
  have plain := free.stack after found
  intro g mem
  have dest := mem
  rw [frames, List.mem_cons] at mem
  rcases mem with rfl | below
  · let act := TailSteps.fresh d
    let v := CaptureFresh.renew 0 (fun _ => (none : Option (Loc Ty))) (future act) (old act)
    obtain ⟨a, state, paths⟩ := tail_paths stack ctl stored arguments v
    have comp : CaptureFresh.compatible d.b 0 (future act) = true :=
      CaptureFresh.compatible_of_reads (fun _ _ _ => rfl) (same act)
    have operands : ∀ i z, (i, z) ∈ future act → v (.at i) = z :=
      fun _ _ hit => CaptureFresh.formed comp (fun _ => none) (old act) hit
    have pos : d.R.nodeOf (TailSteps.next d entry).point = some (d.fn, 0) := TailSteps.enters ctl
    rw [← frames] at paths
    have account := (Paths.account (R := d.R) (m := d.m) (old := v) paths free after found dest
      pos d.body state operands (.inl rfl)).1
    have absent : ∀ t ∈ d.m.strands, ∀ h ∈ t.frames, h.act ≠ act := by
      intro t ht h hh
      unfold act
      rw [tail_fresh]
      exact Hold.act_ne_called d.reached ht hh _
    refine ⟨v, FromArgument d.b n.store act, account, ?_, ?_,
      .entry absent found (by rw [frames]; rfl) rfl pos d.body, CaptureFresh.renew_draws 0 _ _ _⟩
    · intro s t h look member eq
      have oldPlain := free.stack before look
      rw [speakers_plain oldPlain] at member
      exact (absent t (List.mem_of_find?_eq_some look) h member ((oldPlain h member).symm.trans eq)).elim
    · intro _ wait
      exact (running_active (R := d.R) free after found mode frames wait).elim
  · have was : g ∈ d.st.frames := by rw [stack]; exact List.mem_cons_of_mem _ below
    obtain ⟨_, _, _, _, _, _, site⟩ := waiting_at d stack below
    obtain ⟨G, prior⟩ := (accounts g.act).at_frame (R := d.R) free before d.running.2.2.1 was
      site.waits.point site.waits.body site.waits.state
    rw [← values g was] at prior
    have kept := Paths.tail_lower stack ctl stored below site.waits.point site.waits.body site.waits.state prior
    rw [← frames, values g was] at kept
    have waits : g.act ∈ waitingActs n := by
      rw [← plain g dest]
      exact waiting_below (f := TailSteps.next d entry) found (by rw [speakers_plain plain, frames]) below
    rw [silent _ waits]
    have both := Paths.account (R := d.R) (m := d.m) (old := old g.act) (reads := []) kept free after
      found dest site.waits.point site.waits.body site.waits.state (by simp) (.inl rfl)
    exact ⟨_, _, both.1, both.2, fun _ _ => rfl,
      .kept (.inl rfl) (.below (R := d.R) before d.running.2.2.1 stack below), .same _ _⟩

end Kernel.CaptureArrival
