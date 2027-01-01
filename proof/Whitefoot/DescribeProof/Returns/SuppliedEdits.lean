module

public import Whitefoot.DescribeProof.StartedInterval
public import Whitefoot.DescribeProof.Returns.SuppliedComparison
public import Whitefoot.DescribeProof.Returns.SuppliedRegions
public import Whitefoot.DescribeProof.ClauseReads.Return
public import Whitefoot.DescribeProof.Returns.Restore
public import Whitefoot.OwnProofs.ConstantsKept

/-! # Listing edits of a supplied call independently of the valuation -/

@[expose] public section


namespace Kernel.DescribeProof.Returns.SuppliedInput

open StateProof.CallWrites

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {b : BodyReturn R src m prior} {env : Env} {start : EntryStart} {sig : EntrySig (R.setting src)}

/-- A write by this activation on a caller root during the interval.
Include the last row before delivery of the result. -/
def Edited (input : SuppliedInput b env start sig) (d : Place) : Prop :=
  KeptRoot b.s b.under.holding b.k.act d.root ∧ (∀ x, d.root ≠ .constant x) ∧
    ∃ n later st f store events ctl,
      (input.next :: b.made :: b.earlier) <:+ (n :: later) ∧ (n :: later) <:+ (input.last :: input.later) ∧
      SuppliedRuns (R := R) src env start input.next b.s input.strand input.first n b.s st f
        b.info.callee sig input.result input.written ∧
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) n.store [] = .ok store events ctl ∧
      ∃ a ∈ RowEvent.accesses events, a.writes = true ∧ a.place = d

/-- Binding the callee's parameters changes no kept root. Start the
replay with the caller's vacant result destinations already cleared. -/
theorem at_entry (input : SuppliedInput b env start sig) :
    CallProof.KeptOutside (KeptRoot b.s b.under.holding b.k.act) input.Edited
      (b.a1.store.emptied (b.control.vacated b.store)) input.next.store := by
  have agree := b.given.2.2.2.2.1
  have same := after_arguments (s := b.s) (held := b.under.holding) (act := b.k.act)
    (entry := b.entry) (resume := b.resume) (args := b.passed) (dests := b.dests)
    (a := b.a1.store) (t := b.store)
    (fun q free => agree.2.2 q fun d hd gone => Bool.eq_false_iff.mp (free d hd gone))
    (fun x => by rw [agree.2.1])
  intro root kept
  have stored := input.bound.stored
  rw [input.same] at stored
  rw [stored]
  exact .same .refl (same.root root kept).symm

/-- A row of this activation extends the replay by its actual accesses.
Constants need no edit even when the row accesses them. -/
theorem row_edits {received : start.Formed}
    (so : DescribedSoFar (R := R) src env start received m prior)
    (input : SuppliedInput b env start sig)
    {n : Machine SourcePt} {later : List (Machine SourcePt)}
    {st : Strand SourcePt} {f : Frame SourcePt} {store : Store}
    {events : List RowEvent} {ctl : Control SourcePt}
    (since : (input.next :: b.made :: b.earlier) <:+ (n :: later))
    (before : (n :: later) <:+ (input.last :: input.later))
    (run : SuppliedRuns (R := R) src env start input.next b.s input.strand input.first n b.s st f
      b.info.callee sig input.result input.written)
    (row : execRow st.reach (Code.rowAt (R.code src) f.point f.act) n.store [] = .ok store events ctl) :
    CallProof.KeptOutside (KeptRoot b.s b.under.holding b.k.act) input.Edited n.store store := by
  have reach := newest_reached (soFar_before so (before.trans input.returns.before)).execution
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start (R.started src start received))
  intro root kept
  by_cases mutable : ∀ x, root ≠ .constant x
  · apply ((FrameStep.execRow_frame _ _ _ _ _ _ row inv.bound).2.2 root).within
    intro p v change eq
    obtain ⟨a, value, mem, writes, place, _⟩ := change
    refine ⟨p, ⟨eq.symm ▸ kept, eq.symm ▸ mutable, n, later, st, f, store, events, ctl,
      since, before, run, row, a, ?_, writes, place⟩, ov_covers_refl p⟩
    exact List.mem_filterMap.2 ⟨.access a value, mem, rfl⟩
  · obtain ⟨x, eq⟩ := Classical.not_forall.mp mutable
    have same : root = .constant x := Classical.byContradiction eq
    subst root
    exact .same .refl (ConstantsKept.execRow_consts _ _ row x)

/-- Identify each actual running row by its activation, without a
source node or a requirement that the caller consume a result. -/
theorem running_edits {w : Witness R} {permits : HostPermits} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (input : SuppliedInput b env start sig)
    {n : Machine SourcePt} {later : List (Machine SourcePt)}
    {st : Strand SourcePt} {f : Frame SourcePt} {store : Store}
    {events : List RowEvent} {ctl : Control SourcePt}
    (since : (input.next :: b.made :: b.earlier) <:+ (n :: later))
    (before : (n :: later) <:+ (input.last :: input.later))
    (running : RunningFrom (R.code src) env (R.startOf src start) n b.s st f)
    (act : f.act = b.k.act)
    (row : execRow st.reach (Code.rowAt (R.code src) f.point f.act) n.store [] = .ok store events ctl) :
    CallProof.KeptOutside (KeptRoot b.s b.under.holding b.k.act) input.Edited n.store store := by
  letI := R.bodyTypes src
  have ex := (soFar_before so (before.trans input.returns.before)).execution
  obtain ⟨_, _, born, _, _, _, frames⟩ := input.run.began
  obtain ⟨_, _, found, _, _, _, stack⟩ := id running
  have top : input.first ∈ input.strand.frames := by rw [frames]; exact List.mem_cons_self
  have mem : f ∈ st.frames := by rw [stack]; exact List.mem_cons_self
  have same := act.trans input.same.symm
  rcases EntryRows.supplied_or_endpoint h free ex since born top input.run.first found mem same with
    outside | ⟨fn, last⟩
  · obtain ⟨_, marked, _, kept⟩ := EntryRows.library_frame h free ex
      (List.mem_of_find?_eq_some found) mem outside
    obtain ⟨_, points⟩ := kept _ _ since
    have entry := points _ (List.mem_of_find?_eq_some born) _ top same.symm ⟨_, input.run.entry⟩
    rw [Option.some.inj (entry.symm.trans input.run.first)] at marked
    exact input.row_edits so since before (EntryRows.supplied_from_entry input.run ex since running same marked) row
  · have reach := newest_reached ex
    have run : (w.realized src env start received).run.Running n b.s st f :=
      Realized.run_running.mpr ⟨reach, running.2⟩
    obtain ⟨k, j, node, _⟩ := realizes_at (h.runsAt free reach).source.1 run
    have absent : (R.layout src).site f.point = none :=
      ((points_laid h free).members.1 _ fn last).1
    cases absent.symm.trans (h.runs.site f.point k j node)

/-- Stop before the machine installs the results in the caller. -/
theorem through_return {w : Witness R} {permits : HostPermits} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (input : SuppliedInput b env start sig)
    (between : CallProof.KeptOutside (KeptRoot b.s b.under.holding b.k.act) input.Edited
      input.next.store input.last.store) :
    CallProof.KeptOutside (KeptRoot b.s b.under.holding b.k.act) input.Edited
      (b.a1.store.emptied (b.control.vacated b.store)) b.atEnd.store := by
  have ret := input.returns
  have reach := newest_reached (soFar_before so ret.before).execution
  obtain ⟨live, y, found, _, pending, mode, stack⟩ := ret.ready
  obtain rfl := Option.some.inj (ret.running.symm.trans found)
  have running : RunningFrom (R.code src) env (R.startOf src start) input.last b.s input.returning b.k :=
    ⟨reaches_started.1 reach, live, ret.running, pending, mode, stack⟩
  obtain ⟨store, events, row, finish⟩ := ret.row
  rw [finish, Machine.afterRow_store]
  intro root kept
  exact ((input.at_entry root kept).trans (between root kept)).trans
    (input.running_edits h free so input.since (List.suffix_refl _) running rfl row root kept)

/-- Every such edit is below the caller's written places, for each
valuation in which the writes resolve. -/
theorem listed {w : Witness R} {permits : HostPermits} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (input : SuppliedInput b env start sig) (valid : sig.formed = true)
    (slots : WindowSlotsFixed (R.setting src))
    (shapes : ∀ x r, (x, r) ∈ (R.setting src).rowWrites b.info.callee →
      SuppliedRegion ((R.setting src).rowOp b.info.callee) r)
    (well : b.state.WellFormed = true)
    (v : SValuation) (hv : b.args v) (cov : CoversUnder (R.setting src) b.state b.a1 v)
    (one : ∀ x ∈ callWrites (R.setting src) b.info b.state.canon, ∃ t qs, chosenTargets b.state v x = [t] ∧
      rowPlaces (R.setting src) b.state v b.a1.store x.1 t x.2 = some qs) :
    ListedAt input.Edited b.state b.info b.a1 v := by
  intro d edit
  obtain ⟨kept, mutable, n, later, st, f, store, events, ctl, _, _, run, row, a, mem, write, rfl⟩ := edit
  have act := run.act.trans input.same
  obtain ⟨p, covers, ⟨origin⟩⟩ := supplied_write h.base.definitions run row mem write
    (held := b.under.holding) (by rw [act]; exact kept) mutable input.parts
  have written := origin.in_row valid
  rw [input.named] at written
  have formed := ClauseReads.continuation_formed (acceptedCodeFormed R src h.accepts h.reads) b.at_.into b.at_.state
  have args := return_args b.k.act input.bound.distinct (b.given.2.2.2.2.2 v hv cov)
  obtain ⟨root, listed⟩ := origin.call_place valid input.named slots (shapes _ _ written) well formed args one
  exact ⟨(root, p.place), listed, covers⟩

end Kernel.DescribeProof.Returns.SuppliedInput
