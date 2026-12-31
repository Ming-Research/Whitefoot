module

public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd
public import Whitefoot.DescribeProof.Entries
public import Whitefoot.DescribeProof.Forms.ListDelivery
public import Whitefoot.DescribeProof.Forms.Returning.Single
public import Whitefoot.DescribeProof.Forms.Hidden
public import Whitefoot.DescribeProof.Others
public import Whitefoot.OwnProofs.DirectRuns
public import Whitefoot.OwnProofs.PassedFits
public import Whitefoot.ConcurrencyProof.StepActs

/-!
# The waiting caller's list slots (#2124)

What a slot of the waiting caller holds at the end of the callee's last row
is what it held at the call. The caller's frame is on the waiting stack. Its activation is older and present even for an empty
slot. No write selected by a passed argument has that root. The interval
ends before dropping the callee and writing the destinations.
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open CallWrites

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {w : Ongoing R.run} {m n : Machine P} {st : Strand P} {f caller : Frame P}
  {before store : Store} {args : List (String × Held)} {rt : Root → Option Ty}
  {evs : List RowEvent} {rs : List Owned}

theorem waiting_slot (begun : CallWrites.Begun w m before args) (waiting : caller ∈ w.below) (j : Nat) :
    w.Old (listSlot caller.act j).root ∧ CallWrites.Standing (listSlot caller.act j).root m.store := by
  obtain ⟨strand, _, run, _⟩ := begun.running
  obtain ⟨above, g, stack, act, _⟩ := begun.under.parts run.2.2.1
  have order := StackOrder.activationOrder begun.reached (List.mem_of_find?_eq_some run.2.2.1)
  rw [stack] at order
  have older := (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 caller waiting
  rw [act] at older
  refine ⟨older, ?_⟩
  intro a x eq
  have same : caller.act = a := (Root.binding.inj eq).1
  rw [← same]
  exact frameActivationsExist C P R.code R.env m w.call.strand strand (Realized.run_at.mp begun.reached.2.2.1) run.2.2.1 caller
    (by rw [stack]; exact List.mem_append_right _ (List.mem_cons_of_mem _ waiting))

/-- The same argument applies to a source body and a supplied body.
It uses the selected writes of the actual checked call. -/
theorem earlier_through_body (begun : CallWrites.Begun w m before args) (checked : CallWrites.Checked w before args rt)
    (plain : StorePlain m.store) {callers : List (Frame P)}
    (frames : st.frames = f :: caller :: callers)
    (path : DirectPath R.code R.env w.call.strand w.call.depth m n)
    (reach : R.run.Reached n) (history : R.run.AgreedRun n)
    (run : RunningFrame R.code R.env n w.call.strand st f)
    (ran : R.result n st f = .ok store evs (.ret rs)) (act : f.act = w.call.act) (i : Nat) :
    Earlier caller.act i before (n.afterRow w.call.strand store evs).store := by
  have path := path.onRun R
  have last := (begun.under.steps begun.reached.2.2.1 path reach (fun _ => run.2.1)).1
  obtain ⟨above, g, splitAt, same, _⟩ := last.parts run.2.2.1
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
  rw [frames] at order splitAt
  obtain ⟨empty, _⟩ := (front_order splitAt order).2.2.2 (act.trans same.symm)
  rw [empty, List.nil_append] at splitAt
  have waiting : caller ∈ w.below := by
    rw [← (List.cons.inj splitAt).2]
    exact List.mem_cons_self
  intro j _
  obtain ⟨old, standing⟩ := waiting_slot begun waiting j
  have other : ∀ x, (listSlot caller.act j).root ≠ .binding w.call.act x := by
    intro x eq
    rw [eq] at old
    exact Nat.lt_irrefl _ old.2
  have edits := (begun.under.moves begun.reached.2.2.1 path reach (fun _ => run.2.1) old standing).2.1
  have final := (last.last reach history (Realized.run_running.mpr run) ran act old).1
  rw [Machine.afterRow_store]
  refine Eq.trans (b := m.store.get? (listSlot caller.act j)) ?_ ?_
  · apply Classical.byContradiction
    intro different
    obtain ⟨_, _, ⟨d, chosen, covers⟩, hit⟩ := (edits.trans final).changes (q := listSlot caller.act j) rfl different
    obtain ⟨effect, _, _, _, given, mem⟩ := checked.writes d chosen
    obtain ⟨z, hz, rfl⟩ := heldRowPlaces_target mem
    have opened := plain _ _ (begun.root given) z (List.mem_append_left _ hz)
    have away : z.root ≠ (listSlot caller.act j).root :=
      fun eq => list_reserved j (opened.named caller.act _ eq)
    exact Bool.false_ne_true ((ov_apart_of_covers (ov_overlaps_of_root
      (x := z.below effect.path.below) (y := listSlot caller.act j) away) covers (ov_covers_refl _)).symm.trans hit)
  · rw [begun.stored]
    simp only [Store.get?, bindArgs_other before w.call.act args (listSlot caller.act j).root other]

open DescribeProof ReadyArrivalsProof

/-- Use the row of the returning frame itself, including its events.
The two stores compared here exclude argument evaluation and writeback. -/
theorem earlier_at_end {reader : Reader} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {wit : Witness reader} {permits : HostPermits}
    (h : DescribePremises wit permits src env start received)
    (free : RaceFreeRuns (reader.started src start received) env)
    {first lastMachine now atEnd : Machine SourcePt} {prior later : List (Machine SourcePt)}
    (ex : Execution (reader.started src start received) env (now :: prior))
    {call : Ongoing (wit.realized src env start received).run} {types : Root → Option reader.BodyTy}
    (begun : CallWrites.Begun call first before args) (checked : CallWrites.Checked call before args types)
    (path : DirectPath (reader.started src start received) env call.call.strand call.call.depth first lastMachine)
    {under : Strand SourcePt} {callee below : Frame SourcePt} {rest : List (Frame SourcePt)}
    (returns_ : FrameReturns reader src prior call.call.strand under lastMachine later callee rs atEnd)
    (frames : under.frames = callee :: below :: rest) (act : callee.act = call.call.act) (i : Nat) :
    Earlier below.act i before atEnd.store := by
  have reach := newest_reached (execution_suffix (now :: prior) lastMachine later ex
    (returns_.before.trans (List.suffix_cons now prior)))
  obtain ⟨owned, history⟩ := (h.runsAt free reach).owned
  obtain ⟨live, strand, found, _, due, mode, _⟩ := returns_.ready
  obtain rfl := Option.some.inj (returns_.running.symm.trans found)
  obtain ⟨u, events, ran, rfl⟩ := returns_.row
  exact earlier_through_body begun checked (reached_plain h free (Realized.run_at.mp begun.reached.2.2.1)).store frames
    path owned history ⟨reach, live, returns_.running, due, mode, _, frames⟩ ran act i

/-- Both source and supplied entries run the same call control. Use the
actual callee node selected by that row. No source node at the returning
point or symbolic argument transfer is needed for the ownership proof. -/
theorem body_keeps_slots {reader : Reader} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {wit : Witness reader} {permits : HostPermits}
    (h : DescribePremises wit permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (reader.started src start received) env)
    {now made atEnd : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := reader) src env start received now prior)
    {s : StrandId} {act : ActId} {g k : Frame SourcePt} {strand : Strand SourcePt}
    {entry resume : SourcePt} {i : Nat}
    (row : CallRow reader src prior s act made earlier g strand store evs
      (.call entry args [listSlot g.act i] resume))
    (ends : CalleeEnds reader src prior s g.act earlier k rs atEnd) :
    Earlier g.act i store atEnd.store := by
  letI := reader.bodyTypes src
  obtain ⟨under, final, later, below, callers, returns_, after, frames, waits⟩ := ends.returns
  have reach := newest_reached (soFar_before so row.before).execution
  have same : ∀ y l, (y :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready y s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro y l there g' ready eq
    rw [Others.read_ready (h.runsAt free (newest_reached (soFar_before so there).execution)).toLandsAt ready,
      Others.read_ready (h.runsAt free reach).toLandsAt row.ready, eq]
  obtain ⟨first, step, path⟩ := callee_path so.execution (ClauseReads.direct_before (h.lands free so.execution) covered so)
    row returns_ after frames waits same
  obtain ⟨owned, history⟩ := (h.runsAt free reach).owned
  have firstOwned := (h.runsAt free (reach.tail (s := .strand s) step)).source
  have lastOwned := (h.runsAt free (newest_reached (soFar_before so returns_.before).execution)).source
  have from_ : (wit.realized src env start received).run.StepFrom made s strand first :=
    ⟨owned, history.agree, row.running, step, history.share, history, firstOwned.edge owned.2.2.1 (src := .strand s) step, step⟩
  obtain ⟨live, _, found, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  have running : RunningFrame (reader.started src start received) env made s strand g :=
    ⟨reach, live, row.running, pending, mode, rest, stack⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, point, body, node, last, called, _, callee, _⟩ :=
    ClauseReads.call_sides h.static owned history running stack row.row
  have activation := CallWrites.callee_act from_ pending mode stack row.row point body node last called
    (path.onRun (wit.realized src env start received)) lastOwned returns_.running frames waits
  obtain ⟨_, begun, checked, _⟩ :=
    CallWrites.call_checked from_ firstOwned pending mode stack row.row point body node last called callee
  rw [← waits]
  exact earlier_at_end h free so.execution begun checked path returns_ frames activation i

end Kernel.FormsProof.ListStage
