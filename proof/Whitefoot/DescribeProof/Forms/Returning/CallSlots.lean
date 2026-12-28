import Whitefoot.DescribeProof.CallerRecords
import Whitefoot.DescribeProof.Forms.ListDelivery
import Whitefoot.DescribeProof.Forms.Returning.Single
import Whitefoot.DescribeProof.Forms.Hidden
import Whitefoot.DescribeProof.Others
import Whitefoot.OwnProofs.PassedFits
import Whitefoot.ConcurrencyProof.StepActs

/-!
# The waiting caller's list slots (#2124)

Specialize the argument of #2179's caller_get_at_end to a frame on the
waiting stack. Its activation is older and present even for an empty
slot. No write selected by a passed argument has that root. The interval
ends before dropping the callee and writing the destinations.
-/

namespace Kernel.FormsProof.ListStage

open CallWrites

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {w : Ongoing R} {m n : Machine P} {st : Strand P} {f caller : Frame P}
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
  exact frameActivationsExist C P R.code R.env m w.call.strand strand begun.reached.2.2.1 run.2.2.1 caller
    (by rw [stack]; exact List.mem_append_right _ (List.mem_cons_of_mem _ waiting))

/-- The same argument applies to a source body and a supplied body.
It uses the selected writes of the actual checked call. -/
theorem earlier_through_body (begun : CallWrites.Begun w m before args) (checked : CallWrites.Checked w before args rt)
    (plain : StorePlain m.store) {callers : List (Frame P)}
    (frames : st.frames = f :: caller :: callers)
    (path : DirectPath R.code R.env w.call.strand w.call.depth m n)
    (reach : R.Reached n) (history : R.AgreedRun n)
    (run : RunningFrame R.code R.env n w.call.strand st f)
    (ran : R.result n st f = .ok store evs (.ret rs)) (act : f.act = w.call.act) (i : Nat) :
    Earlier caller.act i before (n.afterRow w.call.strand store evs).store := by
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
  have final := (last.last reach history run ran act old).1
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
    {call : Ongoing (wit.realized src env start received)} {types : Root → Option reader.BodyTy}
    (begun : CallWrites.Begun call first before args) (checked : CallWrites.Checked call before args types)
    (path : DirectPath (reader.started src start received) env call.call.strand call.call.depth first lastMachine)
    {under : Strand SourcePt} {callee below : Frame SourcePt} {rest : List (Frame SourcePt)}
    (returns_ : FrameReturns reader src prior call.call.strand under lastMachine later callee rs atEnd)
    (frames : under.frames = callee :: below :: rest) (act : callee.act = call.call.act) (i : Nat) :
    Earlier below.act i before atEnd.store := by
  have reach := newest_reached (execution_suffix (now :: prior) lastMachine later ex
    (returns_.before.trans (List.suffix_cons now prior)))
  obtain ⟨owned, history⟩ := Others.owned_reached h free reach
  obtain ⟨live, strand, found, _, due, mode, _⟩ := returns_.ready
  obtain rfl := Option.some.inj (returns_.running.symm.trans found)
  obtain ⟨u, events, ran, rfl⟩ := returns_.row
  exact earlier_through_body begun checked (machine_plain h free begun.reached.2.2.1).store frames
    path owned history ⟨reach, live, returns_.running, due, mode, _, frames⟩ ran act i

end Kernel.FormsProof.ListStage
