import Whitefoot.DescribeProof.Forms.ListDelivery
import Whitefoot.DescribeProof.Forms.Returning.Single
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

theorem waiting_slot (begun : Begun w m before args) (waiting : caller ∈ w.below) (j : Nat) :
    w.Old (listSlot caller.act j).root ∧ Standing (listSlot caller.act j).root m.store := by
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
theorem earlier_through_body (begun : Begun w m before args) (checked : Checked w before args rt)
    (plain : StorePlain m.store) (waiting : caller ∈ w.below)
    (path : DirectPath R.code R.env w.call.strand w.call.depth m n)
    (reach : R.Reached n) (history : R.AgreedRun n)
    (run : RunningFrame R.code R.env n w.call.strand st f)
    (ran : R.result n st f = .ok store evs (.ret rs)) (act : f.act = w.call.act) (i : Nat) :
    Earlier caller.act i before (n.afterRow w.call.strand store evs).store := by
  have last := (begun.under.steps begun.reached.2.2.1 path reach (fun _ => run.2.1)).1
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
    obtain ⟨_, _, ⟨d, chosen, covers⟩, hit⟩ := (edits.trans final).changes rfl different
    obtain ⟨effect, _, _, _, given, mem⟩ := checked.writes d chosen
    obtain ⟨z, hz, rfl⟩ := heldRowPlaces_target mem
    have opened := plain _ _ (begun.root given) z (List.mem_append_left _ hz)
    have away : z.root ≠ (listSlot caller.act j).root :=
      fun eq => list_reserved j (opened.named caller.act _ eq)
    exact Bool.false_ne_true ((ov_apart_of_covers (ov_overlaps_of_root
      (x := z.below effect.path.below) (y := listSlot caller.act j) away) covers (ov_covers_refl _)).symm.trans hit)
  · rw [begun.stored]
    simp only [Store.get?, bindArgs_other before w.call.act args _ other]

end Kernel.FormsProof.ListStage
