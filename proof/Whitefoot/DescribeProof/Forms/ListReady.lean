module

public import Whitefoot.DescribeProof.Forms.ListDelivery
public import Whitefoot.DescribeProof.Moments

/-!
# Result slots through the cleanup after a row (#2122)

The row compares slots in the successor with its owed releases made.
The predecessor induction of #2124 reads them at the next ready machine.
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof DescribeProof.Arrivals ReadyArrivalsProof

/-- Between the immediate successor and the next ready machine, cleanup
and other strands leave each of the activation's result slots unchanged. -/
theorem slots_since {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    {m m1 : Machine SourcePt} {prior later : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {st1 : Strand SourcePt}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (sub : (m1 :: later) <:+ (m :: prior))
    (found : m1.strand? s = some st1) (mode : st1.mode = .run)
    {callers : List (Frame SourcePt)} (frames : st1.frames = f :: callers)
    (cleanup : CleanupOnly st1.pending) (ready : Ready m s f)
    (quiet : ∀ n rest, (n :: rest) <:+ prior → later.length ≤ rest.length → ¬ Ready n s f) :
    ∀ j, m.store.get? (listSlot f.readAct j) =
      (m1.store.emptied st1.owedPlaces).get? (listSlot f.readAct j) := by
  have mine : f.readAct.1 = s := by
    rw [Others.read_ready (h.runsAt free (newest_reached ex)).toLandsAt ready]
    exact ready_own (h.runsAt free (newest_reached ex)).toLandsAt ready
  obtain ⟨st, at_, _, _, _, _, kept⟩ :=
    store_since (R := w.realized src env start received) found mode frames cleanup prior m ex (h.lands free ex).landed sub ready.1 quiet
  obtain ⟨_, actual, there, _, pending, _⟩ := ready
  have eq : actual = st := Option.some.inj (there.symm.trans at_)
  subst actual
  rw [owedPlaces_eq st, pending] at kept
  exact fun j => kept.get? (r := .binding f.readAct s!"#list{j}") [] mine

theorem Earlier.kept {act : ActId} {i : Nat} {before written after : Store}
    (same : Earlier act i before written)
    (kept : ∀ j, j < i → after.get? (listSlot act j) = written.get? (listSlot act j)) :
    Earlier act i before after :=
  fun j lt => (kept j lt).trans (same j lt)

end Kernel.FormsProof.ListStage
