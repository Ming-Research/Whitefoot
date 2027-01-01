module

public import Whitefoot.CallProof.Standing
public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.DescribeProof.FrameLevels
public import Whitefoot.DescribeProof.Returns.Turns

/-! # The installation step used to identify a replacement's function

The argument store and the inherited result destinations belong to the
transfer row. Locate its step in the same execution as the ready row,
even if releases, a drop or another strand's steps separate them.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

theorem transfer_entry {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {g : Frame SourcePt} {y : Strand SourcePt}
    {last : Machine SourcePt} {history : List (Machine SourcePt)}
    (within : (m :: prior) <:+ (last :: history))
    (runs : RunsAt w permits src env start received m)
    (ex : Execution (R.started src start received) env (m :: prior))
    (path : Clearing (R.started src start received) env g m prior y) (ready : Ready m y.id g) :
    ∃ made earlier installed st f callers store events args rel,
      (installed :: made :: earlier) <:+ (m :: prior) ∧ (made :: earlier) <:+ prior ∧
      earlier.length < prior.length ∧ prior.length ≤ history.length ∧
      turn last history prior.length = m ∧
      BeginsAt (R.started src start received) env (turn last history earlier.length) y.id st f
        (turn last history (earlier.length + 1)) g.act ∧
      RanRow (R.started src start received) made y.id st f callers store events (.tail g.point args rel) ∧
      g.dests = f.dests ∧ EntryRows.Bound installed store g.act args := by
  obtain ⟨made, earlier, installed, ps, _, _, sub, before, step, replacement, lives, _, _, origin,
    _, _, jobs, ⟨z, mem, pending, rest, top⟩, _⟩ :=
    EntryRecords.clearing_installation path runs.toLandsAt ex
  have atRow := runs.toLandsAt.earlier ex before
  obtain ⟨st, f, callers, store, events, args, rel, row, dests, fresh, bound, _⟩ :=
    EntryRows.replacement_bound atRow replacement jobs
  have live := lives ready.1
  have inside : g ∈ z.frames := by rw [top]; exact List.mem_cons_self
  have id := (ExitHistory.frame_ids (runs.suffix ex sub).source live mem g inside).symm.trans origin
  have found := strand?_of_nodup (strandIds_nodup (runs.suffix ex sub).reaches) mem
  rw [id] at found
  obtain ⟨active, x, look, _, empty, mode, _⟩ := row.ready
  have sameStrand := Option.some.inj (look.symm.trans row.found)
  subst x
  have own := FrameLevels.own_step atRow.reaches row.ready step live (by
    intro same
    obtain rfl := Option.some.inj (found.symm.trans (same.trans look))
    exact replacement.pending (pending.symm.trans empty))
  have installedAt : turn last history (earlier.length + 1) = installed := turn_eq (sub.trans within)
  have madeAt := turn_eq (before.trans ((List.suffix_cons m prior).trans within))
  have size := within.length_le
  simp only [List.length_cons] at size
  refine ⟨made, earlier, installed, st, f, callers, store, events, args, rel, sub, before,
    before.length_le, Nat.le_of_succ_le_succ size, turn_eq within, ?_, row, dests, bound⟩
  rw [madeAt, installedAt]
  refine ⟨⟨atRow.reaches, active, look, empty, mode, callers, row.frames⟩, own, ?_, ⟨z, mem, g, inside, rfl⟩⟩
  intro strand present frame member eq
  exact fresh (CallProof.frame_allocated atRow.reaches present
    (CallProof.mem_framed.mpr ⟨frame, member, eq⟩))

end Kernel.DescribeProof.Returns
