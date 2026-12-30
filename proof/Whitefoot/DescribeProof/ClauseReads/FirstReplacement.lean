import Whitefoot.DescribeProof.ClauseReads.Replaced
import Whitefoot.CallProof.Forwarding

/-!
# From a transfer to the first ready replacement

Follow the newly installed frame forward in the recorded execution. The
strand cannot run its next row until pending work is over. A return later
on the strand therefore gives a first ready machine even when the frame
has itself been replaced by the time of that return.
-/

namespace Kernel.ClauseReads

open DescribeProof ReadyArrivalsProof

variable {C P : Type} [Code C P] {c : C} {env : Env}
  {m n : Machine P} {g : Frame P} {x : Strand P}

/-- A release or drop keeps the frame waiting at its entry point. -/
private theorem waiting_step {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (found : m.strand? x.id = some x)
    (due : x.pending ≠ []) (mode : x.mode = .run) :
    ∃ y, n.strand? x.id = some y ∧ Frozen x y := by
  by_cases own : src = .strand x.id
  · subst src
    have by_ : stepBy c env m x.id = some n := step
    cases hp : x.pending with
    | nil => exact (due hp).elim
    | cons p ps =>
      obtain ⟨u, e, raw, done⟩ := ReplaySteps.pendingNext by_ found hp
      rw [done]
      rcases ReplaySteps.pending_strands raw with ⟨_, _, _, strands⟩ | ⟨_, _, strands⟩
      all_goals
        have seen := ReplaySteps.found (n := u) found (by exact rfl) strands
      · exact ⟨_, seen,
          fun _ run => ⟨rfl, run, fun _ => rfl⟩⟩
      · refine ⟨_, seen, fun _ run => ⟨rfl, run, ?_⟩⟩
        intro frames
        change (x.completed || (x.frames.isEmpty && ps.isEmpty)) = x.completed
        simp [List.isEmpty_iff, frames]
  exact ⟨x, CallProof.other_step reach step found mode own, Frozen.refl x⟩

/-- Either the first ready point has occurred in the interval, or the
installed frame is still at the top with work pending. -/
private theorem clearing_until {v u : Machine P} {earlier later : List (Machine P)}
    {below : List (Frame P)} (initial : Clearing c env g v (u :: earlier) x)
    (top : x.frames = g :: below) (mode : x.mode = .run) (active : x.completed = false)
    (sub : (v :: u :: earlier) <:+ (n :: later)) (ex : Execution c env (n :: later))
    (live : n.ended = none) :
    (∃ a prior y, (a :: prior) <:+ (n :: later) ∧ (v :: u :: earlier) <:+ (a :: prior) ∧
      Clearing c env g a prior y ∧ y.id = x.id ∧ y.frames = g :: below ∧ Ready a y.id g) ∨
    ∃ y, Clearing c env g n later y ∧ y.id = x.id ∧ y.frames = g :: below ∧
      y.pending ≠ [] ∧ y.mode = .run ∧ y.completed = false := by
  induction later generalizing n with
  | nil =>
    have len := sub.length_le
    simp only [List.length_cons, List.length_nil] at len
    omega
  | cons m before ih =>
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, tail⟩ := List.cons.inj eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj tail
      by_cases due : x.pending = []
      · exact .inl ⟨_, _, x, List.suffix_refl _, List.suffix_refl _, initial, rfl, top,
          ready_of_mem (strandIds_nodup (newest_reached ex)) (EntryRecords.clearing_top initial).1
            live active due mode top⟩
      exact .inr ⟨x, initial, rfl, top, due, mode, active⟩
    obtain ⟨⟨src, step⟩, older⟩ := execution_tail ex
    rcases ih shorter older (running_of_stepAt step) with
      ⟨a, prior, y, pos, rest⟩ | ⟨z, path, sid, frames, due, run, done⟩
    · exact .inl ⟨a, prior, y, pos.trans (List.suffix_cons _ _), rest⟩
    have reach := newest_reached older
    have found := strand?_of_nodup (strandIds_nodup reach) (EntryRecords.clearing_top path).1
    obtain ⟨y, look, frozen⟩ := waiting_step reach step found due run
    obtain ⟨same, mode', active'⟩ := frozen due run
    have mem := List.mem_of_find?_eq_some look
    have id_ := ExitOthers.strand_id look
    have next := Clearing.more path due step mem id_ same
    have here := same.trans frames
    have awake := (active' (by rw [frames]; simp)).trans done
    by_cases empty : y.pending = []
    · exact .inl ⟨_, _, y, List.suffix_refl _, sub, next, id_.trans sid, here,
        ready_of_mem (strandIds_nodup (newest_reached ex)) mem live awake empty mode' here⟩
    exact .inr ⟨y, next, id_.trans sid, here, empty, mode', awake⟩

/-- Installation and the eventual running row bracket the first ready
point. The retained suffix starts at the actual argument evaluation. -/
theorem first_replacement {Ty : Type} [DecidableEq Ty] {R : Realized C P Ty}
    {w : CallWrites.Ongoing R} {v : Machine P} {st last : Strand P} {k : Nat}
    {earlier later : List (Machine P)}
    (made : R.StepFrom m w.call.strand st v) (transfer : w.Transfer m w.call.strand st k)
    (segment : AboveIn w.call.strand w.call.depth v m earlier (n :: later))
    (ex : Execution R.code R.env (n :: later))
    (run : RunningFrame R.code R.env n w.call.strand last g) :
    ∃ a b prior y h, AboveIn w.call.strand w.call.depth a b prior (n :: later) ∧
      (v :: m :: earlier) <:+ (a :: b :: prior) ∧
      Clearing R.code R.env h a (b :: prior) y ∧ y.id = w.call.strand ∧
      y.frames = h :: w.below ∧ Ready a y.id h ∧ h.act = (w.call.act.1, k) := by
  obtain ⟨number, _, f, store, evs, entry, args, rel, frames, act, running, res⟩ := transfer
  have found := running.2.2.1
  have empty := running.2.2.2.1
  have mode := running.2.2.2.2.1
  have sid := ExitOthers.strand_id found
  have ready := ready_of_running running
  obtain ⟨_, z, there, active, _⟩ := ready
  have eq : z = st := Option.some.inj (there.symm.trans found)
  subst z
  have row : RanRow R.code m st.id st f w.below store evs (.tail entry args rel) := by
    rw [sid]
    exact ⟨ready_of_running running, found, frames, res⟩
  obtain ⟨u, e, raw, done⟩ := made.control empty mode frames res
  have strands := Strands.tail_strands raw
  have stored := Strands.tail_store raw
  rw [Machine.afterRow_strands, Machine.afterRow_counts] at strands
  rw [Machine.afterRow_store, Machine.afterRow_counts] at stored
  have valid : m.record = true → ∀ x v ts, (x, v) ∈ args → v.targets = some ts →
      refValid u.trace (.binding (f.origin, (m.counts f.origin).acts) x) = true := by
    intro record x val ts mem refers
    have now := transfer_valid raw (afterRow_record record _ _ _) mem refers
    rwa [Machine.afterRow_counts] at now
  have seen := ReplaySteps.found (n := u) found (by exact sid) strands
  let h : Frame P := { point := entry, act := (f.origin, (m.counts f.origin).acts),
                        dests := f.dests, origin := f.origin }
  have placed : ∃ x, Clearing R.code R.env h v (m :: earlier) x ∧ x.id = w.call.strand ∧
      x.frames = h :: w.below ∧ x.mode = .run ∧ x.completed = false := by
    have step : stepAt R.code R.env m (.strand w.call.strand) = some v := made.2.2.2.1
    rw [done] at step ⊢
    refine ⟨_, .installed step (List.mem_of_find?_eq_some seen) rfl ?_, sid, rfl, mode, active⟩
    simp only [empty, List.nil_append]
    exact Replaced.tail row stored valid
  obtain ⟨x, installed, id_, top, runMode, awake⟩ := placed
  rcases clearing_until installed top runMode awake segment.starts ex run.2.1 with
    ⟨a, prior, y, pos, after, path, same, shape, first⟩ | ⟨y, path, same, _, due, _⟩
  · cases prior with
    | nil =>
      have len := after.length_le
      simp only [List.length_cons, List.length_nil] at len
      omega
    | cons b prior =>
      refine ⟨a, b, prior, y, h, segment.from_later pos after, after, path, same.trans id_, shape, first, ?_⟩
      have origin : f.act.1 = f.origin :=
        (FrameReach.struct_reaches running.1).org st (List.mem_of_find?_eq_some found) f (by rw [frames]; simp)
      rw [number, ← act, origin]
      rfl
  · have atEnd := strand?_of_nodup (strandIds_nodup run.1) (EntryRecords.clearing_top path).1
    rw [same, id_] at atEnd
    obtain rfl := Option.some.inj (atEnd.symm.trans run.2.2.1)
    exact (due run.2.2.2.1).elim

end Kernel.ClauseReads
