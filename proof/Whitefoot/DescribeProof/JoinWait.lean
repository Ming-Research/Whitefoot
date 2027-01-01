module

public import Whitefoot.DescribeProof.ChildReturn
public import Whitefoot.DescribeProof.Moments

/-!
# The wait for a bound result (part L8, #2187)

The join names the child by the destination the start chose. The caller
waits until the step that writes the result. Just before that step the child
has completed, with the destination still the same, and the caller has not
run since the row of the join. Thus the first machine where the caller runs
again is the machine of the next arrival.
-/

@[expose] public section


namespace Kernel.DescribeProof

open ReadyArrivalsProof Others StrandLocal StepShares

namespace Arrivals

theorem waits_one {C P : Type} [Code C P] {c : C} {env : Env} {n n1 : Machine P}
    {s : StrandId} {g : Frame P} {st : Strand P} {store : Store} {events : List RowEvent}
    {dest : Place} {next : P} (ready : Ready n s g) (running : n.strand? s = some st)
    (row : execRow st.reach (Code.rowAt c g.point g.act) n.store [] = .ok store events (.joinOne dest next))
    (step : stepBy c env n s = some n1) :
    ∃ t y st1 callers, t ∈ g.children ∧ n.strand? t = some y ∧ y.resultTo = some dest ∧
      n1.strand? s = some st1 ∧ st1.mode = .joining [t] [] next ∧
      st1.frames = { g with children := g.children.filter (· != t) } :: callers ∧
      st1.pending = [] ∧ st1.completed = false ∧ st1.holding = st.holding ∧
      n1.store = store ∧ n1.trace = (n.afterRow s store events).trace := by
  obtain ⟨_, _, there0, going, _⟩ := id ready
  obtain rfl := Option.some.inj (running.symm.trans there0)
  obtain ⟨sid, _, pending, callers, eff, N, es, raw, rfl⟩ := row_step ready running row step
  obtain ⟨t, y, child, found, to_, strands⟩ := Strands.joinOne_strands raw
  rw [Machine.afterRow_strands] at strands found
  have there := Strands.strandAt_setL_self (xs := n.strands) (i := s) (y := st) (st := { st with
    steps := st.steps + 1, mode := .joining [t] [] next,
    frames := { g with children := g.children.filter (· != t) } :: callers }) running rfl
  rw [← strands] at there
  refine ⟨t, y, _, callers, child, found, to_, there, rfl, rfl, pending, going, rfl, ?_⟩
  simp only [applyControl] at raw
  split at raw
  · cases raw
    exact ⟨Machine.afterRow_store n s store events, rfl⟩
  · cases raw

end Arrivals

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {dest : Place} {next : SourcePt}

/-- The last step of the wait reads the result of the child's last row.
Before that step, the caller's readable roots have the contents the row left. -/
theorem joined_at (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.joinOne dest next)) :
    R.Moment src m prior s f m.view [] ∧ f.point = next ∧
    ∃ t under n later k rs atEnd, t ∈ g.children ∧ FrameReturns R src prior t under n later k rs atEnd ∧
      later.length + 1 < prior.length ∧ under.frames = [k] ∧ under.resultTo = some dest ∧
      ∃ z st y, (w.realized src env start received).run.StepFrom z s st m ∧ st.pending = [] ∧
        st.mode = .joining [t] [] next ∧ st.frames ≠ [] ∧ st.holding = strand.holding ∧
        z.strand? t = some y ∧ y.resultTo = some dest ∧ y.result = some (.owned (packResults rs)) ∧
        SameOn (Readable ActOrder.machine.home s strand.holding) store z.store ∧
        ∃ new : List Event, z.trace = (made.afterRow s store events).trace ++ new.toArray ∧
          ∀ e ∈ new, EvApart (Readable ActOrder.machine.home s strand.holding) e := by
  obtain ⟨x, sub, step, _, _⟩ := left_by (h.runsAt free (newest_reached ex)).toLandsAt ex ready arrives row
  obtain ⟨t, y0, st, callers, child, found0, to0, found, mode, stack, due, active, holds, stored, trace⟩ :=
    Arrivals.waits_one row.ready row.running row.row step
  have reachMade := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  have own : g.act = f.readAct := (read_ready (h.runsAt free reachMade).toLandsAt row.ready).symm.trans row.own
  have until_ := Arrivals.wait_since (R := w.realized src env start received) found active due mode
    (g := { g with children := g.children.filter (· != t) }) stack prior m ex (h.runsAt free (newest_reached ex)).landed sub ready.1 fun n rest inside size there => by
      refine row.last n rest inside (by simp only [List.length_cons] at size; omega) _ ?_ there
      exact (read_ready (h.runsAt free (newest_reached (execution_suffix _ n rest ex
        (inside.trans (List.suffix_cons _ _))))).toLandsAt there).trans own
  rcases until_ with waiting | ⟨z, rest, rfl, waited, hfrom, back⟩
  · obtain ⟨_, _, found', _, _, run, _⟩ := ready
    obtain rfl := Option.some.inj (waiting.found.symm.trans found')
    cases mode.symm.trans run
  have exZ := (execution_tail ex).2
  obtain ⟨y, foundY, same⟩ := Owing.strand_along reachMade (JoinStarts.suffix_reaches _ z made earlier exZ row.before) found0
  have target := same.trans to0
  have done_ : y.completed = true := by
    obtain ⟨u, es, raw, _⟩ := ConsumeKeeps.stepBy_commit hfrom.2.2.2.1
    obtain ⟨live, _, unspent⟩ := stepStrand_next_shape raw
    have done := Hold.joining_done live waited.found active unspent due mode raw
    have no := List.find?_eq_none.mp (show [t].find? _ = none from done) t List.mem_cons_self
    simpa [foundY] using no
  obtain ⟨under, n, later, k, rs, atEnd, ends, alone, to_, value⟩ :=
    ChildReturn.returned h free target done_ rest z exZ (List.mem_of_find?_eq_some foundY)
  rw [ExitOthers.strand_id foundY] at ends
  have followed : later.length + 1 < (z :: rest).length := by
    rcases List.suffix_cons_iff.mp ends.before with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      obtain ⟨_, _, there, going, _⟩ := ends.ready
      obtain rfl := Option.some.inj (foundY.symm.trans there)
      rw [done_] at going
      cases going
    · have := shorter.length_le
      simp only [List.length_cons] at this ⊢
      omega
  have sameStore := waited.same
  have sameTrace := waited.trace
  rw [stored, holds] at sameStore
  rw [trace, holds] at sameTrace
  refine ⟨.inr ⟨made, earlier, g, strand, store, events, _, row, rfl, m, z :: rest, List.suffix_refl _,
    ?_, ?_, ?_, rfl⟩, congrArg Frame.point (ready_frame ready back), t, under, n, later, k, rs, atEnd, child,
    ends, followed, alone, to_, z, st, y, hfrom, due, mode, by rw [stack]; exact List.cons_ne_nil _ _, holds, foundY, target,
    value, sameStore, sameTrace⟩
  · have := row.before.length_le
    simp only [List.length_cons] at this ⊢
    omega
  · obtain ⟨_, a, ha, _, _, run, cs, frames⟩ := ready
    exact ⟨a, f, cs, ha, run, frames, rfl⟩
  · rintro u between within size less ⟨a, _, _, ha, run, _⟩
    rcases List.suffix_cons_iff.1 within with eq | inside
    · have := congrArg List.length eq
      simp only [List.length_cons] at this less
      omega
    · have same' := waited.during u between inside (by simp only [List.length_cons]; omega)
      obtain rfl := Option.some.inj (same'.symm.trans ha)
      cases mode.symm.trans run

end Kernel.DescribeProof
