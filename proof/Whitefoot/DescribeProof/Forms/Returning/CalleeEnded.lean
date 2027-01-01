module

public import Whitefoot.DescribeProof.AfterReturn

/-!
# The callee that returned before its caller arrives again (#2124)

A caller whose row called a body arrives again only after the callee
returned: the callee's frame stays above the caller's through every other
step of the strand (`above_step`), and an arrival has the caller's frame on
top. So the callee's last row ran at the machine right before the arrival
(`callee_ended`). `returned_at` and the comparisons of the slots take the
`CalleeEnds` this gives.
-/

@[expose] public section


namespace Kernel.DescribeProof

open ReadyArrivalsProof CallProof Others

section Step

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {s : StrandId}

/-- One step keeps a callee above the frame that waits for it, or is the
callee's return to that frame. -/
theorem above_step {y0 y : Machine P} {from_ : StepSource} {below : Frame P} {callers : List (Frame P)}
    {dests : List Place} {st1 : Strand P} (reach : R.run.Reached y0) (history : R.run.AgreedRun y0)
    (reached : Reaches R.code R.env (Machine.start R.code) y) (step : stepAt R.code R.env y0 from_ = some y)
    (live : y.ended = none) (found : y0.strand? s = some st1) (on : Above below callers dests st1.frames) :
    (∃ st, y.strand? s = some st ∧ Above below callers dests st.frames) ∨
      ∃ h rs store events, Ready y0 s h ∧ st1.frames = h :: below :: callers ∧
        execRow st1.reach (Code.rowAt R.code h.point h.act) y0.store [] = .ok store events (.ret rs) := by
  have live0 := running_of_stepAt step
  by_cases host : from_ = .host s
  · subst host
    obtain ⟨z, k, dest, writes, next, _, hz, mem, id_, _, mode, strands⟩ := HostCalls.produced_strands step
    obtain rfl := Option.some.inj (found.symm.trans hz)
    refine .inl ⟨{ st1 with mode := .host k dest writes next (some (R.env.inputs.hostOutcome st1.origin k)) },
      strand_listed reached ?_ id_, on⟩
    rw [strands]
    exact List.mem_map.2 ⟨st1, mem, by simp⟩
  by_cases mine : from_ = .strand s
  · subst mine
    obtain ⟨u, effects, raw⟩ := stepBy_next step
    have eq : y = commit u effects := ReplaySteps.commitOf step raw
    obtain ⟨_, ⟨z, hz, active⟩, _⟩ := stepStrand_next_shape raw
    obtain rfl := Option.some.inj (found.symm.trans hz)
    obtain ⟨X, here, count⟩ : ∃ X, y.strand? s = some X ∧ X.steps = st1.steps + 1 := by
      rcases StrandSteps.ownCount (Realized.run_at.mp reach.2.2.1) step found with ended | own
      · rw [live] at ended
        cases ended
      · exact own
    have there : X ∈ u.strands := by
      have mem := List.mem_of_find?_eq_some here
      rw [eq] at mem
      exact mem
    have moved_ : ∀ z ∈ y0.strands, z.id = s → z ≠ X := by
      intro z mem own same
      obtain rfl := Option.some.inj (found.symm.trans (strand_listed (Realized.run_at.mp reach.2.2.1) mem own))
      rw [← same] at count
      omega
    have own := ExitOthers.strand_id here
    by_cases mode : st1.mode = .run
    · cases frames : st1.frames with
      | nil =>
        obtain ⟨over, k, eq', _⟩ := on
        rw [frames] at eq'
        exact absurd eq'.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      | cons h rest =>
        by_cases due : st1.pending = []
        · obtain ⟨store, evs, ctl, u', e', row, control, eq'⟩ := reach.rowNext step found due mode frames
          have there : X ∈ u'.strands := by
            have mem := List.mem_of_find?_eq_some here
            rw [eq'] at mem
            exact mem
          rcases control_ran (c := R.code) (new := fun _ => True) (st := { st1 with steps := st1.steps + 1 }) frames
              mode ⟨_, _, _, _, row⟩ (fun _ _ => trivial) control X there with old | ⟨moved, _⟩ | ⟨born, _⟩
          · rw [ReplaySteps.rowMachine_strands] at old
            exact absurd rfl (moved_ X old own)
          · rcases row_above moved (frames ▸ on) with on | ⟨_, rfl, rs, rfl⟩
            · exact .inl ⟨X, here, on⟩
            · exact .inr ⟨h, rs, store, evs, ⟨live0, st1, found, active, due, mode, _, frames⟩, rfl, row⟩
          · obtain ⟨_, _, _, _, _, _, ⟨_, _, zero⟩, _⟩ := born
            omega
        · obtain ⟨st2, found', _, frames', _⟩ := own_step reach history found mode frames (fun ready => by
            obtain ⟨_, z, hz, _, owes, _⟩ := ready
            obtain rfl := Option.some.inj (found.symm.trans hz)
            exact due owes) step
          exact .inl ⟨st2, found', by rw [frames', ← frames]; exact on⟩
    · rcases strand_moves (c := R.code) (new := fun _ => True) found (fun _ _ _ _ _ => trivial) raw X there with
        old | ⟨move, _⟩ | born
      · exact absurd rfl (moved_ X old own)
      · exact .inl ⟨X, here, move_above move mode on⟩
      · obtain ⟨_, _, _, _, _, _, ⟨_, _, zero⟩, _⟩ := born
        omega
  · exact .inl ⟨st1, (record_kept reach found mine host step live).trans found, on⟩

end Step

section Source

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The callee of the row an activation left last returned before the
activation's next arrival. -/
theorem callee_ended {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {entry resume : SourcePt} {given : List (String × Held)} {dests : List Place}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume)) :
    ∃ k rs atEnd, CalleeEnds R src prior s g.act earlier k rs atEnd := by
  have good : ∀ n, Reaches (R.started src start received) env (Machine.start (R.started src start received)) n →
      (w.realized src env start received).run.Reached n ∧ (w.realized src env start received).run.AgreedRun n :=
    fun n reach => (h.runsAt free reach).owned
  have reachMade := newest_reached (execution_suffix (m :: prior) made earlier ex
    (row.before.trans (List.suffix_cons m prior)))
  have own : g.act = f.readAct := (read_ready (h.runsAt free reachMade).toLandsAt row.ready).symm.trans row.own
  obtain ⟨n0, sub0, mine, _, _⟩ := left_by (h.lands free ex) ex ready arrives row
  obtain ⟨_, z, hz, _, due, mode, callers, frames0⟩ := id row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans hz)
  have first : ∃ st, n0.strand? s = some st ∧ Above { g with point := resume } callers dests st.frames := by
    obtain ⟨u, es, control, rfl⟩ := ReplaySteps.rowNextOfPlain (c := R.started src start received) mine row.running
      due mode frames0 row.row rfl
    have strands := Strands.call_strands control
    have sid : strand.id = s := ExitOthers.strand_id row.running
    let callee : Frame SourcePt :=
      { point := entry, act := (g.origin, ((ReplaySteps.rowMachine made strand.id store events).counts g.origin).acts),
        dests, origin := g.origin }
    let waiting := { strand with steps := strand.steps + 1, frames := callee :: { g with point := resume } :: callers }
    refine ⟨waiting, strand_listed (R := w.realized src env start received) (x := waiting)
      (newest_reached (execution_suffix (m :: prior) _ (made :: earlier) ex sub0)) ?_ sid, ⟨[], callee, rfl, rfl⟩⟩
    show waiting ∈ u.strands
    rw [strands, ReplaySteps.rowMachine_strands]
    exact List.mem_map.2 ⟨strand, List.mem_of_find?_eq_some row.running, by simp [waiting, callee]⟩
  -- The arrival has the caller's frame on top, so no callee is above it.
  have over : ¬ ∃ st, m.strand? s = some st ∧ Above { g with point := resume } callers dests st.frames := by
    rintro ⟨st, found, on⟩
    obtain ⟨_, z, hz, _, _, _, rest, top⟩ := id ready
    obtain rfl := Option.some.inj (found.symm.trans hz)
    have reach := newest_reached ex
    have sorted := StackOrder.activationOrder (good m reach).1 (List.mem_of_find?_eq_some found)
    rw [top] at on sorted
    have lt := above_top on sorted
    change g.act.2 < f.act.2 at lt
    rw [← read_ready (h.runsAt free reach).toLandsAt ready, ← own] at lt
    exact Nat.lt_irrefl _ lt
  cases prior with
  | nil => exact absurd (List.suffix_nil.1 row.before) (List.cons_ne_nil _ _)
  | cons m0 before =>
    obtain ⟨⟨from_, step⟩, ex0⟩ := execution_tail ex
    obtain ⟨reached0, agreed0⟩ := good m0 (newest_reached ex0)
    rcases List.suffix_cons_iff.1 row.before with same | inside
    · -- The call's own step cannot lead to the arrival.
      obtain ⟨rfl, rfl⟩ := List.cons.inj same
      rcases List.suffix_cons_iff.1 sub0 with eq | shorter
      · obtain ⟨rfl, _⟩ := List.cons.inj eq
        exact absurd first over
      · have := shorter.length_le
        simp only [List.length_cons] at this
        omega
    · have size : earlier.length < before.length := by
        have := inside.length_le
        simp only [List.length_cons] at this
        omega
      have waits : ∀ x rest, (x :: rest) <:+ (m0 :: before) → (made :: earlier).length ≤ rest.length →
          ¬ Ready x s ({ g with point := resume } : Frame SourcePt) := by
        intro x rest sub long there
        have reach := newest_reached (execution_suffix (m :: m0 :: before) x rest ex
          (sub.trans (List.suffix_cons _ _)))
        exact row.last x rest sub (by simp only [List.length_cons] at long; omega) _
          ((read_ready (h.runsAt free reach).toLandsAt there).trans own) there
      have sub1 : (n0 :: made :: earlier) <:+ (m0 :: before) := by
        refine List.suffix_of_suffix_length_le sub0 (List.suffix_cons m _) ?_
        simp only [List.length_cons]
        omega
      obtain ⟨st, found, on⟩ := called_since (R := w.realized src env start received) good (later := made :: earlier)
        first before m0 ex0 sub1 (running_of_stepAt step) waits
      rcases above_step (R := w.realized src env start received) reached0 agreed0 (newest_reached ex) step ready.1
        found on with on | ⟨k, rs, store', events', readyK, frames, ran⟩
      · exact absurd on over
      · refine ⟨k, rs, m0.afterRow s store' events', ⟨st, m0, before, { g with point := resume }, callers, ?_, size,
          frames, rfl⟩⟩
        refine ⟨List.suffix_refl _, readyK, ?_, found, store', events', ran, rfl⟩
        intro n' later' sub long
        have := sub.length_le
        simp only [List.length_cons] at this
        omega

end Source

end Kernel.DescribeProof
