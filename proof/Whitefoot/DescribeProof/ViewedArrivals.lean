module

public import Whitefoot.DescribeProof.SiteBegins

/-!
# The arrivals of an execution as the source's statements have it (part L8)

`Machine.asStatements` gives a machine whose members' frames are of the
activation that reached their site. Its strands are the machine's: each has the
machine's count of steps, and executes a row of the source next where the
machine's does and stands at a point of the source (`ready_viewed`,
`viewed_ready`). A frame of a member is read there where the machine's is, in
one activation and at one statement (`frame_reads`). So the step after which a
strand's record is another arrives in the read execution too
(`viewed_arrives`), and the record of the activation it arrives in is at the
statement the strand stands at (`viewed_record`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace ViewedArrivals

open ReadyArrivalsProof Others

variable {c : SiteCode}

/-! ## A machine as it is read -/

theorem viewed_eq (some_ : c.sites.isEmpty = false) (m : Machine SourcePt) :
    m.asStatements c =
      { m.asSource with strands := m.strands.map (Strand.asStatements c (viewNames m.running)) } := by
  unfold Machine.asStatements
  rw [some_]
  rfl

theorem viewed_ended (c : SiteCode) (m : Machine SourcePt) : (m.asStatements c).ended = m.ended := by
  unfold Machine.asStatements
  split <;> rfl

theorem viewed_strand (some_ : c.sites.isEmpty = false) (m : Machine SourcePt) (s : StrandId) :
    (m.asStatements c).strand? s = (m.strand? s).map (Strand.asStatements c (viewNames m.running)) := by
  rw [viewed_eq some_]
  show (m.strands.map (Strand.asStatements c (viewNames m.running))).find? (·.id == s) =
    (m.strands.find? (·.id == s)).map (Strand.asStatements c (viewNames m.running))
  rw [List.find?_map]
  rfl

theorem viewed_mode {names : Root → Root} {st : Strand SourcePt} {g : Frame SourcePt}
    {callers : List (Frame SourcePt)} (frames : st.frames = g :: callers) :
    (st.asStatements c names).mode = if c.between g.point then .joining [] [] g.point else st.mode := by
  simp only [Strand.asStatements, frames]

/-- A strand that executes a row of the source next in a machine as it is read
does so in the machine, at a point of the source. -/
theorem ready_viewed (some_ : c.sites.isEmpty = false) {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}
    (ready : Ready (m.asStatements c) s f) :
    ∃ g, Ready m s g ∧ c.between g.point = false ∧ f = g.asStatement (viewNames m.running) := by
  obtain ⟨live, st, found, active, pending, mode, rest, frames⟩ := ready
  rw [viewed_strand some_] at found
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp found
  have live : m.ended = none := (viewed_ended c m).symm.trans live
  have frames : x.frames.map (Frame.asStatement (viewNames m.running)) = f :: rest := frames
  cases fs : x.frames with
  | nil =>
    rw [fs] at frames
    cases frames
  | cons g callers =>
    rw [fs, List.map_cons] at frames
    rw [viewed_mode fs] at mode
    have on : c.between g.point = false := by
      cases between : c.between g.point with
      | false => rfl
      | true =>
        rw [between, ite_eq_left rfl] at mode
        cases mode
    rw [on, ite_eq_right Bool.false_ne_true] at mode
    exact ⟨g, ⟨live, x, hx, active, pending, mode, callers, fs⟩, on, (List.cons.inj frames).1.symm⟩

/-- A strand that executes a row next at a point of the source does so in the
machine as it is read. -/
theorem viewed_ready (some_ : c.sites.isEmpty = false) {m : Machine SourcePt} {s : StrandId} {g : Frame SourcePt}
    (ready : Ready m s g) (on : c.between g.point = false) :
    Ready (m.asStatements c) s (g.asStatement (viewNames m.running)) := by
  obtain ⟨live, x, hx, active, pending, mode, callers, fs⟩ := ready
  refine ⟨(viewed_ended c m).trans live, x.asStatements c (viewNames m.running), ?_, active, pending, ?_,
    callers.map (Frame.asStatement (viewNames m.running)), ?_⟩
  · rw [viewed_strand some_, hx]
    rfl
  · rw [viewed_mode fs, on, ite_eq_right Bool.false_ne_true]
    exact mode
  · show x.frames.map (Frame.asStatement (viewNames m.running)) = _
    rw [fs]
    rfl

/-! ## A frame as it is read -/

/-- A point is read under other names where it was: in one activation, at one
statement and one point of the source. -/
theorem point_reads (names : Root → Root) (pt : SourcePt) :
    (∀ own, PointReading.act (pt.asStatement names) ((pt.inside.map (·.base)).getD own) = PointReading.act pt own) ∧
      PointReading.statement (pt.asStatement names) = PointReading.statement pt ∧
      SPt.of (pt.asStatement names) = SPt.of pt := by
  obtain ⟨fn, pos, phase, caller⟩ := pt
  rcases caller with _ | (_ | _ | ⟨_ | _, _, _ | _⟩) <;> exact ⟨fun _ => rfl, rfl, rfl⟩

theorem frame_reads (names : Root → Root) (g : Frame SourcePt) : (g.asStatement names).readAct = g.readAct :=
  (point_reads names g.point).1 g.act

/-- A site is launched at a point under other names where it is at the point. -/
theorem siteAt_viewed (names : Root → Root) (pt : SourcePt) : c.siteAt (pt.asStatement names) = c.siteAt pt := by
  obtain ⟨fn, pos, phase, caller⟩ := pt
  refine congrArg (fun p => c.sites.find? p) (funext fun s => ?_)
  rcases caller with _ | (_ | _ | ⟨_ | _, _, _ | _⟩) <;> cases s.form <;> rfl

/-! ## The arrival of a step -/

/-- A strand that arrives by a step is new, or took a step from a machine where
it had a frame. -/
theorem arrival_moved {P : Type} {m0 m : Machine P} (nd : (m.strands.map (·.id)).Nodup) {a : StepArrival P}
    (mem : a ∈ stepArrivals m0 m) {y : Strand P} (hy : m.strand? a.strand = some y) :
    m0.strand? a.strand = none ∨ ∃ x, m0.strand? a.strand = some x ∧ x.steps ≠ y.steps ∧ x.frames ≠ [] := by
  unfold stepArrivals at mem
  split at mem
  · cases mem
  obtain ⟨z, hz, made⟩ := List.mem_filterMap.mp mem
  try dsimp only at made
  have now : m.strand? z.id = some z := strand?_of_nodup nd hz
  have id : z.id = a.strand := by
    repeat' split at made
    all_goals first
      | (cases made; done)
      | (cases made; rfl)
  rw [id] at now
  have same : y = z := Option.some.inj (hy.symm.trans now)
  subst same
  rw [id] at made
  cases was : m0.strand? a.strand with
  | none => exact .inl rfl
  | some x =>
    rw [was] at made
    dsimp only at made
    refine .inr ⟨x, rfl, fun same => ?_, fun none_ => ?_⟩
    · repeat' split at made
      all_goals first
        | (cases made; done)
        | exact absurd (beq_iff_eq.mpr same) ‹_›
    · rw [none_] at made
      try dsimp only at made
      repeat' split at made
      all_goals first
        | contradiction
        | (cases made; done)

section Execution

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The strands of a machine as it is read have distinct identities. -/
theorem viewed_nodup {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) :
    (((m.asStatements (R.code src)).strands).map (·.id)).Nodup := by
  rw [Machine.asStatements_ids]
  exact strandIds_nodup (newest_reached ex)

/-- A step after which a strand's record is another arrives, in the execution as
it is read, at the row of the source the strand executes next. -/
theorem viewed_arrives (some_ : (R.code src).sites.isEmpty = false) {m m0 : Machine SourcePt}
    {before : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: m0 :: before))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready (m.asStatements (R.code src)) s f)
    (changed : ¬ m.strand? s = m0.strand? s) :
    ∃ a ∈ stepArrivals (m0.asStatements (R.code src)) (m.asStatements (R.code src)), a.strand = s ∧ a.frame = f := by
  obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
  obtain ⟨g, raw, _, _⟩ := ready_viewed some_ ready
  obtain ⟨a, mem, strand, _⟩ := stepArrives (newest_reached earlier) step raw changed
  subst strand
  obtain ⟨_, x, hx, _⟩ := raw
  obtain ⟨live, y, hy, active, pending, mode, rest, frames⟩ := ready
  have id : y.id = a.strand := StepWalk.found_id hy
  have steps : y.steps = x.steps := by
    rw [viewed_strand some_, hx] at hy
    cases hy
    rfl
  have arrives := stepArrivals_of (m := m0.asStatements (R.code src)) live (List.mem_of_find?_eq_some hy) active pending
    mode frames (by
      rw [id, viewed_strand some_]
      rcases arrival_moved (strandIds_nodup (newest_reached ex)) mem hx with none_ | ⟨z, hz, moved, had⟩
      · left
        rw [none_]
        rfl
      · refine .inr ⟨z.asStatements (R.code src) (viewNames m0.running), by rw [hz]; rfl, ?_, fun none_ => ?_⟩
        · rw [steps]
          exact moved
        · exact had (List.map_eq_nil_iff.mp none_))
  rw [id] at arrives
  exact arrives

/-- In the execution as it is read, the activation of a strand that executes a
row of the source next has a record, and its last arrival was at the statement
the strand stands at. -/
theorem viewed_record (some_ : (R.code src).sites.isEmpty = false) :
    ∀ {prior : List (Machine SourcePt)} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt},
      Execution (R.started src start received) env (m :: prior) → Ready (m.asStatements (R.code src)) s f →
      ∃ r, recordOf R src (m.asStatements (R.code src) :: prior.map (Machine.asStatements (R.code src))) s f.readAct =
          some r ∧
        PointReading.statement r.last = PointReading.statement f.point
  | [], m, s, f, ex, ready => by
    have nd := viewed_nodup ex
    obtain ⟨_, st, found, _, _, _, rest, frames⟩ := ready
    obtain ⟨a, mem, strand, frame⟩ := startArrivals_of found frames
    subst strand
    subst frame
    have one : R.recordsOf src [m.asStatements (R.code src)] = _ := recordsAt_one (m.asStatements (R.code src))
    have made : recordOf R src [m.asStatements (R.code src)] a.strand a.frame.readAct =
        some { entry := (m.asStatements (R.code src)).store, last := a.frame.point, took := [], opened := [] } := by
      unfold recordOf
      rw [one, Option.bind_some, into_get_self _ [] (startArrivals_strands nd) mem]
      exact step_get_self _ _ _
    exact ⟨_, made, rfl⟩
  | m0 :: before, m, s, f, ex, ready => by
    have nd := viewed_nodup ex
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) (before.map (Machine.asStatements (R.code src)))
      (m0.asStatements (R.code src))
    have hw' : R.recordsOf src (m0.asStatements (R.code src) :: before.map (Machine.asStatements (R.code src))) =
      some w := hw
    have e : R.recordsOf src (m.asStatements (R.code src) :: m0.asStatements (R.code src) ::
        before.map (Machine.asStatements (R.code src))) = _ := recordsAt_cons (m := m.asStatements (R.code src)) hw
    by_cases same : m.strand? s = m0.strand? s
    · -- The strand's record is as it was, and so is that of its activation.
      obtain ⟨g, raw, on, rfl⟩ := ready_viewed some_ ready
      have raw0 : Ready m0 s g := ready_of_same (running_of_stepAt step) raw same
      obtain ⟨r, record, last⟩ := viewed_record some_ earlier (viewed_ready some_ raw0 on)
      rw [frame_reads] at record ⊢
      refine ⟨r, ?_, last.trans ?_⟩
      · have old : (R.recordsOf src (m0.asStatements (R.code src) ::
            before.map (Machine.asStatements (R.code src)))).bind (·.get (s, g.readAct)) = some r := record
        rw [hw', Option.bind_some] at old
        show (R.recordsOf src (m.asStatements (R.code src) :: m0.asStatements (R.code src) ::
          before.map (Machine.asStatements (R.code src)))).bind (·.get (s, g.readAct)) = some r
        rw [e, Option.bind_some]
        refine (arrivalsInto_other g.readAct _ _ w fun b hb here => ?_).trans old
        subst here
        obtain ⟨_, x, hx, _⟩ := raw
        have now : (m.asStatements (R.code src)).strand? b.strand =
            some (x.asStatements (R.code src) (viewNames m.running)) := by
          rw [viewed_strand some_, hx]
          rfl
        have then_ : (m0.asStatements (R.code src)).strand? b.strand =
            some (x.asStatements (R.code src) (viewNames m0.running)) := by
          rw [viewed_strand some_, ← same, hx]
          rfl
        rcases arrival_moved nd hb now with none_ | ⟨z, hz, moved, _⟩
        · rw [none_] at then_
          cases then_
        · rw [then_] at hz
          cases hz
          exact moved rfl
      · exact (point_reads _ g.point).2.1.trans (point_reads _ g.point).2.1.symm
    · obtain ⟨a, mem, strand, frame⟩ := viewed_arrives some_ ex ready same
      subst strand
      subst frame
      show ∃ r, (R.recordsOf src (m.asStatements (R.code src) :: m0.asStatements (R.code src) ::
        before.map (Machine.asStatements (R.code src)))).bind (·.get (a.strand, a.frame.readAct)) = some r ∧ _
      rw [e, Option.bind_some, into_get_self _ w (stepArrivals_strands nd) mem, step_get_self]
      refine ⟨_, rfl, ?_⟩
      cases w.get (a.strand, a.frame.readAct) <;> rfl

end Execution

end ViewedArrivals
end DescribeProof
end Kernel
