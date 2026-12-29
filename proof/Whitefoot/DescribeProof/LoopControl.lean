import Whitefoot.DescribeProof.LoopSteps
import Whitefoot.DescribeProof.SiteReturn
import Whitefoot.ConcurrencyProof.FrameSample

/-! Physical return and continuation steps on the actual strand. -/

namespace Kernel.DescribeProof.Loop

open ReadyArrivalsProof FrameStep StrandOrigins

variable {b : Started SiteCode} {env : Env} {m u : Machine SourcePt}
  {st : Strand SourcePt} {g f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {t : Store} {evs : List RowEvent} {ctl : Control SourcePt} {next : SourcePt}

private theorem control (run : Launch.Running b env m st g fs t evs ctl)
    (step : stepBy b env m st.id = some u) :
    ∃ n e accs eff, applyControl env (m.afterRow st.id t evs) (Launch.tick st) g fs ctl accs eff = .next n e ∧
      commit n e = u := by
  obtain ⟨n, e, raw⟩ := stepBy_next step
  simp only [stepBy, raw] at step
  split at step
  · refine ⟨n, e, RowEvent.accesses evs,
      ((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared, ?_, Option.some.inj step⟩
    rw [stepStrand_row run.live run.lookup run.active run.room run.empty run.mode] at raw
    have row := run.row
    simp only [rowStep, Launch.tick, run.frames, Strand.reach] at row raw ⊢
    rw [row] at raw
    exact raw
  · cases step

theorem advance (run : Launch.Running b env m st g fs t evs (.goto next))
    (step : stepBy b env m st.id = some u) :
    u.strand? st.id = some {Launch.tick st with frames := {g with point := next} :: fs} ∧
    u.store = t ∧ u.members = m.members := by
  obtain ⟨n, e, _, _, raw, rfl⟩ := control run step
  simp only [applyControl] at raw
  cases raw
  refine ⟨strand?_setStrand_self _ rfl ((strand?_same (Machine.afterRow_strands _ _ _ _) _).trans run.lookup),
    Machine.afterRow_store _ _ _ _, FrameSample.afterRow_members _ _ _ _⟩

theorem invisible {c : SiteCode} (names : Root → Root) (frames : st.frames = g :: fs)
    (between_ : c.between g.point = true) :
    (st.asStatements c names).mode = .joining [] [] g.point := by
  simp [Strand.asStatements, frames, between_]

theorem returned {w : MemberAt} (run : Launch.Running b env m st g (f :: fs) t evs ctl)
    (step : stepBy b env m st.id = some u) (plain : st.reach.redirect = [])
    (role : g.point.caller = some (.member w)) (phase : g.point.phase = memberReturnPhase)
    (iter : b.code.iteration w = true) :
    b.code.loopStep g.point = true ∧ b.code.between g.point = true ∧
    Handed w g.act (w.bound.filter fun name => (Place.binding g.act name).outsideCopies) m.store t ∧
    u.store = t.dropActivation g.act ∧
    u.strand? st.id = some {Launch.tick st with frames := f :: fs} := by
  have site : b.code.siteAt g.point = none := by
    apply List.find?_eq_none.mpr
    intro s _
    cases s.form <;> simp [role, phase, memberReturnPhase]
  have has : b.code.hasMember w = true := by
    unfold SiteCode.iteration at iter
    simp [SiteCode.hasMember, iter]
  have row := run.row
  change execRow st.reach (b.code.rowAt g.point g.act) m.store [] = _ at row
  simp only [SiteCode.rowAt, site, role, has, phase, beq_self_eq_true, ↓reduceIte] at row
  obtain ⟨rfl, writes⟩ := handBack plain row
  obtain ⟨n, e, _, _, raw, rfl⟩ := control run step
  obtain ⟨classify, hidden⟩ := hidden_return role phase iter
  refine ⟨classify, hidden, writes, ?_, ?_⟩
  · change n.store = _
    rw [MemberStacks.ret_next raw, ReplayEffects.setStrand_store, Machine.dropActivation_store,
      Machine.emit_store, Machine.afterRow_store]
  · change n.strand? st.id = _
    rw [MemberStacks.ret_next raw]
    refine strand?_setStrand_self _ rfl ((strand?_same ?_ _).trans run.lookup)
    rw [Machine.dropActivation_strands, Machine.emit_strands, Machine.afterRow_strands]

#print axioms returned

end Kernel.DescribeProof.Loop
