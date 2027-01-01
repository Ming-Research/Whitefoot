module

public import Whitefoot.CalleeControl

/-! # Frame alignment across machine steps, independently of the schedule -/

@[expose] public section


namespace Kernel.CalleeRows

open FrameStep StepWalk ReadyArrivalsProof DescribeProof.MemberStacks

variable {ms : Ledger} {c : Started SiteCode} {ty : SourceTyping} {env : Env} {m n : Machine SourcePt}
  {x t : Strand SourcePt} {p : Option (Frame SourcePt)} {s : StrandId} {e : List Effect}

theorem Moving.resume (mv : Moving ms c m x p) {q : SourcePt}
    (same : n.strands = m.strands) (back : Onward c x.frames q)
    (id : t.id = x.id) (member : t.member = x.member) (starter : t.starter = x.starter)
    (frames : t.frames = x.frames) (run : t.mode = .run) : Aligned ms c (n.setStrand (t.goto q)) := by
  have mode : ∀ xs, t.mode.Onward (Onward c xs) := fun xs => by rw [run]; trivial
  have stack := mv.fits.1
  have par := mv.fits.2.2
  unfold Strand.goto
  split
  · rename_i f rest eq
    have head := frames.symm.trans eq
    rw [head] at stack par
    exact mv.set same id member starter ⟨stack.onward rfl rfl back.1 (back.2 _ _ head), mode _,
      par.onward rfl rfl (back.2 _ _ head)⟩
  · exact mv.set same id member starter ⟨frames.symm ▸ stack, mode _, frames.symm ▸ par⟩

theorem Moving.pending (mv : Moving ms c m x p) {a : Pending} {rest : List Pending}
    (h : pendingStep m { x with steps := x.steps + 1, pending := rest } a = .next n e) :
    Aligned ms c n := by
  cases a <;> simp only [pendingStep] at h <;> split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact mv.set (release_strands (by assumption)) rfl rfl rfl mv.fits)
    | (cases h; exact mv.set (endOfLife_strands (by assumption)) rfl rfl rfl mv.fits)
    | (cases h; exact mv.set (Machine.emit_strands _ _ _) rfl rfl rfl mv.fits)

theorem Aligned.strand (ok : Aligned ms c m) (i : Inputs c ty)
    (known : Known m) (future : Future ms n)
    (grow : ∀ o, (m.counts o).started ≤ (n.counts o).started)
    (h : stepStrand c env m s = .next n e) : Aligned ms c n := by
  obtain ⟨live, ⟨st, hs, active⟩, room⟩ := stepStrand_next_shape h
  obtain ⟨parent, wait, fit⟩ := ok s st hs
  have move : Free m st → Moving ms c m st parent :=
    fun free => ⟨ok, by rw [found_id hs]; exact hs, free, active, wait, fit⟩
  have onward := fit.2.1
  simp only [stepStrand, live, hs] at h
  rw [ite_eq_right (by simp [active]), ite_eq_right (by simp [room])] at h
  split at h
  · rename_i a rest owes
    have owes : st.pending = a :: rest := owes
    exact (move (by intro empty; rw [empty] at owes; cases owes)).pending h
  · rename_i owes
    split at h
    · rename_i mode
      have run : st.mode = .run := mode
      simp only [rowStep] at h
      split at h
      · cases h
      · rename_i f callers eq
        have frames : st.frames = f :: callers := eq
        have stack := fit.1.chain
        rw [frames] at stack
        split at h
        · cases h
        · rename_i store events ctl row
          obtain ⟨settled, roles⟩ := i.rows (f := f) stack.1 row
          obtain ⟨stamp, windows, h⟩ := Machine.stamped h
          refine (move (free_run m run)).control ?_ run owes frames h known future grow
            (Machine.afterStampedRow_counts m st.id store events stamp f.origin)
            (FrameSample.afterStampedRow_members m st.id store events stamp) settled roles
          exact Machine.afterStampedRow_strands _ _ _ _ _
    · rename_i ids cells next eq
      have mode : st.mode = .joining ids cells next := eq
      rw [mode] at onward
      split at h
      · cases h
      · rename_i ready
        have mv := move (by
          intro _ _ _ _ joins
          rw [mode] at joins
          cases joins
          exact ready)
        split at h
        · rename_i reduced
          split at h
          · rename_i joined
            cases h
            refine mv.resume ?_ onward rfl rfl rfl rfl rfl
            exact (Machine.emit_strands _ _ _).trans ((OwnStep.joinResults_strands _ joined).trans
              ((OwnStep.reduceCells_strands _ reduced).trans (Machine.emit_strands _ _ _)))
          · cases h
        · cases h
    · rename_i k dest writes next made eq
      have mode : st.mode = .host k dest writes next made := eq
      rw [mode] at onward
      have mv := move (by intro _ _ _ _ joins; rw [mode] at joins; cases joins)
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact mv.resume ((lifecycleWrite_strands (by assumption)).trans (Machine.emit_strands _ _ _))
             onward rfl rfl rfl rfl rfl)
    · rename_i o hd seen next eq
      have mode : st.mode = .atomic o hd seen next := eq
      rw [mode] at onward
      have mv := move (by intro _ _ _ _ joins; rw [mode] at joins; cases joins)
      simp only [atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact mv.set (Machine.emit_strands _ _ _) rfl rfl rfl ⟨fit.1, onward, fit.2.2⟩)
        | (cases h; exact mv.resume (Machine.emit_strands _ _ _) onward rfl rfl rfl rfl rfl)
        | (cases h; exact mv.set rfl rfl rfl rfl ⟨fit.1, onward, fit.2.2⟩)

theorem Aligned.produced (ok : Aligned ms c m) (h : produceStep env m s = some n) :
    Aligned ms c n := by
  unfold produceStep at h
  split at h
  · cases h
  · rename_i st hs
    obtain ⟨parent, wait, fit⟩ := ok s st hs
    split at h
    · rename_i k dest writes next eq
      have mode := fit.2.1
      rw [eq] at mode
      have free : Free m st := by intro _ _ _ _ joins; rw [eq] at joins; cases joins
      split at h
      · dsimp only at h
        split at h
        · rename_i made
          cases h
          obtain ⟨u, wrote, rfl⟩ := produce_writes made
          refine Aligned.keep (m := (u.markHost m.trace.size).setStrand
            { st with mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k)) }) ?_ rfl
          refine ok.install (more := []) (by rw [found_id hs]; exact hs) free id wait ?_
            rfl rfl rfl ⟨fit.1, mode, fit.2.2⟩ (by simp)
          rw [List.append_nil]
          exact (writePairs_strands wrote).trans (Machine.emit_strands _ _ _)
        · cases h
      · cases h
    · cases h

theorem Aligned.step (ok : Aligned ms c m) (i : Inputs c ty) {src : StepSource}
    (known : Known m) (future : Future ms n)
    (step : stepAt c env m src = some n) : Aligned ms c n := by
  have rel := stepAt_rel known.inv step
  cases src with
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; exact ok.keep rfl)
  | host s =>
    simp only [stepAt] at step
    split at step
    · exact ok.produced step
    · cases step
  | strand s =>
    have step : stepBy c env m s = some n := step
    obtain ⟨n', e, next⟩ := stepBy_next step
    simp only [stepBy, next] at step
    split at step
    · cases step
      exact (ok.strand i known future.committed (fun o => (rel.grow o).2) next).keep rfl
    · cases step

theorem Inputs.start (i : Inputs c ty) (future : Future ms (Machine.start c)) : Aligned ms c (Machine.start c) := by
  have settle := siteCode_rowsSettle (c := c) i.accepts i.formed
    (sitesFollow_of_formed i.formed) i.texts i.once
  intro s st hs
  have mem : st ∈ (Machine.start c : Machine SourcePt).strands := List.mem_of_find?_eq_some hs
  rw [List.mem_singleton.mp mem]
  refine ⟨none, ?_, ?_, True.intro, Parents.free True.intro (memberOf_plain c.code.entry_caller)⟩
  · refine ⟨fun _ => rfl, ?_⟩
    intro impossible
    cases impossible
  · apply Stack.single
    · exact settle.entry
    · exact memberOf_plain c.code.entry_caller

    · rintro ⟨_, key, hk⟩
      have bad := future.earlier ([], key) hk (reservedNil _)
      cases bad

def Ready (ms : Ledger) (c : Started SiteCode) (m : Machine SourcePt) : Prop :=
  Known m ∧ (Future ms m → Aligned ms c m)

theorem Ready.step (ok : Ready ms c m) (i : Inputs c ty) {src : StepSource}
    (step : stepAt c env m src = some n) : Ready ms c n :=
  ⟨ok.1.step step, fun future => (ok.2 (future.back ok.1 step)).step i ok.1 future step⟩

theorem Inputs.ready (i : Inputs c ty) : Ready ms c (Machine.start c) :=
  ⟨Known.initial c, i.start⟩

theorem Ready.follow (ok : Ready ms c m) (i : Inputs c ty)
    {row : Machine SourcePt → StrandId → Option Begun} {who : StrandId → Prop}
    {initial now : Table} (path : FollowedRuns c env row who m initial n now) : Ready ms c n := by
  induction path with
  | refl => exact ok
  | host _ _ _ step ih => exact ih.step i step
  | step s _ _ step ih => exact ih.step (src := .strand s) (env := env) i step

#print axioms Inputs.ready
#print axioms Ready.follow

end Kernel.CalleeRows
