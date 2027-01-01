module

public import Whitefoot.ConcurrencyProof.SerialJoins
public import Whitefoot.ConcurrencyProof.FrameSample

/-!
# The strands a frame started

A frame's children are contexts it started and has not joined, never members of
a site (`contexts`), and a strand that waits at a join which reduces cells
waits for members of a site (`members`).
-/

@[expose] public section


namespace Kernel.SerialChildren

open Strands (setL strandAt)

section own
variable {C P : Type} [Code C P] {c : C} {env : Env} {u u' : Machine P} {s : StrandId}
  {x X : Strand P} {f f' : Frame P} {fs gs : List (Frame P)}

/-- Each child of a frame of `gs` is one of a frame of `fs`. -/
def Within (fs gs : List (Frame P)) : Prop := ∀ g ∈ gs, ∀ i ∈ g.children, ∃ f ∈ fs, i ∈ f.children

theorem Within.refl : Within fs fs := fun g hg _ hi => ⟨g, hg, hi⟩

theorem Within.empty : Within fs ([] : List (Frame P)) := fun _ hg => by cases hg

theorem Within.cons (h : ∀ i ∈ f'.children, ∃ f ∈ fs, i ∈ f.children) (rest : Within fs gs) :
    Within fs (f' :: gs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact h
  · exact rest g hg

theorem Within.new (none : f'.children = []) (rest : Within fs gs) : Within fs (f' :: gs) :=
  .cons (fun i hi => by rw [none] at hi; cases hi) rest

theorem Within.tail (frames : x.frames = f :: fs) : Within x.frames fs :=
  fun g hg _ hi => ⟨g, by rw [frames]; exact List.mem_cons_of_mem _ hg, hi⟩

theorem Within.top (frames : x.frames = f :: fs) (sub : ∀ i ∈ f'.children, i ∈ f.children) :
    Within x.frames (f' :: fs) :=
  .cons (fun i hi => ⟨f, by rw [frames]; exact List.mem_cons_self, sub i hi⟩) (.tail frames)

theorem Within.goto (st : Strand P) (p : P) : Within st.frames (st.goto p).frames := by
  cases frames : st.frames with
  | nil =>
    have same : st.goto p = st := by simp only [Strand.goto, frames]
    rw [same, frames]
    exact .empty
  | cons f fs =>
    have same : (st.goto p).frames = { f with point := p } :: fs := by simp only [Strand.goto, frames]
    rw [same, ← frames]
    exact .top frames fun _ h => h

/-- After a strand's own step each child of its frames is one it had before,
or a context the step started. -/
theorem own (inv : FrameStep.Inv u) (step : stepBy c env u s = some u') (look : u.strand? s = some x)
    (now : u'.strand? s = some X) : ∀ g ∈ X.frames, ∀ i ∈ g.children,
      (∃ f ∈ x.frames, i ∈ f.children) ∨ ∃ w, u'.strand? i = some w ∧ w.member = false := by
  have hid : x.id = s := ReplaySteps.foundId look
  obtain ⟨m₂, e, raw⟩ := stepBy_next step
  have done := ReplaySteps.commitOf step raw
  have now' : m₂.strand? s = some X := by
    rw [done] at now
    exact now
  obtain ⟨hend, ⟨x', look', active'⟩, room⟩ := stepStrand_next_shape raw
  have active : x.completed = false := by
    rw [← Option.some.inj (look'.symm.trans look)]
    exact active'
  have sets : ∀ (L : List (Strand P)) (Y : Strand P), m₂.strands = setL L Y → strandAt L s = some x →
      Y.id = s → X = Y := by
    intro L Y hs hL hY
    have h : strandAt m₂.strands s = some Y := by
      rw [hs]
      exact Strands.strandAt_setL_self hL (hid.trans hY.symm)
    exact Option.some.inj (now'.symm.trans h)
  have quiet : ∀ (L : List (Strand P)) (Y : Strand P), m₂.strands = setL L Y → strandAt L s = some x →
      Y.id = s → Within x.frames Y.frames → ∀ g ∈ X.frames, ∀ i ∈ g.children,
        (∃ f ∈ x.frames, i ∈ f.children) ∨ ∃ w, u'.strand? i = some w ∧ w.member = false := by
    intro L Y hs hL hY old
    rw [sets L Y hs hL hY]
    exact fun g hg i hi => .inl (old g hg i hi)
  have goes : ∀ (st : Strand P) (p : P), st.frames = x.frames → Within x.frames (st.goto p).frames := by
    intro st p same
    rw [← same]
    exact .goto st p
  cases hp : x.pending with
  | cons p rest =>
    rw [stepStrand_pending hend look active room hp] at raw
    rcases ReplaySteps.pending_strands raw with ⟨pend, _, _, hs⟩ | ⟨act, _, hs⟩
    · exact quiet _ _ hs look hid .refl
    · exact quiet _ _ hs look hid .refl
  | nil =>
    cases hm : x.mode with
    | joining ids cells next =>
      exact quiet _ _ (ReplaySteps.joining_strands hend look active room hp hm raw) look
        ((StepWalk.goto_id _ _).trans hid) (goes _ _ rfl)
    | host k dest writes next produced =>
      exact quiet _ _ (ReplaySteps.resume_strands hend look active room hp hm raw) look
        ((StepWalk.goto_id _ _).trans hid) (goes _ _ rfl)
    | atomic o hd seen next =>
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      simp only [atomicStep] at raw
      split at raw
      · split at raw
        · cases raw
          exact quiet _ _ (Strands.setStrand_strands _ _) (by rw [Machine.emit_strands]; exact look) hid .refl
        · cases raw
      · split at raw
        · cases raw
        · split at raw
          · cases raw
          · cases raw
            exact quiet _ _ (Strands.setStrand_strands _ _) (by rw [Machine.emit_strands]; exact look)
              ((StepWalk.goto_id _ _).trans hid) (goes _ _ rfl)
          · split at raw
            · cases raw
              exact quiet _ _ (Strands.setStrand_strands _ _) look hid .refl
            · cases raw
    | run =>
      rw [stepStrand_row hend look active room hp hm] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      · rename_i f fs frames'
        have frames : x.frames = f :: fs := frames'
        split at raw
        · cases raw
        · rename_i store evs ctl row
          obtain ⟨M, accs, eff, pendingWindows, hMs, hMc, raw⟩ : ∃ (M : Machine P) (accs : List Access)
              (eff : List Effect) (pendingWindows : List (ActId × List WindowExtent)), M.strands = u.strands ∧ (∀ o, M.counts o = u.counts o) ∧
              applyControl env M { x with steps := x.steps + 1, windows := pendingWindows } f fs ctl accs eff = .next m₂ e :=
            ⟨_, _, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by (rw [Strands.noteClaims_counts, StepWalk.counts_emit]) <;> rfl, raw⟩
          have here : strandAt M.strands s = some x := by
            rw [hMs]
            exact look
          have stay : m₂.strands = M.strands → ∀ g ∈ X.frames, ∀ i ∈ g.children,
              (∃ f ∈ x.frames, i ∈ f.children) ∨ ∃ w, u'.strand? i = some w ∧ w.member = false := by
            intro hs
            have h : strandAt m₂.strands s = some x := by
              rw [hs]
              exact here
            rw [show X = x from Option.some.inj (now'.symm.trans h)]
            exact fun g hg i hi => .inl ⟨g, hg, hi⟩
          have goto : ∀ p : P, Within x.frames ({ f with point := p } :: fs) :=
            fun _ => .top frames fun _ h => h
          cases ctl with
          | goto p => exact quiet _ _ (Strands.goto_strands raw) here hid (goto p)
          | call entry args dests resume =>
            exact quiet _ _ (Strands.call_strands raw) here hid (.new rfl (goto resume))
          | ret results =>
            rcases Strands.ret_strands raw with hs | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, below, hs⟩
            · exact stay hs
            · exact quiet _ _ hs here hid .empty
            · exact quiet _ _ hs here hid .empty
            · exact quiet _ _ hs here hid (by rw [← below]; exact .tail frames)
          | tail entry args rel =>
            exact quiet _ _ (Strands.tail_strands raw) here hid (.new rfl (.tail frames))
          | start entry args dest p walk =>
            have new : M.strand? (f.origin ++ [(M.counts f.origin).started]) = none := by
              refine (StrandOrigins.strand?_same hMs _).trans ?_
              exact FrameSample.freshStrand inv _ (by rw [hMc]; exact Nat.le_refl _)
            have ne : f.origin ++ [(M.counts f.origin).started] ≠ x.id := by
              intro eq
              rw [eq, hid] at new
              rw [show M.strand? s = some x from here] at new
              cases new
            have eq : m₂ = FrameSample.launched M { x with steps := x.steps + 1, windows := pendingWindows } f fs (M.counts f.origin)
                (f.origin ++ [(M.counts f.origin).started]) entry args dest p walk := by
              simp only [applyControl] at raw
              cases raw
              rfl
            have child : u'.strand? (f.origin ++ [(M.counts f.origin).started]) =
                some (FrameSample.begunStrand (f.origin ++ [(M.counts f.origin).started]) entry dest walk) := by
              rw [done, eq]
              exact FrameSample.launched_child (st := { x with steps := x.steps + 1, windows := pendingWindows }) new ne
            obtain ⟨S, hs, idS, _⟩ := Strands.start_strands raw
            rw [sets _ _ hs (Strands.strandAt_append_some here) hid]
            intro g hg i hi
            rcases List.mem_cons.mp hg with rfl | hg
            · rcases List.mem_append.mp hi with hi | hi
              · exact .inl ⟨f, by rw [frames]; exact List.mem_cons_self, hi⟩
              · rw [List.mem_singleton.mp hi, idS]
                exact .inr ⟨_, child, rfl⟩
            · exact .inl ⟨g, by rw [frames]; exact List.mem_cons_of_mem _ hg, hi⟩
          | join p =>
            exact quiet _ _ (Strands.join_strands raw) here hid (.new rfl (.tail frames))
          | joinOne dest p =>
            obtain ⟨i, y, _, _, _, hs⟩ := Strands.joinOne_strands raw
            exact quiet _ _ hs here hid (.top frames fun _ h => (List.mem_filter.mp h).1)
          | overlap entries cs p =>
            by_cases chosen : env.overlap f.origin (M.counts f.origin).sites = true
            · simp only [applyControl] at raw
              split at raw
              · cases raw
                exact quiet _ _ (Strands.setStrand_strands _ _)
                  (HeldLive.launch_keeps _ _ _ _ _ _ _ _ (by
                    unfold Machine.strand?
                    rw [Strands.setCounts_strands]
                    exact here)) hid .refl
              · contradiction
            · refine quiet _ _ (ReplaySteps.inOrder_strands (Bool.eq_false_iff.mpr chosen) raw) here hid ?_
              intro g hg i hi
              rcases List.mem_append.mp hg with hg | hg
              · rw [((StrandOrigins.ordered _ _ _ _ _).2.2 g hg).2.2.1] at hi
                cases hi
              · exact goto p g hg i hi
          | create kind walk value dest p =>
            exact quiet _ _ (Strands.ctlCreate_strands raw) here hid (goto p)
          | share o dest p => exact quiet _ _ (Strands.ctlShare_strands raw) here hid (goto p)
          | close handle dest p =>
            obtain ⟨_, _, _, hs⟩ := ReplaySteps.close_strands raw
            exact quiet _ _ hs here hid (goto p)
          | scopeExit ends rel p =>
            exact quiet _ _ (ReplaySteps.scopeExit_exact raw) here hid (goto p)
          | atomicBegin o hd p =>
            exact quiet _ _ (Strands.ctlAtomicBegin_strands raw).2 here hid .refl
          | atomicEnd p =>
            obtain ⟨_, _, _, hs⟩ := ReplaySteps.atomicEnd_pend raw
            exact quiet _ _ hs here hid (goto p)
          | host fn args waits dest writes p =>
            cases hw : waits
            · exact quiet _ _ (ReplaySteps.hostNow_strands hw raw) here hid (goto p)
            · subst hw
              simp only [applyControl, ↓reduceIte] at raw
              split at raw
              · cases raw
              · cases raw
                exact quiet _ _ (Strands.setStrand_strands _ _)
                  (by rw [Machine.emit_strands, Strands.setCounts_strands]; exact here) hid (goto p)
          | input dest p => exact quiet _ _ (ReplaySteps.input_strands raw) here hid (goto p)
          | endExecution fn args status dest =>
            apply stay
            simp only [applyControl] at raw
            split at raw
            · cases raw
            · cases raw
              simp only [Strands.setCounts_strands, Machine.emit_strands]

end own

/-- Each child of a frame is a context. -/
theorem contexts {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {T : CellDomain} {n : Machine P} (facts : MemberFacts c env J V den T n)
    (unended : n.ended = none) : ∀ t y, n.strand? t = some y → ∀ f ∈ y.frames, ∀ i ∈ f.children,
      ∃ w, n.strand? i = some w ∧ w.member = false := by
  have steps := SerialJoins.preserves facts unended
  refine SerialJoins.along (last := n) (I := fun m => ∀ t y, m.strand? t = some y → ∀ f ∈ y.frames,
    ∀ i ∈ f.children, ∃ w, m.strand? i = some w ∧ w.member = false) ?_ facts.reached (.refl _) ?_ (.refl _)
  · intro m m' src before step after old t y look f hf i hi
    have advance := steps m m' src before step after (steps.state ⟨before, .step _ _ _ src step after⟩)
    have inv := FrameStep.inv_reaches before (FrameStep.inv_start c)
    have carry : (∃ w, m.strand? i = some w ∧ w.member = false) → ∃ w, m'.strand? i = some w ∧ w.member = false := by
      rintro ⟨w, hw, free⟩
      obtain ⟨v, hv, keep⟩ := advance.strand i w hw
      exact ⟨v, hv, keep.member.trans free⟩
    rcases StrandOrigins.moved inv (StrandOrigins.everyone before) step with eq | ⟨x, _, look', moves⟩
    · subst eq
      exact carry (old t y ((StrandOrigins.strand?_same (HeldLive.terminateStrands step) t).symm.trans look) f hf i hi)
    by_cases same : t = src.concerns
    · subst same
      cases src with
      | strand s =>
        rcases own inv step look' look f hf i hi with ⟨g, hg, hi'⟩ | new
        · exact carry (old _ x look' g hg i hi')
        · exact new
      | host s =>
        obtain ⟨⟨frames, _⟩, _⟩ := SerialJoins.produced step look' look
        rw [frames] at hf
        exact carry (old _ x look' f hf i hi)
      | terminate =>
        exact carry (old _ y ((StrandOrigins.strand?_same (HeldLive.terminateStrands step) _).symm.trans look)
          f hf i hi)
    · rcases moves.others t y same look with was | ⟨begun, _⟩
      · exact carry (old t y was f hf i hi)
      · obtain ⟨p, frames⟩ := begun.frames
        rw [frames] at hf
        rw [List.mem_singleton.mp hf] at hi
        cases hi
  · intro t y look f hf i hi
    have mem := List.mem_of_find?_eq_some look
    rw [List.mem_singleton.mp mem] at hf
    rw [List.mem_singleton.mp hf] at hi
    cases hi

/-- A strand that waits at a join which reduces a cell waits for members. -/
theorem members {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {T : CellDomain} {n : Machine P} (facts : MemberFacts c env J V den T n)
    (unended : n.ended = none) : ∀ t y, n.strand? t = some y → ∀ ids cells next,
      y.mode = .joining ids cells next → cells ≠ [] → ∀ i ∈ ids, ∃ w, n.strand? i = some w ∧ w.member = true := by
  have steps := SerialJoins.preserves facts unended
  refine SerialJoins.along (last := n) (I := fun m => ∀ t y, m.strand? t = some y → ∀ ids cells next,
    y.mode = .joining ids cells next → cells ≠ [] → ∀ i ∈ ids, ∃ w, m.strand? i = some w ∧ w.member = true)
    ?_ facts.reached (.refl _) ?_ (.refl _)
  · intro m m' src before step after old t y look ids cells next mode some_ i hi
    have advance := steps m m' src before step after (steps.state ⟨before, .step _ _ _ src step after⟩)
    have carry : (∃ w, m.strand? i = some w ∧ w.member = true) → ∃ w, m'.strand? i = some w ∧ w.member = true := by
      rintro ⟨w, hw, taken⟩
      obtain ⟨v, hv, keep⟩ := advance.strand i w hw
      exact ⟨v, hv, keep.member.trans taken⟩
    rcases SerialJoins.records before step look with same | ⟨x, eq, here, _, entered⟩ | ⟨_, _, _, never⟩ | ⟨run, _⟩
    · exact carry (old t y same ids cells next mode some_ i hi)
    · rcases entered ids cells next mode with ⟨_, kept⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, how⟩
      · exact carry (old t x here ids cells next (kept.symm.trans mode) some_ i hi)
      · rcases how with ⟨none, _⟩ | ⟨_, _, _, _, _, _, all⟩
        · exact absurd none some_
        · exact (all i hi).2
    · exact absurd mode (never ids cells next)
    · rw [run] at mode
      cases mode
  · intro t y look ids cells next mode
    rw [(SerialJoins.start_strand look).1] at mode
    cases mode

end Kernel.SerialChildren
