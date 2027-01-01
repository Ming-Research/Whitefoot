module

public import Whitefoot.ConcurrencyProof.SerialChildren
public import Whitefoot.ConcurrencyProof.SerialApart

/-!
# A member's first activation

The first activation of a member holds the copies of the cells [WAIT-2]. While
the member has not completed, that activation is its bottom frame's
(`first`), so it exists (`first_live`): a step keeps the act of the bottom frame
(`own`), except a self-tail transfer from it, which a member's view excludes
(`StepsFaithful.firstFrame`), and the last return, which completes the member.
-/

@[expose] public section


namespace Kernel.SerialFirst

open Strands (setL strandAt)

section own
variable {C P : Type} [Code C P] {c : C} {env : Env} {u u' : Machine P} {s : StrandId}
  {x X : Strand P} {f f' : Frame P}

/-- The activation of the bottom frame. -/
def bottom : List (Frame P) → Option ActId
  | [] => none
  | [g] => some g.act
  | _ :: g :: gs => bottom (g :: gs)

theorem bottom_top (h : f'.act = f.act) : ∀ fs : List (Frame P), bottom (f' :: fs) = bottom (f :: fs)
  | [] => congrArg some h
  | _ :: _ => rfl

theorem bottom_under : ∀ (pre : List (Frame P)) (g : Frame P) (gs : List (Frame P)),
    bottom (pre ++ g :: gs) = bottom (g :: gs)
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: x :: xs, g, gs => bottom_under (x :: xs) g gs

theorem bottom_goto (st : Strand P) (p : P) : bottom (st.goto p).frames = bottom st.frames := by
  cases frames : st.frames with
  | nil =>
    have same : st.goto p = st := by simp only [Strand.goto, frames]
    rw [same, frames]
  | cons f fs =>
    have same : (st.goto p).frames = { f with point := p } :: fs := by simp only [Strand.goto, frames]
    rw [same]
    exact bottom_top (f := f) (f' := { f with point := p }) rfl fs

theorem bottom_mem : ∀ {fs : List (Frame P)} {a : ActId}, bottom fs = some a → a ∈ fs.map Frame.act
  | [], _, h => by cases h
  | [g], a, h => by
    have eq : g.act = a := Option.some.inj h
    rw [← eq]
    exact List.mem_cons_self
  | _ :: g :: gs, _, h => List.mem_cons_of_mem _ (bottom_mem (fs := g :: gs) h)

/-- The row of a strand's only frame ends in a self-tail transfer. -/
def LeavesFirst (c : C) (u : Machine P) (x : Strand P) : Prop :=
  ∃ f store evs ctl, x.frames = [f] ∧ x.mode = .run ∧ x.pending = [] ∧
    execRow x.reach (Code.rowAt c f.point f.act) u.store [] = .ok store evs ctl ∧ ctl.isTail = true

/-- A member's own step completes it, keeps its bottom frame's activation, or
is a self-tail transfer from that frame. -/
theorem ownReturn (step : stepBy c env u s = some u') (look : u.strand? s = some x) (member : x.member = true)
    (now : u'.strand? s = some X) :
    (X.completed = true ∧ (bottom x.frames = some (s, 0) → u'.store.acts = u.store.acts)) ∨
      bottom X.frames = bottom x.frames ∨ LeavesFirst c u x := by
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
      Y.id = s → bottom Y.frames = bottom x.frames →
        (X.completed = true ∧ (bottom x.frames = some (s, 0) → u'.store.acts = u.store.acts)) ∨
      bottom X.frames = bottom x.frames ∨ LeavesFirst c u x := by
    intro L Y hs hL hY same
    rw [sets L Y hs hL hY]
    exact .inr (.inl same)
  cases hp : x.pending with
  | cons p rest =>
    rw [stepStrand_pending hend look active room hp] at raw
    rcases ReplaySteps.pending_strands raw with ⟨pend, _, _, hs⟩ | ⟨act, _, hs⟩
    · exact quiet _ _ hs look hid rfl
    · exact quiet _ _ hs look hid rfl
  | nil =>
    cases hm : x.mode with
    | joining ids cells next =>
      exact quiet _ _ (ReplaySteps.joining_strands hend look active room hp hm raw) look
        ((StepWalk.goto_id _ _).trans hid) (bottom_goto _ _)
    | host k dest writes next produced =>
      exact quiet _ _ (ReplaySteps.resume_strands hend look active room hp hm raw) look
        ((StepWalk.goto_id _ _).trans hid) (bottom_goto _ _)
    | atomic o hd seen next =>
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      simp only [atomicStep] at raw
      split at raw
      · split at raw
        · cases raw
          exact quiet _ _ (Strands.setStrand_strands _ _) (by rw [Machine.emit_strands]; exact look) hid rfl
        · cases raw
      · split at raw
        · cases raw
        · split at raw
          · cases raw
          · cases raw
            exact quiet _ _ (Strands.setStrand_strands _ _) (by rw [Machine.emit_strands]; exact look)
              ((StepWalk.goto_id _ _).trans hid) (bottom_goto _ _)
          · split at raw
            · cases raw
              exact quiet _ _ (Strands.setStrand_strands _ _) look hid rfl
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
          obtain ⟨M, accs, eff, pendingWindows, hMs, hStore, raw⟩ : ∃ (M : Machine P) (accs : List Access)
              (eff : List Effect) (pendingWindows : List (ActId × List WindowExtent)), M.strands = u.strands ∧ M.store = store ∧
              applyControl env M { x with steps := x.steps + 1, windows := pendingWindows } f fs ctl accs eff = .next m₂ e :=
            ⟨_, _, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              by simp only [Machine.noteClaims_store, Machine.emit_store], raw⟩
          have here : strandAt M.strands s = some x := by
            rw [hMs]
            exact look
          have stay : m₂.strands = M.strands →
              (X.completed = true ∧ (bottom x.frames = some (s, 0) → u'.store.acts = u.store.acts)) ∨
      bottom X.frames = bottom x.frames ∨ LeavesFirst c u x := by
            intro hs
            have h : strandAt m₂.strands s = some x := by
              rw [hs]
              exact here
            rw [show X = x from Option.some.inj (now'.symm.trans h)]
            exact .inr (.inl rfl)
          have goto : ∀ f' : Frame P, f'.act = f.act → bottom (f' :: fs) = bottom x.frames := by
            intro f' act
            rw [frames]
            exact bottom_top act fs
          cases ctl with
          | goto p => exact quiet _ _ (Strands.goto_strands raw) here hid (goto _ rfl)
          | call entry args dests resume =>
            exact quiet _ _ (Strands.call_strands raw) here hid (goto { f with point := resume } rfl)
          | ret results =>
            rcases ReplaySteps.ret_member (st := { x with steps := x.steps + 1, windows := pendingWindows }) member raw with
              hs | ⟨empty, _, hs⟩ | ⟨g, rest, below, hs⟩
            · exact stay hs
            · rw [sets _ _ hs here hid]
              refine .inl ⟨rfl, fun bottomEq => ?_⟩
              subst fs
              rw [frames] at bottomEq
              have first : f.act = (x.id, 0) := by rw [hid]; exact Option.some.inj bottomEq
              rw [done]
              change m₂.store.acts = _
              rw [← (PlaceFrame.rowFrame row).1, ← hStore]
              simp only [applyControl, member, Machine.lastReturn_first first] at raw
              repeat' split at raw
              all_goals first | contradiction | (cases raw; simp [Machine.emit_store, Machine.setStrand])
            · refine quiet _ _ hs here hid ?_
              rw [frames, below]
              rfl
          | tail entry args rel =>
            cases fs with
            | nil => exact .inr (.inr ⟨f, store, evs, _, frames, hm, hp, row, rfl⟩)
            | cons g gs =>
              refine quiet _ _ (Strands.tail_strands raw) here hid ?_
              rw [frames]
              rfl
          | start entry args dest p walk =>
            obtain ⟨S, hs, _, _⟩ := Strands.start_strands raw
            exact quiet _ _ hs (Strands.strandAt_append_some here) hid (goto _ rfl)
          | join p => exact quiet _ _ (Strands.join_strands raw) here hid (goto _ rfl)
          | joinOne dest p =>
            obtain ⟨i, y, _, _, _, hs⟩ := Strands.joinOne_strands raw
            exact quiet _ _ hs here hid (goto _ rfl)
          | overlap entries cs p =>
            by_cases chosen : env.overlap f.origin (M.counts f.origin).sites = true
            · simp only [applyControl] at raw
              split at raw
              · cases raw
                refine quiet _ _ (Strands.setStrand_strands _ _) ?_ hid rfl
                rw [Machine.noteLaunch_strands]
                exact HeldLive.launch_keeps _ _ _ _ _ _ _ _ (by
                  unfold Machine.strand?
                  rw [Strands.setCounts_strands]
                  exact here)
              · contradiction
            · exact quiet _ _ (ReplaySteps.inOrder_strands (Bool.eq_false_iff.mpr chosen) raw) here hid
                ((bottom_under _ _ _).trans (goto _ rfl))
          | create kind walk value dest p =>
            exact quiet _ _ (Strands.ctlCreate_strands raw) here hid (goto _ rfl)
          | share o dest p => exact quiet _ _ (Strands.ctlShare_strands raw) here hid (goto _ rfl)
          | close handle dest p =>
            obtain ⟨_, _, _, hs⟩ := ReplaySteps.close_strands raw
            exact quiet _ _ hs here hid (goto _ rfl)
          | scopeExit ends rel p =>
            exact quiet _ _ (ReplaySteps.scopeExit_exact raw) here hid (goto _ rfl)
          | atomicBegin o hd p =>
            exact quiet _ _ (Strands.ctlAtomicBegin_strands raw).2 here hid rfl
          | atomicEnd p =>
            obtain ⟨_, _, _, hs⟩ := ReplaySteps.atomicEnd_pend raw
            exact quiet _ _ hs here hid (goto _ rfl)
          | host fn args waits dest writes p =>
            cases hw : waits
            · exact quiet _ _ (ReplaySteps.hostNow_strands hw raw) here hid (goto _ rfl)
            · subst hw
              simp [applyControl, member] at raw
          | input dest p => exact quiet _ _ (ReplaySteps.input_strands raw) here hid (goto _ rfl)
          | endExecution fn args status dest =>
            simp [applyControl, member] at raw

/-- A member's own step completes it, keeps its bottom frame's activation, or
is a self-tail transfer from that frame. -/
theorem own (step : stepBy c env u s = some u') (look : u.strand? s = some x) (member : x.member = true)
    (now : u'.strand? s = some X) :
    X.completed = true ∨ bottom X.frames = bottom x.frames ∨ LeavesFirst c u x :=
  (ownReturn step look member now).imp_left And.left

end own

/-- The bottom frame of a member that has not completed is of its first
activation. -/
theorem firstAt {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {n : Machine P}
    (reached : Reaches c env (Machine.start c) n) (faithful : StepsFaithful c env J V den n)
    (permitted : PermittedChoice J V env)
    (unended : n.ended = none) : ∀ t y, n.strand? t = some y → y.member = true → y.completed = false →
      bottom y.frames = some (t, 0) := by
  have steps := Lineage.ofPrefix faithful.stayLocal faithful.sites permitted unended
  refine SerialJoins.along (last := n) (I := fun m => ∀ t y, m.strand? t = some y → y.member = true →
    y.completed = false → bottom y.frames = some (t, 0)) ?_ reached (.refl _) ?_ (.refl _)
  · intro m m' src before step after old t y look member live
    have onward : Reaches c env m n := .step _ _ _ src step after
    have state := steps.state ⟨before, onward⟩
    have advance := steps m m' src before step after state
    have inv := FrameStep.inv_reaches before (FrameStep.inv_start c)
    have carry : ∀ z, m.strand? t = some z → z.member = true ∧ z.completed = false := by
      intro z hz
      obtain ⟨v, hv, keep⟩ := advance.strand t z hz
      obtain rfl : y = v := Option.some.inj (look.symm.trans hv)
      exact ⟨keep.member.symm.trans member, keep.completed live⟩
    rcases StrandOrigins.moved inv (StrandOrigins.everyone before) step with eq | ⟨x, _, look', moves⟩
    · subst eq
      exact old t y ((StrandOrigins.strand?_same (HeldLive.terminateStrands step) t).symm.trans look) member live
    by_cases same : t = src.concerns
    · subst same
      cases src with
      | strand s =>
        obtain ⟨memberX, liveX⟩ := carry x look'
        have was := old _ x look' memberX liveX
        rcases own step look' memberX look with over | kept | ⟨f, store, evs, ctl, frames, mode, pending, row, tail⟩
        · rw [live] at over
          cases over
        · exact kept.trans was
        · exfalso
          rw [frames] at was
          have act : f.act = (x.id, 0) := by
            rw [ReplaySteps.foundId look']
            exact Option.some.inj was
          have at' := Lineage.lookupSelf look'
          obtain ⟨key, tk⟩ := state.marked x at' memberX
          obtain ⟨b, occurs, starts, _⟩ := state.launch x at' liveX key tk
          have leaves := faithful.firstFrame m x f [] store evs ctl x.id key ⟨before, onward⟩
            (List.mem_of_find?_eq_some look') mode pending frames row tail tk.1 act
          obtain ⟨origin, site, _, index, _⟩ := starts
          have ok := MemberSite.unbarred occurs faithful.sites permitted index
          rw [site, origin] at leaves
          simp [Member.barred, leaves] at ok
      | host s =>
        obtain ⟨memberX, liveX⟩ := carry x look'
        obtain ⟨⟨frames, _⟩, _⟩ := SerialJoins.produced step look' look
        rw [frames]
        exact old _ x look' memberX liveX
      | terminate =>
        exact old _ y ((StrandOrigins.strand?_same (HeldLive.terminateStrands step) _).symm.trans look) member live
    · rcases moves.others t y same look with was | ⟨begun, _⟩
      · exact old t y was member live
      · obtain ⟨p, frames⟩ := begun.frames
        rw [frames]
        rfl
  · intro t y look member _
    have mem := List.mem_singleton.mp (List.mem_of_find?_eq_some look)
    rw [mem] at member
    cases member

theorem first {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {T : CellDomain} {n : Machine P} (facts : MemberFacts c env J V den T n)
    (unended : n.ended = none) : ∀ t y, n.strand? t = some y → y.member = true → y.completed = false →
      bottom y.frames = some (t, 0) :=
  firstAt facts.reached facts.faithful facts.permitted unended

/-- The first activation of a member that has not completed exists. -/
theorem first_live {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {T : CellDomain} {n : Machine P} (facts : MemberFacts c env J V den T n)
    (unended : n.ended = none) {t : StrandId} {y : Strand P} (look : n.strand? t = some y)
    (member : y.member = true) (live : y.completed = false) : (t, 0) ∈ n.store.acts :=
  (StrandOrigins.everyone facts.reached t y look).live _
    (List.mem_append_left _ (bottom_mem (first facts unended t y look member live)))

end Kernel.SerialFirst
