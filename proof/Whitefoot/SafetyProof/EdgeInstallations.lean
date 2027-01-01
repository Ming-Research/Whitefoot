module

public import Whitefoot.SafetyProof.EdgeEntries

/-! # Ordinary frames at a launch

Even with no permission taken, one step can push a list of member
frames. All of those frames have a member role. Track an ordinary
activation by its role, including the resumption point while waiting. -/

@[expose] public section

namespace Kernel.DescribeProof

open MemberRoles MemberStacks ReadyArrivalsProof

variable {b : Started SiteCode} {env : Env} {m n : Machine SourcePt}
  {y : Strand SourcePt} {a : ActId}

private theorem allocated_frame (reach : Reaches b env (Machine.start b) m)
    (hy : y ∈ m.strands) {f : Frame SourcePt} (hf : f ∈ y.frames) :
    FrameStep.Allocated m f.act := by
  refine (FrameReach.struct_reaches reach).allocated hy (List.mem_append_left _ ?_)
  exact List.mem_map_of_mem (f := Prod.fst) (List.mem_map_of_mem (f := FrameReach.key) hf)

private theorem frame_of_role (ha : (a, none) ∈ roles y.mode y.frames) :
    ∃ f ∈ y.frames, f.act = a := by
  have mem := List.mem_map_of_mem (f := Prod.fst) ha
  rw [MemberRoles.roleActs, stackActs, FrameReach.keys, List.map_map] at mem
  exact List.mem_map.mp (show a ∈ y.frames.map Frame.act from mem)

private theorem launch_old (reach : Reaches b env (Machine.start b) m)
    (settle : RowsSettle b b.code.Good) (ok : Loop.PlainRows b.code)
    (launch : LaunchStep b env m n) (none_ : NoneTaken n)
    (hy : y ∈ n.strands) (ha : (a, none) ∈ roles y.mode y.frames) :
    FrameStep.Allocated m a := by
  obtain ⟨s, x, f, fs, store, events, ms, cells, next, accs, eff, u, e, row, raw, rfl⟩ := launch
  change y ∈ u.strands at hy
  change NoneTaken u at none_
  have hx := List.mem_of_find?_eq_some row.found
  have good := (SourceStops.settled settle reach x hx).1 f (by rw [row.frames]; exact List.mem_cons_self)
  have keep := rowFollows settle ok f x.reach _ _ _ _ good row.ran
  have old : ∀ z ∈ m.strands, (a, none) ∈ roles z.mode z.frames → FrameStep.Allocated m a := by
    intro z hz mem
    obtain ⟨g, hg, rfl⟩ := frame_of_role mem
    exact allocated_frame reach hz hg
  have running : x.mode = .run := by
    obtain ⟨_, _, found, _, _, mode, _⟩ := row.ready
    cases found.symm.trans row.found
    exact mode
  let M := m.afterRow s store events
  let Z := { x with steps := x.steps + 1 }
  change applyControl env M Z f fs (.overlap ms cells next) accs eff = .next u e at raw
  have strands : M.strands = m.strands := Machine.afterRow_strands _ _ _ _
  simp only [applyControl] at raw
  split at raw
  · cases ms with
    | cons entry rest =>
      cases raw
      obtain ⟨w, hw, taken⟩ := startMembers_taken Z.id f.origin (M.counts f.origin).sites cells Z.reach
        (List.cons_ne_nil entry rest)
        (M.setCounts f.origin { M.counts f.origin with sites := (M.counts f.origin).sites + 1 }) 0
      have off := none_ w hw
      rw [taken] at off
      cases off
    | nil =>
      cases raw
      rcases HostCalls.mem_setL hy with rfl | ⟨prev, _⟩
      · obtain ⟨g, hg, rfl⟩ := frame_of_role ha
        exact allocated_frame reach hx (f := g) hg
      · exact old y (by rw [← strands]; exact prev) ha
  · cases raw
    rcases HostCalls.mem_setL hy with rfl | ⟨prev, _⟩
    · simp only [Z, running, roles, rolesBy, List.map_append, List.map_cons, ReplayEffects.inOrder_frames] at ha
      rcases List.mem_append.mp ha with fresh | prior
      · obtain ⟨g, hg, eq⟩ := List.mem_map.mp fresh
        obtain ⟨item, inside, point⟩ := MemberRoles.orderedPoint _ _ _ g hg
        have role : g.point.memberOf = none := congrArg Prod.snd eq
        rw [point] at role
        exact (keep.2 item inside role).elim
      · apply old x hx
        rw [running, row.frames]
        change (a, none) ∈ (f.act, f.point.memberOf) :: fs.map (roleBy SourcePt.memberOf)
        rw [← keep.1]
        exact prior
    · rw [Machine.noteLaunch_strands, Machine.emit_strands, OwnStep.inOrderMembers_strands,
        OwnStep.setCounts_strands, strands] at prev
      exact old y prev ha

private theorem role_step (reach : Reaches b env (Machine.start b) m)
    (settle : RowsSettle b b.code.Good) (ok : Loop.PlainRows b.code)
    (noTail : ∀ {s st f callers store events entry args rel},
      ¬ RanRow b m s st f callers store events (.tail entry args rel))
    {src : StepSource} (step : stepAt b env m src = some n)
    (none_ : NoneTaken n) (live : n.ended = none)
    (hy : y ∈ n.strands) (ha : (a, none) ∈ roles y.mode y.frames) :
    (∃ x ∈ m.strands, x.id = y.id ∧ (a, none) ∈ roles x.mode x.frames) ∨
    ∃ f fs, y.frames = f :: fs ∧ Ready n y.id f ∧ f.readAct = a ∧ Began b m n y.id f := by
  have old := priorRole settle (rowFollows settle ok) reach step live hy ha
  have split_ : LaunchStep b env m n ∨ ∀ x ∈ n.strands, FramesFrom b m n x := by
    cases src with
    | strand s => exact own_frames_or_launch noTail step
    | host s =>
      simp only [stepAt] at step
      split at step
      · exact .inr (host_frames step)
      · cases step
    | terminate => exact .inr (from_same (HeldLive.terminateStrands step))
  rcases split_ with launch | all
  · exact .inl (old (launch_old reach settle ok launch none_ hy ha))
  obtain ⟨g, hg, act⟩ := frame_of_role ha
  rcases all y hy with ⟨x, hx, _, kept⟩ | ⟨f, fs, frames, done, empty, mode, began, rest⟩
  · obtain ⟨k, hk, eq⟩ := kept g hg
    exact .inl (old ((eq.trans act) ▸ allocated_frame reach hx hk))
  rw [frames] at hg
  rcases List.mem_cons.mp hg with rfl | low
  · have ready := ready_of_mem (strandIds_nodup (reach.tail step)) hy live done empty mode frames
    have member : roleBy SourcePt.memberOf g ∈ roles y.mode y.frames := by
      rw [mode, frames]
      exact List.mem_cons_self
    have plain : g.point.memberOf = none := by
      subst a
      exact oneRole (FrameReach.struct_reaches (reach.tail step)) hy hy member ha
    exact .inr ⟨g, fs, frames, ready, (readAct_of_none plain).trans act, began⟩
  · obtain ⟨x, hx, _, k, hk, eq⟩ := rest g low
    exact .inl (old ((eq.trans act) ▸ allocated_frame reach hx hk))

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {xs : List (Machine SourcePt)}

private theorem role_read (settle : RowsSettle (R.started src start received) (R.code src).Good)
    (ok : Loop.PlainRows (R.code src))
    (noTail : EntryRecords.NoTransfer R src start received xs)
    (ex : Execution (R.started src start received) env (m :: xs))
    (none_ : NoneTaken m) (live : m.ended = none)
    (hy : y ∈ m.strands) (ha : (a, none) ∈ roles y.mode y.frames) :
    ∃ u ys g, u :: ys <:+ m :: xs ∧ Ready u y.id g ∧ g.readAct = a := by
  induction xs generalizing m y with
  | nil =>
    have initial : m = Machine.start (R.started src start received) := ex
    have eq := hy
    rw [initial] at eq
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at eq
    subst y
    change (a, none) ∈ [roleBy SourcePt.memberOf (R.entryFrame src start)] at ha
    obtain ⟨act, plain⟩ := Prod.mk.inj (List.mem_singleton.mp ha).symm
    exact ⟨m, [], R.entryFrame src start, List.suffix_refl _,
      ready_of_mem (strandIds_nodup (newest_reached ex)) hy live rfl rfl rfl rfl,
      (readAct_of_none (f := R.entryFrame src start) plain).trans act⟩
  | cons u ys ih =>
    obtain ⟨⟨from_, step⟩, prev⟩ := execution_tail ex
    rcases role_step (newest_reached prev) settle ok (noTail u ys (List.suffix_refl _))
        step none_ live hy ha with ⟨x, hx, same, mem⟩ | ⟨g, _, _, ready, act, _⟩
    · obtain ⟨v, zs, g, sub, ready, act⟩ := ih
        (fun v zs sub => noTail v zs (sub.trans (List.suffix_cons _ _))) prev
        (noneTaken_suffix _ _ u ys ex none_ (List.suffix_cons _ _)) (running_of_stepAt step) hx mem
      exact ⟨v, zs, g, sub.trans (List.suffix_cons _ _), same ▸ ready, act⟩
    · exact ⟨m, _, g, List.suffix_refl _, ready, act⟩

/-- The first reading of an ordinary activation is made immediately
after its call or start, even when the history includes ordered launches. -/
theorem first_began_on (settle : RowsSettle (R.started src start received) (R.code src).Good)
    (ok : Loop.PlainRows (R.code src))
    (noTail : EntryRecords.NoTransfer R src start received (m :: xs))
    (ex : Execution (R.started src start received) env (n :: m :: xs)) (none_ : NoneTaken n)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready n s f)
    (plain : f.point.memberOf = none) (first : R.lastPoint src (m :: xs) s f = none) :
    Began (R.started src start received) m n s f := by
  obtain ⟨⟨from_, step⟩, prev⟩ := execution_tail ex
  obtain ⟨live, z, found, _, _, mode, fs, frames⟩ := ready
  have mem : (f.act, none) ∈ roles z.mode z.frames := by
    rw [mode, frames, ← plain]
    exact List.mem_cons_self
  have id := ReplaySteps.foundId found
  rcases role_step (newest_reached prev) settle ok (noTail m xs (List.suffix_refl _))
      step none_ live (List.mem_of_find?_eq_some found) mem with
      ⟨x, hx, same, prior⟩ | ⟨g, _, eq, _, _, began⟩
  · obtain ⟨u, ys, h, sub, there, act⟩ := role_read settle ok
      (fun u ys sub => noTail u ys (sub.trans (List.suffix_cons _ _))) prev
      (noneTaken_suffix _ _ m xs ex none_ (List.suffix_cons _ _)) (running_of_stepAt step) hx prior
    rw [same, id] at there
    exact (arrived_before ex sub there (act.trans (readAct_of_none plain).symm) first).elim
  · rw [frames] at eq
    rw [id, ← (List.cons.inj eq).1] at began
    exact began

#print axioms first_began_on

end Kernel.DescribeProof
