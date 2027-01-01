module

public import Whitefoot.ConcurrencyProof.StepKeeps
public import Whitefoot.SafetyProof.EdgeEntries

/-! # Installing an ordinary activation

Even with no permission taken, one step can push a list of member
frames. All of those frames have a member role. Track an ordinary
activation by its role, including the resumption point while waiting.

A self-tail transfer installs its frame while the releases of the previous
activation are pending. The frame first runs after them. They do not reach a
binding of the new activation, which had no number when its row ran. -/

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
  obtain ⟨s, x, f, fs, store, events, ms, cells, next, stamp, windows, accs, eff, u, e, row, raw, rfl⟩ := launch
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
  let M := m.afterStampedRow s store events stamp
  let Z := { x with steps := x.steps + 1, windows }
  change applyControl env M Z f fs (.overlap ms cells next) accs eff = .next u e at raw
  have strands : M.strands = m.strands := Machine.afterStampedRow_strands _ _ _ _ _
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

/-- A strand with jobs pending keeps its frames, whichever source steps. -/
private theorem pending_frames {x : Strand SourcePt} (reach : Reaches b env (Machine.start b) m)
    {src : StepSource} (step : stepAt b env m src = some n)
    (hx : x ∈ m.strands) (due : x.pending ≠ []) (hy : y ∈ n.strands) (same : y.id = x.id) :
    y.frames = x.frames ∧ y.mode = .run ∧ (x.frames ≠ [] → y.completed = x.completed) := by
  have found := strand?_of_nodup (strandIds_nodup reach) hx
  have after := strand?_of_nodup (strandIds_nodup (reach.tail step)) hy
  have mode := StepKeeps.owesRuns reach found due
  rw [same] at after
  by_cases own : src = .strand x.id
  · subst own
    have taken : stepBy b env m x.id = some n := step
    cases queue : x.pending with
    | nil => exact (due queue).elim
    | cons job rest =>
      obtain ⟨u, e, raw, done⟩ := ReplaySteps.pendingNext taken found queue
      rw [done, ReplaySteps.commit_strand] at after
      rcases ReplaySteps.pending_strands raw with ⟨_, _, _, strands⟩ | ⟨_, _, strands⟩
      · rw [Option.some.inj (after.symm.trans (ReplaySteps.found found (by exact rfl) strands))]
        exact ⟨rfl, mode, fun _ => rfl⟩
      · rw [Option.some.inj (after.symm.trans (ReplaySteps.found found (by exact rfl) strands))]
        refine ⟨rfl, mode, fun frames => ?_⟩
        change (x.completed || (x.frames.isEmpty && rest.isEmpty)) = x.completed
        simp [List.isEmpty_iff, frames]
  · rw [Option.some.inj (after.symm.trans (CallProof.other_step reach step found mode own))]
    exact ⟨rfl, mode, fun _ => rfl⟩

private theorem role_step (reach : Reaches b env (Machine.start b) m)
    (settle : RowsSettle b b.code.Good) (ok : Loop.PlainRows b.code)
    {src : StepSource} (step : stepAt b env m src = some n)
    (none_ : NoneTaken n) (live : n.ended = none)
    (hy : y ∈ n.strands) (ha : (a, none) ∈ roles y.mode y.frames) :
    (∃ x ∈ m.strands, x.id = y.id ∧ (a, none) ∈ roles x.mode x.frames) ∨
    ∃ f fs, y.frames = f :: fs ∧ f.point.memberOf = none ∧ f.act = a ∧ y.completed = false ∧ y.mode = .run ∧
      ((y.pending = [] ∧ Began b m n y.id f) ∨ Replaced b m n y.id f y.pending y.holding) := by
  have old := priorRole settle (rowFollows settle ok) reach step live hy ha
  have split_ : LaunchStep b env m n ∨ ∀ x ∈ n.strands, FramesFrom b m n x := by
    cases src with
    | strand s => exact own_frames_or_launch step
    | host s =>
      simp only [stepAt] at step
      split at step
      · exact .inr (host_frames step)
      · cases step
    | terminate => exact .inr (from_same (HeldLive.terminateStrands step))
  rcases split_ with launch | all
  · exact .inl (old (launch_old reach settle ok launch none_ hy ha))
  obtain ⟨g, hg, act⟩ := frame_of_role ha
  rcases all y hy with ⟨x, hx, ⟨_, kept⟩, _⟩ | ⟨f, fs, frames, done, mode, began, rest⟩
  · obtain ⟨k, hk, eq⟩ := kept g hg
    exact .inl (old ((eq.trans act) ▸ allocated_frame reach hx hk))
  rw [frames] at hg
  rcases List.mem_cons.mp hg with rfl | low
  · have member : roleBy SourcePt.memberOf g ∈ roles y.mode y.frames := by
      rw [mode, frames]
      exact List.mem_cons_self
    have plain : g.point.memberOf = none := by
      subst a
      exact oneRole (FrameReach.struct_reaches (reach.tail step)) hy hy member ha
    exact .inr ⟨g, fs, frames, plain, act, done, mode, began⟩
  · obtain ⟨x, hx, _, _, k, hk, eq⟩ := rest g low
    exact .inl (old ((eq.trans act) ▸ allocated_frame reach hx hk))

/-- What a frame may name is of an activation that already has a number. -/
private theorem vis_allocated {u : StrandId} {k : Nat} {d : ActId}
    (reach : Reaches b env (Machine.start b) m) (own : FrameStep.Allocated m a)
    (vis : FrameReach.Vis b env m u k a d) : FrameStep.Allocated m d := by
  have w := FrameReach.struct_reaches reach
  rcases vis with gone | rfl | ⟨v, j, always⟩ | ⟨z, hz, _, owes⟩
  · rcases gone with lent | old
    · exact (FrameReach.lends_reaches reach lent).1
    · exact old.1
  · exact own
  · obtain ⟨z, ks, A, hz, suf, _⟩ := always m (.refl _)
    exact w.allocated (List.mem_of_find?_eq_some hz)
      (List.mem_append_left _ (List.mem_map.mpr ⟨(d, ks), suf.subset List.mem_cons_self, rfl⟩))
  · exact w.allocated (List.mem_of_find?_eq_some hz) (List.mem_append_right _ owes)

private theorem named_allocated {s : StrandId} {x : Strand SourcePt} {f : Frame SourcePt}
    {fs : List (Frame SourcePt)} (reach : Reaches b env (Machine.start b) m)
    (rows : RowsStayLocalIn b env m) (found : m.strand? s = some x) (clear : x.pending = [])
    (frames : x.frames = f :: fs) {p : Place} {d : ActId} {i : String}
    (near : LocalTo [m.store] f.act x.redirect p) (root : (x.reached p).root = .binding d i) :
    FrameStep.Allocated m d := by
  have refs := FrameReach.refs_reaches rows reach
  have top : FrameReach.keys x = (f.act, f.children) :: fs.map FrameReach.key := by
    unfold FrameReach.keys
    rw [frames]
    rfl
  have own : FrameStep.Allocated m f.act :=
    allocated_frame reach (List.mem_of_find?_eq_some found) (by rw [frames]; exact List.mem_cons_self)
  have sees : ∀ q : Place, LocalTo [m.store] f.act x.redirect q → q.root = .binding d i →
      FrameStep.Allocated m d := fun q near root =>
    vis_allocated reach own (refs.local reach found (by rw [clear]; rfl) top near d i root)
  unfold Strand.reached Place.redirectBy at root
  split at root
  · rename_i cell copy there
    have mem := List.mem_of_find?_eq_some there
    rw [Lineage.reachRedirect] at mem
    exact sees copy (fun _ _ _ => .inr (.inl ⟨_, mem, ov_covers_refl copy⟩)) root
  · exact sees p near root

/-- At the installation every job is of another activation, because each place
the row names had its number before the new activation was numbered. -/
private theorem replaced_bindings {src : StepSource} {g : Frame SourcePt} {below : List (Frame SourcePt)}
    {ps : List Pending} {held : List ObjId} (reach : Reaches b env (Machine.start b) m)
    (step : stepAt b env m src = some n) (rows : RowsStayLocalIn b env n)
    (hy : y ∈ n.strands) (top : y.frames = g :: below) (row : Replaced b m n y.id g ps held) :
    ∃ st f callers store events args rel,
      RanRow b m y.id st f callers store events (.tail g.point args rel) ∧
      n.store = bindArgs store g.act args ∧ ∀ j ∈ ps, EntryRecords.Clears (· ≠ g.act) j := by
  have fresh := EntryRecords.transfer_fresh row
  cases row with
  | @tail st f callers store events entry args rel ran stored valid =>
    refine ⟨_, _, _, _, _, _, _, ran, stored, ?_⟩
    obtain ⟨_, t, found, _, empty, mode, _, _⟩ := ran.ready
    obtain rfl := Option.some.inj (found.symm.trans ran.found)
    have mem := List.mem_of_find?_eq_some found
    have here : f ∈ t.frames := by rw [ran.frames]; exact List.mem_cons_self
    have source : src = .strand y.id := by
      apply Classical.byContradiction
      intro other
      have same := CallProof.other_step reach step found mode other
      have eq : y = t := Option.some.inj
        ((strand?_of_nodup (strandIds_nodup (reach.tail step)) hy).symm.trans same)
      refine fresh (allocated_frame reach mem ?_)
      rw [← eq, top]
      exact List.mem_cons_self
    subst source
    have id_ : t.id = y.id := ReplaySteps.foundId found
    have taken : stepBy b env m t.id = some n := by rw [id_]; exact step
    have near := (rows.1 m t f callers store events _ ⟨reach, n, taken, .refl _⟩ mem mode empty
      ran.frames ran.ran).2.2.2.2
    have old := MemberRestriction.localRows (.step _ _ _ _ step (.refl _)) rows
    intro j hj
    rcases List.mem_append.mp hj with released | dropped
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp released
      obtain ⟨pair, inside, rfl⟩ := List.mem_map.mp hp
      intro d x root eq
      have name := near pair.1 (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨pair, inside, rfl⟩)))
      rw [Lineage.reachRedirect] at name
      exact fresh (eq ▸ named_allocated reach old found empty ran.frames name root)
    · obtain rfl := List.mem_singleton.mp dropped
      intro eq
      exact fresh (eq ▸ allocated_frame reach mem here)

private theorem pending_binding {x : Strand SourcePt} (found : m.strand? x.id = some x)
    (due : x.pending ≠ []) (jobs : ∀ j ∈ x.pending, EntryRecords.Clears (· ≠ a) j)
    (step : stepBy b env m x.id = some n) (name : String) :
    n.store.root? (.binding a name) = m.store.root? (.binding a name) := by
  cases queue : x.pending with
  | nil => exact (due queue).elim
  | cons job rest =>
    have head := jobs job (by rw [queue]; exact List.mem_cons_self)
    cases job with
    | release p walk =>
      have away : ∀ d z, p.root = .binding d z → d ≠ a := head
      obtain ⟨u, _, _, released, done⟩ := ConsumeKeeps.release_step_shape step found queue
      rw [done]
      exact StoreSame.release_same (u := u) (r := .binding a name) released
        (.other fun eq => away a name eq.symm rfl)
    | endOfLife o receiver =>
      obtain rfl : receiver = none := head
      obtain ⟨u, _, ended, done⟩ := ConsumeKeeps.endOfLife_step_shape step found queue
      rw [done]
      exact StoreSame.endOfLife_same (u := u) (r := .binding a name) ended (by simp)
    | drop d =>
      have away : d ≠ a := head
      obtain ⟨_, _, _, _, _, done⟩ := OwedRetire.drop_step_shape step found queue
      rw [done]
      show ((m.emit x.id (activationEnd m d)).dropActivation d).store.root? (.binding a name) = _
      rw [Machine.dropActivation_store, Machine.emit_store]
      exact RootKept.dropActivation_same m.store d fun z eq => away (Root.binding.inj eq).1.symm

/-- The frame that a self-tail transfer installed still has the bindings that
the transfer's row gave it, also where other strands step during the releases
of the activation it replaced. -/
theorem clearing_bindings {g : Frame SourcePt} {xs : List (Machine SourcePt)}
    (path : Clearing b env g n xs y) (ex : Execution b env (n :: xs)) (live : n.ended = none)
    (rows : RowsStayLocalIn b env n) :
    ∃ made earlier st f callers store events args rel,
      made :: earlier <:+ xs ∧ RanRow b made y.id st f callers store events (.tail g.point args rel) ∧
      (∀ x, n.store.root? (.binding g.act x) = (bindArgs store g.act args).root? (.binding g.act x)) ∧
      ∀ j ∈ y.pending, EntryRecords.Clears (· ≠ g.act) j := by
  induction path with
  | installed step mem top row =>
    obtain ⟨_, _, _, _, _, _, _, ran, stored, jobs⟩ :=
      replaced_bindings (newest_reached (execution_tail ex).2) step rows mem top row
    exact ⟨_, _, _, _, _, _, _, _, _, List.suffix_refl _, ran, fun x => by rw [stored], jobs⟩
  | @more m n prior x y src path due step mem id_ frames ih =>
    have prev := (execution_tail ex).2
    have reach := newest_reached prev
    obtain ⟨hx, below, top⟩ := EntryRecords.clearing_top path
    obtain ⟨_, _, _, _, _, _, _, _, _, sub, ran, roots, jobs⟩ :=
      ih prev (running_of_stepAt step) (MemberRestriction.localRows (.step _ _ _ _ step (.refl _)) rows)
    have found := strand?_of_nodup (strandIds_nodup reach) hx
    have after := strand?_of_nodup (strandIds_nodup (newest_reached ex)) mem
    have mode := StepKeeps.owesRuns reach found due
    rw [id_] at after
    refine ⟨_, _, _, _, _, _, _, _, _, sub.trans (List.suffix_cons _ _), id_ ▸ ran, ?_⟩
    by_cases own : src = .strand x.id
    · subst own
      have taken : stepBy b env m x.id = some n := step
      exact ⟨fun v => (pending_binding found due jobs taken v).trans (roots v),
        EntryRecords.pending_jobs found after due jobs taken⟩
    · have same : y = x := Option.some.inj
        (after.symm.trans (CallProof.other_step reach step found mode own))
      have apart : src.concerns ≠ x.id := by
        intro eq
        cases src with
        | strand s => exact own (congrArg StepSource.strand eq)
        | host s =>
          obtain ⟨z, _, _, _, _, _, here, _, _, _, waits, _⟩ := HostCalls.produced_strands step
          change s = x.id at eq
          subst eq
          obtain rfl := Option.some.inj (here.symm.trans found)
          rw [mode] at waits
          cases waits
        | terminate =>
          have ended := terminate_ended step
          rw [live] at ended
          cases ended
      refine ⟨fun v => (MemberStacks.otherBinding reach rows step live found apart
        (by rw [top]; exact List.mem_cons_self) (by intro i w _ _; rw [mode]; rfl) v).trans (roots v), ?_⟩
      rw [same]
      exact jobs

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {xs : List (Machine SourcePt)}

/-- An ordinary activation on a stack was read before, or its frame waits for
the releases of the activation that it replaced. -/
private theorem role_read (settle : RowsSettle (R.started src start received) (R.code src).Good)
    (ok : Loop.PlainRows (R.code src))
    (ex : Execution (R.started src start received) env (m :: xs))
    (none_ : NoneTaken m) (live : m.ended = none)
    (hy : y ∈ m.strands) (ha : (a, none) ∈ roles y.mode y.frames) :
    (∃ u ys g, u :: ys <:+ m :: xs ∧ Ready u y.id g ∧ g.readAct = a) ∨
    ∃ g rest, y.pending ≠ [] ∧ y.completed = false ∧ y.frames = g :: rest ∧ g.point.memberOf = none ∧
      g.act = a ∧ Clearing (R.started src start received) env g m xs y := by
  induction xs generalizing m y with
  | nil =>
    have initial : m = Machine.start (R.started src start received) := ex
    have eq := hy
    rw [initial] at eq
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at eq
    subst y
    change (a, none) ∈ [roleBy SourcePt.memberOf (R.entryFrame src start)] at ha
    obtain ⟨act, plain⟩ := Prod.mk.inj (List.mem_singleton.mp ha).symm
    exact .inl ⟨m, [], R.entryFrame src start, List.suffix_refl _,
      ready_of_mem (strandIds_nodup (newest_reached ex)) hy live rfl rfl rfl rfl,
      (readAct_of_none (f := R.entryFrame src start) plain).trans act⟩
  | cons u ys ih =>
    obtain ⟨⟨from_, step⟩, prev⟩ := execution_tail ex
    have here : ∀ {g : Frame SourcePt} {rest : List (Frame SourcePt)}, y.completed = false → y.pending = [] →
        y.mode = .run → y.frames = g :: rest → g.point.memberOf = none → g.act = a →
        ∃ u' ys' h, u' :: ys' <:+ m :: u :: ys ∧ Ready u' y.id h ∧ h.readAct = a :=
      fun done idle mode top plain act => ⟨m, _, _, List.suffix_refl _,
        ready_of_mem (strandIds_nodup (newest_reached ex)) hy live done idle mode top,
        (readAct_of_none plain).trans act⟩
    rcases role_step (newest_reached prev) settle ok step none_ live hy ha with
        ⟨x, hx, same, mem⟩ | ⟨g, rest, top, plain, act, done, mode, ⟨idle, _⟩ | replaced⟩
    · rcases ih prev (noneTaken_suffix _ _ u ys ex none_ (List.suffix_cons _ _)) (running_of_stepAt step) hx mem with
          ⟨v, zs, g, sub, ready, act⟩ | ⟨g, rest, due, done, frames, plain, act, path⟩
      · exact .inl ⟨v, zs, g, sub.trans (List.suffix_cons _ _), same ▸ ready, act⟩
      obtain ⟨still, mode, complete⟩ := pending_frames (newest_reached prev) step hx due hy same.symm
      have top := still.trans frames
      have open_ : y.completed = false := (complete (by rw [frames]; exact List.cons_ne_nil _ _)).trans done
      by_cases idle : y.pending = []
      · exact .inl (here open_ idle mode top plain act)
      · exact .inr ⟨g, rest, idle, open_, top, plain, act, .more path due step hy same.symm still⟩
    · exact .inl (here done idle mode top plain act)
    · exact .inr ⟨g, rest, replaced.pending, done, top, plain, act, .installed step hy top replaced⟩

/-- The first reading of an ordinary activation is made immediately
after its call or start, or once the releases of the activation it replaced
are done, even when the history includes ordered launches. -/
theorem first_installed_on (settle : RowsSettle (R.started src start received) (R.code src).Good)
    (ok : Loop.PlainRows (R.code src))
    (ex : Execution (R.started src start received) env (n :: m :: xs)) (none_ : NoneTaken n)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready n s f)
    (plain : f.point.memberOf = none) (first : R.lastPoint src (m :: xs) s f = none) :
    Began (R.started src start received) m n s f ∨
    ∃ y, n.strand? s = some y ∧ Clearing (R.started src start received) env f n (m :: xs) y := by
  obtain ⟨⟨from_, step⟩, prev⟩ := execution_tail ex
  obtain ⟨live, z, found, _, idle, mode, fs, frames⟩ := ready
  have hz := List.mem_of_find?_eq_some found
  have mem : (f.act, none) ∈ roles z.mode z.frames := by
    rw [mode, frames, ← plain]
    exact List.mem_cons_self
  have id := ReplaySteps.foundId found
  rcases role_step (newest_reached prev) settle ok step none_ live hz mem with
      ⟨x, hx, same, prior⟩ | ⟨g, _, eq, _, _, _, _, ⟨_, began⟩ | replaced⟩
  · rcases role_read settle ok prev
        (noneTaken_suffix _ _ m xs ex none_ (List.suffix_cons _ _)) (running_of_stepAt step) hx prior with
        ⟨u, ys, h, sub, there, act⟩ | ⟨g, rest, due, _, top, _, _, path⟩
    · rw [same, id] at there
      exact (arrived_before ex sub there (act.trans (readAct_of_none plain).symm) first).elim
    obtain ⟨still, _⟩ := pending_frames (newest_reached prev) step hx due hz same.symm
    obtain rfl : f = g := (List.cons.inj (frames.symm.trans (still.trans top))).1
    exact .inr ⟨z, found, .more path due step hz same.symm still⟩
  · rw [frames] at eq
    rw [id, ← (List.cons.inj eq).1] at began
    exact .inl began
  · exact (replaced.pending idle).elim

#print axioms clearing_bindings
#print axioms first_installed_on

end Kernel.DescribeProof
