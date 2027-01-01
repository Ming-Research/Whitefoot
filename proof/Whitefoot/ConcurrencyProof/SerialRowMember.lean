module

public import Whitefoot.ConcurrencyProof.SerialMemberClose
public import Whitefoot.ConcurrencyProof.SerialMemberShared
public import Whitefoot.ConcurrencyProof.SerialRowStore

/-!
# A row of the running member, below

`member_row`: where the running member's next step is a row whose control goes
on in the same activation, the step is its starter's below. The two runs alone
of the member agree after the step, so the control of the run `LevelSite.varied`
goes on at the same point, releases the same places and does the same deed as
the member's own (`SerialRowShared.deed_same`). The starter below ends its row
in that control. So the levels share the same parts, and the starter's record is
the member's below its frames. The control writes the same values in the run and
below, at places that stand for each other (`row_beside`).
-/

@[expose] public section


namespace Kernel.SerialRowMember

open SerialSites SerialMember SerialMemberStart SerialMemberTwin SerialMemberStep SerialMemberShared
open SerialMemberClose SerialRowShared SerialRowStore
open SerialMemberCalls (logs_stamped stamped_beside writeAt beside_puts stamped_look frees_none drops_released)
open ReplaySteps (rowRaw)

/-! ## The machine a row leaves before its control -/

section rows
variable {P : Type} {m : Machine P} {s : StrandId} {t : Strand P} {f : Frame P} {fs : List (Frame P)}

/-- A row changes the objects' claims, the store and the trace alone. -/
theorem row_rest (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) (stamp : WindowStamp) :
    (m.afterStampedRow s store evs stamp).record = m.record ∧ (m.afterStampedRow s store evs stamp).walks = m.walks ∧
      (m.afterStampedRow s store evs stamp).origins = m.origins ∧
      (Kernel.history (m.afterStampedRow s store evs stamp).trace).map Event.proj =
        (Kernel.history m.trace).map Event.proj := by
  obtain ⟨_, eq⟩ := FrameReads.noteClaims_objects (RowEvent.accesses evs)
    (({ m with store } : Machine P).emit s (stamp.kinds evs))
  have same := (same_store m store).trans (same_emit _ s (SerialLike.quiet_stamped stamp evs))
  simp only [Machine.afterStampedRow_eq, eq]
  exact ⟨same.record, same.walks, same.origins, same.history⟩

theorem row_handles (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) (stamp : WindowStamp) (i : ObjId) :
    ((m.afterStampedRow s store evs stamp).obj? i).map Obj.handles = (m.obj? i).map Obj.handles := by
  rw [stamped_obj, Option.map_map]
  rfl

theorem row_origin (look : m.strand? t.id = some t) (frames : t.frames = f :: fs) (store : Store)
    (evs : List RowEvent) (stamp : WindowStamp) : (m.afterStampedRow t.id store evs stamp).originOf t.id = f.origin := by
  rw [ChildWrites.found_origin (stamped_look stamp t.id store evs look)]
  unfold Strand.origin
  rw [frames]

end rows

/-! ## Controls that go on -/

section controls
variable {P : Type} {env : Env} {m n : Machine P} {st t old x : Strand P} {f : Frame P} {fs : List (Frame P)}
  {ctl : Control P} {accs : List Access} {eff e : List Effect}

theorem goes_on (kind : ctl.serialKind = .rows) (quiet : ctl.waits = false) (stays : ∀ k, ctl ≠ .atomicEnd k) :
    ∃ k rel, goesOn ctl = some (k, rel) := by
  cases ctl
  case atomicEnd k => exact absurd rfl (stays k)
  case host fn args waiting d ws k =>
    cases waiting
    · exact ⟨_, _, rfl⟩
    · cases quiet
  all_goals first
    | exact ⟨_, _, rfl⟩
    | (cases kind; done)
    | (cases quiet; done)

/-- A member's control of a row that leaves the member running does not wait,
if it neither closes a handle nor ends the execution. -/
theorem waits_not (member : st.member = true) (kind : ctl.serialKind = .rows) (keeps : ∀ a b k, ctl ≠ .close a b k)
    (goes : ∀ fn args s d, ctl ≠ .endExecution fn args s d) (look : m.strand? st.id = some old)
    (h : applyControl env m st f fs ctl accs eff = .next n e) (now : n.strand? st.id = some t)
    (mode : t.mode = .run) : ctl.waits = false := by
  cases ctl
  case close a b k => exact absurd rfl (keeps a b k)
  case endExecution fn args s d => exact absurd rfl (goes fn args s d)
  case atomicBegin i hd k =>
    obtain ⟨_, strands⟩ := Strands.ctlAtomicBegin_strands h
    have new := ReplaySteps.found (new := { st with mode := .atomic i hd [] k }) look rfl strands
    obtain rfl := Option.some.inj (now.symm.trans new)
    cases mode
  case host fn args waiting d ws k =>
    cases waiting
    · rfl
    · simp [applyControl, member] at h
  all_goals first
    | rfl
    | cases kind

/-- A control names the places it releases. -/
theorem goes_places {k : P} {rel : List (Place × (Owned → List ObjId))} (goes : goesOn ctl = some (k, rel)) :
    ∀ q ∈ rel, q.1 ∈ ctl.places := by
  intro q hq
  cases ctl
  case scopeExit ends rel₀ k' =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj goes)
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  case host fn args waiting d ws k' =>
    cases waiting
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj goes)
      cases hq
    · cases goes
  all_goals first
    | (cases goes; done)
    | (obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj goes)
       cases hq)

theorem run_strands (d : Deed) (m : Machine P) (o : StrandId) : (d.run m o).strands = m.strands := by
  cases d with
  | shared i =>
    simp only [Deed.run]
    split <;> rfl
  | _ => rfl

/-- The record a control that goes on sets is found. -/
theorem set_look {d : Deed} {s y o : StrandId} {store : Store} {evs : List RowEvent} {u : Machine P}
    {stamp : WindowStamp} (same : Same (d.run (m.afterStampedRow y store evs stamp) o) u) (look : m.strand? s = some old) (id : t.id = s) :
    (u.setStrand t).strand? s = some t :=
  FrameStep.strand?_setStrand_self u id
    ((StrandOrigins.strand?_same (same.strands.trans (run_strands _ _ _)) s).trans (stamped_look stamp y store evs look))

/-- Going on and owing releases, a strand holds the activations it held. -/
theorem held_same (frames : x.frames = f :: fs) (empty : x.pending = []) (j : Nat) (ws : List (ActId × List WindowExtent)) (k : P) (g : Place → Place)
    (rel : List (Place × (Owned → List ObjId))) :
    ({ x with
      steps := j
      windows := ws
      frames := { f with point := k } :: fs
      pending := x.pending ++ rel.map fun q => Pending.release (g q.1) q.2 } : Strand P).activations =
      x.activations := by
  have none : StrandOrigins.dropsOf (rel.map fun q => Pending.release (g q.1) q.2) = [] := by
    have none := drops_released (rel.map fun q => (g q.1, q.2))
    rw [List.map_map] at none
    exact none
  rw [activations_held, activations_held]
  show Frame.act { f with point := k } :: fs.map Frame.act ++
    StrandOrigins.dropsOf (x.pending ++ rel.map fun q => Pending.release (g q.1) q.2) =
      x.frames.map Frame.act ++ StrandOrigins.dropsOf x.pending
  rw [empty, List.nil_append, none, frames]
  rfl

end controls

/-! ## The running member's -/

section running
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n n₁ : Machine P} {e : List Effect} {os : List (LevelSite P)} {o : LevelSite P} {x y st v : Strand P}
  {later : List (Strand P)} {k : MemberKey} {f : Frame P} {fs : List (Frame P)}

/-- After a control that goes on, the starter's store is beside the run
`varied`, whose step made the writes of the row and of the control. -/
theorem row_beside (h : Runner c env J T L n os o x st k)
    (layer : x.redirect = (((List.range o.site.cells.length).zip o.site.cells).map fun (i, cl) =>
      (cl.places, copyPlace (x.id, 0) i)) ++ o.site.starter.reach.redirect)
    (redirect : y.reach.redirect = o.site.starter.reach.redirect) (reach : v.reach = x.reach)
    {alone below : Store} {evs : List RowEvent} {ctl : Control P} (plain : ctl.outsideCopies = true)
    (record : o.varied.record = true)
    (beside : o.site.Beside o.parts x.id m.store (· ∈ x.activations) (RowEvent.accesses evs) (fun _ => False) below alone)
    {mb v₁ m₁ : Machine P} (starts : mb.store = below) {d : Counts}
    {stamp : WindowStamp} (run : Wrote (o.varied.afterStampedRow v.id alone evs stamp) v₁ (writes env v.reached f.origin d ctl))
    (step : Wrote mb m₁ (writes env y.reached f.origin d ctl))
    (sites : ∀ ev ∈ stepEvents o.varied v₁, ∀ a, ev.kind = .access a →
      ReplayKeep.OnSite o.site (· ∈ o.parts) x.id a.place) :
    ∃ log, (∀ a, a ∈ log ↔ ∃ ev ∈ stepEvents o.varied v₁, ev.kind = .access a) ∧
      o.site.Beside o.parts x.id m.store (· ∈ x.activations) log (fun _ => False) m₁.store v₁.store := by
  have named : ∀ p ∈ ctl.places, p.outsideCopies = true := fun p mem =>
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp plain).1 p (List.mem_append_left _ mem)
  have all := ((logs_stamped stamp record v.id alone evs).trans run.logs).events
  have on : ∀ a ∈ (RowEvent.accesses evs).map stamp.access ++ (writes env v.reached f.origin d ctl).map fun x => writeAt x.1,
      ReplayKeep.OnSite o.site (· ∈ o.parts) x.id a.place := by
    intro a ha
    obtain ⟨ev, here, kind⟩ := (all a).mp ha
    exact sites ev here a kind
  have lands : ∀ w ∈ writes env v.reached f.origin d ctl, SerialBeside.Lands o.site o.parts x.id w.1 := by
    intro w hw
    refine ⟨on (writeAt w.1) (List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)), fun copy => ?_⟩
    rcases writes_places hw with ⟨p, hp, eq⟩ | ⟨kind, i, eq⟩
    · have eq : w.1 = p.redirectBy x.reach.redirect := by
        rw [eq, ← reach]
        rfl
      rw [eq] at copy ⊢
      exact copy_under h layer (named p hp) copy
    · rw [eq] at copy
      cases kind <;> exact copy.elim
  have stack : writes env y.reached f.origin d ctl =
      (writes env v.reached f.origin d ctl).map fun w => (o.site.onStack x.id w.1, w.2) :=
    writes_stack (fun p hp => by
      show p.redirectBy y.reach.redirect = o.site.onStack x.id (p.redirectBy v.reach.redirect)
      rw [reach]
      exact names_below h layer redirect (named p hp))
      fun kind i => ReplayKeep.onStack_off _ _ fun j _ eq => by cases kind <;> cases eq
  have putsV := run.puts
  rw [ReplaySteps.stamped_store] at putsV
  have putsM := step.puts
  rw [starts, stack] at putsM
  exact ⟨_, all, beside_puts (near h) (stamped_beside stamp beside) (fun a ha => on a (List.mem_append_left _ ha)) lands putsV putsM⟩

/-- A row of the running member is its starter's below. -/
theorem member_row (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    (frames : x.frames ≠ []) (early : ¬ AfterIncomplete n (n.originOf x.id)) (empty : x.pending = [])
    (kind : serialKind c n (.strand x.id) = .rows)
    (step : stepBy c (env.below (L + 1)) n x.id = some (commit n₁ e))
    (raw : stepStrand c (env.below (L + 1)) n x.id = .next n₁ e) {ps : List Place}
    (held : ∀ q ∈ os, q.Holds c env ps) (sub : ∀ p ∈ n₁.touches, p ∈ ps) :
    ¬ AfterIncomplete m (m.originOf (StepSource.under L n (.strand x.id)).concerns) ∧
      ∃ m', stepAt c (env.below L) m (StepSource.under L n (.strand x.id)) = some m' ∧
        LevelRelatedAt c env T L ps m' (commit n₁ e) := by
  have listed : o.Holds c env n₁.touches := (held o run.listed).mono sub
  obtain ⟨m₁, low⟩ := SerialMemberEffect.of_row faithful run empty raw listed
  obtain ⟨st, k, h⟩ := runner faithful run
  have b := running_between faithful run
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  obtain ⟨⟨_, _, _, _, layer⟩, framesY, ⟨modeY, pendingY, liveY⟩, ⟨_, _, redirectY⟩, _⟩ :=
    memberStands C P Q c env J T L m n os o x later y faithful run
  obtain ⟨t, lookA, control, _⟩ := h.position.control
  obtain ⟨framesT, _, _, _, _, modeX, modeT, _, _, memberT, _⟩ := id control
  obtain ⟨f, fs, framesX⟩ := List.exists_cons_of_ne_nil frames
  obtain ⟨above, evs, ctl, row, up⟩ := rowRaw raw h.look empty modeX framesX
  have kindC : ctl.serialKind = .rows := by
    simp only [serialKind, h.look, empty, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at kind
    rw [modeX, framesX] at kind
    dsimp only at kind
    rw [row] at kind
    exact kind
  obtain ⟨v, alone, evs', ctl', lookV, emptyV, framesV, reachV, rowV, checked, kind', same, ⟨quiet, stays⟩, _,
    twins⟩ := row_known h b run.listed run.first layer empty framesX row raw listed
  obtain ⟨v₂, _, below, _, _, ⟨lookV₂, _⟩, rowV₂, _, rowM, _, beside, sites, _⟩ :=
    row_lowers faithful run empty modeX framesX row raw listed
  obtain rfl : v = v₂ := Option.some.inj (lookV.symm.trans lookV₂)
  rw [rowV] at rowV₂
  injection rowV₂ with eqS eqE eqC
  subst eqS eqE eqC
  obtain rfl : v = t := Option.some.inj (lookV.symm.trans (h.twin.strand.trans lookA))
  have idX : v.id = x.id := ReplaySteps.foundId lookA
  have idY : y.id = o.site.starter.id := ReplaySteps.foundId run.starter
  have framesVX : v.frames = f :: fs := framesV.trans framesX
  have stays' := SerialMemberEffect.ends_none h run.first v f fs _ _ _ lookV modeT emptyV framesVX rowV
  obtain ⟨keeps, goes, _, claims⟩ := same stays'
  -- The starter's step below.
  have framesM : y.frames =
      f :: (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames) := by
    rw [framesY, framesX]
    rfl
  obtain ⟨_, _, _, rowB, down⟩ := rowRaw low run.starter (by rw [pendingY, empty]; rfl) (modeY.trans modeX) framesM
  rw [rowM] at rowB
  injection rowB with eqS eqE eqC
  subst eqS eqE eqC
  -- The step of the two runs alone.
  obtain ⟨store, u₁, w₁, uc, wc, e₁, e₂, stepA, stepV, ctlA, eqU, ctlV, eqW, tw⟩ := twins
  subst eqU eqW
  let rest := fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames
  let stampA := rowStamp c o.actual store v f fs ctl
  let stampV := rowStamp c o.varied alone v f fs ctl'
  let stampN := rowStamp c n above x f fs ctl
  let stampM := rowStamp c m below y f rest ctl'
  let nextA := windowStrand { v with steps := v.steps + 1 } fs ctl stampA.localBoundary
  let nextV := windowStrand { v with steps := v.steps + 1 } fs ctl' stampV.localBoundary
  let nextN := windowStrand { x with steps := x.steps + 1 } fs ctl stampN.localBoundary
  let nextM := windowStrand { y with steps := y.steps + 1 } rest ctl' stampM.localBoundary
  have reads := row_touches h framesX up lookA control ctlA quiet stays
  obtain ⟨_, _, _, access, invV, _⟩ := twin_step h run.first stepA
  have solo := ReplaySides.soloFacts mf h.position.birth h.stage.live h.position.alone
  have recordM := (like_running faithful run).recordL
  have recordN := (like_running faithful run).recordR
  have under : x.id <+: f.origin :=
    ((PendingStep.soloRecord h.position.birth h.position.alone lookA).origins f
      (by rw [framesVX]; exact List.mem_cons_self)).1
  obtain ⟨pt, rel, goC⟩ := goes_on kindC quiet stays
  obtain ⟨uA, eqA, doesA, knownA⟩ := control_does (st := nextA) goC
    ((row_rest _ _ _ _ stampA).1.trans solo.frame.record)
    (row_origin ((congrArg o.actual.strand? idX).trans lookA) framesVX _ _ stampA) ctlA
  subst eqA
  have nowA := set_look (t := { v with
      steps := v.steps + 1
      windows := nextA.windows
      frames := { f with point := pt } :: fs
      pending := v.pending ++ rel.map fun q => Pending.release (v.reached q.1) q.2 }) doesA lookA idX
  have nowV := tw.strand.trans nowA
  have quiet' : ctl'.waits = false :=
    waits_not (st := nextV) memberT (kind'.trans kindC) keeps goes
      (stamped_look stampV _ _ _ ((congrArg o.varied.strand? idX).trans lookV)) ctlV
      ((congrArg wc.strand? idX).trans nowV) modeT
  obtain ⟨pt', rel', goV⟩ := goes_on (kind'.trans kindC) quiet' stays'
  obtain ⟨uV, eqV, doesV, knownV⟩ := control_does (st := nextV) goV
    ((row_rest _ _ _ _ stampV).1.trans invV.record)
    (row_origin ((congrArg o.varied.strand? idX).trans lookV) framesVX _ _ stampV) ctlV
  have wroteV := control_wrote goV ((row_rest _ _ _ _ stampV).1.trans invV.record) ctlV
  subst eqV
  have nowV' := set_look (t := { v with
      steps := v.steps + 1
      windows := nextV.windows
      frames := { f with point := pt' } :: fs
      pending := v.pending ++ rel'.map fun q => Pending.release (v.reached q.1) q.2 }) doesV lookV idX
  have records := Option.some.inj (nowV'.symm.trans nowV)
  have points : pt' = pt := congrArg Frame.point (List.cons.inj (congrArg Strand.frames records)).1
  have releases : (rel'.map fun q => Pending.release (v.reached q.1) q.2) =
      rel.map fun q => Pending.release (v.reached q.1) q.2 :=
    List.append_cancel_left (congrArg Strand.pending records)
  subst points
  -- The controls of the two levels.
  obtain ⟨uN, eqN, doesN, _⟩ := control_does (st := nextN) goC
    ((row_rest _ _ _ _ stampN).1.trans recordN) (row_origin h.look framesX _ _ stampN) up
  have lookY : m.strand? y.id = some y := by
    rw [idY]
    exact run.starter
  obtain ⟨uM, eqM, doesM, _⟩ := control_does (st := nextM) goV
    ((row_rest _ _ _ _ stampM).1.trans recordM) (row_origin lookY framesM _ _ stampM) down
  have wroteM := control_wrote goV ((row_rest _ _ _ _ stampM).1.trans recordM) down
  subst eqN eqM
  -- They do one deed.
  have countsV : o.varied.counts f.origin = o.actual.counts f.origin := by
    unfold Machine.counts
    rw [h.twin.origins]
  have countsN : n.counts f.origin = o.actual.counts f.origin := h.position.counts _ under
  have countsM : m.counts f.origin = o.actual.counts f.origin :=
    ((like_running faithful run).counts _).trans countsN
  rw [ReplaySteps.stamped_counts, deed_env (env := env) (env' := (env.below (L + 1)).solo) ctl rfl rfl]
    at doesA knownA
  rw [ReplaySteps.stamped_counts, countsV,
    deed_env (env := env) (env' := (env.below (L + 1)).solo) ctl' rfl rfl] at doesV knownV
  rw [ReplaySteps.stamped_counts, countsN, deed_env (env := env) (env' := env.below (L + 1)) ctl rfl rfl]
    at doesN
  rw [ReplaySteps.stamped_counts, countsM, deed_env (env := env) (env' := env.below L) ctl' rfl rfl]
    at doesM
  have one := deed_same (o := f.origin)
    ((row_rest _ _ _ _ stampV).2.2.1.trans (h.twin.origins.trans (row_rest _ _ _ _ stampA).2.2.1.symm))
    (fun i => by
      rw [row_handles, row_handles]
      unfold Machine.obj?
      rw [h.twin.objects])
    knownA knownV (doesV.origins.symm.trans ((show uV.origins = uA.origins from tw.origins).trans doesA.origins))
    (doesV.objects.symm.trans ((show uV.objects = uA.objects from tw.objects).trans doesA.objects))
    (doesV.walks.symm.trans ((show uV.walks = uA.walks from tw.walks).trans doesA.walks))
    (doesV.history.symm.trans ((congrArg (fun tr => (Kernel.history tr).map Event.proj)
      (show uV.trace = uA.trace from tw.trace)).trans doesA.history))
  rw [one] at doesM
  have both := like_same (like_run (stamped_shared stampM stampN h run.listed (like_running faithful run) sites claims y.id x.id
    below above) (deed env f.origin (o.actual.counts f.origin) ctl) f.origin) doesM doesN
  -- What the starter owes is what the member's stands for.
  have plain := ReplayPlaces.checkedControl checked
  have owed : (y.pending ++ rel'.map fun q => Pending.release (y.reached q.1) q.2) =
      (x.pending ++ rel.map fun q => Pending.release (x.reached q.1) q.2).map (Pending.onStack o.site x.id) := by
    have reached : ∀ p, v.reached p = x.reached p := fun p => by
      unfold Strand.reached
      rw [reachV]
    simp only [reached] at releases
    rw [pendingY, empty, List.map_nil, List.nil_append, List.nil_append, ← releases, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    exact congrArg (Pending.release · q.2) (names_below h layer redirectY
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp plain).1 q.1 (List.mem_append_left _ (goes_places goV q hq))))
  have acts := held_same framesX empty (x.steps + 1) nextN.windows pt' x.reached rel
  refine member_lowers (x' := { x with
      steps := x.steps + 1
      windows := nextN.windows
      frames := { f with point := pt' } :: fs
      pending := x.pending ++ rel.map fun q => Pending.release (x.reached q.1) q.2 })
    (y' := { y with
      steps := y.steps + 1
      windows := nextM.windows
      frames := { f with point := pt' } ::
        (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames)
      pending := y.pending ++ rel'.map fun q => Pending.release (y.reached q.1) q.2 })
    faithful run early step raw held sub low (like_shared both _ _ e) both.members (set_look doesN h.look rfl) h.live
    (fun v₁ goes => ?_) (fun r freed => ?_) (set_look doesM run.starter idY) ?_ fun s ne => ?_
  · obtain ⟨_, stepV'⟩ := goes.resolve_left fun ⟨⟨w, _, _, look, pend, _⟩, _⟩ => by
      obtain rfl := Option.some.inj (h.look.symm.trans look)
      rw [empty] at pend
      cases pend
    have stepV' : stepBy c (env.below (L + 1)).solo o.varied x.id = some v₁ := stepV'
    obtain rfl := Option.some.inj (stepV.symm.trans stepV')
    rw [acts, frees_none n empty]
    have acts : (fun a => a ∈ x.activations ∨ a ∈ x.activations) = (· ∈ x.activations) :=
      funext fun a => propext ⟨fun held => held.elim id id, .inl⟩
    rw [acts]
    rw [ReplaySteps.stamped_counts, countsV,
      writes_env (env := env) (env' := (env.below (L + 1)).solo) ctl' rfl rfl rfl] at wroteV
    rw [ReplaySteps.stamped_counts, countsM,
      writes_env (env := env) (env' := env.below L) ctl' rfl rfl rfl] at wroteM
    refine row_beside (y := y) (v := v) (f := f) (evs := evs') h layer redirectY reachV plain invV.record beside
      (ReplaySteps.stamped_store _ _ _ _ _) (wroteV.keep rfl rfl rfl) wroteM fun ev here a kind => ?_
    unfold stepEvents at here
    rw [tw.trace, h.twin.trace] at here
    obtain ⟨i, le, found⟩ := ReplayKeep.index_of_drop here
    exact held_at h listed (event_places h stepA access le found kind).1 (reads ev here a kind)
  · rw [frees_none n empty] at freed
    exact freed.elim
  · refine ⟨?_, fun current prior => by
      obtain ⟨inside, apart⟩ := SerialMemberCalls.window_frames h run.first
      have goes_ := SerialMemberCalls.continued_windows c m.store below
        (later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames)
        prior framesX inside apart goV
      rw [← List.append_assoc] at goes_
      exact ⟨goes_.1, goes_.2⟩⟩
    show ({ y with
        windows := nextM.windows
        steps := 0
        frames := { f with point := pt' } ::
          (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames)
        pending := y.pending ++ rel'.map fun q => Pending.release (y.reached q.1) q.2 } : Strand P) =
      { y with
        windows := nextM.windows
        steps := 0
        frames := { f with point := pt' } ::
          (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames)
        pending := (x.pending ++ rel.map fun q => Pending.release (x.reached q.1) q.2).map
          (Pending.onStack o.site x.id) }
    rw [owed]
  · refine Eq.trans (FrameStep.strand?_setStrand_other uM ?_) ?_
    · exact fun eq => ne (eq.trans idY)
    exact StrandOrigins.strand?_same (doesM.strands.trans ((run_strands _ _ _).trans
      (ReplaySteps.stamped_strands _ _ _ _ _))) s

end running

end Kernel.SerialRowMember
