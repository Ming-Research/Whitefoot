import Whitefoot.ConcurrencyProof.SerialMemberClose
import Whitefoot.ConcurrencyProof.SerialMemberShared
import Whitefoot.ConcurrencyProof.SerialRowStore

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

namespace Kernel.SerialRowMember

open SerialSites SerialMember SerialMemberStart SerialMemberTwin SerialMemberStep SerialMemberShared
open SerialMemberClose SerialRowShared SerialRowStore
open SerialEffects (ofRow)
open ReplaySteps (rowMachine)

/-! ## Rows and the machines before their controls -/

section rows
variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId} {t : Strand P}
  {f : Frame P} {fs : List (Frame P)} {e : List Effect}

/-- The row and the control of a step of a strand that owes nothing. -/
theorem row_raw (raw : stepStrand c env m s = .next n e) (look : m.strand? s = some t) (empty : t.pending = [])
    (mode : t.mode = .run) (frames : t.frames = f :: fs) :
    ∃ store evs ctl, execRow t.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl ∧
      applyControl env (rowMachine m t.id store evs) { t with steps := t.steps + 1 } f fs ctl
        (RowEvent.accesses evs) (ofRow evs) = .next n e := by
  obtain ⟨hend, ⟨t₀, look₀, active⟩, room⟩ := stepStrand_next_shape raw
  have same : t₀ = t := Option.some.inj (look₀.symm.trans look)
  rw [same] at active
  rw [stepStrand_row hend look active room empty mode] at raw
  unfold rowStep at raw
  split at raw
  · cases raw
  · rename_i f' fs' frames'
    have heads : f' :: fs' = f :: fs := frames'.symm.trans frames
    obtain ⟨hf, hfs⟩ := List.cons.inj heads
    subst hf hfs
    split at raw
    · cases raw
    · rename_i store evs ctl row
      exact ⟨store, evs, ctl, row, raw⟩

omit [Code C P] in
/-- A row changes the objects' claims, the store and the trace alone. -/
theorem row_rest (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    (rowMachine m s store evs).record = m.record ∧ (rowMachine m s store evs).walks = m.walks ∧
      (rowMachine m s store evs).origins = m.origins ∧
      (Kernel.history (rowMachine m s store evs).trace).map Event.proj =
        (Kernel.history m.trace).map Event.proj := by
  obtain ⟨_, eq⟩ := FrameReads.noteClaims_objects (RowEvent.accesses evs)
    (({ m with store } : Machine P).emit s (evs.map RowEvent.toEvKind))
  have same := (same_store m store).trans (same_emit _ s (quiet_row evs))
  unfold rowMachine
  rw [eq]
  exact ⟨same.record, same.walks, same.origins, same.history⟩

omit [Code C P] in
theorem row_handles (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) (i : ObjId) :
    ((rowMachine m s store evs).obj? i).map Obj.handles = (m.obj? i).map Obj.handles := by
  rw [row_obj, Option.map_map]
  rfl

omit [Code C P] in
theorem row_look (look : m.strand? s = some t) (y : StrandId) (store : Store) (evs : List RowEvent) :
    (rowMachine m y store evs).strand? s = some t :=
  (StrandOrigins.strand?_same (ReplaySteps.rowMachine_strands m y store evs) s).trans look

omit [Code C P] in
theorem row_origin (look : m.strand? t.id = some t) (frames : t.frames = f :: fs) (store : Store)
    (evs : List RowEvent) : (rowMachine m t.id store evs).originOf t.id = f.origin := by
  rw [ChildWrites.found_origin (row_look look t.id store evs)]
  unfold Strand.origin
  rw [frames]

omit [Code C P] in
/-- The new events of a row hold its accesses. -/
theorem row_trace (record : m.record = true) (s : StrandId) (store : Store) (evs : List RowEvent) :
    ∃ es, (rowMachine m s store evs).trace.toList = m.trace.toList ++ es ∧
      ∀ a, (∃ ev ∈ es, ev.kind = .access a) ↔ a ∈ RowEvent.accesses evs := by
  obtain ⟨tr, mem⟩ := emitted_access (m := { m with store }) s (xs := RowEvent.accesses evs) record
    fun a => (ReplayKeep.log_row evs a).symm
  refine ⟨_, ?_, mem⟩
  unfold rowMachine
  rw [FrameSample.claims_trace]
  exact tr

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
    (goes : ∀ fn args s, ctl ≠ .endExecution fn args s) (look : m.strand? st.id = some old)
    (h : applyControl env m st f fs ctl accs eff = .next n e) (now : n.strand? st.id = some t)
    (mode : t.mode = .run) : ctl.waits = false := by
  cases ctl
  case close a b k => exact absurd rfl (keeps a b k)
  case endExecution fn args s => exact absurd rfl (goes fn args s)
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
    exact List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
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
    (same : Same (d.run (rowMachine m y store evs) o) u) (look : m.strand? s = some old) (id : t.id = s) :
    (u.setStrand t).strand? s = some t :=
  FrameStep.strand?_setStrand_self u id
    ((StrandOrigins.strand?_same (same.strands.trans (run_strands _ _ _)) s).trans (row_look look y store evs))

theorem frees_none (n : Machine P) (empty : x.pending = []) : n.Frees x = fun _ => False := by
  funext r
  refine propext ⟨?_, False.elim⟩
  rintro ⟨_, _, _, _, pend, _⟩
  rw [empty] at pend
  cases pend

/-- Going on and owing releases, a strand holds the activations it held. -/
theorem held_same (frames : x.frames = f :: fs) (empty : x.pending = []) (j : Nat) (k : P) (g : Place → Place)
    (rel : List (Place × (Owned → List ObjId))) :
    ({ x with
      steps := j
      frames := { f with point := k } :: fs
      pending := x.pending ++ rel.map fun q => Pending.release (g q.1) q.2 } : Strand P).activations =
      x.activations := by
  have none : ∀ rel : List (Place × (Owned → List ObjId)),
      StrandOrigins.dropsOf (rel.map fun q => Pending.release (g q.1) q.2) = [] := by
    intro rel
    induction rel with
    | nil => rfl
    | cons _ _ ih => exact ih
  rw [activations_held, activations_held]
  show Frame.act { f with point := k } :: fs.map Frame.act ++
    StrandOrigins.dropsOf (x.pending ++ rel.map fun q => Pending.release (g q.1) q.2) =
      x.frames.map Frame.act ++ StrandOrigins.dropsOf x.pending
  rw [empty, List.nil_append, none, frames]
  rfl

end controls

/-! ## The running member's -/

section running
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop} {L : Nat}
  {m n n' : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y st v : Strand P}
  {later : List (Strand P)} {k : MemberKey} {f : Frame P} {fs : List (Frame P)}

/-- After a control that goes on, the starter's store is beside the run
`varied`, whose step made the writes of the row and of the control. -/
theorem row_beside (h : Runner c env J T L n os o x st k)
    (layer : x.redirect = (((List.range o.site.cells.length).zip o.site.cells).map fun (i, cl) =>
      (cl.cell, copyPlace (x.id, 0) i)) ++ o.site.starter.reach.redirect)
    (redirect : y.reach.redirect = o.site.starter.reach.redirect) (reach : v.reach = x.reach)
    {alone below : Store} {evs : List RowEvent} {ctl : Control P} (plain : ctl.outsideCopies = true)
    (record : o.varied.record = true)
    (beside : o.site.Beside x.id m.store (· ∈ x.activations) (RowEvent.accesses evs) (fun _ => False) below alone)
    {mb v₁ m₁ : Machine P} (starts : mb.store = below) {d : Counts}
    (run : Wrote (rowMachine o.varied v.id alone evs) v₁ (writes env v.reached f.origin d ctl))
    (step : Wrote mb m₁ (writes env y.reached f.origin d ctl))
    (sites : ∀ ev ∈ stepEvents o.varied v₁, ∀ a, ev.kind = .access a →
      ReplayKeep.OnSite o.site x.id a.place) :
    ∃ log, (∀ a, a ∈ log ↔ ∃ ev ∈ stepEvents o.varied v₁, ev.kind = .access a) ∧
      o.site.Beside x.id m.store (· ∈ x.activations) log (fun _ => False) m₁.store v₁.store := by
  have named : ∀ p ∈ ctl.places, p.outsideCopies = true := fun p mem =>
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp plain).1 p (List.mem_append_left _ mem)
  obtain ⟨es, tr, mem⟩ := row_trace record v.id alone evs
  obtain ⟨es', tr', mem'⟩ := run.events
  rw [tr, List.append_assoc] at tr'
  have events : stepEvents o.varied v₁ = es ++ es' := StepCounts.stepEvents_append tr'
  have all : ∀ a, a ∈ RowEvent.accesses evs ++ (writes env v.reached f.origin d ctl).map wrote ↔
      ∃ ev ∈ stepEvents o.varied v₁, ev.kind = .access a := by
    intro a
    rw [events, List.mem_append, ← mem, ← mem']
    constructor
    · rintro (⟨ev, here, kind⟩ | ⟨ev, here, kind⟩)
      · exact ⟨ev, List.mem_append_left _ here, kind⟩
      · exact ⟨ev, List.mem_append_right _ here, kind⟩
    · rintro ⟨ev, here, kind⟩
      rcases List.mem_append.mp here with first | second
      · exact .inl ⟨ev, first, kind⟩
      · exact .inr ⟨ev, second, kind⟩
  have on : ∀ a ∈ RowEvent.accesses evs ++ (writes env v.reached f.origin d ctl).map wrote,
      ReplayKeep.OnSite o.site x.id a.place := by
    intro a ha
    obtain ⟨ev, here, kind⟩ := (all a).mp ha
    exact sites ev here a kind
  have lands : ∀ w ∈ writes env v.reached f.origin d ctl, SerialBeside.Lands o.site x.id w.1 := by
    intro w hw
    refine ⟨on (wrote w) (List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)), fun copy => ?_⟩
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
  rw [ReplaySteps.rowMachine_store] at putsV
  have putsM := step.puts
  rw [starts, stack] at putsM
  exact ⟨_, all, beside_puts (near h) beside (fun a ha => on a (List.mem_append_left _ ha)) lands putsV putsM⟩

/-- A row of the running member is its starter's below. -/
theorem member_row (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    (frames : x.frames ≠ []) (early : ¬ AfterIncomplete n (n.originOf x.id)) (empty : x.pending = [])
    (kind : serialKind c n (.strand x.id) = .rows) (step : stepBy c (env.below (L + 1)) n x.id = some n') :
    ¬ AfterIncomplete m (m.originOf (StepSource.under L n (.strand x.id)).concerns) ∧
      ∃ m', stepAt c (env.below L) m (StepSource.under L n (.strand x.id)) = some m' ∧
        LevelRelated c env T L m' n' := by
  obtain ⟨n₁, e, raw⟩ := stepBy_next step
  obtain rfl := ReplaySteps.commitOf step raw
  obtain ⟨m₁, low⟩ := SerialMemberEffect.of_row faithful run empty raw
  obtain ⟨st, k, h⟩ := runner faithful run
  have b := running_between faithful run
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  obtain ⟨⟨_, _, _, _, layer⟩, framesY, ⟨modeY, pendingY, liveY⟩, ⟨_, _, redirectY⟩, _⟩ :=
    memberStands C P Q c env J T L m n os o x later y faithful run
  obtain ⟨t, lookA, control, _⟩ := h.position.control
  obtain ⟨framesT, _, _, _, _, modeX, modeT, _, _, memberT, _⟩ := id control
  obtain ⟨f, fs, framesX⟩ := List.exists_cons_of_ne_nil frames
  obtain ⟨above, evs, ctl, row, up⟩ := row_raw raw h.look empty modeX framesX
  have kindC : ctl.serialKind = .rows := by
    simp only [serialKind, h.look, empty, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at kind
    rw [modeX, framesX] at kind
    dsimp only at kind
    rw [row] at kind
    exact kind
  obtain ⟨v, alone, evs', ctl', lookV, emptyV, framesV, reachV, rowV, checked, kind', same, ⟨quiet, stays⟩, _,
    twins⟩ := row_known h b run.listed run.first layer empty framesX row
  obtain ⟨v₂, _, below, _, _, ⟨lookV₂, _⟩, rowV₂, _, rowM, _, beside, sites, _⟩ :=
    row_lowers faithful run empty modeX framesX row (more := fun _ => False) fun _ no => no.elim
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
  obtain ⟨_, _, _, rowB, down⟩ := row_raw low run.starter (by rw [pendingY, empty]; rfl) (modeY.trans modeX) framesM
  rw [rowM] at rowB
  injection rowB with eqS eqE eqC
  subst eqS eqE eqC
  -- The step of the two runs alone.
  obtain ⟨store, u₁, w₁, uc, wc, e₁, e₂, stepA, stepV, ctlA, eqU, ctlV, eqW, tw⟩ := twins
  subst eqU eqW
  obtain ⟨_, _, _, access, invV, _⟩ := twin_step h run.first stepA
  have solo := ReplaySides.soloFacts mf h.position.birth h.stage.live h.position.alone
  have recordM := (like_running faithful run).recordL
  have recordN := (like_running faithful run).recordR
  have under : x.id <+: f.origin :=
    ((PendingStep.soloRecord h.position.birth h.position.alone lookA).origins f
      (by rw [framesVX]; exact List.mem_cons_self)).1
  obtain ⟨pt, rel, goC⟩ := goes_on kindC quiet stays
  obtain ⟨uA, eqA, doesA, knownA⟩ := control_does (st := { v with steps := v.steps + 1 }) goC
    ((row_rest _ _ _ _).1.trans solo.frame.record)
    (row_origin ((congrArg o.actual.strand? idX).trans lookA) framesVX _ _) ctlA
  subst eqA
  have nowA := set_look (t := { v with
      steps := v.steps + 1
      frames := { f with point := pt } :: fs
      pending := v.pending ++ rel.map fun q => Pending.release (v.reached q.1) q.2 }) doesA lookA idX
  have nowV := tw.strand.trans nowA
  have quiet' : ctl'.waits = false :=
    waits_not (st := { v with steps := v.steps + 1 }) memberT (kind'.trans kindC) keeps goes
      (row_look ((congrArg o.varied.strand? idX).trans lookV) _ _ _) ctlV
      ((congrArg wc.strand? idX).trans nowV) modeT
  obtain ⟨pt', rel', goV⟩ := goes_on (kind'.trans kindC) quiet' stays'
  obtain ⟨uV, eqV, doesV, knownV⟩ := control_does (st := { v with steps := v.steps + 1 }) goV
    ((row_rest _ _ _ _).1.trans invV.record)
    (row_origin ((congrArg o.varied.strand? idX).trans lookV) framesVX _ _) ctlV
  have wroteV := control_wrote goV ((row_rest _ _ _ _).1.trans invV.record) ctlV
  subst eqV
  have nowV' := set_look (t := { v with
      steps := v.steps + 1
      frames := { f with point := pt' } :: fs
      pending := v.pending ++ rel'.map fun q => Pending.release (v.reached q.1) q.2 }) doesV lookV idX
  have records := Option.some.inj (nowV'.symm.trans nowV)
  have points : pt' = pt := congrArg Frame.point (List.cons.inj (congrArg Strand.frames records)).1
  have releases : (rel'.map fun q => Pending.release (v.reached q.1) q.2) =
      rel.map fun q => Pending.release (v.reached q.1) q.2 :=
    List.append_cancel_left (congrArg Strand.pending records)
  subst points
  -- The controls of the two levels.
  obtain ⟨uN, eqN, doesN, _⟩ := control_does (st := { x with steps := x.steps + 1 }) goC
    ((row_rest _ _ _ _).1.trans recordN) (row_origin h.look framesX _ _) up
  have lookY : m.strand? y.id = some y := by
    rw [idY]
    exact run.starter
  obtain ⟨uM, eqM, doesM, _⟩ := control_does (st := { y with steps := y.steps + 1 }) goV
    ((row_rest _ _ _ _).1.trans recordM) (row_origin lookY framesM _ _) down
  have wroteM := control_wrote goV ((row_rest _ _ _ _).1.trans recordM) down
  subst eqN eqM
  -- They do one deed.
  have countsV : o.varied.counts f.origin = o.actual.counts f.origin := by
    unfold Machine.counts
    rw [h.twin.origins]
  have countsN : n.counts f.origin = o.actual.counts f.origin := h.position.counts _ under
  have countsM : m.counts f.origin = o.actual.counts f.origin :=
    ((like_running faithful run).counts _).trans countsN
  rw [ReplaySteps.rowMachine_counts, deed_env (env := env) (env' := (env.below (L + 1)).solo) ctl rfl rfl]
    at doesA knownA
  rw [ReplaySteps.rowMachine_counts, countsV,
    deed_env (env := env) (env' := (env.below (L + 1)).solo) ctl' rfl rfl] at doesV knownV
  rw [ReplaySteps.rowMachine_counts, countsN, deed_env (env := env) (env' := env.below (L + 1)) ctl rfl rfl]
    at doesN
  rw [ReplaySteps.rowMachine_counts, countsM, deed_env (env := env) (env' := env.below L) ctl' rfl rfl]
    at doesM
  have one := deed_same (o := f.origin)
    ((row_rest _ _ _ _).2.2.1.trans (h.twin.origins.trans (row_rest _ _ _ _).2.2.1.symm))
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
  have both := like_same (like_run (row_shared h run.listed (like_running faithful run) sites claims y.id x.id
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
  have acts := held_same framesX empty (x.steps + 1) pt' x.reached rel
  refine member_lowers (x' := { x with
      steps := x.steps + 1
      frames := { f with point := pt' } :: fs
      pending := x.pending ++ rel.map fun q => Pending.release (x.reached q.1) q.2 })
    (y' := { y with
      steps := y.steps + 1
      frames := { f with point := pt' } ::
        (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames)
      pending := y.pending ++ rel'.map fun q => Pending.release (y.reached q.1) q.2 })
    faithful run early step raw low (like_shared both _ _ e) both.members (set_look doesN h.look rfl) h.live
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
    rw [ReplaySteps.rowMachine_counts, countsV,
      writes_env (env := env) (env' := (env.below (L + 1)).solo) ctl' rfl rfl rfl] at wroteV
    rw [ReplaySteps.rowMachine_counts, countsM,
      writes_env (env := env) (env' := env.below L) ctl' rfl rfl rfl] at wroteM
    refine row_beside (y := y) (v := v) (f := f) (evs := evs') h layer redirectY reachV plain invV.record beside
      (ReplaySteps.rowMachine_store _ _ _ _) (wroteV.keep rfl rfl rfl) wroteM fun ev here a kind => ?_
    unfold stepEvents at here
    rw [tw.trace, h.twin.trace] at here
    obtain ⟨i, le, found⟩ := ReplayKeep.index_of_drop here
    exact (event_places h stepA access le found kind).1
  · rw [frees_none n empty] at freed
    exact freed.elim
  · show ({ y with
        steps := 0
        frames := { f with point := pt' } ::
          (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames)
        pending := y.pending ++ rel'.map fun q => Pending.release (y.reached q.1) q.2 } : Strand P) =
      { y with
        steps := 0
        frames := { f with point := pt' } ::
          (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames)
        pending := (x.pending ++ rel.map fun q => Pending.release (x.reached q.1) q.2).map
          (Pending.onStack o.site x.id) }
    rw [owed]
  · refine Eq.trans (FrameStep.strand?_setStrand_other uM ?_) ?_
    · exact fun eq => ne (eq.trans idY)
    exact StrandOrigins.strand?_same (doesM.strands.trans ((run_strands _ _ _).trans
      (ReplaySteps.rowMachine_strands _ _ _ _))) s

end running

end Kernel.SerialRowMember
