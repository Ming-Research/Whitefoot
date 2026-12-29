import Whitefoot.DescribeProof.CallerRecords
import Whitefoot.DescribeProof.EntrySteps
import Whitefoot.DescribeProof.Others
import Whitefoot.OwnProofs.BegunFrames

/-!
# The entry store of an activation holds no reference into it (part L8)

An arrival record keeps the store of the first ready row. For a replacement
frame the machine binds the arguments earlier, before it clears the outgoing
activation. Those steps and steps of other strands leave the last binding
events of the new activation unchanged.
-/

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.EntryRecords

open Others

/-- The references the bindings of an activation hold in a store refer to
places outside it, and so do the places they select by. -/
def OutsideRefs (s : Store) (a : ActId) : Prop :=
  ∀ x v ts, s.root? (.binding a x) = some v → v.targets = some ts →
    ts.all (outsideAct a) = true ∧ v.support.places.all (outsideAct a) = true

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- No row of the machines of `prior` ends in a self-tail transfer, as
`EntryRows.never_tails` says of the machines described. -/
def NoTransfer (R : Reader) (src : SourceProgram) (start : EntryStart) (received : start.Formed)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ n later, (n :: later) <:+ prior → ∀ {s st f callers store events entry args rel},
    ¬ RanRow (R.started src start received) n s st f callers store events (.tail entry args rel)

/-! ## The entry store of a record -/

/-- A step keeps the entry store of each record. -/
theorem entry_kept {m m0 : Machine SourcePt} {before : List (Machine SourcePt)} {s : StrandId} {act : ActId}
    {r : ArrivalRecord SourcePt} (ex : Execution (R.started src start received) env (m :: m0 :: before))
    (h : recordOf R src (m0 :: before) s act = some r) :
    ∃ r', recordOf R src (m :: m0 :: before) s act = some r' ∧ r'.entry = r.entry := by
  have nd := strandIds_nodup (newest_reached ex)
  obtain ⟨u, records⟩ := recordsOf_some (R := R) (src := src) m0 before
  unfold recordOf at h ⊢
  rw [records, Option.bind_some] at h
  rw [recordsOf_cons, records, Option.map_some, Option.bind_some]
  by_cases arr : ∃ a ∈ stepArrivals m0 m, (s, act) = (a.strand, a.frame.readAct)
  · obtain ⟨a, ha, e⟩ := arr
    injection e with es ea
    subst es ea
    rw [into_get_self _ u (stepArrivals_strands nd) ha, step_get_self, h]
    exact ⟨_, rfl, rfl⟩
  · rw [into_get_other _ u fun a ha e => arr ⟨a, ha, e⟩]
    exact ⟨r, h, rfl⟩

/-- An activation that had no record and executes a row next has the machine's
store as its entry store. -/
theorem entry_first {m m0 : Machine SourcePt} {before : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    (ex : Execution (R.started src start received) env (m :: m0 :: before)) (h : recordOf R src (m0 :: before) s f.readAct = none)
    (ready : Ready m s f) :
    ∃ r, recordOf R src (m :: m0 :: before) s f.readAct = some r ∧ r.entry = m.store := by
  have nd := strandIds_nodup (newest_reached ex)
  obtain ⟨r, record⟩ := Option.isSome_iff_exists.mp (ready_recorded (R := R) (src := src) ex ready)
  refine ⟨r, record, ?_⟩
  obtain ⟨u, records⟩ := recordsOf_some (R := R) (src := src) m0 before
  unfold recordOf at h record
  rw [records, Option.bind_some] at h
  rw [recordsOf_cons, records, Option.map_some, Option.bind_some] at record
  by_cases arr : ∃ a ∈ stepArrivals m0 m, (s, f.readAct) = (a.strand, a.frame.readAct)
  · obtain ⟨a, ha, e⟩ := arr
    rw [e] at h record
    rw [into_get_self _ u (stepArrivals_strands nd) ha, step_get_self, h] at record
    exact (congrArg ArrivalRecord.entry (Option.some.inj record)).symm
  · rw [into_get_other _ u fun a ha e => arr ⟨a, ha, e⟩, h] at record
    cases record

/-- At the start each record has the start's store as its entry store. -/
theorem entry_start {m : Machine SourcePt} {s : StrandId} {act : ActId} {r : ArrivalRecord SourcePt}
    (ex : Execution (R.started src start received) env [m]) (h : recordOf R src [m] s act = some r) : r.entry = m.store := by
  have nd := strandIds_nodup (newest_reached ex)
  have at_ : R.recordsOf src [m] = some (arrivalsInto (R.symbolic src).joinOf (R.symbolic src).preds
      (R.symbolic src).opens [] (startArrivals m) m) := recordsAt_one m
  unfold recordOf at h
  rw [at_, Option.bind_some] at h
  by_cases arr : ∃ a ∈ startArrivals m, (s, act) = (a.strand, a.frame.readAct)
  · obtain ⟨a, ha, e⟩ := arr
    rw [e, into_get_self _ [] (startArrivals_strands nd) ha, step_get_self] at h
    exact (congrArg ArrivalRecord.entry (Option.some.inj h)).symm
  · rw [into_get_other _ [] fun a ha e => arr ⟨a, ha, e⟩] at h
    cases h

/-! ## An activation with a record is one the counts numbered -/

theorem numbered_later {C P : Type} [Code C P] {c : C} {act : ActId} :
    ∀ (before : List (Machine P)) (m n : Machine P) (later : List (Machine P)), Execution c env (m :: before) →
      (n :: later) <:+ (m :: before) → FrameStep.Allocated n act → FrameStep.Allocated m act
  | [], m, n, later, _, sub, h => by
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with en _
      rw [← en]
      exact h
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | m0 :: before, m, n, later, ex, sub, h => by
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with en _
      rw [← en]
      exact h
    · obtain ⟨⟨_, step⟩, earlier⟩ := execution_tail ex
      have old := numbered_later before m0 n later earlier shorter h
      have grow := (FrameStep.stepAt_rel (FrameStep.inv_reaches (newest_reached earlier) (FrameStep.inv_start c))
        step).grow
      exact ⟨Nat.lt_of_lt_of_le old.1 (grow act.1).1, FrameStep.reservedGrow old.2 fun y => (grow y).2⟩

theorem recorded_numbered {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {before : List (Machine SourcePt)} {s : StrandId}
    {act : ActId} {r : ArrivalRecord SourcePt} (ex : Execution (R.started src start received) env (m :: before))
    (record : recordOf R src (m :: before) s act = some r) : FrameStep.Allocated m act := by
  have record' : (recordsAt (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens
      (m :: before)).bind (·.get (s, act)) = some r := record
  obtain ⟨made, earlier, f, ⟨sub, ready, same, _⟩, _, _⟩ := left_from before m ex s act r record'
  have reach := newest_reached (execution_suffix _ made earlier ex sub)
  have owned := (h.suffix ex sub).landed.arrived
  have read := read_ready (h.suffix ex sub) ready
  obtain ⟨_, st, found, _, _, _, rest, frames⟩ := ready
  have mem : st ∈ made.strands := List.mem_of_find?_eq_some found
  have here : f ∈ st.frames := by
    rw [frames]
    exact List.mem_cons_self
  have reserved := (FrameStep.inv_reaches reach (FrameStep.inv_start (R.started src start received))).frames st mem f here
  rw [StackOrder.frameOrigin owned mem f here] at reserved
  rw [← same, read]
  exact numbered_later before m made earlier ex sub ⟨StackOrder.counted owned mem here, reserved⟩

/-! ## Each activation of a running machine -/

/-- What a reference argument of the entry reaches is outside the entry's activation:
the storage of its caller belongs to an earlier one. -/
theorem admitted_outside {start : EntryStart} {q : Place} (admits : start.admits q.root) :
    outsideAct start.act q = true := by
  unfold outsideAct
  cases root : q.root with
  | binding a y =>
    obtain ⟨rfl, mem⟩ := EntryStart.admits_binding admits root
    rw [EntryStart.act_of_caller mem]
    rfl
  | _ => rfl

private theorem last_elsewhere {a : ActId} (x : String) :
    ∀ (es : List Event) (t : History), (∀ e ∈ es, Elsewhere a e) →
      lastBind (t ++ es.toArray) (.binding a x) = lastBind t (.binding a x)
  | [], t, _ => by simp
  | e :: es, t, apart => by
    rw [ConsumeKeeps.append_cons_toArray,
      last_elsewhere x es (t.push e) (fun v hv => apart v (List.mem_cons_of_mem _ hv))]
    rw [Creation.last_push]
    cases kind : e.kind <;> try rfl
    have other := apart e List.mem_cons_self _ _ _ kind x
    simp [other]

private theorem direct_fresh {C P : Type} [Code C P] {c : C} {m n : Machine P}
    {s : StrandId} {g : Frame P} (row : Began c m n s g) : ¬ FrameStep.Allocated m g.act := by
  cases row
  · exact BegunFrames.call_unnumbered _
  · exact BegunFrames.start_unnumbered _

theorem transfer_fresh {C P : Type} [Code C P] {c : C} {m n : Machine P}
    {s : StrandId} {g : Frame P} {ps : List Pending} (row : Replaced c m n s g ps) :
    ¬ FrameStep.Allocated m g.act := by
  cases row
  exact BegunFrames.call_unnumbered _

theorem clearing_top {C P : Type} [Code C P] {c : C} {g : Frame P} {m : Machine P}
    {prior : List (Machine P)} {y : Strand P} (path : Clearing c env g m prior y) :
    y ∈ m.strands ∧ ∃ below, y.frames = g :: below := by
  induction path with
  | installed _ mem top _ => exact ⟨mem, _, top⟩
  | more _ _ _ mem _ frames ih => exact ⟨mem, by rw [frames]; exact ih.2⟩

/-- A pending step leaves every live frame's entry copies intact. A
release of a binding excludes entry names, a close delivers to a source
name, and a drop retires an activation outside the stack. -/
private theorem pending_copy {C P Ty : Type} [Code C P] [DecidableEq Ty] {A : Realized C P Ty}
    {m n : Machine P} {st : Strand P} {g : Frame P} (reach : A.Reached m) (live : m.ended = none)
    (found : m.strand? st.id = some st) (due : st.pending ≠ []) (mem : g ∈ st.frames)
    (step : stepBy A.code A.env m st.id = some n) (x : String) :
    n.store.root? (.binding g.act (entryName x)) = m.store.root? (.binding g.act (entryName x)) := by
  cases queue : st.pending with
  | nil => exact (due queue).elim
  | cons job rest =>
    have origin := pendingHeadOrigin C P Ty A m st.id st job rest reach live found queue
    cases job with
    | release p walk =>
      obtain ⟨u, _, _, released, rfl⟩ := ConsumeKeeps.release_step_shape step found queue
      refine StoreSame.release_same (u := u) (r := .binding g.act (entryName x)) released (.other ?_)
      intro eq
      rcases origin with ⟨k, o, rfl⟩ | ⟨_, _, _, _, root, names, _⟩ | ⟨_, empty, _⟩ | ⟨_, _, _, _, root, names, _⟩
      · cases k <;> cases eq
      · exact names x (Root.binding.inj (root.symm.trans eq)).2
      · rw [empty] at mem
        cases mem
      · exact names x (Root.binding.inj (root.symm.trans eq)).2
    | endOfLife o receiver =>
      obtain ⟨u, _, ended, rfl⟩ := ConsumeKeeps.endOfLife_step_shape step found queue
      refine StoreSame.endOfLife_same (u := u) (r := .binding g.act (entryName x)) ended ?_
      intro d delivered
      refine ⟨by simp, by simp, by simp, ?_⟩
      rcases origin with none_ | ⟨f, _, _, to, _, _, y, _, _, _, _, _, rfl, _, body, decl, _⟩
      · rw [none_] at delivered
        cases delivered
      obtain rfl := Option.some.inj (delivered.symm.trans to)
      obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := reach.1
      have source := ExitPlaces.sourceNames names (List.mem_of_getElem? body) y (by rw [decl]; rfl)
      intro eq
      have same : entryName x = y := (Root.binding.inj eq).2
      rw [← same, Creation.entry_machine] at source
      cases source
    | drop a =>
      obtain ⟨_, _, _, _, _, after⟩ := OwedRetire.drop_step_shape step found queue
      have store : n.store = m.store.dropActivation a := by
        rw [after]
        show ((m.emit st.id (activationEnd m a)).dropActivation a).store = _
        rw [Machine.dropActivation_store, Machine.emit_store]
      rw [store]
      refine RootKept.dropActivation_same m.store a (r := .binding g.act (entryName x)) ?_
      intro y eq
      rcases origin.1 with empty | replaced
      · rw [empty] at mem
        cases mem
      exact replaced.ne g mem (Root.binding.inj eq).1

/-- Locate the installation in the execution and preserve the binding
index, targets and support of every name through the entire cleanup.
Other strands can extend the history in this interval. -/
theorem clearing_installation {w : Witness R} {permits : HostPermits} {g : Frame SourcePt}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {y : Strand SourcePt}
    (path : Clearing (R.started src start received) env g m prior y)
    (h : LandsAt w permits src env start received m)
    (ex : Execution (R.started src start received) env (m :: prior)) :
    ∃ made earlier installed ps source,
      (installed :: made :: earlier) <:+ (m :: prior) ∧ (made :: earlier) <:+ prior ∧
      stepAt (R.started src start received) env made source = some installed ∧
      Replaced (R.started src start received) made installed y.id g ps ∧
      (m.ended = none → installed.ended = none) ∧ installed.trace.toList <+: m.trace.toList ∧
      (∀ x, lastBind m.trace (.binding g.act x) = lastBind installed.trace (.binding g.act x)) ∧
      ∀ x, m.store.root? (.binding g.act (entryName x)) = installed.store.root? (.binding g.act (entryName x)) := by
  induction path with
  | installed step _ _ row =>
    exact ⟨_, _, _, _, _, List.suffix_refl _, List.suffix_refl _, step, row, id, List.prefix_refl _, (fun _ => rfl), fun _ => rfl⟩
  | @more m n prior st y from_ path due step _ same _ ih =>
    have earlier := (execution_tail ex).2
    have live0 := running_of_stepAt step
    obtain ⟨_, _, _, _, _, sub, before, put, row, live, grows, bindings, copies⟩ :=
      ih (h.earlier ex (List.suffix_refl _)).toLandsAt earlier
    obtain ⟨mem, below, top⟩ := clearing_top path
    have reach := newest_reached earlier
    have found := strand?_of_nodup (strandIds_nodup reach) mem
    obtain ⟨_, owned, run, next⟩ := h.landed.back reach step
    have quiet : ∃ es : List Event, n.trace = m.trace ++ es.toArray ∧ ∀ e ∈ es, Elsewhere g.act e := by
      by_cases own : from_ = .strand st.id
      · subst from_
        obtain ⟨es, trace, silent⟩ := owed_unbinding owned found due step
        exact ⟨es, trace, fun e he => elsewhere_of_unbinding (silent e he)⟩
      · obtain ⟨es, trace, apart⟩ := source_elsewhere owned run next step own found
          (by rw [top]; exact List.cons_ne_nil _ _)
        have id_ := ExitHistory.frame_ids owned live0 mem g (by rw [top]; exact List.mem_cons_self)
        exact ⟨es, trace, fun e he => apart e he g.act id_⟩
    obtain ⟨es, trace, apart⟩ := quiet
    rw [same]
    refine ⟨_, _, _, _, _, sub.trans (List.suffix_cons _ _), before.trans (List.suffix_cons _ _),
      put, row, fun _ => live live0, grows.trans ?_, (fun x => ?_), fun x => ?_⟩
    · rw [trace, Array.toList_append]
      exact List.prefix_append _ _
    · rw [trace, last_elsewhere x es m.trace apart, bindings]
    · refine Eq.trans ?_ (copies x)
      have member : g ∈ st.frames := by rw [top]; exact List.mem_cons_self
      by_cases own : from_ = .strand st.id
      · subst from_
        exact pending_copy owned live0 found due member step x
      have away : from_ ≠ .host st.id := by
        intro host
        subst from_
        obtain ⟨z, _, _, _, _, _, here, _, _, _, mode, _⟩ := HostCalls.produced_strands step
        obtain rfl := Option.some.inj (here.symm.trans found)
        have running := (FrameSteps.ready (ExitHistory.rootTracking _) owned live0 mem).pending due
        rw [running] at mode
        cases mode
      have kept := source_keeps owned run next step own away found (by rw [top]; simp)
      exact kept.root (.binding g.act (entryName x)) (ExitHistory.frame_ids owned live0 mem g member)

/-- The last binding of each reference at first readiness still comes from
the transfer, even when another strand ran during the releases. -/
private theorem clearing_outside {w : Witness R} {permits : HostPermits} {g : Frame SourcePt}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {y : Strand SourcePt}
    (path : Clearing (R.started src start received) env g m prior y)
    (h : LandsAt w permits src env start received m)
    (ex : Execution (R.started src start received) env (m :: prior)) (live : m.ended = none)
    {x : String} {i : Nat} {ts : List Place} {base : RefSupport}
    (last : lastBind m.trace (.binding g.act x) = some (i, ts, base)) :
    ts.all (outsideAct g.act) = true ∧ base.places.all (outsideAct g.act) = true := by
  obtain ⟨_, _, _, _, _, _, before, step, row, alive, _, bindings, _⟩ := clearing_installation path h ex
  rw [bindings] at last
  exact BegunFrames.begun_outside_trace (h.earlier ex before).source.bare step (alive live) (transfer_fresh row) last

/-- Only ready frames need a record. Induct on the records themselves so
a frame still clearing its predecessor need not yet have one. -/
theorem record_outside {w : Witness R} {permits : HostPermits} {s : StrandId} {a : ActId} :
    ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt), LandsAt w permits src env start received m →
      Execution (R.started src start received) env (m :: prior) → ∀ r,
      recordOf R src (m :: prior) s a = some r → OutsideRefs r.entry a
  | [], m, h, ex, r, record => by
    have entry := entry_start ex record
    have begun : m = Machine.start (R.started src start received) := ex
    have record' : (recordsAt (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens
        [m]).bind (·.get (s, a)) = some r := record
    obtain ⟨n, earlier, f, ⟨sub, ready, same, _⟩, _, _⟩ := left_from [] m ex s a r record'
    rcases List.suffix_cons_iff.mp sub with eq | empty
    · cases eq
      rw [← same, read_ready h ready, entry]
      obtain ⟨_, st, found, _, _, _, rest, frames⟩ := ready
      have mem := List.mem_of_find?_eq_some found
      rw [begun] at mem ⊢
      have here : f ∈ st.frames := by rw [frames]; exact List.mem_cons_self
      obtain rfl := List.mem_singleton.mp mem
      obtain rfl := List.mem_singleton.mp here
      intro x v ts get refs
      have outside : ∀ q : Place, q ∈ ts ∨ q ∈ v.support.places → outsideAct start.act q = true := fun q mem =>
        admitted_outside (Machine.start_admits (EntryStart.mem_of_lookup get) refs mem)
      exact ⟨List.all_eq_true.mpr fun q mem => outside q (.inl mem),
        List.all_eq_true.mpr fun q mem => outside q (.inr mem)⟩
    · exact absurd (List.suffix_nil.mp empty) (List.cons_ne_nil _ _)
  | m0 :: before, m, h, ex, r, record => by
    have runs := h.earlier ex (List.suffix_refl _)
    cases prev : recordOf R src (m0 :: before) s a with
    | some old =>
      obtain ⟨r', kept, entry⟩ := entry_kept ex prev
      rw [record] at kept
      cases kept
      rw [entry]
      exact record_outside before m0 runs.toLandsAt (execution_tail ex).2 old prev
    | none =>
      have arrived : ∃ a' ∈ stepArrivals m0 m, (s, a) = (a'.strand, a'.frame.readAct) := by
        apply Classical.byContradiction
        intro absent
        obtain ⟨u, records⟩ := recordsOf_some (R := R) (src := src) m0 before
        unfold recordOf at prev record
        rw [records, Option.bind_some] at prev
        rw [recordsOf_cons, records, Option.map_some, Option.bind_some,
          into_get_other _ u fun v hv e => absent ⟨v, hv, e⟩, prev] at record
        cases record
      obtain ⟨v, hv, eq⟩ := arrived
      injection eq with es ea
      subst es ea
      obtain ⟨live, st, mem, id_, hc, hp, mode, rest, frames⟩ := mem_stepArrivals hv
      have ready : Ready m v.strand v.frame := by
        rw [← id_]
        exact ready_of_mem (strandIds_nodup (newest_reached ex)) mem live hc hp mode frames
      obtain ⟨_, now, entry⟩ := entry_first ex prev ready
      rw [record] at now
      cases now
      have first : R.lastPoint src (m0 :: before) v.strand v.frame = none := by
        change (recordOf R src (m0 :: before) v.strand v.frame.readAct).map (·.last) = none
        rw [prev]
        rfl
      rw [entry, read_ready h ready]
      intro x val ts get refs
      rcases first_origin h ex ready first with direct | ⟨_, _, path⟩
      · obtain ⟨from_, step⟩ := (execution_tail ex).1
        exact BegunFrames.begun_outside runs.source.bare h.landed.arrived step live (direct_fresh direct) get refs
      · obtain ⟨_, _, last, _⟩ := ExitHistory.recordedAt h.landed.arrived _ _ _ get refs
        exact clearing_outside path h ex live last

/-- The reading of a frame that executes a row next has an entry store that
holds no reference of the activation's bindings into itself. -/
theorem reading_outside {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) :
    OutsideRefs (R.reading src m prior s f).entry f.readAct := by
  obtain ⟨r, record⟩ := Option.isSome_iff_exists.mp (ready_recorded (R := R) (src := src) ex ready)
  have outside := record_outside prior m h ex r record
  unfold recordOf at record
  unfold Reader.reading arrivalRead recordKey
  dsimp only
  rw [record]
  exact outside

end DescribeProof.EntryRecords
end Kernel
