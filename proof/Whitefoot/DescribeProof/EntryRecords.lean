module

public import Whitefoot.CallProof.Forwarding
public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.DescribeProof.EntrySteps
public import Whitefoot.DescribeProof.Others
public import Whitefoot.OwnProofs.BegunFrames

/-!
# The entry store of an activation holds no reference into it (part L8)

An arrival record keeps the store of the first ready row. For a replacement
frame the machine binds the arguments earlier, before it clears the outgoing
activation. Those steps and steps of other strands leave the last binding
events of the new activation unchanged.
-/

@[expose] public section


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
  rw [← same, read]
  exact numbered_later before m made earlier ex sub (owned.2.2.1.allocated mem here)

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
    {s : StrandId} {g : Frame P} {ps : List Pending} {held : List ObjId} (row : Replaced c m n s g ps held) :
    ¬ FrameStep.Allocated m g.act := by
  cases row
  exact BegunFrames.call_unnumbered _

theorem clearing_top {C P : Type} [Code C P] {c : C} {g : Frame P} {m : Machine P}
    {prior : List (Machine P)} {y : Strand P} (path : Clearing c env g m prior y) :
    y ∈ m.strands ∧ ∃ below, y.frames = g :: below := by
  induction path with
  | installed _ mem top _ => exact ⟨mem, _, top⟩
  | more _ _ _ mem _ frames ih => exact ⟨mem, by rw [frames]; exact ih.2⟩

/-- The binding jobs left by a transfer belong to the outgoing activation.
Jobs added by closing an object never deliver a result to a binding. -/
def Cleanup (old : ActId) : Pending → Prop
  | .release p _ => ∀ a x, p.root = .binding a x → a = old
  | .endOfLife _ receiver => receiver = none
  | .drop a => a = old

theorem initial_cleanup {w : Witness R} {permits : HostPermits} {m n : Machine SourcePt}
    {s : StrandId} {g : Frame SourcePt} {ps : List Pending} {held : List ObjId}
    (runs : RunsAt w permits src env start received m)
    (replacement : Replaced (R.started src start received) m n s g ps held) :
    g.act.1 = s ∧ ∃ old, g.act ≠ old ∧ ∀ j ∈ ps, Cleanup old j := by
  cases replacement with
  | @tail st f callers store events entry args rel row _ _ =>
    obtain ⟨live, t, found, _, empty, mode, _, _⟩ := row.ready
    obtain rfl := Option.some.inj (found.symm.trans row.found)
    have mem : t ∈ m.strands := List.mem_of_find?_eq_some found
    have run : RunningFrame (R.started src start received) env m s t f :=
      ⟨runs.reaches, live, found, empty, mode, callers, row.frames⟩
    have red := ((reached_strands runs.source.1 runs.reaches).2.2 t mem).redirect
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, each, _⟩ :=
      ExitHistory.exit_names runs.source.bare run
        (show (w.realized src env start received).result m t f = .ok store events (.tail entry args rel) from row.ran)
        (rs := rel) rfl
    let next : Frame SourcePt :=
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests := f.dests, origin := f.origin }
    have replaced := StackOrder.replaces runs.source.bare mem row.frames (g := next) rfl
    have here : f ∈ t.frames := by rw [row.frames]; exact List.mem_cons_self
    have id_ := (StackOrder.frameOrigin runs.source mem f here).trans
      ((ExitHistory.frame_ids runs.source live mem f here).trans (ReplaySteps.foundId found))
    refine ⟨id_, f.act, replaced.ne next List.mem_cons_self, ?_⟩
    intro j hj
    rcases List.mem_append.mp hj with released | dropped
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp released
      obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hp
      obtain ⟨i, lt, eq⟩ := List.mem_iff_getElem.mp hpair
      obtain ⟨x, _, root, _⟩ := each i pair.1 pair.2 (rel.drop (i+1)) (by
        rw [List.drop_eq_getElem_cons lt, eq])
      intro a y same
      change (t.reached pair.1).root = .binding a y at same
      rw [Strand.reached_nil red, root] at same
      exact (Root.binding.inj same).1.symm
    · obtain rfl := List.mem_singleton.mp dropped
      rfl

theorem pending_jobs {C P : Type} [Code C P] {c : C} {m n : Machine P}
    {st y : Strand P} {old : ActId} (found : m.strand? st.id = some st)
    (after : n.strand? st.id = some y) (due : st.pending ≠ [])
    (jobs : ∀ j ∈ st.pending, Cleanup old j) (step : stepBy c env m st.id = some n) :
    ∀ j ∈ y.pending, Cleanup old j := by
  cases queue : st.pending with
  | nil => exact (due queue).elim
  | cons job rest =>
    rw [queue] at jobs
    have head := jobs job List.mem_cons_self
    have tail : ∀ j ∈ rest, Cleanup old j := fun j hj => jobs j (List.mem_cons_of_mem _ hj)
    have pushJobs : ∀ (u : Machine P) (ps : List Pending) (e : List Effect), u.strands = m.strands →
        n = commit (u.setStrand { st with steps := st.steps + 1, pending := ps ++ rest }) e →
        (∀ j ∈ ps, Cleanup old j) → ∀ j ∈ y.pending, Cleanup old j := by
      intro u ps e same done extra
      rw [done, ReplaySteps.commit_strand] at after
      have lookup : u.strand? st.id = some st := by unfold Machine.strand?; rw [same]; exact found
      obtain rfl := Option.some.inj (after.symm.trans (FrameStep.strand?_setStrand_self u
        (st := { st with steps := st.steps + 1, pending := ps ++ rest }) rfl lookup))
      exact fun j hj => (List.mem_append.mp hj).elim (extra j) (tail j)
    cases job with
    | release p walk =>
      obtain ⟨u, ps, e, released, done⟩ := ConsumeKeeps.release_step_shape step found queue
      obtain ⟨_, same, ends⟩ := JoinWrites.releaseLog (W := fun _ => True) released trivial
      refine pushJobs u ps e same done ?_
      intro j hj
      obtain ⟨_, rfl⟩ := ends j hj
      rfl
    | endOfLife o receiver =>
      obtain rfl : receiver = none := head
      obtain ⟨u, ps, ended, done⟩ := ConsumeKeeps.endOfLife_step_shape step found queue
      obtain ⟨_, same, ob, _, _, rfl⟩ := JoinWrites.lifeLog (W := fun _ => True) ended
      refine pushJobs u _ [] same done ?_
      intro j hj
      obtain rfl := List.mem_singleton.mp hj
      intro a x eq
      change ob.kind.root o = .binding a x at eq
      cases k : ob.kind <;> rw [k] at eq <;> cases eq
    | drop a =>
      have sameAct : a = old := head
      subst a
      obtain ⟨z, _, id_, _, ⟨pending, _⟩, done⟩ := OwedRetire.drop_step_shape step found queue
      rw [done, ReplaySteps.commit_strand] at after
      have lookup : ((m.emit st.id (activationEnd m old)).dropActivation old).strand? st.id = some st := by
        unfold Machine.strand?
        rw [Machine.dropActivation_strands, Machine.emit_strands]
        exact found
      have eq := Option.some.inj (after.symm.trans (FrameStep.strand?_setStrand_self _ (st := z) id_ lookup))
      rw [eq, pending]
      exact tail

open StrandLocal

/-- The outgoing frame is the only activation whose bindings cleanup
can remove. A held object's state cannot be queued for release. -/
def Survives (s : StrandId) (held : List ObjId) (old : ActId) (r : Root) : Prop :=
  Readable s held r ∧ ∀ x, r ≠ .binding old x

structure Preserved {P : Type} (Z : Root → Prop) (m n : Machine P) : Prop where
  roots : ∀ r, Z r → n.store.root? r = m.store.root? r
  events : ∃ es : List Event, n.trace = m.trace ++ es.toArray ∧ ∀ e ∈ es, EvApart Z e

theorem Preserved.refl {P : Type} (Z : Root → Prop) (m : Machine P) : Preserved Z m m :=
  ⟨fun _ _ => rfl, [], by simp, by simp⟩

theorem Preserved.trans {P : Type} {Z : Root → Prop} {m n u : Machine P}
    (h : Preserved Z m n) (k : Preserved Z n u) : Preserved Z m u := by
  obtain ⟨xs, first, one⟩ := h.events
  obtain ⟨ys, second, two⟩ := k.events
  exact ⟨fun r hr => (k.roots r hr).trans (h.roots r hr), xs ++ ys,
    by simp [second, first, Array.append_assoc],
    fun e he => (List.mem_append.mp he).elim (one e) (two e)⟩

theorem Preserved.valid {P : Type} {Z : Root → Prop} {m n : Machine P}
    (h : Preserved Z m n) {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (binding : lastBind m.trace r = some (i, ts, base)) (valid : refValid m.trace r = true)
    (holder : Z r) (targets : ∀ p ∈ ts, Z p.root) (support : ∀ p ∈ base.places, Z p.root) :
    refValid n.trace r = true := by
  obtain ⟨es, trace, apart⟩ := h.events
  rw [trace]
  exact (valid_extend targets support holder es binding valid apart).2

theorem pending_preserved {C P Ty : Type} [Code C P] [DecidableEq Ty] {A : Realized C P Ty}
    {m n : Machine P} {st y : Strand P} {old : ActId} (reach : A.Reached m) (live : m.ended = none)
    (found : m.strand? st.id = some st) (after : n.strand? st.id = some y) (due : st.pending ≠ [])
    (jobs : ∀ j ∈ st.pending, Cleanup old j) (step : stepBy A.code A.env m st.id = some n) :
    y.holding = st.holding ∧ Preserved (Survives st.id st.holding old) m n := by
  have record := ExitHistory.recording reach
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  cases queue : st.pending with
  | nil => exact (due queue).elim
  | cons job rest =>
    have head := jobs job (by rw [queue]; exact List.mem_cons_self)
    constructor
    · obtain ⟨u, e, raw, done⟩ := ReplaySteps.pendingNext step found queue
      rw [done, ReplaySteps.commit_strand] at after
      rcases ReplaySteps.pending_strands raw with ⟨_, _, _, strands⟩ | ⟨_, _, strands⟩
      all_goals
        have eq := Option.some.inj (after.symm.trans (ReplaySteps.found found (by exact rfl) strands))
        rw [eq]
    cases job with
    | release p walk =>
      change ∀ a x, p.root = .binding a x → a = old at head
      have apart : ¬ Survives st.id st.holding old p.root := by
        intro protectedRoot
        have binding : ∀ a x, p.root = .binding a x → False := by
          intro a x eq
          have same : a = old := head a x eq
          exact protectedRoot.2 x (by rw [eq, same])
        have origin := pendingHeadOrigin C P Ty A m st.id st (.release p walk) rest reach live found queue
        rcases origin with ⟨k, o, rfl⟩ | ⟨_, _, _, _, root, _⟩ | ⟨a, _, _, rfl, _⟩ | ⟨_, _, _, _, root, _⟩
        · cases k with
          | frozen | word => exact protectedRoot.1
          | shared =>
            obtain ⟨_, here, dead⟩ := ExitHistory.pendingObjectsEnded reach st mem
              ⟨ObjKind.root .shared o, []⟩ walk .shared o (by rw [queue]; exact List.mem_cons_self) rfl
            obtain ⟨_, there, alive⟩ := reach.statementsLive st mem o (.inl protectedRoot.1)
            obtain rfl := Option.some.inj (here.symm.trans there)
            rw [dead] at alive
            cases alive
        · exact binding _ _ root
        · exact binding a "%spawn-result" rfl
        · exact binding _ _ root
      obtain ⟨u, _, _, released, done⟩ := ConsumeKeeps.release_step_shape step found queue
      obtain ⟨_, _, ext, _⟩ := ConsumeKeeps.release_shape released
      obtain ⟨es, trace, safe⟩ := ext.trace record
      refine ⟨?_, es, by rw [done]; exact trace, fun e he => OwedRetire.evApart_of_harmless (safe e he) apart⟩
      intro r hr
      rw [done]
      exact StoreSame.release_same (u := u) (r := r) released (.other fun eq => apart (eq ▸ hr))
    | endOfLife o receiver =>
      obtain rfl : receiver = none := head
      obtain ⟨u, _, ended, done⟩ := ConsumeKeeps.endOfLife_step_shape step found queue
      obtain ⟨es, trace, inert⟩ := (ConsumeKeeps.endOfLife_shape ended).1.trace record
      refine ⟨?_, es, by rw [done]; exact trace, fun e he =>
        OwedRetire.evApart_of_harmless (d := .frozen o) (.inl (inert e he)) (fun h => h.1)⟩
      intro r _
      rw [done]
      exact StoreSame.endOfLife_same (u := u) (r := r) ended (by simp)
    | drop a =>
      have same : a = old := head
      subst a
      obtain ⟨_, _, _, _, _, done⟩ := OwedRetire.drop_step_shape step found queue
      obtain ⟨es, trace, ends⟩ := OtherSteps.emit_appends m st.id (activationEnd m old)
      refine ⟨?_, es, by rw [done]; exact trace, ?_⟩
      · intro r hr
        rw [done]
        show ((m.emit st.id (activationEnd m old)).dropActivation old).store.root? r = _
        rw [Machine.dropActivation_store, Machine.emit_store]
        exact RootKept.dropActivation_same m.store old (r := r) hr.2
      intro e he
      obtain ⟨roots, kind, named⟩ := OwedRetire.activationEnd_own (ends e he)
      refine ExitOthers.evApart_scopeEnd kind fun z hz protectedRoot => ?_
      obtain ⟨x, eq⟩ := named z hz
      exact protectedRoot.2 x eq

/-- Locate the installation in the execution and preserve the binding
index, targets and support of every name through the entire cleanup.
Other strands can extend the history in this interval. -/
theorem clearing_installation {w : Witness R} {permits : HostPermits} {g : Frame SourcePt}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {y : Strand SourcePt}
    (path : Clearing (R.started src start received) env g m prior y)
    (h : LandsAt w permits src env start received m)
    (ex : Execution (R.started src start received) env (m :: prior)) :
    ∃ made earlier installed ps source held,
      (installed :: made :: earlier) <:+ (m :: prior) ∧ (made :: earlier) <:+ prior ∧
      stepAt (R.started src start received) env made source = some installed ∧
      Replaced (R.started src start received) made installed y.id g ps held ∧
      (m.ended = none → installed.ended = none) ∧ installed.trace.toList <+: m.trace.toList ∧
      (∀ x, lastBind m.trace (.binding g.act x) = lastBind installed.trace (.binding g.act x)) ∧
      g.act.1 = y.id ∧ ∃ old, g.act ≠ old ∧ (∀ j ∈ ps, Cleanup old j) ∧
      (∃ z ∈ installed.strands, z.pending = ps ∧ ∃ rest, z.frames = g :: rest) ∧
      held = y.holding ∧ (∀ j ∈ y.pending, Cleanup old j) ∧
        (∀ a : ActId, a.1 = y.id → a ≠ old → ∀ x,
          m.store.root? (.binding a x) = installed.store.root? (.binding a x)) ∧
        (m.ended = none → Preserved (Survives y.id y.holding old) installed m) := by
  induction path with
  | installed step mem top row =>
    obtain ⟨actor, old, ne, jobs⟩ := initial_cleanup (h.earlier ex (List.suffix_refl _)) row
    exact ⟨_, _, _, _, _, _, List.suffix_refl _, List.suffix_refl _, step, row, id, List.prefix_refl _,
      (fun _ => rfl), actor, old, ne, jobs, ⟨_, mem, rfl, _, top⟩, rfl, jobs, (fun _ _ _ _ => rfl), fun _ => .refl _ _⟩
  | @more m n prior st y from_ path due step present same _ ih =>
    have earlier := (execution_tail ex).2
    have live0 := running_of_stepAt step
    obtain ⟨_, _, _, _, _, _, sub, before, put, row, live, grows, bindings, actor, old, ne, initial, witness, heldSame, jobs, copies, preserved⟩ :=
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
    have after := strand?_of_nodup (strandIds_nodup (newest_reached ex)) present
    rw [same] at after ⊢
    refine ⟨_, _, _, _, _, _, sub.trans (List.suffix_cons _ _), before.trans (List.suffix_cons _ _),
      put, row, fun _ => live live0, grows.trans ?_, (fun x => ?_), actor, old, ne, initial, witness, ?_⟩
    · rw [trace, Array.toList_append]
      exact List.prefix_append _ _
    · rw [trace, last_elsewhere x es m.trace apart, bindings]
    · by_cases own : from_ = .strand st.id
      · subst from_
        have queue := pending_jobs found after due jobs
          (show stepBy (R.started src start received) env m st.id = some n from step)
        obtain ⟨holding, kept⟩ := pending_preserved owned live0 found after due jobs step
        refine ⟨heldSame.trans holding.symm, queue, fun a id_ outside x => ?_, fun _ => ?_⟩
        · exact (kept.roots (.binding a x) ⟨id_, fun _ eq => outside (Root.binding.inj eq).1⟩).trans
            (copies a id_ outside x)
        · rw [holding]
          exact (preserved live0).trans kept
      have running := (FrameSteps.ready (ExitHistory.rootTracking _) owned live0 mem).pending due
      have unchanged := Option.some.inj (after.symm.trans (CallProof.other_step reach step found running own))
      have away : from_ ≠ .host st.id := by
        intro host
        subst from_
        obtain ⟨z, _, _, _, _, _, here, _, _, _, mode, _⟩ := HostCalls.produced_strands step
        obtain rfl := Option.some.inj (here.symm.trans found)
        rw [running] at mode
        cases mode
      have kept := source_keeps owned run next step own away found (by rw [top]; simp)
      refine ⟨by rw [unchanged]; exact heldSame, by rw [unchanged]; exact jobs, (fun a id_ outside x =>
        (kept.root (.binding a x) id_).trans (copies a id_ outside x)), fun live1 => ?_⟩
      rw [unchanged]
      apply (preserved live0).trans
      obtain ⟨new, grows, safe⟩ := source_apart owned run next step live1 own away found (by rw [top]; simp)
      refine ⟨fun r hr => kept.root r hr.1, new, grows, fun e he => ?_⟩
      obtain ⟨binds, writes, ends, finishes⟩ := safe e he
      exact ⟨fun r ts b kind hr => binds r ts b kind hr.1,
        fun access kind edit hr => writes access kind edit hr.1,
        fun rs kind r hr keptRoot => ends rs kind r hr keptRoot.1,
        fun o kind hr => finishes o kind hr.1⟩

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
  obtain ⟨_, _, _, _, _, _, _, before, step, row, alive, _, bindings, _⟩ := clearing_installation path h ex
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
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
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

/-- An earlier arrival suffices, even if the frame now waits. -/
theorem entry_kept_since {s : StrandId} {a : ActId} {n₁ : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {E : Store} (first : ∃ r, (R.recordsOf src (n₁ :: earlier)).bind (·.get (s, a)) = some r ∧ r.entry = E) :
    ∀ (later : List (Machine SourcePt)) (n : Machine SourcePt),
      Execution (R.started src start received) env (n :: later) → (n₁ :: earlier) <:+ (n :: later) →
      ∃ r, (R.recordsOf src (n :: later)).bind (·.get (s, a)) = some r ∧ r.entry = E := by
  intro later
  induction later with
  | nil =>
    intro n _ sub
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · rw [← eq]
      exact first
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons m before ih =>
    intro n ex sub
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · rw [← eq]
      exact first
    obtain ⟨r, record, entry⟩ := ih m (execution_tail ex).2 shorter
    obtain ⟨r', now, same⟩ := entry_kept (R := R) (src := src) (s := s) (act := a) ex record
    exact ⟨r', now, same.trans entry⟩

/-- The entry record of a waiting frame comes from an actual ready
row. A replacement still clearing its predecessor needs no such record. -/
theorem outside_since_ready {w : Witness R} {permits : HostPermits} {m made : Machine SourcePt}
    (h : LandsAt w permits src env start received m) {prior earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (sub : (made :: earlier) <:+ (m :: prior))
    (ready : Ready made s f) :
    OutsideRefs (R.reading src m prior s f).entry f.readAct := by
  obtain ⟨first, found⟩ := Option.isSome_iff_exists.mp
    (ready_recorded (R := R) (src := src) (execution_suffix _ made earlier ex sub) ready)
  obtain ⟨r, record, _⟩ := entry_kept_since (R := R) (src := src) (s := s) (a := f.readAct)
    (n₁ := made) (earlier := earlier) (E := first.entry) ⟨first, found, rfl⟩ prior m ex sub
  change recordOf R src (m :: prior) s f.readAct = some r at record
  have outside := record_outside prior m h ex r record
  unfold recordOf at record
  unfold Reader.reading arrivalRead recordKey
  dsimp only
  rw [record]
  exact outside
=======
    rw [read_ready h ready, id] at record
    refine ⟨r, by rw [act] at record ⊢; exact record, fun x v ts get refs => ?_⟩
    rw [entry, begun] at get
    rw [act]
    have outside : ∀ q : Place, q ∈ ts ∨ q ∈ v.support.places → outsideAct start.act q = true := fun q mem =>
      admitted_outside (Machine.start_admits (EntryStart.mem_of_lookup get) refs mem)
    exact ⟨List.all_eq_true.mpr fun q mem => outside q (.inl mem), List.all_eq_true.mpr fun q mem => outside q (.inr mem)⟩
  | m0 :: before, m, h, noTail, ex, live, y, hy, g, hg => by
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have reach := newest_reached ex
    have runs0 := h.earlier ex (List.suffix_refl _)
    have owned0 := runs0.source.bare
    have old : ∀ a : ActId, BegunFrames.Had m0 a →
        ∃ r, recordOf R src (m :: m0 :: before) a.1 a = some r ∧ OutsideRefs r.entry a := by
      rintro _ ⟨x, hx, g0, hg0, rfl⟩
      obtain ⟨r, record, outside⟩ := frames_recorded before m0 runs0.toLandsAt
        (fun n later sub => noTail n later (sub.trans (List.suffix_cons _ _))) earlier (running_of_stepAt step)
        x hx g0 hg0
      obtain ⟨r', record', entry⟩ := entry_kept ex record
      exact ⟨r', record', by rw [entry]; exact outside⟩
    have stays : ∀ {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {u : Store} {es : List RowEvent}
        {entry : SourcePt} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))},
        (w.realized src env start received).run.Running m0 s st f →
        st.completed = false →
        (w.realized src env start received).result m0 st f ≠ .ok u es (.tail entry args rel) := by
      intro s st f u es entry args rel run goes res
      obtain ⟨_, live0, found, owes, mode, rest, frames⟩ := run
      have row : RanRow (R.started src start received) m0 s st f rest u es (.tail entry args rel) :=
        { ready := ⟨live0, st, found, goes, owes, mode, rest, frames⟩, found, frames, ran := res }
      exact noTail m0 before (List.suffix_refl _) row
    rcases BegunFrames.step_frames owned0 stays step y hy with all | ⟨g', rest, eq, mode, owes, goes, new, inside⟩
    · exact old _ (all g hg)
    · rw [eq] at hg
      rcases List.mem_cons.mp hg with here | later
      · rw [here]
        have ready : Ready m y.id g' := ready_of_mem (strandIds_nodup reach) hy live goes owes mode eq
        have read := read_ready h ready
        have none_ : recordOf R src (m0 :: before) y.id g'.readAct = none := by
          cases record : recordOf R src (m0 :: before) y.id g'.readAct with
          | none => rfl
          | some r =>
            have numbered := recorded_numbered runs0.toLandsAt earlier record
            rw [read] at numbered
            exact absurd numbered new
        obtain ⟨r, record, entry⟩ := entry_first ex none_ ready
        have id : y.id = g'.act.1 :=
          (ExitHistory.frame_ids h.landed.arrived live hy g' (by rw [eq]; exact List.mem_cons_self)).symm
        rw [read, id] at record
        refine ⟨r, record, fun x v ts get refs => ?_⟩
        rw [entry] at get
        exact BegunFrames.begun_outside owned0 h.landed.arrived step live new get refs
      · exact old _ (inside g later)
>>>>>>> de7dcff8b2

/-- The reading of a frame that executes a row next has an entry store that
holds no reference of the activation's bindings into itself. -/
theorem reading_outside {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) :
    OutsideRefs (R.reading src m prior s f).entry f.readAct := by
  exact outside_since_ready h ex (List.suffix_refl _) ready

end DescribeProof.EntryRecords
end Kernel
