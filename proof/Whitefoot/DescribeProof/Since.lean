import Whitefoot.DescribeProof.CallerRecords
import Whitefoot.DescribeProof.Others

/-!
# What is valid at an arrival was valid at its moment (part L8)

The way to an arrival counts references as valid as the trace of a moment does
(`Moment`, `ValidIn`), and the machine at the arrival has a longer trace. From
that moment on the strand runs in the activation without coming to a row of it,
so it makes only steps it owes (`own_step`), and the other steps are of other
strands (`source_elsewhere`): none puts a reference into a binding of the
activation (`runs_since`). So a reference valid at the machine was valid at the
moment, and what the moment adds to the trace, the ends of scopes and the
consumptions the strand owed then, did not end it: each of these events is in the
machine's trace too, since the strand owes nothing when it comes to a row
(`moment_from`).
-/

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof

open Others OtherSteps

/-! ## The events of a step the strand owes -/

section Steps

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P}

/-- A release consumes its place, and its other events end no reference. -/
theorem release_events {walk : Owned → List ObjId} {m1 : Machine P} {p : Place} {pend : List Pending}
    (h : release walk m s p = .ok (m1, pend)) (recording : m.record = true) :
    ∃ (e : Event) (rest : List Event), m1.trace = m.trace ++ (e :: rest).toArray ∧
      e.kind = .access { kind := .consume, place := p } ∧ ∀ x ∈ rest, Unbinding x := by
  cases hg : m.store.get? p with
  | none => simp [release, hg] at h
  | some hd =>
    cases hp : m.store.put p none with
    | none => simp [release, hg, hp] at h
    | some store =>
      have first : (({ m with store := store } : Machine P).emit s
            [.access { kind := .consume, place := p }]).trace =
          m.trace ++ [(⟨s, .access { kind := .consume, place := p },
            ({ m with store := store } : Machine P).originOf s, false⟩ : Event)].toArray := by
        unfold Machine.emit
        simp [recording]
      suffices follows : ConsumeKeeps.Extends ConsumeKeeps.InertKind (({ m with store := store } : Machine P).emit s
          [.access { kind := .consume, place := p }]) m1 by
        obtain ⟨rest, trace, kinds⟩ := follows.trace ((Machine.emit_record _ s _).trans recording)
        refine ⟨⟨s, .access { kind := .consume, place := p },
          ({ m with store := store } : Machine P).originOf s, false⟩, rest, ?_, rfl,
          fun x hx => unbinding_of_inert (kinds x hx)⟩
        rw [trace, first, Array.append_assoc]
        simp
      cases hd with
      | ref q =>
        simp only [release, hg, hp, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .refl _ _
      | range b es =>
        simp only [release, hg, hp, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .refl _ _
      | owned v =>
        simp only [release, hg, hp] at h
        split at h
        · exact (ConsumeKeeps.endHandles_extends h).1
        · refine (ConsumeKeeps.Extends.emit _ _ _ ?_).trans (ConsumeKeeps.endHandles_extends h).1
          intro k hk
          rw [List.mem_singleton] at hk
          subst hk
          exact trivial

/-- The release of the place `p` is owed still, or its consumption is among
the events. -/
def OwedOrMade (pending : List Pending) (new : List Event) (p : Place) (walk : Owned → List ObjId) : Prop :=
  Pending.release p walk ∈ pending ∨ ∃ e ∈ new, e.kind = .access { kind := .consume, place := p }

/-- A step of a strand that runs in an activation and does not come to a row
next is one it owes: the strand runs there still, the step puts no reference into
a root, and each release it owed is made or owed still. -/
theorem own_step (reach : R.Reached m) (found : m.strand? s = some st) (mode : st.mode = .run) {g : Frame P}
    {callers : List (Frame P)} (frames : st.frames = g :: callers) (waits : ¬ Ready m s g)
    (step : stepBy R.code R.env m s = some m') :
    ∃ st', m'.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧
      ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ (∀ e ∈ new, Unbinding e) ∧
        ∀ p walk, Pending.release p walk ∈ st.pending → OwedOrMade st'.pending new p walk := by
  obtain ⟨_, _, next, _⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨z, hz, running⟩, _⟩ := stepStrand_next_shape next
  obtain rfl := Option.some.inj (found.symm.trans hz)
  have record := ExitHistory.recording reach
  have sid : st.id = s := ExitOthers.strand_id found
  have set : ∀ (M : Machine P) (X : Strand P) (e : List Effect), M.strands = m.strands → X.id = s →
      (commit (M.setStrand X) e).strand? s = some X := by
    intro M X e same id_
    rw [ExitOthers.commit_strand?]
    refine FrameStep.strand?_setStrand_self M (y := st) id_ ?_
    unfold Machine.strand?
    rw [same]
    exact found
  cases due : st.pending with
  | nil => exact absurd ⟨live, st, found, running, due, mode, callers, frames⟩ waits
  | cons head tail =>
    have origin := pendingHeadOrigin C P Ty R m s st head tail reach live found due
    cases head with
    | endOfLife o receiver =>
      have none_ : receiver = none := origin
      subst none_
      obtain ⟨m₁, pend, ends, after⟩ := ConsumeKeeps.endOfLife_step_shape step found due
      have extends' := (ConsumeKeeps.endOfLife_shape ends).1
      obtain ⟨new, trace, kinds⟩ := extends'.trace record
      refine ⟨{ st with steps := st.steps + 1, pending := pend ++ tail }, ?_, mode, frames, new, ?_,
        fun e he => unbinding_of_inert (kinds e he), fun p walk mem => .inl ?_⟩
      · rw [after]
        exact set _ _ _ extends'.strands sid
      · rw [after]
        exact trace
      · rcases List.mem_cons.mp mem with eq | mem
        · cases eq
        · exact List.mem_append_right _ mem
    | release q w =>
      obtain ⟨m₁, pend, e, released, after⟩ := ConsumeKeeps.release_step_shape step found due
      obtain ⟨store, _, extends', _⟩ := ConsumeKeeps.release_shape released
      obtain ⟨first, rest, trace, consumes, quiet⟩ := release_events released record
      refine ⟨{ st with steps := st.steps + 1, pending := pend ++ tail }, ?_, mode, frames, first :: rest, ?_,
        fun x hx => ?_, fun p walk mem => ?_⟩
      · rw [after]
        exact set _ _ _ extends'.strands sid
      · rw [after]
        exact trace
      · rcases List.mem_cons.mp hx with rfl | hx
        · intro r ts b kind
          rw [consumes] at kind
          cases kind
        · exact quiet x hx
      · rcases List.mem_cons.mp mem with eq | mem
        · cases eq
          exact .inr ⟨first, List.mem_cons_self, consumes⟩
        · exact .inl (List.mem_append_right _ mem)
    | drop a =>
      -- the activation a self-tail transfer replaced: the strand runs on in the one it entered
      obtain ⟨X, e, same, stack, ⟨pend, mode'⟩, after⟩ := OwedRetire.drop_step_shape step found due
      obtain ⟨new, trace, kinds⟩ := OtherSteps.emit_appends m s (activationEnd m a)
      refine ⟨X, ?_, mode'.trans mode, stack.trans frames, new, ?_, fun x hx q ts b kind => ?_,
        fun p walk mem => ?_⟩
      · rw [after]
        exact set _ _ _ (by rw [Machine.dropActivation_strands, Machine.emit_strands]) same
      · rw [after]
        exact trace
      · obtain ⟨roots, eq⟩ := activationEnd_scope (kinds x hx)
        rw [kind] at eq
        cases eq
      · rcases List.mem_cons.mp mem with eq | mem
        · cases eq
        · exact .inl (by rw [pend]; exact mem)

/-- From the machine `x`, at which the strand runs in an activation, to a later
one before which it came to no row of it. -/
theorem runs_since (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.Reached n ∧ R.AgreedRun n)
    {x : Machine P} {later : List (Machine P)} {act : ActId} (found0 : x.strand? s = some st) (mode0 : st.mode = .run)
    {g : Frame P} {callers : List (Frame P)} (frames0 : st.frames = g :: callers) (own : g.act = act) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ∀ h, h.act = act → ¬ Ready n s h) →
      ∃ st', y.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧
        ∃ new : List Event, y.trace = x.trace ++ new.toArray ∧ (∀ e ∈ new, Elsewhere act e) ∧
          ∀ p walk, Pending.release p walk ∈ st.pending → OwedOrMade st'.pending new p walk := by
  have here : ∃ st', x.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧
      ∃ new : List Event, x.trace = x.trace ++ new.toArray ∧ (∀ e ∈ new, Elsewhere act e) ∧
        ∀ p walk, Pending.release p walk ∈ st.pending → OwedOrMade st'.pending new p walk :=
    ⟨st, found0, mode0, frames0, [], by simp, fun _ h => (by cases h), fun _ _ h => .inl h⟩
  intro before
  induction before with
  | nil =>
    intro y _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact here
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex sub live none_
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact here
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have live0 := running_of_stepAt step
    obtain ⟨st1, found, mode, frames, new, trace, quiet, owed⟩ :=
      ih y0 earlier shorter live0 fun n rest sub' => none_ n rest (sub'.trans (List.suffix_cons _ _))
    have waits : ¬ Ready y0 s g := by
      refine none_ y0 before (List.suffix_refl _) ?_ g own
      have := shorter.length_le
      simp only [List.length_cons] at this
      omega
    obtain ⟨reach, run⟩ := good y0 (newest_reached earlier)
    have next := (good y (newest_reached ex)).1
    have strand : act.1 = s := by
      rw [← own]
      refine (ExitHistory.frame_ids reach live0 (List.mem_of_find?_eq_some found) g ?_).trans
        (ExitOthers.strand_id found)
      rw [frames]
      exact List.mem_cons_self
    have busy : st1.frames ≠ [] := by
      rw [frames]
      exact List.cons_ne_nil _ _
    by_cases mine : from_ = .strand s
    · subst mine
      obtain ⟨st2, found', mode', frames', more, trace', quiet', owed'⟩ :=
        own_step reach found mode frames waits step
      refine ⟨st2, found', mode', frames', new ++ more, ?_, fun e he => ?_, fun p walk mem => ?_⟩
      · rw [trace', trace, Array.append_assoc]
        simp
      · rcases List.mem_append.mp he with he | he
        · exact quiet e he
        · exact elsewhere_of_unbinding (quiet' e he)
      · rcases owed p walk mem with due | ⟨e, he, kind⟩
        · rcases owed' p walk due with due | ⟨e, he, kind⟩
          · exact .inl due
          · exact .inr ⟨e, List.mem_append_right _ he, kind⟩
        · exact .inr ⟨e, List.mem_append_left _ he, kind⟩
    · obtain ⟨more, trace', quiet'⟩ := source_elsewhere reach run next step live mine found busy
      have same : y.strand? s = y0.strand? s := by
        apply Classical.byContradiction
        intro changed
        have ne : s ≠ from_.concerns := by
          intro eq
          cases from_ with
          | strand t => exact mine (by rw [show s = t from eq])
          | host t =>
            obtain ⟨z, _, _, _, _, _, hz, _, _, _, waiting, _⟩ := HostCalls.produced_strands step
            rw [show s = t from eq] at found
            cases found.symm.trans hz
            cases mode.symm.trans waiting
          | terminate =>
            have ended := terminate_ended step
            rw [live] at ended
            cases ended
        have gone := ((frameRecords C P R.code R.env y0 y from_ reach.2.2.1 step).1 s ne changed).1
        rw [found] at gone
        cases gone
      refine ⟨st1, same.trans found, mode, frames, new ++ more, ?_, fun e he => ?_, fun p walk mem => ?_⟩
      · rw [trace', trace, Array.append_assoc]
        simp
      · rcases List.mem_append.mp he with he | he
        · exact quiet e he
        · exact quiet' e he act strand
      · rcases owed p walk mem with due | ⟨e, he, kind⟩
        · exact .inl due
        · exact .inr ⟨e, List.mem_append_left _ he, kind⟩

end Steps

/-! ## Events that end no more -/

section Spared

variable {r : Root} {ts : List Place} {base : RefSupport}

theorem spares_kind {e e' : Event} (same : e.kind = e'.kind) (h : Spares r ts base e) : Spares r ts base e' := by
  unfold Spares invEvOf at h ⊢
  rw [← same]
  exact h

private theorem any_less {α : Type} {p : α → Bool} {xs ys : List α} (sub : ∀ x ∈ xs, x ∈ ys)
    (h : ys.any p = false) : xs.any p = false :=
  List.any_eq_false.mpr fun x hx => List.any_eq_false.mp h x (sub x hx)

/-- The end of some of the scopes ends no reference that the end of all of them
spares. -/
theorem spares_scopes {e e' : Event} {rs rs' : List Root} (kind : e.kind = .scopeEnd rs)
    (kind' : e'.kind = .scopeEnd rs') (sub : ∀ x ∈ rs', x ∈ rs) (h : Spares r ts base e) : Spares r ts base e' := by
  obtain ⟨places, support, self⟩ := h (.scopeEnd rs) (by simp [invEvOf, kind])
  have fewer : ∀ (rel : PlaceRel Place Root) (q : Place), invalidates rel (.scopeEnd rs) q = false →
      invalidates rel (.scopeEnd rs') q = false := by
    intro rel q hq
    show rs'.any (rel.rootIs q) = false
    exact any_less sub hq
  intro ev hev
  have eq : some (InvEv.scopeEnd rs') = some ev := by
    rw [← hev]
    simp [invEvOf, kind']
  cases eq
  refine ⟨?_, ?_, ?_⟩
  · exact List.any_eq_false.mpr fun q hq =>
      Bool.eq_false_iff.mp (fewer _ q (Bool.eq_false_iff.mpr (List.any_eq_false.mp places q hq)))
  · have support : base.places.any (rangePathEnds (.scopeEnd rs)) = false := support
    show base.places.any (rangePathEnds (.scopeEnd rs')) = false
    exact List.any_eq_false.mpr fun q hq =>
      Bool.eq_false_iff.mp (fewer rangePathRel q (Bool.eq_false_iff.mpr (List.any_eq_false.mp support q hq)))
  · have self : rs.contains r = false := self
    show rs'.contains r = false
    refine Bool.eq_false_iff.mpr fun hit => ?_
    rw [List.contains_iff_mem.mpr (sub r (List.contains_iff_mem.mp hit))] at self
    cases self

/-- The end of no scope ends no reference. -/
theorem spares_none {e : Event} (kind : e.kind = .scopeEnd []) : Spares r ts base e := by
  intro ev hev
  have eq : some (InvEv.scopeEnd []) = some ev := by
    rw [← hev]
    simp [invEvOf, kind]
  cases eq
  refine ⟨?_, ?_, rfl⟩
  · exact List.any_eq_false.mpr fun q _ hit => by cases hit
  · show base.places.any (rangePathEnds (.scopeEnd [])) = false
    exact List.any_eq_false.mpr fun q _ hit => by cases hit

end Spared

/-! ## From the moment to the arrival -/

variable {R : Reader} {src : SourceProgram} {env : Env}

/-- The records a row makes after others are the last events of its trace. -/
theorem afterRow_more {P : Type} {n : Machine P} (recording : n.record = true) (s : StrandId) (store : Store)
    (events more : List RowEvent) :
    (n.afterRow s store (events ++ more)).trace = (n.afterRow s store events).trace ++
      (more.map fun x => (⟨s, x.toEvKind,
        ({ n with store := store } : Machine P).originOf s, false⟩ : Event)).toArray := by
  unfold Machine.afterRow
  rw [ExitSeparate.noteClaims_trace, ExitSeparate.noteClaims_trace]
  unfold Machine.emit
  apply Array.ext'
  simp [recording, Function.comp_def]

private theorem noteClaims_record {P : Type} (as : List Access) (m : Machine P) :
    (m.noteClaims as).record = m.record := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

/-- The first machine after a row that ends scopes or leaves releases: the
strand runs in the activation still, its trace has the row's events and then the
end of the scopes, and it owes the releases. -/
theorem exit_step {C P : Type} [Code C P] {c : C} {n n1 : Machine P} {s : StrandId} {g : Frame P}
    {strand : Strand P} {store : Store} {events : List RowEvent} {gone : List String}
    {rel : List (Place × (Owned → List ObjId))} {next : P} (recording : n.record = true) (ready : Ready n s g)
    (running : n.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt c g.point g.act) n.store [] = .ok store events (.scopeExit gone rel next))
    (step : stepBy c env n s = some n1) :
    ∃ st1 callers, n1.strand? s = some st1 ∧ st1.mode = .run ∧ st1.frames = { g with point := next } :: callers ∧
      (∀ x ∈ rel, Pending.release (x.1.redirectBy strand.reach.redirect) x.2 ∈ st1.pending) ∧
      ∃ new : List Event, n1.trace = (n.afterRow s store events).trace ++ new.toArray ∧
        (∀ e ∈ new, Unbinding e) ∧
        (gone ≠ [] → ∃ e ∈ new, e.kind = .scopeEnd (gone.map (Root.binding g.act))) := by
  obtain ⟨live, z, hz, going, pending, mode, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (running.symm.trans hz)
  have sid : strand.id = s := ExitOthers.strand_id running
  obtain ⟨N, es, raw, rfl⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨_, _, room⟩ := stepStrand_next_shape raw
  rw [stepStrand_row live running going room pending mode] at raw
  unfold rowStep at raw
  rw [show ({ strand with steps := strand.steps + 1 } : Strand P).reach = strand.reach from rfl] at raw
  simp only [frames, row] at raw
  have strands : ∀ M : Machine P, M.strands = n.strands → M.strand? s = some strand := by
    intro M same
    unfold Machine.strand?
    rw [same]
    exact running
  have base : (((({ n with store := store } : Machine P).emit strand.id (events.map RowEvent.toEvKind)).noteClaims
      (RowEvent.accesses events))) = n.afterRow s store events := by
    rw [sid]
    rfl
  rw [base] at raw
  have kept : (n.afterRow s store events).strands = n.strands := by
    unfold Machine.afterRow
    rw [Machine.noteClaims_strands, Machine.emit_strands]
  have record : (n.afterRow s store events).record = true := by
    unfold Machine.afterRow
    rw [noteClaims_record]
    exact (Machine.emit_record _ s _).trans recording
  simp only [applyControl] at raw
  split at raw
  · injection raw with raw _
    subst raw
    obtain ⟨X, hX⟩ : ∃ X : Strand P, X = { strand with
        steps := strand.steps + 1
        frames := { g with point := next } :: callers
        pending := strand.pending ++ (rel.map fun (p, w) =>
          (({ strand with steps := strand.steps + 1 } : Strand P).reached p, w)).map fun (p, w) =>
            Pending.release p w } := ⟨_, rfl⟩
    have owes : ∀ x ∈ rel, Pending.release (x.1.redirectBy strand.reach.redirect) x.2 ∈ X.pending := by
      intro x hx
      rw [hX]
      refine List.mem_append_right _ (List.mem_map.mpr ⟨(x.1.redirectBy strand.reach.redirect, x.2), ?_, rfl⟩)
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    have run : X.mode = .run := by
      rw [hX]
      exact mode
    have at_ : X.frames = { g with point := next } :: callers := by rw [hX]
    cases gone with
    | nil =>
      refine ⟨X, callers, ?_, run, at_, owes, [], ?_, fun _ h => (by cases h), fun h => absurd rfl h⟩
      · rw [ExitOthers.commit_strand?, hX]
        exact FrameStep.strand?_setStrand_self _ (y := strand) sid (strands _ kept)
      · show (n.afterRow s store events).trace = _
        simp
    | cons x xs =>
      refine ⟨X, callers, ?_, run, at_, owes, [⟨s, .scopeEnd ((x :: xs).map (Root.binding g.act)),
        (n.afterRow s store events).originOf s, false⟩], ?_, fun e he => ?_,
        fun _ => ⟨_, List.mem_singleton.mpr rfl, rfl⟩⟩
      · rw [ExitOthers.commit_strand?, hX]
        exact FrameStep.strand?_setStrand_self _ (y := strand) sid
          (strands _ ((Machine.emit_strands _ _ _).trans kept))
      · show ((n.afterRow s store events).emit strand.id [.scopeEnd ((x :: xs).map (Root.binding g.act))]).trace = _
        rw [sid]
        unfold Machine.emit
        simp [record]
      · rw [List.mem_singleton.mp he]
        intro r ts b kind
        cases kind
  · cases raw

/-- A reference of the state's roots that is valid at an arrival's machine is
valid at each arrival that counts references as its moment does. -/
theorem moment_from {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env)
    (free : RaceFreeRuns (R.code src) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.code src) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {t : Array Event} {ends : List Root}
    (moment : R.Moment src m prior s f t ends) {a : ArrivalAt (R.setting src)}
    (valid : R.ValidIn src f.readAct t ends (SPt.of f.point) a) :
    R.ValidFrom src f.readAct (SPt.of f.point) a (R.reading src m prior s f) := by
  have reads := read_ready h free (newest_reached ex) ready
  -- A machine at which the activation comes to a row of its own is one at which it comes to a row it is read in.
  have rows : ∀ n rest, (n :: rest) <:+ (m :: prior) → ∀ g, Ready n s g → (g.readAct = f.readAct ↔ g.act = f.act) :=
    fun n rest sub g there => by
      rw [reads, read_ready h free (newest_reached (execution_suffix (m :: prior) n rest ex sub)) there]
  rw [reads] at valid ⊢
  intro state at_ x hx now
  have here : (R.setting src).refValid a.history (.binding f.act x.1) =
      Kernel.refValid (t.push ⟨[], .scopeEnd (endedIn state f.act ends), [], false⟩) (.binding f.act x.1) :=
    beq_iff_eq.mp (List.all_eq_true.mp (valid state at_) x hx)
  rw [here]
  have now : (R.setting src).refValid (R.history src m.trace) (.binding f.act x.1) = true := now
  rw [(h.validity m.trace (.binding f.act x.1)).1] at now
  have good : ∀ n, Reaches (R.code src) env (Machine.start (R.code src)) n →
      (w.realized src env).Reached n ∧ (w.realized src env).AgreedRun n := fun n reach => owned_reached h free reach
  -- A moment whose trace the machine's goes on from, no scope left to end.
  have plain : ∀ (t : Array Event) (new : List Event), m.trace = t ++ new.toArray →
      (∀ e ∈ new, Elsewhere f.act e) →
      Kernel.refValid (t.push ⟨[], .scopeEnd (endedIn state f.act []), [], false⟩) (.binding f.act x.1) = true := by
    intro t new trace quiet
    rw [trace] at now
    obtain ⟨old, _⟩ := valid_since new t (fun e he q ts b kind => quiet e he q ts b kind x.1) now
    obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid old
    have silent : Unbinding (⟨[], .scopeEnd (endedIn state f.act []), [], false⟩ : Event) := fun _ _ _ kind => by
      cases kind
    exact Creation.valid_push last old _ (last_unbinding silent) (spares_none rfl)
      (Creation.completes_none fun _ kind => by cases kind)
  rcases moment with ⟨_, rfl, rfl⟩ | ⟨n, earlier, g, strand, store, events, c, row, what⟩
  · exact plain m.trace [] (by simp) fun _ he => by cases he
  by_cases exits : ∃ names rel next, c = .scopeExit names rel next
  · obtain ⟨names, rel, next, rfl⟩ := exits
    obtain ⟨rfl, rfl⟩ := what
    obtain ⟨n1, from_, sub, step, live1, changed⟩ :=
      left_changed ex ⟨row.before, row.ready, row.own, row.last⟩ (arrives_any arrives) ready.1
    have sub0 := row.before.trans (List.suffix_cons m prior)
    have own := (rows n earlier sub0 g row.ready).mp row.own
    have reach := newest_reached (execution_suffix (m :: prior) n earlier ex sub0)
    have owned := (good n reach).1
    have record := ExitHistory.recording owned
    have mine : stepBy (R.code src) env n s = some n1 := by
      cases from_ with
      | strand z =>
        by_cases same : s = z
        · rw [same]
          exact step
        · have gone := ((frameRecords _ _ (R.code src) env n n1 (.strand z) reach step).1 s same changed).1
          rw [row.running] at gone
          cases gone
      | host z =>
        exfalso
        by_cases same : s = z
        · subst same
          obtain ⟨x, _, _, _, _, _, hx, _, _, _, waiting, _⟩ := HostCalls.produced_strands step
          obtain ⟨_, y, hy, _, _, run, _⟩ := row.ready
          cases hx.symm.trans hy
          cases run.symm.trans waiting
        · have gone := ((frameRecords _ _ (R.code src) env n n1 (.host z) reach step).1 s same changed).1
          rw [row.running] at gone
          cases gone
      | terminate =>
        have ended := terminate_ended step
        rw [live1] at ended
        cases ended
    obtain ⟨st1, callers, found1, mode1, frames1, owes, scopes, trace1, quiet1, scopeEnds⟩ :=
      exit_step record row.ready row.running row.row mine
    obtain ⟨st2, found2, _, _, new, trace2, quiet2, owed⟩ :=
      runs_since (R := w.realized src env) (act := f.act) good found1 mode1 frames1 own prior m ex sub ready.1
        fun n2 rest sub2 size g2 own2 ready2 => row.last n2 rest sub2 (by simp only [List.length_cons] at size; omega)
          g2 ((rows n2 rest (sub2.trans (List.suffix_cons _ _)) g2 ready2).mpr own2) ready2
    have nothing : st2.pending = [] := by
      obtain ⟨_, z, hz, _, pending, _⟩ := ready
      obtain rfl := Option.some.inj (found2.symm.trans hz)
      exact pending
    have whole : m.trace = (n.afterRow s store events).trace ++ (scopes ++ new).toArray := by
      rw [trace2, trace1, Array.append_assoc]
      simp
    rw [whole] at now
    obtain ⟨old, spared⟩ := valid_since (scopes ++ new) _ (fun e he q ts b kind => by
      rcases List.mem_append.mp he with he | he
      · exact (quiet1 e he q ts b kind).elim
      · exact quiet2 e he q ts b kind x.1) now
    obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid old
    have spared := spared i ts base last
    obtain ⟨left, shape⟩ : ∃ left, R.leftTrace src n s f strand.reach store events (names.map (Root.binding f.act)) rel =
        (n.afterRow s store (events ++ owedConsumes strand.reach left rel)).trace := ⟨_, rfl⟩
    have joined : ∀ (T : Array Event) (A : List Event) (e : Event),
        (T ++ A.toArray).push e = T ++ (A ++ [e]).toArray := by
      intro T A e
      apply Array.ext'
      simp
    rw [shape, afterRow_more record, joined]
    refine (valid_quiet _ _ last fun e he => ?_).mpr ⟨old, fun e he => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
        intro _ _ _ kind
        cases kind
      · rw [List.mem_singleton.mp he]
        intro _ _ _ kind
        cases kind
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        refine ⟨?_, Creation.completes_none fun _ kind => by cases kind⟩
        rcases owed _ _ (owes z (List.mem_filter.mp hz).1) with due | ⟨e', he', kind⟩
        · rw [nothing] at due
          cases due
        · refine spares_kind (e := e') (by rw [kind]; rfl) (spared e' (List.mem_append_right _ he') ?_).1
          intro _ _ _ binds
          rw [kind] at binds
          cases binds
      · rw [List.mem_singleton.mp he]
        refine ⟨?_, Creation.completes_none fun _ kind => by cases kind⟩
        by_cases some_ : names = []
        · subst some_
          exact spares_none rfl
        · obtain ⟨e', he', kind⟩ := scopeEnds some_
          refine spares_scopes kind rfl (fun y hy => ?_)
            (spared e' (List.mem_append_left _ he') (quiet1 e' he')).1
          rw [own]
          exact (List.mem_filter.mp hy).1
  · have what : ends = [] ∧ ∃ n' later, (n' :: later) <:+ (m :: prior) ∧ earlier.length < later.length ∧
        Reader.RunsIn n' s f.readAct ∧
        (∀ x between, (x :: between) <:+ (m :: prior) → earlier.length < between.length →
          between.length < later.length → ¬ Reader.RunsIn x s f.readAct) ∧ t = n'.trace := by
      split at what
      · exact absurd ⟨_, _, _, rfl⟩ exits
      · exact what
    obtain ⟨rfl, n', later, sub, after, ⟨st, g', callers, found, mode, frames, own⟩, _, rfl⟩ := what
    have own : g'.act = f.act := by
      have there := newest_reached (execution_suffix (m :: prior) n' later ex sub)
      rw [← read_own h free there found (by rw [frames]; exact List.mem_cons_self), own, reads]
    obtain ⟨_, _, _, _, new, trace, quiet, _⟩ :=
      runs_since (R := w.realized src env) (act := f.act) good found mode frames own prior m ex sub ready.1
        fun n2 rest sub2 size g2 own2 ready2 => row.last n2 rest sub2 (by omega) g2
          ((rows n2 rest (sub2.trans (List.suffix_cons _ _)) g2 ready2).mpr own2) ready2
    exact plain n'.trace new trace quiet

end DescribeProof
end Kernel
