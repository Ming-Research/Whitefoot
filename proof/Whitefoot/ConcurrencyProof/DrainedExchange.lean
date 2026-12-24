import Whitefoot.ConcurrencyProof.CleanupSettle
import Whitefoot.ConcurrencyProof.DrainedSquare

/-! # Two drained steps in either order (#1964)

`drainedStepsExchange_of` and `drainedStepsPass_of` give `DrainedStepsExchange`
and `DrainedStepsPass` from the statements that are not proved yet: the frame
of reads from a machine with other handle counts (`FrameRepeatsRecounted`),
that a step leaves the events of other strands (`EventsStayWithTheirStrand`),
that a step is taken beside cleanups (`StepBesideCleanup`), and that
equivalent drained machines take the same steps (`DrainedStepsRespect`).

A drained machine is equivalent to the drained form of a machine an execution
reaches, and there the two strands may first do the cleanups they owe next
(`ready`). From then on the drained steps are steps of reached machines
(`real`, `back`), of which `DrainedSquare.lean` proves what the two statements
say. The step of one strand makes no cleanup of what the other owes next
(`entry_stays`), so the second step is one the first statement is of too.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel.DrainedExchange

open DrainedSquare StepSquare

variable {C P : Type}

/-! ## What the drain and a step beside leave -/

theorem shared_steps {w w' : CleanupOrder.View} {os : List ObjId}
    (path : Confluence.Path CleanupOrder.View.step w os w') : w.Good → ∀ (o : ObjId) (ob : Obj),
      w.obj o = some ob → ob.kind = .shared → w'.obj o = some ob := by
  induction path with
  | nil => exact fun _ _ _ look _ => look
  | cons w w₁ w₂ o' os step _ ih =>
    intro g o ob look shared
    refine ih (g.step step) o ob ?_ shared
    rcases g.cases step with ⟨ob', walk, e, rfl⟩ | ⟨ob', walk, h, e, rfl⟩
    · have ne : o ≠ o' := by
        rintro rfl
        obtain rfl := Option.some.inj (look.symm.trans e.obj)
        exact e.kind shared
      rw [CleanupOrder.View.afterEnd_obj, ite_eq_right ne]
      exact look
    · have out : o ∉ ReplayOwed.walked walk h := by
        intro mem
        obtain ⟨ob₂, look₂, _, un, _⟩ := e.handle g mem
        obtain rfl := Option.some.inj (look.symm.trans look₂)
        exact un shared
      rw [CleanupOrder.View.afterRelease_out _ out]
      exact look

/-- The drain leaves every shared object as it was. -/
theorem shared_drained {m : Machine P} (g : m.Cleanable) {o : ObjId} {ob : Obj} (look : m.obj? o = some ob)
    (shared : ob.kind = .shared) : m.drain.obj? o = some ob := by
  obtain ⟨_, path⟩ := (CleanupOrder.drain_drains g).steps
  exact shared_steps path (CleanupOrder.goodView g) o ob look shared

variable [Code C P] {c : C} {env : Env} {m n x : Machine P} {a b : StepSource}

/-- What a strand owes is a cleanup after another strand's step only if it was
one before. -/
theorem entry_back (premises : CleanupPremises c env) (reach : Reaches c env.unordered (Machine.start c) m)
    (step : stepAt c env.unordered m a = some n) {t : Strand P} (ht : t ∈ m.strands) {q : Pending}
    (mem : q ∈ t.pending) (entry : n.cleanupEntry q = true) : m.cleanupEntry q = true := by
  have kept : ∀ {o : ObjId} {ob : Obj}, m.obj? o = some ob → n.unshared o = true → m.unshared o = true := by
    intro o ob look un
    obtain ⟨ob', look', kind⟩ := kind_after reach step look
    obtain ⟨ob₂, look₂, un⟩ := CleanupOrder.unshared_iff.mp un
    obtain rfl := Option.some.inj (look'.symm.trans look₂)
    exact CleanupOrder.unshared_iff.mpr ⟨ob, look, by rwa [← kind]⟩
  cases q with
  | drop => cases entry
  | endOfLife o r =>
    obtain ⟨ob, look, _⟩ := due_of_owed reach ht mem
    exact kept look entry
  | release p walk =>
    have entry : (n.cleanupObject? p).any n.unshared = true := entry
    cases found : n.cleanupObject? p with
    | none =>
      rw [found] at entry
      cases entry
    | some o =>
      rw [found] at entry
      have un : n.unshared o = true := entry
      obtain ⟨ob', look', kind⟩ := CleanupOrder.unshared_iff.mp un
      obtain ⟨before, after, eq⟩ := List.append_of_mem mem
      have was := ((cleanable_of_reaches premises reach).follows t ht before after p walk o eq
        (CleanupOrder.unshared_root found look' kind)).1
      obtain ⟨ob, look, _⟩ := ReplayCleanup.cleanup_some was
      show (m.cleanupObject? p).any m.unshared = true
      rw [was]
      exact kept look un

/-- A step beside a strand makes no cleanup of what that strand owes next. -/
theorem entry_stays (premises : CleanupPremises c env) (reach : Reaches c env.unordered (Machine.start c) m)
    (step : stepAt c env.unordered m a = some n) {s : StrandId} (ne : s ≠ a.concerns)
    (starts : ∀ e ∈ stepEvents m n, e.kind ≠ .start s) (own : m.cleansNext s = false) : n.cleansNext s = false := by
  have look : n.strand? s = m.strand? s := Classical.byContradiction fun d =>
    have ⟨_, e, he, k⟩ := (frameRecords C P c _ m n a reach step).1 s ne d
    starts e he k
  unfold Machine.cleansNext at own ⊢
  rw [look]
  cases here : m.strand? s with
  | none => rfl
  | some st =>
    rw [here] at own
    dsimp only at own ⊢
    cases owes : st.pending with
    | nil => simp
    | cons q rest =>
      rw [owes, List.head?_cons, Option.any_some] at own
      rw [List.head?_cons, Option.any_some]
      cases entry : n.cleanupEntry q with
      | false => simp
      | true =>
        rw [entry_back premises reach step (List.mem_of_find?_eq_some here) (by rw [owes]; exact List.mem_cons_self)
          entry] at own
        exact own

/-! ## Drained steps as steps of a reached machine -/

theorem source_own {s : StepSource} (own : m.cleansNext s.concerns = false) : m.sourceCleans s = false := by
  cases s with
  | strand s => exact own
  | host | terminate => rfl

theorem drain_ended (reach : Reaches c env.unordered (Machine.start c) m) : m.drain.ended = m.ended :=
  (drain_distinct (distinct_of_reaches reach)).2

/-- A machine an execution reaches has a drained form that is `Drained`. -/
theorem drained_of (reach : Reaches c env.unordered (Machine.start c) m) : Drained c env m.drain :=
  ⟨(drain_distinct (distinct_of_reaches reach)).1, m, reach, .refl _⟩

/-- The strands `who` admits do the cleanups they owe next. -/
theorem ready (premises : CleanupPremises c env) (reach : Reaches c env.unordered (Machine.start c) m)
    (live : m.ended = none) (who : StrandId → Prop) :
    ∃ n, Reaches c env.unordered (Machine.start c) n ∧ Machine.AlikeButCleanup m.drain n.drain ∧
      ∀ s, who s → n.cleansNext s = false := by
  obtain ⟨n, path, own⟩ := (cleanupsSettle.2 C P c env m premises reach live).2 who
  exact ⟨n, reaches_append reach path.reaches,
    (CleanupParts.cleanupReaches_drain cleanupsSettle premises path reach live).2.2, own⟩

section
variable {d d' : Machine P} {l : DrainedLabel}

/-- A drained step is a step of a reached machine whose drained form is
equivalent and whose stepping strand owes no cleanup next. -/
theorem real (beside : StepBesideCleanup) (respect : DrainedStepsRespect) (premises : CleanupPremises c env)
    (good : Drained c env d) (reach : Reaches c env.unordered (Machine.start c) m)
    (same : Machine.AlikeButCleanup m.drain d) (own : m.sourceCleans l.source = false)
    (step : drainedStep c env d l = some d') :
    d'.Distinct ∧ l.source ≠ .terminate ∧ ∃ m', stepAt c env.unordered m l.source = some m' ∧
      (drainedLabelOf m m' l.source).Alike l ∧ Machine.AlikeButCleanup m'.drain d' := by
  obtain ⟨e, again, distinct, _⟩ := respect C P c env d d d' l premises good good (.refl d) step
  obtain rfl : d' = e := Option.some.inj (step.symm.trans again)
  obtain ⟨e, step₁, _, alike₁⟩ := respect C P c env d m.drain d' l premises good (drained_of reach) same.symm step
  obtain ⟨live, u, taken, label, rfl⟩ := drainedStep_some.mp step₁
  have running : m.ended = none := (drain_ended reach).symm.trans (live_of_step taken)
  obtain ⟨there, back⟩ := beside C P c env m m.drain l.source premises reach running
    (CleanupOrder.drain_drains (cleanable_of_reaches premises reach)).path own live
  obtain ⟨m', final⟩ := back u taken
  obtain ⟨u', taken', label', alike'⟩ := there m' final
  obtain rfl : u = u' := Option.some.inj (taken.symm.trans taken')
  exact ⟨distinct, live, m', final, label'.symm.trans label, alike'.trans alike₁.symm⟩

/-- Such a step is a drained step. -/
theorem back (beside : StepBesideCleanup) (respect : DrainedStepsRespect) (premises : CleanupPremises c env)
    (good : Drained c env d) (reach : Reaches c env.unordered (Machine.start c) m)
    (same : Machine.AlikeButCleanup m.drain d) (own : m.sourceCleans l.source = false)
    (live : l.source ≠ .terminate) (step : stepAt c env.unordered m l.source = some n)
    (label : (drainedLabelOf m n l.source).Alike l) :
    ∃ d', drainedStep c env d l = some d' ∧ d'.Distinct ∧ Machine.AlikeButCleanup n.drain d' := by
  obtain ⟨e, stepE, alikeE⟩ :=
    (CleanupParts.projects cleanupsSettle beside C P c env m n l.source premises reach step).2 own live
  obtain ⟨_, u, taken, labelE, eq⟩ := drainedStep_some.mp stepE
  obtain ⟨d', stepD, distinct, alikeD⟩ := respect C P c env m.drain d e l premises (drained_of reach) good same
    (drainedStep_some.mpr ⟨live, u, taken, labelE.trans label, eq⟩)
  exact ⟨d', stepD, distinct, alikeE.trans alikeD⟩

/-- A step whose label is alike one that starts no strand `t` starts none. -/
theorem starts_none (label : (drainedLabelOf m n a).Alike l) {t : StrandId} (none : ∀ e ∈ l.events, e.kind ≠ .start t) :
    ∀ e ∈ stepEvents m n, e.kind ≠ .start t := by
  intro e he k
  obtain ⟨e', he', al⟩ := label.1.2.1.symm.mem he
  exact none e' he' (al.kind k (by simp))

theorem ends_of (label : (drainedLabelOf m n a).Alike l) (o : ObjId) : stepEnds m n o = l.endsOf o :=
  alike_count (key_same (fun e => e.kind == .handleEnd o) fun e rs k => by rw [k]; rfl) label.1.2.1

end

/-- A drained step of a drained machine `d`, taken from a reached machine `m`
whose drained form is `d`, where the strand of `b` owes no cleanup before the
step nor after it. -/
theorem first (beside : StepBesideCleanup) (respect : DrainedStepsRespect) (premises : CleanupPremises c env)
    {d d₁ : Machine P} {a b : DrainedLabel} (good : Drained c env d) (step : drainedStep c env d a = some d₁)
    (ne : a.source.concerns ≠ b.source.concerns) (starts : ∀ e ∈ a.events, e.kind ≠ .start b.source.concerns) :
    a.source ≠ .terminate ∧ ∃ m x, Reaches c env.unordered (Machine.start c) m ∧ Machine.AlikeButCleanup m.drain d ∧
      m.cleansNext a.source.concerns = false ∧ m.cleansNext b.source.concerns = false ∧
      stepAt c env.unordered m a.source = some x ∧ (drainedLabelOf m x a.source).Alike a ∧
      Machine.AlikeButCleanup x.drain d₁ ∧ Drained c env d₁ ∧ x.cleansNext b.source.concerns = false := by
  obtain ⟨_, m₀, reach₀, same₀⟩ := id good
  obtain ⟨_, _, taken, _⟩ := drainedStep_some.mp step
  have live₀ : m₀.ended = none := ((drain_ended reach₀).symm.trans same₀.ended).trans (live_of_step taken)
  obtain ⟨m, reach, same, own⟩ := ready premises reach₀ live₀ fun s => s = a.source.concerns ∨ s = b.source.concerns
  have sameM := same.symm.trans same₀
  have ownA := own _ (.inl rfl)
  have ownB := own _ (.inr rfl)
  obtain ⟨distinct, live, x, ha, label, sameX⟩ := real beside respect premises good reach sameM (source_own ownA) step
  exact ⟨live, m, x, reach, sameM, ownA, ownB, ha, label, sameX, ⟨distinct, x, reach.tail ha, sameX⟩,
    entry_stays premises reach ha ne.symm (starts_none label starts) ownB⟩

/-- Two adjacent drained steps whose labels allow it are taken in the other
order. -/
theorem _root_.Kernel.drainedStepsExchange_of (frame : FrameRepeatsRecounted) (stay : EventsStayWithTheirStrand)
    (beside : StepBesideCleanup) (respect : DrainedStepsRespect) : DrainedStepsExchange := by
  intro C P _ c env d d₁ d₂ a b premises good may s₁ s₂
  obtain ⟨liveA, m, x, reach, same, ownA, ownB, ha, labelA, sameX, good₁, ownX⟩ :=
    first (b := b) beside respect premises good s₁ may.1.1 fun e he => (may.2.2.2 e he).1
  have reachX := reach.tail ha
  obtain ⟨_, liveB, y, hb, labelB, sameY⟩ := real beside respect premises good₁ reachX sameX (source_own ownX) s₂
  obtain ⟨w, y', hb', ha', lb, la, _, owners⟩ := DrainedSquare.exchange frame stay premises reach ha hb liveA liveB
    (may.congr labelA.symm labelB.symm)
  have reachW := reach.tail hb'
  obtain ⟨e₁, t₁, distinct₁, sameW⟩ := back beside respect premises good reach same (source_own ownB) liveB hb'
    (lb.trans labelB)
  have ownW : w.cleansNext a.source.concerns = false := entry_stays premises reach hb' may.1.1
    (starts_none (lb.trans labelB) fun e he => (may.2.1.2 e he).1) ownA
  obtain ⟨e₂, t₂, _, sameY'⟩ := back beside respect premises ⟨distinct₁, w, reachW, sameW⟩ reachW sameW
    (source_own ownW) liveA ha' (la.trans labelA)
  exact ⟨e₁, e₂, t₁, t₂, sameY.symm.trans ((owners.drained (cleanable_of_reaches premises (reachX.tail hb))
    (cleanable_of_reaches premises (reachW.tail ha'))).trans sameY')⟩

/-- A drained step that another may pass stays available before and after
it. -/
theorem _root_.Kernel.drainedStepsPass_of (frame : FrameRepeatsRecounted) (stay : EventsStayWithTheirStrand)
    (beside : StepBesideCleanup) (respect : DrainedStepsRespect) : DrainedStepsPass := by
  intro C P _ c env d d₁ a b premises good s₁ may
  obtain ⟨liveA, m, x, reach, same, _, ownB, ha, labelA, sameX, good₁, ownX⟩ :=
    first (b := b) beside respect premises good s₁ may.1.1 fun e he => (may.2.2.2 e he).1
  have reachX := reach.tail ha
  constructor
  · intro d₂ s₂
    obtain ⟨_, liveB, y, hb, labelB, sameY⟩ := real beside respect premises good₁ reachX sameX (source_own ownX) s₂
    obtain ⟨w, hb', lb, ended⟩ := DrainedSquare.before frame stay premises reach ha hb liveA liveB
      (may.congr labelA.symm labelB.symm)
    obtain ⟨e, t, _, sameW⟩ := back beside respect premises good reach same (source_own ownB) liveB hb'
      (lb.trans labelB)
    exact ⟨e, t, (sameW.ended.symm.trans (drain_ended (reach.tail hb'))).trans
      (ended.trans ((drain_ended (reachX.tail hb)).symm.trans sameY.ended))⟩
  · intro e s turn leaves
    have g := cleanable_of_reaches premises reach
    obtain ⟨_, liveB, w, hb, labelB, sameW⟩ := real beside respect premises good reach same (source_own ownB) s
    have eventsA : EventsAlike (stepEvents m x) a.events := labelA.1.2.1
    have eventsB : EventsAlike (stepEvents m w) b.events := labelB.1.2.1
    have hosts : d.hostDone = m.hostDone :=
      ((CleanupOrder.drain_drains g).same.hostDone.trans same.hostDone).symm
    obtain ⟨y, hb', lb, ended⟩ := DrainedSquare.after frame stay premises reach ha hb liveA liveB
      (may.congr labelA.symm labelB.symm)
      (fun i hi => by
        rw [hosts_alike eventsA, hosts_alike eventsB] at hi
        rw [← hosts]
        exact turn i hi)
      fun o ob look shared endsA endsB => by
        rw [ends_of labelA] at endsA ⊢
        rw [ends_of labelB] at endsB ⊢
        exact leaves o ob ((same.objects o).symm.trans (shared_drained g look shared)) shared endsA endsB
    obtain ⟨d₂, t, _, sameY⟩ := back beside respect premises good₁ reachX sameX (source_own ownX) liveB hb'
      (lb.trans labelB)
    exact ⟨d₂, t, (sameY.ended.symm.trans (drain_ended (reachX.tail hb'))).trans
      (ended.trans ((drain_ended (reach.tail hb)).symm.trans sameW.ended))⟩

end Kernel.DrainedExchange
