module

public import Whitefoot.ConcurrencyProof.MemberLineage.Divergence
public import Whitefoot.ConcurrencyProof.MemberLineage.Controls
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.ConcurrencyProof.StrandSteps

/-! # Project the history of a member from its actual birth step -/

@[expose] public section


namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m u : Machine P}
  {x y : StrandId} {k : MemberKey} {st : Strand P}

section Reservations

variable {n : Machine P} {src : StepSource}

/-- Track saved frame metadata against each state of the actual history,
including the interval before a deciding return. -/
structure Tracked (c : C) (env : Env) (last m : Machine P) : Prop where
  state : State c env last m
  ids : (m.strands.map (·.id)).Nodup
  saved : Reservations m

theorem Tracked.initial (c : C) (env : Env) (last : Machine P) :
    Tracked c env last (Machine.start c) := by
  refine ⟨Lineage.initial c env last, by simp [Machine.start, Machine.startAt], ?_⟩
  intro t mem a active
  obtain rfl := List.mem_singleton.mp (List.mem_of_find?_eq_some mem)
  cases active

theorem Tracked.adjacent (h : Tracked c env last m)
    (before : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) :
    (n.strands.map (·.id)).Nodup ∧
    ∀ t ∈ n.strands, ∀ a, t.attempt = some a → SavedBy m t.id a := by
  have kept : (n.strands.map (·.id)).Nodup ∧ OwnStep.AttemptsFrom m n := by
    cases src with
    | strand s =>
      have inv := FrameStep.inv_reaches before (FrameStep.inv_start c)
      have result := (OwnStep.keptWalk c env s).step (.initial s inv h.ids) step
      exact ⟨result.ids, result.attempts⟩
    | host _ | terminate =>
      obtain ⟨ids, prior⟩ := OwnStep.host_records (fun _ e => by cases e) step
      exact ⟨by rw [ids]; exact h.ids, prior⟩
  refine ⟨kept.1, ?_⟩
  intro t mem a active
  obtain ⟨p, old, id, prior⟩ := kept.2 t mem a active
  rw [id]
  rcases Saved.fromStep h.state (st := p) (OwnStep.find?_of_nodup h.ids old) prior active with
    inherited | fresh
  · exact h.saved p (OwnStep.find?_of_nodup h.ids old) a inherited
  · exact fresh

theorem Tracked.advance (h : Tracked c env last m)
    (before : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (advance : Advance c env last m n src.concerns) : Tracked c env last n := by
  obtain ⟨ids, prior⟩ := h.adjacent before step
  refine ⟨advance.state, ids, ?_⟩
  intro t mem a active
  exact (prior t (List.mem_of_find?_eq_some mem) a active).move advance.growth

theorem Tracked.interval (h : Tracked c env last m) (steps : Preserves c env last)
    (before : Reaches c env (Machine.start c) m) (path : Reaches c env m n)
    (after : Reaches c env n last) : Tracked c env last n := by
  induction path with
  | refl => exact h
  | step a b d src step rest ih =>
    have next := steps a b src before step (append rest after) h.state
    exact ih (h.advance before step next) (append before (.step a b b src step (.refl b))) after

theorem Tracked.decide (h : Tracked c env last m)
    (before : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (decision : Decides c env last m n st) : Tracked c env last n := by
  obtain ⟨u, f, g, gs, results, eff, b, w, a, r, ret, q⟩ := decision
  have saved := h.saved st r.turn.get a ret.active
  obtain ⟨state, prior⟩ := r.guardState h.saved ret q (r.windowOwners b) saved.saved
  exact ⟨state, (h.adjacent before step).1, prior⟩

variable {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}

theorem Tracked.step (h : Tracked c env last m)
    (rows : RowsStayLocalIn c env last) (sites : SitesFaithfulIn c J V den env last)
    (choice : PermittedChoice J V env) (live : last.ended = none)
    (before : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (after : Reaches c env n last) : Tracked c env last n := by
  cases src with
  | strand s =>
    obtain ⟨t, id, turn⟩ := turnOfStep (s := s) h.state before step after
    subst s
    rcases turn.scheduledCases rows sites choice live step with ordinary | ⟨_, _, ret⟩
    · exact h.advance before step ordinary
    · exact h.decide before step ret
  | host s => exact h.advance before step (production (s := s) rows h.state before step after)
  | terminate =>
    have openEnd := openOfReaches after live
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    cases openEnd

/-- Each prefix retains the actual launch witnesses of its live members.
A deciding return may erase completed members before the next prefix. -/
theorem trackedPrefix (rows : RowsStayLocalIn c env last)
    (sites : SitesFaithfulIn c J V den env last) (choice : PermittedChoice J V env)
    (live : last.ended = none) (path : PassesThrough c env last n) :
    Tracked c env last n := by
  have along : ∀ m, Tracked c env last m → Reaches c env (Machine.start c) m →
      Reaches c env m n → Reaches c env n last → Tracked c env last n := by
    clear path
    intro m h before steps after
    induction steps with
    | refl => exact h
    | step a b d src step rest ih =>
      have next := h.step rows sites choice live before step (append rest after)
      exact ih next (append before (.step a b b src step (.refl b))) after
  exact along _ (Tracked.initial c env last) (.refl _) path.1 path.2

end Reservations

section Installation

variable {n : Machine P} {src : StepSource}

/-- The launch event belongs to the step entering the left endpoint.
A later start with the same number belongs to another installation. -/
def SameInstallation (m n : Machine P) (y : StrandId) : Prop :=
  ∀ e ∈ stepEvents m n, e.kind ≠ .start y

theorem traceAlong (inv : FrameStep.Inv m) (path : Reaches c env m n) :
    m.trace.toList <+: n.trace.toList := by
  induction path with
  | refl => exact ⟨[], List.append_nil _⟩
  | step a b d src step _ ih =>
    have first := FrameStep.stepAt_rel inv step
    exact first.trace.trans (ih first.now)

theorem SameInstallation.split (same : SameInstallation m n y)
    (inv : FrameStep.Inv m) (first : Reaches c env m u) (rest : Reaches c env u n) :
    SameInstallation m u y ∧ SameInstallation u n y := by
  obtain ⟨es, ext⟩ := traceAlong (FrameStep.inv_reaches first inv) rest
  have events : stepEvents u n = es := by
    unfold stepEvents
    rw [← ext, show u.trace.size = u.trace.toList.length by simp, List.drop_left]
  have joined := FrameStep.stepEvents_extend (n := n) (traceAlong inv first) ext.symm
  rw [← events] at joined
  unfold SameInstallation at same
  rw [joined] at same
  exact ⟨fun e he => same e (List.mem_append_left _ he), fun e he => same e (List.mem_append_right _ he)⟩

private theorem active_source (step : stepAt c env m src = some n)
    (own : y = src.concerns) (live : Active n y) : Active m y := by
  subst y
  cases src with
  | strand s =>
    change stepBy c env m s = some n at step
    have run := scheduled step
    unfold stepStrand at run
    split at run
    · cases run
    · split at run
      · cases run
      · rename_i t get
        split at run
        · cases run
        · rename_i ok
          exact ⟨t, get, by simpa using ok⟩
  | host s =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i t get
    split at step <;> try contradiction
    split at step <;> try contradiction
    rename_i ok
    exact ⟨t, get, by simpa using (Bool.and_eq_true_iff.mp ok).1⟩
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact live

theorem SameInstallation.active (same : SameInstallation m n y)
    (inv : FrameStep.Inv m) (path : Reaches c env m n) (live : Active n y) : Active m y := by
  induction path with
  | refl => exact live
  | step a b d src step rest ih =>
    have first := FrameStep.stepAt_rel inv step
    obtain ⟨here, later⟩ := same.split inv (.step a b b src step (.refl _)) rest
    have current := ih later first.now live
    by_cases own : y = src.concerns
    · exact active_source step own current
    obtain ⟨t, get, unfinished⟩ := current
    by_cases eq : b.strand? y = a.strand? y
    · exact ⟨t, eq.symm.trans get, unfinished⟩
    obtain ⟨_, e, he, kind⟩ := first.records.started own eq get
    exact False.elim (here e he kind)

/-- Counts at two cuts compare within an installation. A later launch
of the same id starts a fresh count and is excluded by the trace. -/
theorem SameInstallation.steps {t : Strand P} (same : SameInstallation m n y)
    (reach : Reaches c env (Machine.start c) m) (path : Reaches c env m n)
    (get : m.strand? y = some st) (now : n.strand? y = some t)
    (live : t.completed = false) : st.steps ≤ t.steps := by
  induction path generalizing st with
  | refl =>
    obtain rfl := Option.some.inj (get.symm.trans now)
    exact Nat.le_refl _
  | step a b d src step rest ih =>
    have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
    have later := (same.split inv (.step a b b src step (.refl _)) rest).2
    have next := reach.tail step
    obtain ⟨v, found, _⟩ := later.active (FrameStep.stepAt_rel inv step).now rest ⟨t, now, live⟩
    obtain ⟨w, hw, le⟩ := StrandSteps.stepCount reach step get (by
      intro _ missing
      rw [found] at missing
      cases missing)
    exact Nat.le_trans le (ih later next hw now)

/-- A scheduled turn inside a surviving installation strictly advances
the count, even when the turn itself released a guard reservation. -/
theorem SameInstallation.afterTurn {t : Strand P} (same : SameInstallation u n y)
    (reach : Reaches c env (Machine.start c) m) (turn : stepBy c env m y = some u)
    (path : Reaches c env u n) (get : m.strand? y = some st)
    (now : n.strand? y = some t) (live : t.completed = false) (open_ : n.ended = none) :
    st.steps < t.steps := by
  rcases StrandSteps.ownCount reach turn get with ended | ⟨v, found, inc⟩
  · rw [openOfReaches path open_] at ended
    cases ended
  · have le := same.steps (reach.tail (s := .strand y) turn) path found now live
    omega

/-- The only way to lose a member key is to remove the whole subtree.
In particular no ancestor of a surviving strand loses its key. -/
theorem key_survives (records : StepRecords m n src.concerns) (present : Present n y)
    (pre : x <+: y) (old : (x, k) ∈ m.members) : (x, k) ∈ n.members := by
  rcases records with h | ⟨v, t, z, a, h, _, _, ready, idz, _, _, _, _, rfl⟩
  · exact h.2.2.2 _ old
  have outside : a.child y = false := by
    by_cases eq : y = z.id
    · rw [eq, idz]
      simp only [GuardAttempt.canRetire, Bool.and_eq_true, Bool.not_eq_true'] at ready
      exact ready.1.1.1.2
    obtain ⟨w, hw⟩ := present
    rw [FrameStep.strand?_setStrand_other _ eq, StepWalk.strand_retire] at hw
    cases hit : a.child y with
    | false => rfl
    | true => simp [hit] at hw
  have keep : a.child x = false := by
    cases hit : a.child x with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (outside.symm.trans (StepWalk.child_below hit pre)))
  change (x, k) ∈ v.members.filter (fun d => !a.child d.1)
  exact List.mem_filter.mpr ⟨h.2.2.2 _ old, by simp [keep]⟩

theorem SameInstallation.key (same : SameInstallation m n y)
    (inv : FrameStep.Inv m) (path : Reaches c env m n) (live : Active n y)
    (pre : x <+: y) (old : (x, k) ∈ m.members) : (x, k) ∈ n.members := by
  induction path with
  | refl => exact old
  | step a b d src step rest ih =>
    have first := FrameStep.stepAt_rel inv step
    have later := (same.split inv (.step a b b src step (.refl _)) rest).2
    have now := later.active first.now rest live
    exact ih later first.now live (key_survives (src := src) first.records now.present pre old)

/-- Distinguish an earlier launch with reused numbers from the current
one by a concrete event. In the uninterrupted case both the member and
its enclosing keys were present throughout the interval. -/
theorem installation_history (birth : MemberStart c env n y k m) (live : Active n y) :
    (∃ e ∈ stepEvents m n, e.kind = .start y) ∨
    (SameInstallation m n y ∧ ∀ u, Reaches c env m u → Reaches c env u n →
      Active u y ∧ ∀ z l, z <+: y → (z, l) ∈ m.members → (z, l) ∈ u.members) := by
  by_cases fresh : ∃ e ∈ stepEvents m n, e.kind = .start y
  · exact .inl fresh
  have same : SameInstallation m n y := fun e he h => fresh ⟨e, he, h⟩
  obtain ⟨before, s, path, launch, _⟩ := birth
  have inv := (FrameStep.stepAt_rel (c := c) (src := .strand s)
    (FrameStep.inv_reaches path (FrameStep.inv_start c)) (env := env) launch).now
  refine .inr ⟨same, ?_⟩
  intro u first rest
  obtain ⟨early, late⟩ := same.split inv first rest
  have active := late.active (FrameStep.inv_reaches first inv) rest live
  exact ⟨active, fun _ _ pre old => early.key inv first active pre old⟩

/-- A waiting starter cannot execute, produce a host result or be
retired while a listed member is active. This uses the actual scheduler,
including steps of a strand outside the waiting subtree. -/
theorem blocked_lookup {parent : Strand P} {ids : List StrandId}
    {cells : List Cell} {pt : P} (inv : FrameStep.Inv m)
    (step : stepAt c env m src = some n) (get : m.strand? parent.id = some parent)
    (open_ : parent.completed = false) (pending : parent.pending = [])
    (mode : parent.mode = .joining ids cells pt) (listed : y ∈ ids)
    (live : Active m y) : n.strand? parent.id = some parent := by
  by_cases own : parent.id = src.concerns
  · cases src with
    | strand s =>
      change parent.id = s at own
      subst s
      have run := scheduled (c := c) (env := env) (s := parent.id) (m := m) (n := n) step
      cases waiting : waitingAtJoin m ids with
      | none => exact False.elim (clear waiting y listed live)
      | some z =>
        unfold stepStrand at run
        split at run
        · cases run
        · rw [get] at run
          simp only [open_, Bool.false_eq_true, ↓reduceIte] at run
          split at run
          · cases run
          · simp [pending, mode, waiting, Yields] at run
    | host s =>
      change parent.id = s at own
      subst s
      simp [stepAt, produceStep, get, mode] at step
    | terminate =>
      simp only [stepAt] at step
      split at step <;> try contradiction
      unfold terminateStep at step
      split at step <;> try contradiction
      split at step <;> try contradiction
      cases step
      exact get
  exact ((FrameStep.stepAt_rel inv step).records.active own get open_).trans get

theorem SameInstallation.suspended {parent : Strand P} {ids : List StrandId}
    {cells : List Cell} {pt : P} (same : SameInstallation m n y)
    (inv : FrameStep.Inv m) (path : Reaches c env m n) (live : Active n y)
    (get : m.strand? parent.id = some parent) (open_ : parent.completed = false)
    (pending : parent.pending = []) (mode : parent.mode = .joining ids cells pt)
    (listed : y ∈ ids) : n.strand? parent.id = some parent := by
  induction path with
  | refl => exact get
  | step a b d src step rest ih =>
    have first := FrameStep.stepAt_rel inv step
    have here : Reaches c env a b := .step a b b src step (.refl _)
    have later := (same.split inv here rest).2
    have now := same.active inv (append here rest) live
    exact ih later first.now live (blocked_lookup inv step get open_ pending mode listed now)

theorem Waiting.alongInstallation {b : MemberSite P} {parent t : Strand P}
    {ids : List StrandId} (wait : Waiting b m st parent ids)
    (same : SameInstallation m n st.id) (inv : FrameStep.Inv m)
    (path : Reaches c env m n) (live : Active n st.id)
    (member : st.member = true) (child : Continues st t) :
    Waiting b n t parent ids := by
  have held := same.suspended inv path live wait.atParent wait.active wait.pending wait.mode wait.listed
  rw [foundId wait.lookup] at held
  exact wait.ofLookup held member child

section MemberInterval

variable {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : CellDomain} {t : Strand P}

/-- Only the final test of a call guard needs additional locality.
Check the header at its original wait, including when the deciding
return runs after nested calls or an unrelated retry. -/
def WaitReads (c : C) (env : Env) (last : Machine P) : Prop :=
  ∀ m s a u, Reaches c env m last → GuardSavedAt c env m s a u → ReadsResult a

theorem outsideStep (facts : MemberFacts c env J V den T last)
    (running : last.ended = none) (tests : WaitReads c env last)
    (before : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (after : Reaches c env n last) (live : Active m y) (outside : ¬ y <+: m.originOf src.concerns) :
    Protected m n y := by
  have rest := Reaches.step m n last src step after
  have state := (trackedPrefix facts.faithful.stayLocal facts.faithful.sites facts.permitted
    running ⟨before, rest⟩).state
  cases src with
  | strand s =>
    obtain ⟨t, idEq, turn⟩ := turnOfStep (s := s) state before step after
    subst s
    rcases turn.scheduledCases facts.faithful.stayLocal facts.faithful.sites facts.permitted
        running step with ordinary | ⟨_, _, decision⟩
    · exact ordinary.protect y live outside
    refine decision.protect ?_ live ?_
    · intro a active
      obtain ⟨u, wait⟩ := before.savedCaller t (List.mem_of_find?_eq_some turn.get) a active
      exact tests m t.id a u rest wait
    · change ¬ y <+: m.originOf t.id at outside
      unfold Machine.originOf at outside
      rw [turn.get] at outside
      exact outside
  | host s =>
    exact (production (s := s) facts.faithful.stayLocal state before step after).protect y live outside
  | terminate =>
    have openEnd := openOfReaches after running
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    cases openEnd

/-- Private bindings remain protected at every cut of the current
installation, without requiring completed siblings to survive. -/
theorem SameInstallation.protectedAt (same : SameInstallation m last y)
    (facts : MemberFacts c env J V den T last) (running : last.ended = none)
    (tests : WaitReads c env last) (before : Reaches c env (Machine.start c) m)
    (live : Active last y) (path : Reaches c env m u) (step : stepAt c env u src = some n)
    (after : Reaches c env n last) (outside : ¬ y <+: u.originOf src.concerns) :
    Protected u n y := by
  have inv := FrameStep.inv_reaches before (FrameStep.inv_start c)
  have rest := Reaches.step u n last src step after
  have active := (same.split inv path rest).2.active (FrameStep.inv_reaches path inv) rest live
  exact outsideStep facts running tests (append before path) step after active outside

/-- A deciding return can remove keys but cannot be mistaken for a
launch, even when the same key was present in an earlier attempt. -/
theorem Decides.keys (decision : Decides c env last m n st) :
    ∀ d ∈ n.members, d ∈ m.members := by
  obtain ⟨u, f, g, gs, results, eff, b, w, a, r, ret, q⟩ := decision
  obtain ⟨answer, reads, _, run⟩ := ret.decision
  have emit : ∀ (v : Machine P) s ks, (v.emit s ks).members = v.members := by
    intro v s ks
    unfold Machine.emit
    split <;> rfl
  have keys : (guardCut w st.id a reads).members = m.members := by
    rw [guardCut, emit]
    change w.members = _
    rw [q.members]
    change (u.emit st.id (activationEnd u f.act)).members = _
    rw [emit, r.quiet.members]
  intro d mem
  simp only [settleGuard] at run
  split at run
  · simp only [Yields] at run
    rw [run] at mem
    change d ∈ ((guardCut w st.id a reads).emit st.id (a.header.effects a.target)).members at mem
    rw [emit, keys] at mem
    exact mem
  · split at run
    · simp only [Yields] at run
      rw [run] at mem
      change d ∈ (guardCut w st.id a reads).members.filter (fun e => !a.child e.1) at mem
      rw [← keys]
      exact (List.mem_filter.mp mem).1
    · cases run

/-- Recover the launch at its own historical cut without requiring its
member to survive to the end of the execution. -/
theorem launchAtBirth (facts : MemberFacts c env J V den T last)
    (running : last.ended = none) (birth : MemberStart c env last y k m) :
    ∃ b : MemberSite P, b.Occurs c env last ∧ b.start = m ∧ b.Starts y k := by
  obtain ⟨u, s, before, step, after, absent, present, taken⟩ := birth
  have state := (trackedPrefix (n := u) facts.faithful.stayLocal facts.faithful.sites
    facts.permitted running ⟨before, .step _ _ _ (.strand s) step after⟩).state
  obtain ⟨t, id, turn⟩ := turnOfStep (s := s) state before step after
  rcases turn.scheduledCases facts.faithful.stayLocal facts.faithful.sites facts.permitted
      running (by rw [id]; exact step) with ordinary | ⟨_, _, decision⟩
  · exact ordinary.born y k ⟨present, taken⟩ absent
  · exact False.elim (absent (decision.keys _ present))

/-- On its own turn a member has the ordinary update. On another turn
its live record survives even a retry by the other strand. -/
theorem member_continues (facts : MemberFacts c env J V den T last)
    (running : last.ended = none) (state : State c env last m)
    (before : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (after : Reaches c env n last) (get : m.strand? y = some st)
    (member : st.member = true) (live : st.completed = false) :
    ∃ v, n.strand? y = some v ∧ Continues st v := by
  by_cases own : y = src.concerns
  · subst y
    cases src with
    | strand s =>
      obtain ⟨x, id, turn⟩ := turnOfStep (s := s) state before step after
      have found : m.strand? s = some x := by rw [← id]; exact turn.get
      change m.strand? s = some st at get
      obtain rfl := Option.some.inj (found.symm.trans get)
      have adv := turn.memberAdvance facts.faithful.stayLocal facts.faithful.sites
        facts.permitted running (by rw [id]; exact step) (.inr member)
      exact adv.strand _ _ get
    | host s =>
      exact (production facts.faithful.stayLocal state before step after).strand _ _ get
    | terminate =>
      have openEnd := openOfReaches after running
      simp only [stepAt] at step
      split at step <;> try contradiction
      unfold terminateStep at step
      split at step <;> try contradiction
      split at step <;> try contradiction
      cases step
      cases openEnd
  · have records := frameRecords _ _ c env m n src before step
    exact ⟨st, (records.active own get live).trans get, .refl _⟩

/-- Induct over the uninterrupted part of the actual execution. Only
the member's record travels through the interval. -/
theorem SameInstallation.continues (same : SameInstallation m n y)
    (facts : MemberFacts c env J V den T last) (running : last.ended = none)
    (before : Reaches c env (Machine.start c) m) (path : Reaches c env m n)
    (after : Reaches c env n last) (get : m.strand? y = some st)
    (member : st.member = true) (live : Active n y) :
    ∃ v, n.strand? y = some v ∧ Continues st v := by
  induction path generalizing st with
  | refl => exact ⟨_, get, .refl _⟩
  | step a b d src step rest ih =>
    have inv := FrameStep.inv_reaches before (FrameStep.inv_start c)
    have here : Reaches c env a b := .step a b b src step (.refl _)
    have later := (same.split inv here rest).2
    have span := append here rest
    obtain ⟨x, hx, ready⟩ := same.active inv span live
    cases Option.some.inj (hx.symm.trans get)
    have state := (trackedPrefix (n := a) facts.faithful.stayLocal facts.faithful.sites
      facts.permitted running ⟨before, append span after⟩).state
    obtain ⟨v, hv, kept⟩ := member_continues facts running state before step (append rest after)
      get member ready
    obtain ⟨w, hw, lastStep⟩ := ih later (append before here) after hv (kept.member.trans member) live
    exact ⟨w, hw, kept.trans lastStep⟩

theorem Waiting.current {b : MemberSite P} {parent : Strand P} {ids : List StrandId}
    (wait : Waiting b m st parent ids) (same : SameInstallation m n st.id)
    (facts : MemberFacts c env J V den T last) (running : last.ended = none)
    (before : Reaches c env (Machine.start c) m) (path : Reaches c env m n)
    (after : Reaches c env n last) (get : m.strand? st.id = some st)
    (member : st.member = true) (now : n.strand? st.id = some t)
    (live : t.completed = false) :
    Waiting b n t parent ids ∧ t.reach = st.reach := by
  have active : Active n st.id := ⟨t, now, live⟩
  obtain ⟨v, hv, kept⟩ := same.continues facts running before path after get member active
  cases Option.some.inj (hv.symm.trans now)
  exact ⟨wait.alongInstallation same (FrameStep.inv_reaches before (FrameStep.inv_start c))
    path active member kept, kept.inheritReach member⟩

/-- An ancestor may itself be a member. Its activity at every cut
suffices to transport the waiting relationship to its own starter. -/
theorem Waiting.through {b : MemberSite P} {parent : Strand P} {ids : List StrandId}
    (wait : Waiting b m st parent ids)
    (facts : MemberFacts c env J V den T last) (running : last.ended = none)
    (before : Reaches c env (Machine.start c) m) (path : Reaches c env m n)
    (after : Reaches c env n last) (get : m.strand? y = some st) (member : st.member = true)
    (alive : ∀ u, Reaches c env m u → Reaches c env u n → Active u y) :
    ∃ v, n.strand? y = some v ∧ Waiting b n v parent ids ∧ v.reach = st.reach := by
  induction path generalizing st with
  | refl => exact ⟨st, get, wait, rfl⟩
  | step a d z src step rest ih =>
    have first : Reaches c env a d := .step a d d src step (.refl _)
    have full := append first rest
    have now := alive a (.refl _) full
    obtain ⟨w, hw, ready⟩ := now
    cases Option.some.inj (hw.symm.trans get)
    have state := (trackedPrefix (n := a) facts.faithful.stayLocal facts.faithful.sites
      facts.permitted running ⟨before, append full after⟩).state
    obtain ⟨v, hv, keep⟩ := member_continues facts running state before step
      (append rest after) get member ready
    have held := blocked_lookup (FrameStep.inv_reaches before (FrameStep.inv_start c))
      step wait.atParent wait.active wait.pending wait.mode wait.listed
      (by rw [foundId get]; exact alive a (.refl _) full)
    rw [foundId wait.lookup] at held
    obtain ⟨t, ht, waiting, reach⟩ := ih (wait.ofLookup held member keep) (append before first)
      after hv (keep.member.trans member) (fun u p => alive u (append first p))
    exact ⟨t, ht, waiting, reach.trans (keep.inheritReach member)⟩

/-- Intermediate records of the current installation, even across
deciding returns in other subtrees. -/
theorem SameInstallation.liveAt (same : SameInstallation m last y)
    (facts : MemberFacts c env J V den T last) (running : last.ended = none)
    (before : Reaches c env (Machine.start c) m) (get : last.strand? y = some st)
    (live : st.completed = false) (key : Taken m y k)
    (path : Reaches c env m u) (rest : Reaches c env u last) :
    ∃ t, u.strand? y = some t ∧ t.completed = false ∧ t.reach = st.reach ∧
      (∀ f ∈ t.frames, y <+: f.act.1 ∧ f.act ∈ u.store.acts) ∧
      (∀ o ∈ t.reach.holding, ∃ h ∈ u.strands, h.id <+: y ∧ o ∈ h.holding) := by
  have inv := FrameStep.inv_reaches before (FrameStep.inv_start c)
  obtain ⟨early, late⟩ := same.split inv path rest
  have active : Active last y := ⟨_, get, live⟩
  have here := late.active (FrameStep.inv_reaches path inv) rest active
  have state := (trackedPrefix facts.faithful.stayLocal facts.faithful.sites facts.permitted
    running ⟨append before path, rest⟩).state
  have taken : Taken u y k := ⟨early.key inv path here (self _) key.1, key.2⟩
  obtain ⟨t, ht, ready⟩ := here
  obtain ⟨v, hv, keep⟩ := late.continues facts running (append before path) rest (.refl _)
    ht (state.member ht taken) active
  cases Option.some.inj (hv.symm.trans get)
  refine ⟨t, ht, ready, (keep.inheritReach (state.member ht taken)).symm, ?_, ?_⟩
  · intro f hf
    have frm := (state.get ht).stack.frame f hf
    rw [← foundId ht]
    exact ⟨frm.act.under, frm.live⟩
  · rw [← foundId ht]
    exact state.holder (lookupSelf ht) ready

theorem SameInstallation.ancestors (same : SameInstallation m last y)
    (facts : MemberFacts c env J V den T last) (running : last.ended = none)
    (before : Reaches c env (Machine.start c) m) (path : Reaches c env m last)
    (get : last.strand? y = some st) (live : st.completed = false) (key : Taken m y k)
    (z : StrandId) (l : MemberKey) (record : (z, l) ∈ m.members) (tk : l.taken = true)
    (pre : z <+: y) :
    ∃ b : MemberSite P, b.Occurs c env last ∧ b.Starts z l ∧ Reaches c env b.start m ∧
      ∀ u, Reaches c env m u → Reaches c env u last → b.Joining u z st.reach := by
  have state := (trackedPrefix facts.faithful.stayLocal facts.faithful.sites facts.permitted
    running ⟨before, path⟩).state
  obtain ⟨child, hc, ready, reach, _⟩ :=
    same.liveAt (u := m) facts running before get live key (.refl _) path
  obtain ⟨t, b, parent, ids, ht, _, occurs, starts, since, wait, suffix⟩ :=
    state.ancestor (lookupSelf hc) ready (x := z) (k := l) ⟨record, tk⟩
      (by rw [foundId hc]; exact pre)
  have marked := state.member ht (k := l) ⟨record, tk⟩
  have inv := FrameStep.inv_reaches before (FrameStep.inv_start c)
  have active : ∀ u, Reaches c env m u → Reaches c env u last → Active u z := by
    intro u early late
    have atU := (trackedPrefix facts.faithful.stayLocal facts.faithful.sites facts.permitted
      running ⟨append before early, late⟩).state
    obtain ⟨d, hd, unfinished, _⟩ := same.liveAt facts running before get live key early late
    have kept := (same.split inv early late).1.key inv early ⟨_, hd, unfinished⟩ pre record
    obtain ⟨v, _, _, _, hv, open_, _⟩ := atU.ancestor (lookupSelf hd) unfinished
      (x := z) (k := l) ⟨kept, tk⟩ (by rw [foundId hd]; exact pre)
    exact ⟨v, hv, open_⟩
  refine ⟨b, occurs, starts, since, ?_⟩
  intro u early late
  obtain ⟨v, hv, held, eq⟩ := wait.through facts running before early late ht marked
    (fun w p q => active w p (append q late))
  obtain ⟨w, hw, unfinished⟩ := active u early late
  cases Option.some.inj (hw.symm.trans hv)
  have atU := (trackedPrefix facts.faithful.stayLocal facts.faithful.sites facts.permitted
    running ⟨append before early, late⟩).state
  apply held.joining atU hw unfinished
  rw [← reachRedirect v, eq, reachRedirect, ← reach, reachRedirect]
  exact suffix

end MemberInterval

end Installation

/-- At each point of the interval, recover the same unfinished member,
with its reach at the right endpoint. -/
theorem Span.unfinished (path : Span m u) (get : m.strand? x = some st)
    (mem : st.member = true) (live : Active u x) :
    ∃ t, u.strand? x = some t ∧ t.completed = false ∧ t.reach = st.reach := by
  obtain ⟨t, ht, ct⟩ := path.strand _ _ get
  obtain ⟨v, hv, ready⟩ := live
  cases Option.some.inj (ht.symm.trans hv)
  exact ⟨t, ht, ready, ct.inheritReach mem⟩

theorem Preserves.history (steps : Preserves c env last)
    (running : last.ended = none) (get : last.strand? y = some st)
    (live : st.completed = false) (birth : MemberStart c env last y k m) :
    MemberHistory c env m last y k st := by
  have original := birth
  obtain ⟨before, s, reached, run, endPath, absent, present, taken⟩ := birth
  have first := steps before m (.strand s) reached run endPath
    (steps.state ⟨reached, .step _ _ _ (.strand s) run endPath⟩)
  have launched := first.born y k ⟨present, taken⟩ absent
  have h := first.state
  have start := append reached (.step _ _ _ (.strand s) run (.refl _))
  have all := (steps.interval start h endPath (.refl _)).2
  obtain ⟨child, hc, member⟩ := h.taken _ _ ⟨present, taken⟩
  have idChild := foundId hc
  have unfinished := all.live hc ⟨_, get, live⟩
  have same : st.reach = child.reach := by
    obtain ⟨t, ht, keep⟩ := all.strand _ _ hc
    cases Option.some.inj (get.symm.trans ht)
    exact keep.inheritReach member
  have middle : ∀ u, Reaches c env m u → Reaches c env u last →
      State c env last u ∧ Span m u ∧ Active u y := by
    intro u path rest
    obtain ⟨hu, span⟩ := steps.interval start h path rest
    have later := (steps.interval (append start path) hu rest (.refl _)).2
    obtain ⟨d, hd, _⟩ := span.strand _ _ hc
    exact ⟨hu, span, d, hd, later.live hd ⟨_, get, live⟩⟩
  refine ⟨original, get, live, running, launched, ?_, ?_, ?_⟩
  · intro z l record tk pre
    obtain ⟨t, b, p, ids, ht, _, occurs, starts, since, wait, suffix⟩ :=
      h.ancestor (lookupSelf hc) unfinished (x := z) (k := l) ⟨record, tk⟩
        (by rw [idChild]; exact pre)
    refine ⟨b, occurs, starts, since, ?_⟩
    intro u path rest
    obtain ⟨hu, span, alive⟩ := middle u path rest
    obtain ⟨d, hd, ready, _⟩ := span.unfinished hc member alive
    have record' : Taken u z l := ⟨span.records _ record, tk⟩
    obtain ⟨w, _, _, _, hw, current, _⟩ :=
      hu.ancestor (lookupSelf hd) ready record' (by rw [foundId hd]; exact pre)
    have marked := h.member ht (k := l) ⟨record, tk⟩
    have stable := span.waiting t p ids b (lookupSelf ht) marked wait w
      (by rw [foundId ht]; exact hw) current
    obtain ⟨w', hw', kept⟩ := span.strand _ _ ht
    cases Option.some.inj (hw.symm.trans hw')
    apply stable.joining hu hw current
    rw [← reachRedirect w, kept.inheritReach marked, reachRedirect, same, reachRedirect]
    exact suffix
  · intro u path rest
    obtain ⟨hu, span, active⟩ := middle u path rest
    obtain ⟨t, ht, ready, eq⟩ := span.unfinished hc member active
    have ok := hu.get ht
    refine ⟨t, ht, ready, eq.trans same.symm, ?_, ?_⟩
    · intro f hf
      have frm := ok.stack.frame f hf
      rw [← foundId ht]
      exact ⟨frm.act.under, frm.live⟩
    · rw [← foundId ht]
      exact hu.holder (lookupSelf ht) ready
  · intro u v r path step tail outside
    obtain ⟨hu, span, active⟩ := middle u path (.step _ _ _ _ step tail)
    have a := steps u v r (append start path) step tail hu
    exact ⟨steps.divergence h hu endPath span a hc unfinished active outside,
      a.protect y active outside⟩

end Kernel.Lineage
