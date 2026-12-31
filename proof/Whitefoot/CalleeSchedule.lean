module

public import Whitefoot.CalleeWork

/-! # The control that installed an outstanding operation -/

@[expose] public section


namespace Kernel.CalleeRows

open FrameStep StrandOrigins

variable {c : Started SiteCode} {E : Env → Prop} {s y : StrandId} {a : ActId}
  {x X : Strand SourcePt} {v : Option Kernel.Begun}

/-- A transfer leaves the retiring activation's releases and final drop
beside a new head. No other queued control replaces the head. -/
def QueueSource (st : Strand SourcePt) (f : Frame SourcePt) (fs : Frames)
    (ctl : Control SourcePt) (X : Strand SourcePt) (m : Machine SourcePt) : Prop :=
  X.frames = [] ∨ (∃ g, X.frames = g :: fs ∧ g.act = f.act) ∨
    ∃ entry args rel, ∃ g : Frame SourcePt, ctl = .tail entry args rel ∧ X.frames = g :: fs ∧
      g.point = entry ∧ g.dests = f.dests ∧ ¬ Allocated m g.act ∧
      X.pending = (rel.map fun p => Pending.release (st.reached p.1) p.2) ++ [.drop f.act]

inductive Scheduled (st : Strand SourcePt) (f : Frame SourcePt) (fs : Frames)
    (ctl : Control SourcePt) (X : Strand SourcePt) (m u : Machine SourcePt) : Prop where
  | queue (run : X.mode = .run) (source : QueueSource st f fs ctl X m)
  | join (q) (is : ctl = .join q) (mode : X.mode = .joining f.children [] q) (empty : X.pending = [])
  | one (d q z) (is : ctl = .joinOne d q) (kid : z ∈ f.children)
      (mode : X.mode = .joining [z] [] q) (empty : X.pending = [])
  | group (es cells q) (is : ctl = .overlap es cells q)
      (mode : X.mode = .joining (startMembers (Launch.incrementSite u f.origin) st.id f.origin
        (u.counts f.origin).sites cells st.reach 0 es).2 cells q) (empty : X.pending = [])
  | host (fn args d ws q k) (is : ctl = .host fn args true d ws q)
      (mode : X.mode = .host k d ws q none) (empty : X.pending = [])
  | atomic (o hd q) (is : ctl = .atomicBegin o hd q) (mode : X.mode = .atomic o hd [] q)
      (empty : X.pending = [])

private theorem schedule {m n u : Machine SourcePt} {env : Env} {st : Strand SourcePt}
    {f : Frame SourcePt} {fs : Frames} {ctl : Control SourcePt} {accs : List Access} {eff e : List Effect}
    {windows : List (ActId × List WindowExtent)} (look : u.strand? s = some st) (run : st.mode = .run) (empty : st.pending = [])
    (counts : u.counts f.origin = m.counts f.origin)
    (out : n.strand? s = some X)
    (ok : applyControl env u {st with steps := st.steps + 1, windows} f fs ctl accs eff = .next n e)
    (busy : Busy X) : Scheduled st f fs ctl X m u := by
  have id := found_id look
  have set : ∀ {Z : Strand SourcePt}, n.strands = Strands.setL u.strands Z → Z.id = s → X = Z :=
    fun sh h => Option.some.inj (out.symm.trans (ReplaySteps.found look h sh))
  have skip : n.strands = u.strands → False := by
    intro eq
    have same := Option.some.inj (out.symm.trans ((strand?_same eq s).trans look))
    subst X
    exact busy.elim (· empty) (· run)
  have plain : ∀ {Z : Strand SourcePt}, n.strands = Strands.setL u.strands Z → Z.id = s →
      Z.mode = .run → Z.pending = [] → False := by
    intro Z eq same mode owes
    rw [set eq same] at busy
    exact busy.elim (· owes) (· mode)
  have appended : ∀ {Z : Strand SourcePt} {more : List (Strand SourcePt)},
      n.strands = Strands.setL (u.strands ++ more) Z → Z.id = s → X = Z := by
    intro Z more sh h
    have pre := append_lookup (n := {u with strands := u.strands ++ more}) (more := more) rfl look
    exact Option.some.inj (out.symm.trans (ReplaySteps.found pre h sh))
  cases ctl with
  | goto _ => exact (plain (Strands.goto_strands ok) id run empty).elim
  | call _ _ _ _ => exact (plain (Strands.call_strands ok) id run empty).elim
  | ret _ =>
    rcases Strands.ret_strands ok with same | ⟨_, _, _, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, _, _, eq⟩
    · exact (skip same).elim
    · exact (plain eq id run empty).elim
    · rw [set eq id]; exact .queue run (.inl rfl)
    · exact (plain eq id run empty).elim
  | tail entry args rel =>
    rw [set (Strands.tail_strands ok) id]
    refine .queue run (.inr (.inr ⟨entry, args, rel, _, rfl, rfl, rfl, rfl, ?_, ?_⟩))
    · intro al
      have bad : (u.counts f.origin).acts < (m.counts f.origin).acts := al.1
      rw [counts] at bad
      exact Nat.lt_irrefl _ bad
    · simp [empty, List.map_map, Function.comp_def]
      intros; rfl
  | start _ _ _ _ _ =>
    obtain ⟨z, eq, _⟩ := Strands.start_strands ok
    rw [appended eq id] at busy
    exact (busy.elim (· empty) (· run)).elim
  | join q =>
    rw [set (Strands.join_strands ok) id]
    exact .join q rfl rfl empty
  | joinOne d q =>
    obtain ⟨z, _, kid, _, _, eq⟩ := Strands.joinOne_strands ok
    rw [set eq id]
    exact .one d q z rfl kid rfl empty
  | overlap es cells q =>
    cases choice : env.overlap f.origin (u.counts f.origin).sites with
    | false => exact (plain (ReplaySteps.inOrder_strands choice ok) id run empty).elim
    | true =>
      simp only [applyControl, choice, ↓reduceIte] at ok
      cases ok
      obtain ⟨more, wide, _⟩ := FrameReach.startMembers_strands st.id f.origin
        (u.counts f.origin).sites cells st.reach es (Launch.incrementSite u f.origin) 0
      let ids := (startMembers (Launch.incrementSite u f.origin) st.id f.origin
        (u.counts f.origin).sites cells st.reach 0 es).2
      let Z := {st with steps := st.steps + 1, windows, mode := Mode.joining ids cells q}
      have eq : X = Z := appended (more := more) (Z := Z)
        (congrArg (fun xs => Strands.setL xs Z) wide) id
      rw [eq]
      exact .group es cells q rfl rfl empty
  | create _ _ _ _ _ => exact (plain (Strands.ctlCreate_strands ok) id run empty).elim
  | share _ _ _ => exact (plain (Strands.ctlShare_strands ok) id run empty).elim
  | close _ _ _ =>
    obtain ⟨_, _, _, _, eq⟩ := Strands.ctlClose_strands ok
    rw [set eq id]
    exact .queue run (.inr (.inl ⟨_, rfl, rfl⟩))
  | scopeExit _ _ _ =>
    obtain ⟨_, eq⟩ := Strands.scopeExit_strands ok
    rw [set eq id]
    exact .queue run (.inr (.inl ⟨_, rfl, rfl⟩))
  | atomicBegin o hd q =>
    rw [set (Strands.ctlAtomicBegin_strands ok).2 id]
    exact .atomic o hd q rfl rfl empty
  | atomicEnd _ =>
    obtain ⟨_, eq⟩ := Strands.ctlAtomicEnd_strands ok
    rw [set eq id]
    exact .queue run (.inr (.inl ⟨_, rfl, rfl⟩))
  | host fn args waits d ws q =>
    obtain ⟨mode, eq, cases'⟩ := Strands.ctlHost_strands ok
    rcases cases' with ⟨_, same⟩ | ⟨rfl, same⟩
    · exact (plain eq id (same.trans run) empty).elim
    · rw [set eq id]
      exact .host fn args d ws q _ rfl same empty
  | input _ _ => exact (plain (ReplaySteps.input_strands ok) id run empty).elim
  | endExecution _ _ _ _ => exact (skip (Strands.ctlEnd_strands ok)).elim

theorem Issued.scheduled (i : Issued c E y a s v X) (busy : Busy X) :
    Scheduled i.st i.head i.rest i.ctl X i.before
      (ReplaySteps.rowMachine i.before i.st.id i.store i.events) := by
  have out := i.result
  cases ends : i.ctl.endsWindow with
  | false =>
    obtain ⟨n, eff, ok, done⟩ := ReplaySteps.rowNextOfPlain i.step i.look i.ran.owes i.ran.mode
      i.ran.frames i.ran.row ends
    rw [done] at out
    exact schedule (windows := i.st.windows)
      ((strand?_same (ReplaySteps.rowMachine_strands _ _ _ _) s).trans i.look)
      i.ran.mode i.ran.owes (ReplaySteps.rowMachine_counts _ _ _ _ _) (n := n) out ok busy
  | true =>
    -- Such a control leaves a queue, which names no machine after the row.
    obtain ⟨stamp, windows, n, eff, ok, done⟩ := ReplaySteps.rowNextOfWith i.step i.look i.ran.owes i.ran.mode
      i.ran.frames i.ran.row
    rw [done] at out
    cases schedule ((strand?_same (ReplaySteps.stamped_strands _ _ _ _ stamp) s).trans i.look)
        i.ran.mode i.ran.owes (ReplaySteps.stamped_counts _ _ _ _ _ _) (n := n) out ok busy with
    | queue run source => exact .queue run source
    | join q is | one d q z is | group es cells q is | host fn args d ws q k is | atomic o hd q is =>
      rw [is] at ends
      cases ends

/-- If a nonempty queue belongs to someone other than the current head,
the queue was installed by the retiring frame's tail transfer. The new
activation's slot is still empty, even halfway through the releases. -/
theorem Trail.retiring (history : Trail c E y a s x v) (owed : x.pending ≠ [])
    {g : Frame SourcePt} {fs : Frames} (head : x.frames = g :: fs)
    (other : x.actor ≠ some g.act) :
    ∃ X, ∃ i : Issued c E y a s v X, Outstanding c E s X x ∧
      x.actor = some i.head.act ∧ (a = g.act → v = none) ∧
      ∃ entry args rel, i.ctl = .tail entry args rel ∧
        X.pending = (rel.map fun p => Pending.release (i.st.reached p.1) p.2) ++ [.drop i.head.act] := by
  obtain ⟨X, ⟨i⟩, path⟩ := history.busy (.inl owed)
  obtain ⟨start, actor, frames, _⟩ := path.pending i owed
  rw [head, List.map_cons] at frames
  have source : QueueSource i.st i.head i.rest i.ctl X i.before := by
    cases i.scheduled (.inl start) with
    | queue _ source => exact source
    | _ => exact (start (by assumption)).elim
  rcases source with nil | ⟨f, eq, same⟩ | ⟨entry, args, rel, f, ctl, eq, _, _, fresh, queue⟩
  · rw [nil, List.map_nil] at frames
    cases frames
  · rw [eq, List.map_cons] at frames
    have act := (List.cons.inj frames).1.trans same
    exact (other (actor.trans (congrArg some act.symm))).elim
  · rw [eq, List.map_cons] at frames
    refine ⟨X, i, path, actor, ?_, entry, args, rel, ctl, queue⟩
    intro same
    apply i.fresh
    exact fun al => fresh (show Allocated i.before f.act from
      (same.trans (List.cons.inj frames).1) ▸ al)

/-- The exact waiting list, destination and cells on the starter come from
the same row that set its slot, including when children have run since. -/
theorem Trail.joining (history : Trail c E y a s x v) {ids cells q}
    (wait : x.mode = .joining ids cells q) {g : Frame SourcePt} {fs : Frames}
    (frames : x.frames = g :: fs) (owner : g.act = a) (inside : y <+: a.1) :
    ∃ X, ∃ i : Issued c E y a s v X, Outstanding c E s X x ∧
      X.mode = .joining ids cells q ∧ i.head.act = a ∧
      v = some ⟨i.head.point, i.before, s⟩ ∧
      Scheduled i.st i.head i.rest i.ctl X i.before
        (ReplaySteps.rowMachine i.before i.st.id i.store i.events) := by
  obtain ⟨X, ⟨i⟩, path⟩ := history.busy (.inr (by rw [wait]; intro e; cases e))
  obtain ⟨mode, eq⟩ := path.joining wait
  obtain ⟨⟨f, line, act⟩, _⟩ := i.turn.joins _ _ _ mode
  have same := (List.cons.inj (frames.symm.trans (eq.trans line))).1
  have body := act.symm.trans ((congrArg (·.act) same.symm).trans owner)
  have org := i.shape.org i.st (List.mem_of_find?_eq_some i.look) i.head
    (by rw [i.ran.frames]; exact List.mem_cons_self)
  exact ⟨X, i, path, mode, body, i.self body (by rw [← org, body]; exact inside),
    i.scheduled (.inr (by rw [mode]; intro e; cases e))⟩

/-- An empty slot during a wait means the control did not select this
activation and there was no prior row for it on the issuing strand. -/
theorem Issued.absent (i : Issued c E y a s v X) :
    v = none ↔ i.before.beginning? y a s = none ∧ i.prior = none := by
  have update := i.updated
  cases hit : i.before.beginning? y a s with
  | none =>
    rw [hit] at update
    change v = i.prior at update
    exact ⟨fun h => ⟨rfl, update.symm.trans h⟩, fun h => update.trans h.2⟩
  | some b =>
    rw [hit] at update
    change v = some b at update
    constructor
    · intro h
      cases update.symm.trans h
    · intro h
      cases h.1

#print axioms Issued.absent
#print axioms Trail.joining
#print axioms Trail.retiring
#print axioms Issued.scheduled

end Kernel.CalleeRows
