module

public import Whitefoot.CalleeSchedule
public import Whitefoot.CallProof.RowSources

/-! # An activation runs a row before its strand owes work

A release, a join, a host outcome or a guard is accessed by a turn that
runs no row. Follow the strand from the row that left the work. A member
still waiting below its siblings owes nothing and makes no access. -/

@[expose] public section


namespace Kernel.CalleeRows

open FrameStep CallProof

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {p t : Nat}

/-- The local histories of `CalleeTrail`, at each machine of one run. -/
theorem accountAt (run : RunTo c env ms p) (y : StrandId) (a : ActId) :
    ∀ t, t ≤ p → ∃ T, Account c (· = env) y a (ms t) T := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [run.1]
    exact ⟨_, Account.initial⟩
  | succ t ih =>
    intro le
    obtain ⟨_, old⟩ := ih (Nat.le_of_succ_le le)
    obtain ⟨src, step⟩ := run.2 t le
    cases src with
    | strand s => exact ⟨_, old.strand rfl step⟩
    | host s => exact ⟨_, old.host rfl (fun _ h => by cases h) step⟩
    | terminate => exact ⟨_, old.host rfl (fun _ h => by cases h) step⟩

def RanBefore (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (t : Nat)
    (a : ActId) : Prop :=
  ∃ q < t, ∃ s st f, RunningFrame c env (ms q) s st f ∧ f.act = a

theorem RanBefore.later {a : ActId} (h : RanBefore c env ms t a) : RanBefore c env ms (t + 1) a := by
  obtain ⟨q, lt, rest⟩ := h
  exact ⟨q, Nat.lt_succ_of_lt lt, rest⟩

/-- What a busy strand keeps of the row that left its work. The waiting
frame is needed when a queue empties and leaves the strand waiting. -/
structure Carried (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (t : Nat)
    (x : Strand SourcePt) : Prop where
  drops : ∀ pre a post, x.pending = pre ++ .drop a :: post → post = []
  actor : ∀ a, x.actor = some a → RanBefore c env ms t a
  head : x.mode ≠ .run → ∀ f fs, x.frames = f :: fs → RanBefore c env ms t f.act

theorem Carried.later {x : Strand SourcePt} (h : Carried c env ms t x) :
    Carried c env ms (t + 1) x :=
  ⟨h.drops, fun a act => (h.actor a act).later, fun wait f fs frames => (h.head wait f fs frames).later⟩

/-- A row that leaves its strand waiting keeps its own frame on top. -/
private theorem issuedHead {E : Env → Prop} {y s : StrandId} {a : ActId} {v : Option Kernel.Begun}
    {X : Strand SourcePt} (i : Issued c E y a s v X) (wait : X.mode ≠ .run) :
    ∃ g fs, X.frames = g :: fs ∧ g.act = i.head.act := by
  have joins : ∀ ids cells q, X.mode = .joining ids cells q →
      ∃ g fs, X.frames = g :: fs ∧ g.act = i.head.act := by
    intro ids cells q mode
    obtain ⟨g, frames, act⟩ := (i.turn.joins _ _ _ mode).1
    exact ⟨g, _, frames, act⟩
  cases i.scheduled (.inr wait) with
  | queue run _ => exact (wait run).elim
  | join _ _ mode _ => exact joins _ _ _ mode
  | one _ _ _ _ _ mode _ => exact joins _ _ _ mode
  | group _ _ _ _ mode _ => exact joins _ _ _ mode
  | host _ _ _ _ _ _ _ mode _ =>
    obtain ⟨g, frames, act⟩ := (i.turn.hosts _ _ _ _ _ mode).1
    exact ⟨g, _, frames, act⟩
  | atomic _ _ _ is _ _ =>
    refine ⟨i.head, i.rest, ?_, rfl⟩
    obtain ⟨n, eff, ok, done⟩ := ReplaySteps.rowNextOfPlain i.step i.look i.ran.owes i.ran.mode
      i.ran.frames i.ran.row (by rw [is]; rfl)
    rw [is] at ok
    have out := i.result
    rw [done] at out
    have before : (ReplaySteps.rowMachine i.before i.st.id i.store i.events).strand? s = some i.st :=
      (StrandOrigins.strand?_same (ReplaySteps.rowMachine_strands _ _ _ _) s).trans i.look
    have set : ∀ {Y : Strand SourcePt}, n.strands = Strands.setL
        (ReplaySteps.rowMachine i.before i.st.id i.store i.events).strands Y → Y.id = s → X = Y :=
      fun sh h => Option.some.inj (out.symm.trans (ReplaySteps.found before h sh))
    have id : i.st.id = s := found_id i.look
    have eq := set (Strands.ctlAtomicBegin_strands ok).2 id
    have top := congrArg (fun z : Strand SourcePt => z.frames) eq
    exact top.trans i.ran.frames

/-- Outside the strand turns only a host's outcome changes a record. It
stays in the strand that called the host, with the same frames. -/
private theorem hostTurn {m n : Machine SourcePt} {src : StepSource} {Z : Strand SourcePt}
    (step : stepAt c env m src = some n) (other : ∀ s, src ≠ .strand s) (mem : Z ∈ n.strands) :
    Z ∈ m.strands ∨ ∃ s x, m.strand? s = some x ∧ x.mode ≠ .run ∧
      Z.frames = x.frames ∧ Z.pending = x.pending := by
  cases src with
  | strand s => exact (other s rfl).elim
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first | (cases step; done) | (cases step; exact .inl mem)
  | host s =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i st look
    split at step <;> try contradiction
    rename_i k d ws q mode
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    rename_i made
    cases step
    obtain ⟨u, wrote, rfl⟩ := produce_writes made
    let X := {st with mode := Mode.host k d ws q (some (env.inputs.hostOutcome st.origin k))}
    have present : Z ∈ Strands.setL m.strands X := by
      change Z ∈ Strands.setL u.strands X at mem
      rw [writePairs_strands wrote, Machine.emit_strands] at mem
      exact mem
    rcases set_cases present with same | ⟨before, _⟩
    · rw [same]
      exact .inr ⟨s, st, look, (by rw [mode]; intro e; cases e), rfl, rfl⟩
    · exact .inl before

theorem carried (run : RunTo c env ms p) : ∀ t, t ≤ p → ∀ s x, (ms t).strand? s = some x →
    Busy x → Carried c env ms t x := by
  intro t
  induction t with
  | zero =>
    intro _ s x look busy
    rw [run.1] at look
    have mem : x ∈ (Machine.start c : Machine SourcePt).strands := List.mem_of_find?_eq_some look
    rw [List.mem_singleton.mp mem] at busy
    exact (busy.elim (· rfl) (· rfl)).elim
  | succ t ih =>
    intro lt z Z hz busy
    have early : t ≤ p := Nat.le_of_succ_le lt
    have reach := run.started early
    have shape := FrameReach.struct_reaches reach
    have kept : Z ∈ (ms t).strands → Carried c env ms (t + 1) Z := fun old =>
      (ih early _ _ (strand?_of_nodup shape.nd old) busy).later
    have mem : Z ∈ (ms (t + 1)).strands := List.mem_of_find?_eq_some hz
    obtain ⟨src, step⟩ := run.2 t lt
    have outside : (∀ s, src ≠ .strand s) → Carried c env ms (t + 1) Z := by
      intro other
      rcases hostTurn step other mem with old | ⟨s, x, look, wait, frames, pending⟩
      · exact kept old
      have prior := (ih early s x look (.inr wait)).later
      have same : Z.actor = x.actor := by unfold Strand.actor; rw [frames, pending]
      exact ⟨by rw [pending]; exact prior.drops, by rw [same]; exact prior.actor,
        fun _ f fs top => prior.head wait f fs (frames.symm.trans top)⟩
    cases src with
    | terminate => exact outside fun _ h => by cases h
    | host s => exact outside fun _ h => by cases h
    | strand s =>
      have step' : stepBy c env (ms t) s = some (ms (t + 1)) := step
      obtain ⟨u, eff, raw⟩ := stepBy_next step'
      have done := ReplaySteps.commitOf step' raw
      obtain ⟨_, ⟨st, look, _⟩, _⟩ := stepStrand_next_shape raw
      have mem' : Z ∈ u.strands := by rw [done] at mem; exact mem
      rcases strand_detail shape.inv look raw with same | ⟨X, idX, _, _, turn, all⟩
      · exact kept (same Z mem')
      rcases all Z mem' with eqX | ⟨before, _⟩ | ⟨_, mode, empty, _⟩
      rotate_left
      · exact kept before
      · exact (busy.elim (· empty) (· mode)).elim
      subst X
      have at_ : z = s := (found_id hz).symm.trans (idX.trans (found_id look))
      subst z
      rcases turn with ⟨f, fs, store, evs, ctl, ran, row⟩ | ⟨late, cont⟩
      · obtain ⟨T, old⟩ := accountAt run [] ([], 0) t early
        let i : Issued c (· = env) [] ([], 0) s (((ms t).beginning? [] ([], 0) s).or (T s)) Z :=
          ⟨env, rfl, ms t, ms (t + 1), st, f, fs, store, evs, ctl, T s, old.shape,
            (fun i => (old.ready i).2 (Future.refl (ms t))), look, step', hz, ran,
            row.same (by rw [done]; rfl), rfl, old.next⟩
        have now : RanBefore c env ms (t + 1) f.act :=
          ⟨t, Nat.lt_succ_self t, s, st, f, (ran_row reach step look ran).1, rfl⟩
        have top : Z.mode ≠ .run → ∀ g gs, Z.frames = g :: gs → RanBefore c env ms (t + 1) g.act := by
          intro wait g gs frames
          obtain ⟨g', gs', frames', same⟩ := issuedHead i wait
          have eq := (List.cons.inj (frames.symm.trans frames')).1
          have act : g.act = f.act := (congrArg (fun h : Frame SourcePt => h.act) eq).trans same
          rw [act]
          exact now
        refine ⟨row.drops, ?_, top⟩
        intro a act
        by_cases owed : Z.pending = []
        · have wait : Z.mode ≠ .run := busy.resolve_left (fun h => h owed)
          obtain ⟨g, gs, frames, eq⟩ := actor_frame owed act
          rw [← eq]
          exact top wait g gs frames
        · have eq := Option.some.inj (act.symm.trans (row.actor owed))
          rw [eq]
          exact now
      have prior := (ih early s st look (cont.imp_right And.left)).later
      have top : Z.mode ≠ .run → ∀ g gs, Z.frames = g :: gs → RanBefore c env ms (t + 1) g.act := by
        intro wait g gs frames
        have oldWait : st.mode ≠ .run := by
          cases owes : st.pending with
          | nil => exact (cont.resolve_left (fun h => h owes)).1
          | cons p ps =>
            obtain ⟨w, e, queue, endStep⟩ := ReplaySteps.pendingNext step' look owes
            have out : w.strand? s = some Z := by rw [endStep] at hz; exact hz
            have set : ∀ {Y : Strand SourcePt}, w.strands = Strands.setL (ms t).strands Y →
                Y.id = s → Z = Y :=
              fun sh h => Option.some.inj (out.symm.trans (ReplaySteps.found look h sh))
            have same : Z.mode = st.mode := by
              rcases ReplaySteps.pending_strands queue with ⟨_, _, _, eq⟩ | ⟨_, _, eq⟩
              all_goals
                have id := found_id look
                have now := set eq id
                have mode := congrArg (fun x : Strand SourcePt => x.mode) now
                exact mode
            rwa [same] at wait
        rcases late.frames with eq | ⟨f, fs, _, before, after⟩
        · exact prior.head oldWait g gs (eq.symm.trans frames)
        · have eq := (List.cons.inj (frames.symm.trans after)).1
          have act := congrArg (fun h : Frame SourcePt => h.act) eq
          change g.act = f.act at act
          rw [act]
          exact prior.head oldWait f fs before
      refine ⟨late.drops prior.drops, ?_, top⟩
      intro a act
      rcases late.actor prior.drops with owed | same
      · have wait : Z.mode ≠ .run := busy.resolve_left (fun h => h owed)
        obtain ⟨g, gs, frames, eq⟩ := actor_frame owed act
        rw [← eq]
        exact top wait g gs frames
      · exact prior.actor a (same.symm.trans act)

/-- Every access follows, or belongs to, a row that its own activation
ran. This covers releases, joins, guards and the host's outcome. -/
theorem ranBy (run : RunTo c env ms p) (lt : t < p) {n : Nat} {s : StrandId} {x : ActId} {a : Access}
    (made : MadeAt ms t n s x a) :
    ∃ q ≤ t, ∃ z st f, RunningFrame c env (ms q) z st f ∧ f.act = x := by
  obtain ⟨st, look, act⟩ := made.actor
  by_cases busy : Busy st
  · obtain ⟨q, less, rest⟩ := (carried run t (Nat.le_of_lt lt) s st look busy).actor x act
    exact ⟨q, Nat.le_of_lt less, rest⟩
  have owes : st.pending = [] := Classical.byContradiction fun h => busy (.inl h)
  have mode : st.mode = .run := Classical.byContradiction fun h => busy (.inr h)
  obtain ⟨f, fs, frames, eq⟩ := actor_frame owes act
  obtain ⟨_, step⟩ := run.2 t lt
  exact ⟨t, Nat.le_refl t, s, st, f, ⟨run.started (Nat.le_of_lt lt), LateSteps.goingBefore step,
    look, owes, mode, fs, frames⟩, eq⟩

#print axioms ranBy

end Kernel.CalleeRows
