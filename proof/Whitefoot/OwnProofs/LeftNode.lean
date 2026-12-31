module

public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.OwnProofs.HostLeft
public import Whitefoot.OwnProofs.OtherSteps

/-!
# The machine in which a strand has left a node

A row that ends no scope, makes no call or self-tail transfer and does not
return goes on to the next
node in its own step, or its strand waits at the node: for the strands a join
names, or for an atomic statement's guard. Where the strand has left the node,
its frame agrees with the state the node's events leave
(`Realized.LeftWith`), whatever other edges come to the next node. A host call
that waits puts the frame at the next node before the outcome is there
(`SeqRun.LeftAtHost`).

- `row_leaves`: after the row's step.
- `wait_leaves`: after a step of a strand that waits.

A row that returns leaves its strand without frames, or in its caller with the
activation ended (`row_returns`), and a strand without frames begins none
(`empty_stays`). One that ends in a self-tail transfer leaves its strand owing
the end of the activation (`row_tails`), until it ends (`owes_end`).
-/

@[expose] public section


namespace Kernel
namespace LeftNode

open Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- After a row that goes on to the next node with its own events alone. -/
private theorem goto_left (d : RowDone C P Ty) {callers : List (Frame P)} {m' : Machine P}
    (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers) {n : P} (ctl : d.ctl = .goto n) :
    d.R.LeftWith m' d.f := by
  have res := d.ran
  rw [ctl] at res
  obtain ⟨e, left⟩ := goto_machine h d.running.2.2.2.1 d.running.2.2.2.2.1 frames res
  have after := RowControl.after_row d rowEventsAgreeShared
  rw [ctl] at after
  have store : m'.store = d.store := by
    rw [left]
    exact Machine.afterRow_store d.m d.strand d.store d.events
  have trace : m'.trace = (d.m.afterRow d.strand d.store d.events).trace := by
    rw [left]
    rfl
  refine RowControl.left_with d (val := d.R.val d.m d.f) (rt := d.R.rootTy d.st.frames d.store) (releasing := []) ?_
  rw [store, trace]
  exact after

variable {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P} {f g : Frame P}
  {callers rest : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}

/-- After the step of a row that ends no scope, makes no call or self-tail
transfer and does not return, its strand has left the node, or waits there or for
the host, unless the row ended the execution. -/
theorem row_leaves (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs ctl)
    (exits : ∀ gone rel n, ctl ≠ .scopeExit gone rel n) (tails : ∀ entry args rel, ctl ≠ .tail entry args rel)
    (calls : ∀ entry args dests n, ctl ≠ .call entry args dests n)
    (returns : ∀ r, ctl ≠ .ret r) (live : m'.ended = none) : R.LeftOrWaits m' s f ∨ R.LeftAtHost m' s f := by
  obtain ⟨run, _⟩ := StackNext.before h hp hm hfr
  obtain ⟨fn, j, b, node, a, out, here⟩ := SharesKept.at_of h.1 run hres
  have acts := here.acts
  simp only [stepActs, Bool.and_eq_true] at acts
  have kind := controlMatches_realizable acts.2
  clear acts
  obtain ⟨n', e, control, eq⟩ := rowStep_of_stepFrom h hp hm hfr hres
  have rows := Machine.afterRow_strands m s store evs
  have sid : st.id = s := ExitOthers.strand_id h.2.2.1
  have found : ∀ {X : Strand P}, n'.strands = setL (m.afterRow s store evs).strands X → X.id = s →
      m'.strand? s = some X := by
    intro X strands id
    refine SharesKept.own_strand h ?_ id
    rw [eq]
    show n'.strands = _
    rw [strands, rows]
  have leaves : ∀ {X : Strand P} {n : P} {cs : List StrandId}, m'.strand? s = some X → X.mode = .run →
      X.frames = { f with point := n, children := cs } :: callers → R.LeftWith m' f →
        R.LeftOrWaits m' s f ∨ R.LeftAtHost m' s f :=
    fun at' runs stack left => .inl ⟨_, _, _, at', stack, rfl, .inl ⟨runs, left⟩⟩
  have waiting : ∀ {X : Strand P} {cs : List StrandId}, m'.strand? s = some X → X.mode ≠ .run → ¬ X.atHost →
      X.frames = { f with children := cs } :: callers → R.LeftOrWaits m' s f ∨ R.LeftAtHost m' s f :=
    fun at' waits away stack => .inl ⟨_, _, _, at', stack, rfl, .inr ⟨waits, away, rfl⟩⟩
  cases ctl
  case goto n =>
    exact leaves (found (goto_strands control) sid) hm rfl
      (goto_left (SharesKept.contextOf h.1 h.2.2.2.2.2.1 run hfr hres here) h hfr rfl)
  case scopeExit => exact absurd rfl (exits _ _ _)
  case tail => exact absurd rfl (tails _ _ _)
  case call => exact absurd rfl (calls _ _ _ _)
  case ret => exact absurd rfl (returns _)
  case create =>
    exact leaves (found (ctlCreate_strands control) sid) hm rfl
      (RowControl.ofRow (Q := fun R f => R.LeftWith m' f) h hp hm hfr hres
        fun d h frames below ctl => (RowStepsAgree.create_row d h frames below ctl).2)
  case share =>
    exact leaves (found (ctlShare_strands control) sid) hm rfl
      (RowControl.ofRow (Q := fun R f => R.LeftWith m' f) h hp hm hfr hres
        fun d h frames below ctl =>
          (RowControl.share_agrees d rowEventsAgreeShared otherStrandsAgree h frames below ctl).2)
  case close =>
    obtain ⟨_, _, _, _, strands⟩ := ctlClose_strands control
    exact leaves (found strands sid) hm rfl
      (RowControl.ofRow (Q := fun R f => R.LeftWith m' f) h hp hm hfr hres
        fun d h frames below ctl =>
          (RowControl.close_agrees d rowEventsAgreeShared otherStrandsAgree h frames below ctl).2)
  case start =>
    obtain ⟨S, strands, _⟩ := start_strands control
    rw [rows] at strands
    have started : ∀ {X : Strand P}, n'.strands = setL (m.strands ++ [S]) X → X.id = s → m'.strand? s = some X := by
      intro X strands id
      rw [eq]
      show strandAt n'.strands s = some X
      rw [strands]
      exact strandAt_setL_self (strandAt_append_some h.2.2.1) (sid.trans id.symm)
    exact leaves (started strands sid) hm rfl
      (RowControl.ofRow (Q := fun R f => R.LeftWith m' f) h hp hm hfr hres
        fun d h frames below ctl =>
          (RowControl.start_agrees d rowEventsAgreeShared otherStrandsAgree h frames below ctl).2)
  case atomicEnd =>
    obtain ⟨_, strands⟩ := ctlAtomicEnd_strands control
    exact leaves (found strands sid) hm rfl
      (RowControl.ofRow (Q := fun R f => R.LeftWith m' f) h hp hm hfr hres
        fun d h frames below ctl =>
          (RowControl.atomicEnd_agrees d rowEventsAgreeShared otherStrandsAgree h frames below ctl).2)
  case join =>
    exact waiting (found (join_strands control) sid) nofun (fun ⟨_, _, _, _, _, mode⟩ => nomatch mode) rfl
  case joinOne =>
    obtain ⟨_, _, _, _, _, strands⟩ := joinOne_strands control
    exact waiting (found strands sid) nofun (fun ⟨_, _, _, _, _, mode⟩ => nomatch mode) rfl
  case atomicBegin =>
    obtain ⟨_, strands⟩ := ctlAtomicBegin_strands control
    exact waiting (found strands sid) nofun (fun ⟨_, _, _, _, _, mode⟩ => nomatch mode) rfl
  case input =>
    exact leaves (found (ctlInput_strands control) sid) hm rfl
      (RowControl.ofRow (Q := fun R f => R.LeftWith m' f) h hp hm hfr hres
        fun d h frames below ctl => (HostSteps.input_agrees d h frames below ctl).2)
  case host name args waits dest writes n =>
    cases waits with
    | false =>
      obtain ⟨mode, strands, same⟩ := ctlHost_strands control
      obtain rfl : mode = st.mode := same.elim And.right fun no => nomatch no.1
      exact leaves (found strands sid) hm rfl
        (RowControl.ofRow (Q := fun R f => R.LeftWith m' f) h hp hm hfr hres
          fun d h frames below ctl => HostLeft.answered d h frames below ctl)
    | true =>
      exact .inr (RowControl.ofRowAt (Q := fun R s f => R.LeftAtHost m' s f) h hp hm hfr hres
        fun d h frames below ctl => HostLeft.called d h frames below ctl)
  case endExecution =>
    have done := HostSteps.ended_of control
    rw [eq] at live
    rw [show n'.ended = none from live] at done
    cases done
  all_goals simp [Control.realizable, Control.concurrent] at kind

/-- A step a strand owes leaves it its frames and its mode. -/
theorem owes_kept (h : R.StepFrom m s st m') (due : st.pending ≠ []) :
    ∃ X, m'.strand? s = some X ∧ X.frames = st.frames ∧ X.mode = st.mode := by
  obtain ⟨_, _, found, step, _⟩ := id h
  cases pending : st.pending with
  | nil => exact absurd pending due
  | cons p tail =>
    obtain ⟨n, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
    obtain ⟨going, ⟨st', found', running⟩, supplied⟩ := stepStrand_next_shape taken
    obtain rfl := Option.some.inj (found.symm.trans found')
    have stayed : ∀ {m₃ : Machine P} {X : Strand P}, n = m₃.setStrand X → m₃.strands = m.strands → X.id = st.id →
        X.frames = st.frames → X.mode = st.mode →
        ∃ X, m'.strand? s = some X ∧ X.frames = st.frames ∧ X.mode = st.mode := by
      intro m₃ X moved kept id frames mode
      refine ⟨X, SharesKept.own_strand h ?_ (id.trans (ExitOthers.strand_id found)), frames, mode⟩
      rw [eq]
      show n.strands = _
      rw [moved, setStrand_strands, kept]
    rw [stepStrand_pending going found running supplied pending] at taken
    cases p with
    | release q walk =>
      cases released : release walk m st.id q with
      | error err => simp [pendingStep, released] at taken
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, released] at taken
        cases taken
        exact stayed rfl (release_strands released) rfl rfl rfl
    | endOfLife o recv =>
      cases ended : endOfLife m st.id o recv with
      | error err => simp [pendingStep, ended] at taken
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, ended] at taken
        cases taken
        exact stayed rfl (endOfLife_strands ended) rfl rfl rfl
    | drop a =>
      simp only [pendingStep] at taken
      split at taken
      · cases taken
      · cases taken
        exact stayed rfl (Machine.emit_strands m st.id (activationEnd m a)) rfl rfl rfl

/-- After a step of a strand that waits at a node, it has left the node or
waits there still. -/
theorem wait_leaves (h : R.StepFrom m s st m') (waits : st.mode ≠ .run) (away : ¬ st.atHost) (stack : st.frames = g :: rest)
    (live : m'.ended = none) : R.LeftOrWaits m' s g := by
  cases pending : st.pending with
  | cons p tail =>
    obtain ⟨X, found, frames, mode⟩ := owes_kept h (by rw [pending]; exact List.cons_ne_nil _ _)
    exact ⟨X, g, rest, found, frames.trans stack, rfl, .inr ⟨by rw [mode]; exact waits, fun ⟨k, d, ws, n, p, at'⟩ => away ⟨k, d, ws, n, p, mode.symm.trans at'⟩, rfl⟩⟩
  | nil =>
    have mem : st ∈ m.strands := List.mem_of_find?_eq_some h.2.2.1
    rcases ((reached_strands h.1.1 h.1.2.2.1).2.2 st mem).mode with run |
      ⟨g', rest', ids, next, frames, mode, joins⟩ | ⟨g', rest', o, hd, seen, next, frames, mode, free, atomic⟩ |
      ⟨_, _, _, _, _, _, _, mode⟩
    · exact absurd run waits
    · obtain ⟨rfl, rfl⟩ := List.cons.inj (stack.symm.trans frames)
      exact (OtherSteps.joining_agrees h pending frames mode joins).2
    · obtain ⟨rfl, rfl⟩ := List.cons.inj (stack.symm.trans frames)
      exact (OtherSteps.atomic_agrees h pending frames mode free atomic).2 live
    · exact absurd ⟨_, _, _, _, _, mode⟩ away

/-! ## A strand that has returned -/

/-- A strand with no frames begins none: it only does what it owes. -/
theorem empty_stays (h : R.StepFrom m s st m') (stack : st.frames = []) :
    ∃ X, m'.strand? s = some X ∧ X.frames = [] := by
  cases pending : st.pending with
  | cons p tail =>
    obtain ⟨X, found, frames, _⟩ := owes_kept h (by rw [pending]; exact List.cons_ne_nil _ _)
    exact ⟨X, found, frames.trans stack⟩
  | nil =>
    exfalso
    have mem : st ∈ m.strands := List.mem_of_find?_eq_some h.2.2.1
    rcases ((reached_strands h.1.1 h.1.2.2.1).2.2 st mem).mode with run |
      ⟨_, _, _, _, frames, _⟩ | ⟨_, _, _, _, _, _, frames, _⟩ | ⟨_, _, _, _, _, _, frames, _⟩
    · obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit h.2.2.2.1
      obtain ⟨going, ⟨st', found', running⟩, supplied⟩ := stepStrand_next_shape taken
      obtain rfl := Option.some.inj (h.2.2.1.symm.trans found')
      rw [stepStrand_row going found' running supplied pending run] at taken
      unfold rowStep at taken
      split at taken
      · cases taken
      · rename_i frames
        cases stack.symm.trans frames
    all_goals
      rw [stack] at frames
      cases frames

/-- A return to a caller ends the activation. -/
private theorem ret_ends {env : Env} {m₁ m₂ : Machine P} {results : List Owned} {accs : List Access}
    {eff e : List Effect} (h : applyControl env m₁ st f (g :: rest) (.ret results) accs eff = .next m₂ e) :
    f.act ∉ m₂.store.acts := by
  simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       intro mem
       have same := (StrandOrigins.calm_writes ‹writePairs _ _ _ _ = .ok _›).2
       exact (FrameStep.mem_drop.mp ((congrArg (f.act ∈ ·) same).mp mem)).2 rfl)

/-- After a return that does not end the execution the strand has no frames, or
its activation has ended. -/
theorem row_returns (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) {results : List Owned} (hres : R.result m st f = .ok store evs (.ret results))
    (changed : ¬ m'.strand? s = m.strand? s) :
    (∃ X, m'.strand? s = some X ∧ X.frames = []) ∨ f.act ∉ m'.store.acts := by
  obtain ⟨n', e, control, eq⟩ := rowStep_of_stepFrom h hp hm hfr hres
  have rows := Machine.afterRow_strands m s store evs
  have sid : st.id = s := ExitOthers.strand_id h.2.2.1
  have found : ∀ {X : Strand P}, n'.strands = setL (m.afterRow s store evs).strands X → X.id = s →
      m'.strand? s = some X := by
    intro X strands id
    refine SharesKept.own_strand h ?_ id
    rw [eq]
    show n'.strands = _
    rw [strands, rows]
  rcases ret_strands control with same | ⟨_, _, _, strands⟩ | ⟨_, _, _, strands⟩ | ⟨g', rest', below, _⟩
  · refine absurd ?_ changed
    rw [eq, ExitOthers.commit_strand?]
    unfold Machine.strand?
    rw [same, rows]
  · exact .inl ⟨_, found strands sid, rfl⟩
  · exact .inl ⟨_, found strands sid, rfl⟩
  · subst below
    rw [eq]
    refine .inr ?_
    show f.act ∉ n'.store.acts
    exact ret_ends control

/-- After a self-tail transfer the strand owes the end of the activation it
replaced [FN-10]. -/
theorem row_tails (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (hres : R.result m st f = .ok store evs (.tail entry args rel)) :
    ∃ X, m'.strand? s = some X ∧ X.mode = .run ∧ Pending.drop f.act ∈ X.pending := by
  obtain ⟨n', e, control, eq⟩ := rowStep_of_stepFrom h hp hm hfr hres
  have strands := tail_strands control
  rw [Machine.afterRow_strands m s store evs] at strands
  have after := (congrArg Machine.strands eq).trans strands
  have sid : st.id = s := ExitOthers.strand_id h.2.2.1
  refine ⟨_, SharesKept.own_strand h after sid, hm, ?_⟩
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- A step of a strand that owes the end of an activation leaves it owed, or
ends the activation. -/
theorem owes_end (h : R.StepFrom m s st m') {a : ActId} (owed : Pending.drop a ∈ st.pending) :
    (∃ X, m'.strand? s = some X ∧ X.mode = st.mode ∧ Pending.drop a ∈ X.pending) ∨ a ∉ m'.store.acts := by
  obtain ⟨_, _, found, step, _⟩ := id h
  cases pending : st.pending with
  | nil =>
    rw [pending] at owed
    cases owed
  | cons p tail =>
    rw [pending] at owed
    obtain ⟨n, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
    obtain ⟨going, ⟨st', found', running⟩, supplied⟩ := stepStrand_next_shape taken
    obtain rfl := Option.some.inj (found.symm.trans found')
    have stayed : ∀ {m₃ : Machine P} {X : Strand P}, n = m₃.setStrand X → m₃.strands = m.strands → X.id = st.id →
        X.mode = st.mode → Pending.drop a ∈ X.pending →
        (∃ X, m'.strand? s = some X ∧ X.mode = st.mode ∧ Pending.drop a ∈ X.pending) ∨ a ∉ m'.store.acts := by
      intro m₃ X moved kept id mode owed
      refine .inl ⟨X, SharesKept.own_strand h ?_ (id.trans (ExitOthers.strand_id found)), mode, owed⟩
      rw [eq]
      show n.strands = _
      rw [moved, setStrand_strands, kept]
    rw [stepStrand_pending going found running supplied pending] at taken
    cases p with
    | release q walk =>
      have rest : Pending.drop a ∈ tail := (List.mem_cons.mp owed).resolve_left nofun
      cases released : release walk m st.id q with
      | error err => simp [pendingStep, released] at taken
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, released] at taken
        cases taken
        exact stayed rfl (release_strands released) rfl rfl (List.mem_append_right _ rest)
    | endOfLife o recv =>
      have rest : Pending.drop a ∈ tail := (List.mem_cons.mp owed).resolve_left nofun
      cases ended : endOfLife m st.id o recv with
      | error err => simp [pendingStep, ended] at taken
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, ended] at taken
        cases taken
        exact stayed rfl (endOfLife_strands ended) rfl rfl (List.mem_append_right _ rest)
    | drop b =>
      simp only [pendingStep] at taken
      split at taken
      · cases taken
      · cases taken
        rcases List.mem_cons.mp owed with same | rest
        · obtain rfl := Pending.drop.inj same
          rw [eq]
          refine .inr fun mem => ?_
          exact (FrameStep.mem_drop (t := (m.emit st.id (activationEnd m a)).store).mp mem).2 rfl
        · exact stayed rfl (Machine.emit_strands m st.id (activationEnd m b)) rfl rfl rest

end LeftNode
end Kernel
