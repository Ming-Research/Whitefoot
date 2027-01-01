module

public import Whitefoot.StampedRow
public import Whitefoot.Unrecorded
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.ConcurrencyProof.StepWalk
public import Whitefoot.ConcurrencyProof.JoinWrites
public import Whitefoot.OwnProofs.Strands

/-! # The record a strand's step sets (#1168)

A member's return cannot settle a guard. The calling context alone
can publish the answer or retire completed private strands. By the step's kind: a control's
frames and queue above the callers, an owed step's queue, a join's or a
statement's resumption. The steps a strand owes queue no drop.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace ReplaySteps

variable {C P : Type}

open Strands (setL strandAt)

/-- The record a step sets is found by its identity. -/
theorem found {m n : Machine P} {s : StrandId} {old new : Strand P}
    (look : m.strand? s = some old) (id : new.id = s) (h : n.strands = setL m.strands new) :
    n.strand? s = some new := by
  have hold : old.id = s := by
    have h₁ : m.strands.find? (·.id == s) = some old := look
    simpa using List.find?_some h₁
  show strandAt n.strands s = some new
  rw [h]
  exact Strands.strandAt_setL_self look (hold.trans id.symm)

/-- A strand found by an identity has it. -/
theorem foundId {m : Machine P} {s : StrandId} {st : Strand P} (look : m.strand? s = some st) :
    st.id = s := by
  have h₁ : m.strands.find? (·.id == s) = some st := look
  simpa using List.find?_some h₁

theorem commit_strand (m : Machine P) (e : List Effect) (s : StrandId) :
    (commit m e).strand? s = m.strand? s := rfl

/-! ## The controls -/

section
variable {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
  {accs : List Access} {eff e : List Effect}

/-- An overlap site whose members run in order puts their frames above
the site's successor. -/
theorem inOrder_strands {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (order : env.overlap f.origin (m1.counts f.origin).sites = false)
    (h : applyControl env m1 st f callers (.overlap members cells next) accs eff = .next m₂ e) :
    m₂.strands = setL m1.strands { st with
      frames := (inOrderMembers (m1.setCounts f.origin
          { m1.counts f.origin with sites := (m1.counts f.origin).sites + 1 })
        f.origin (m1.counts f.origin).sites 0 members).2 ++ { f with point := next } :: callers } := by
  simp only [applyControl] at h
  split at h
  · rename_i yes
    rw [order] at yes
    cases yes
  · cases h
    (rw [Strands.setStrand_strands, Machine.noteLaunch_strands, Machine.emit_strands,
      OwnStep.inOrderMembers_strands]) <;> rfl

/-- A host call that does not wait goes on at its successor. -/
theorem hostNow_strands {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {next : P} (now : waits = false)
    (h : applyControl env m1 st f callers (.host fn args waits dest writes next) accs eff = .next m₂ e) :
    m₂.strands = setL m1.strands { st with frames := { f with point := next } :: callers } := by
  subst now
  simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i v pairs
    split at h
    · rename_i v' write
      cases h
      (rw [Strands.setStrand_strands, lifecycleWrite_strands write, writePairs_strands pairs,
        Machine.emit_strands, Strands.setCounts_strands]) <;> rfl
    · cases h

theorem input_strands {dest : Place} {next : P}
    (h : applyControl env m1 st f callers (.input dest next) accs eff = .next m₂ e) :
    m₂.strands = setL m1.strands { st with frames := { f with point := next } :: callers } := by
  simp only [applyControl] at h
  split at h
  · rename_i v write
    cases h
    (rw [Strands.setStrand_strands, Strands.setCounts_strands, lifecycleWrite_strands write]) <;> rfl
  · cases h

/-- A close goes on at its successor, owing what the end of the handle
owes. -/
theorem close_strands {handle dest : Place} {next : P}
    (h : applyControl env m1 st f callers (.close handle dest next) accs eff = .next m₂ e) :
    ∃ m' pend, close m1 st.id st.writes (st.reached handle) (st.reached dest) = .ok (m', pend) ∧
      m₂.strands = setL m1.strands
        { st with frames := { f with point := next } :: callers, pending := pend ++ st.pending } := by
  obtain ⟨m', pend, closed, _, strands⟩ := Strands.ctlClose_strands h
  exact ⟨m', pend, closed, strands⟩

/-- An atomic statement's end goes on at its successor, owing what the end
of the statement's handle owes. -/
theorem atomicEnd_pend {next : P}
    (h : applyControl env m1 st f callers (.atomicEnd next) accs eff = .next m₂ e) :
    ∃ m' pend, completeStatement m1 st.id st.holding = .ok (m', pend) ∧
      m₂.strands = setL m1.strands { st with
        holding := [], readOnly := false,
        frames := { f with point := next } :: callers, pending := pend ++ st.pending } := by
  simp only [applyControl] at h
  split at h
  · rename_i m' pend done
    cases h
    exact ⟨m', pend, done, by (rw [Strands.setStrand_strands, OwnStep.complete_strands _ done]) <;> rfl⟩
  · cases h

/-- A member's return: the end of the execution, which changes no strand,
the member's completion, or the return to its caller. -/
theorem ret_member {r : List Owned} (member : st.member = true)
    (h : applyControl env m1 st f callers (.ret r) accs eff = .next m₂ e) :
    m₂.strands = m1.strands ∨
      (callers = [] ∧ ∃ res : Option Held,
        m₂.strands = setL m1.strands { st with completed := true, frames := [], result := res }) ∨
      ∃ g rest, callers = g :: rest ∧ m₂.strands = setL m1.strands { st with frames := g :: rest } := by
  cases callers with
  | nil =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; done)
      | (cases h; left; simp only [Machine.emit_strands]; done)
      | (cases h
         exact .inr (.inl ⟨rfl, _, (Strands.setStrand_strands _ _).trans
           (congrArg (fun l => setL l _) (Machine.lastReturn_strands _ _ _))⟩))
  | cons g rest =>
    obtain ⟨v, wrote, resumed, _⟩ := applyControl_ret_cons h
    refine .inr (.inr ⟨g, rest, rfl, ?_⟩)
    have same := writePairs_strands wrote
    simp only [Machine.dropActivation, Machine.dropActivations, Machine.emit_strands] at same
    simp only [resumeCaller, member, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] at resumed ⊢
    split at resumed <;> cases resumed <;> rw [Strands.setStrand_strands, same]

/-- A scope exit goes on at its successor, owing the releases it names
through the strand's redirects. -/
theorem scopeExit_exact {ends : List String} {rel : List (Place × (Owned → List ObjId))} {next : P}
    (h : applyControl env m1 st f callers (.scopeExit ends rel next) accs eff = .next m₂ e) :
    m₂.strands = setL m1.strands { st with
      frames := { f with point := next } :: callers,
      pending := st.pending ++ (rel.map fun x => (st.reached x.1, x.2)).map
        (fun x => Pending.release x.1 x.2) } := by
  simp only [applyControl] at h
  split at h
  · cases h
    split
    · (rw [Strands.setStrand_strands]) <;> rfl
    · (rw [Strands.setStrand_strands, Machine.emit_strands]) <;> rfl
  · cases h

/-- A member control that does not wait, other than an atomic statement's end,
keeps its strand's mode and the object its statement holds, in an
execution that runs every overlap site in order. -/
theorem controlKeeps {ctl : Control P} (member : st.member = true)
    (now : ctl.waits = false) (notEnd : ∀ n, ctl ≠ .atomicEnd n)
    (order : ∀ o i, env.overlap o i = false)
    (h : applyControl env m1 st f callers ctl accs eff = .next m₂ e) :
    m₂.strands = m1.strands ∨ ∃ X : Strand P, m₂.strands = setL m1.strands X ∧ X.id = st.id ∧
      X.mode = st.mode ∧ X.holding = st.holding ∧ X.readOnly = st.readOnly ∧ X.member = true ∧ X.attempt = st.attempt := by
  cases ctl
  case goto n => exact .inr ⟨_, Strands.goto_strands h, rfl, rfl, rfl, rfl, member, rfl⟩
  case call entry args dests resume => exact .inr ⟨_, Strands.call_strands h, rfl, rfl, rfl, rfl, member, rfl⟩
  case ret results =>
    rcases ret_member member h with same | ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩
    · exact .inl same
    · exact .inr ⟨_, eq, rfl, rfl, rfl, rfl, member, rfl⟩
    · exact .inr ⟨_, eq, rfl, rfl, rfl, rfl, member, rfl⟩
  case tail entry args rel => exact .inr ⟨_, Strands.tail_strands h, rfl, rfl, rfl, rfl, member, rfl⟩
  case start => simp [Control.waits] at now
  case join => simp [Control.waits] at now
  case joinOne => simp [Control.waits] at now
  case close => simp [Control.waits] at now
  case atomicBegin => simp [Control.waits] at now
  case endExecution => simp [Control.waits] at now
  case atomicEnd n => exact absurd rfl (notEnd n)
  case overlap members cells next =>
    exact .inr ⟨_, inOrder_strands (order _ _) h, rfl, rfl, rfl, rfl, member, rfl⟩
  case create kind walk value dest next =>
    exact .inr ⟨_, Strands.ctlCreate_strands h, rfl, rfl, rfl, rfl, member, rfl⟩
  case share o dest next => exact .inr ⟨_, Strands.ctlShare_strands h, rfl, rfl, rfl, rfl, member, rfl⟩
  case scopeExit ends rel next => exact .inr ⟨_, scopeExit_exact h, rfl, rfl, rfl, rfl, member, rfl⟩
  case host fn args waits dest writes next =>
    exact .inr ⟨_, hostNow_strands (waits := waits) now h, rfl, rfl, rfl, rfl, member, rfl⟩
  case input dest next => exact .inr ⟨_, input_strands h, rfl, rfl, rfl, rfl, member, rfl⟩

end

/-- The frames of an overlap site's members run in order: each the first
activation of an origin numbered below the site's. -/
theorem inOrder_frames (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      ∀ g ∈ (inOrderMembers m o site i entries).2, ∃ j, g.origin = o ++ [j] ∧ g.act = (o ++ [j], 0)
  | [], _, _ => by simp [inOrderMembers]
  | (entry, args) :: rest, m, i => by
    rw [inOrderMembers_cons]
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hm
    · exact ⟨_, rfl, rfl⟩
    · exact inOrder_frames o site rest _ _ g hm

/-! ## The steps a strand owes and the resumptions -/

section
variable {m n : Machine P}

/-- A step a strand owes, from its record `st` with the step taken off its
queue: a release or an end of life queues what it owes in front, and a
drop may complete the strand. -/
theorem pending_strands {st : Strand P} {p : Pending} {e : List Effect}
    (h : pendingStep m st p = .next n e) :
    (∃ pend, (∀ a, Pending.drop a ∉ pend) ∧ (∀ act, p ≠ .drop act) ∧
        n.strands = setL m.strands { st with pending := pend ++ st.pending }) ∨
      ∃ act, p = .drop act ∧ n.strands = setL m.strands
        { st with completed := st.completed || (st.frames.isEmpty && st.pending.isEmpty) } := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · rename_i m' pend rel
      cases h
      obtain ⟨_, same, ends⟩ := JoinWrites.releaseLog (W := fun _ => True) rel trivial
      refine .inl ⟨pend, fun a mem => ?_, fun _ eq => (by cases eq), ?_⟩
      · obtain ⟨_, eq⟩ := ends _ mem
        cases eq
      · rw [Strands.setStrand_strands, same]
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · rename_i m' pend life
      cases h
      refine .inl ⟨pend, fun a mem => ?_, fun _ eq => (by cases eq), ?_⟩
      · simp only [endOfLife] at life
        repeat' split at life
        all_goals first
          | contradiction
          | (simp only [Except.ok.injEq, Prod.mk.injEq] at life
             obtain ⟨_, rfl⟩ := life
             simp at mem)
      · rw [Strands.setStrand_strands, endOfLife_strands life]
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      exact .inr ⟨act, rfl, by
        rw [Strands.setStrand_strands, Machine.dropActivation_strands, Machine.emit_strands]⟩

/-- The end of a handle owes no drop. -/
theorem endHandle_noDrop {s : StrandId} {o : ObjId} {r : Option Place} {pend : List Pending}
    (h : endHandle m s o r = .ok (n, pend)) : ∀ a, Pending.drop a ∉ pend := by
  intro a mem
  obtain ⟨_, _, ends⟩ := JoinWrites.endHandleLog (W := fun _ => True) h
  obtain ⟨_, _, eq, _⟩ := ends _ mem
  cases eq

theorem close_noDrop {s : StrandId} {hs : List ObjId} {handle dest : Place} {pend : List Pending}
    (h : close m s hs handle dest = .ok (n, pend)) : ∀ a, Pending.drop a ∉ pend := by
  simp only [close] at h
  split at h
  · exact endHandle_noDrop h
  all_goals cases h

theorem complete_noDrop {s : StrandId} :
    ∀ (os : List ObjId) {m n : Machine P} {pend : List Pending},
      completeStatement m s os = .ok (n, pend) → ∀ a, Pending.drop a ∉ pend
  | [], _, _, _, h => by
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp
  | o :: os, _, _, _, h => by
    simp only [completeStatement] at h
    split at h
    · cases h
    · rename_i m' p first
      split at h
      · cases h
      · rename_i m'' q rest
        cases h
        intro a mem
        rcases List.mem_append.mp mem with l | r
        · exact endHandle_noDrop first a l
        · exact complete_noDrop os rest a r

/-- A join's step, once every strand it waits for has completed, resumes
the strand at the join's successor. -/
theorem joining_strands [Code C P] {c : C} {env : Env} {s : StrandId} {st : Strand P} {e : List Effect}
    {ids : List StrandId} {cells : List Cell} {next : P}
    (hend : m.ended = none) (hs : m.strand? s = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .joining ids cells next)
    (h : stepStrand c env m s = .next n e) :
    n.strands = setL m.strands (Strand.goto { st with steps := st.steps + 1, mode := .run } next) := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  split at h
  · rename_i m₃ h₃
    split at h
    · rename_i m₄ h₄
      cases h
      (simp only [Strands.setStrand_strands, Machine.dropActivations, Machine.emit_strands,
        Strands.joinResults_strands _ _ _ h₄, Strands.reduceCells_strands _ _ _ _ h₃, hp, hc]) <;> rfl
    · cases h
  · cases h

/-- A step of a drop on a strand that keeps a frame leaves it running. -/
theorem dropKeeps (st : Strand P) (frames : st.frames.isEmpty = false) :
    ({ st with completed := st.completed || (st.frames.isEmpty && st.pending.isEmpty) } : Strand P) = st := by
  (rw [frames, Bool.false_and, Bool.or_false]) <;> rfl

/-- A host call's resumption goes on at the call's successor. -/
theorem resume_strands [Code C P] {c : C} {env : Env} {s : StrandId} {st : Strand P} {e : List Effect}
    {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (hend : m.ended = none) (hs : m.strand? s = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .host k dest writes next produced)
    (h : stepStrand c env m s = .next n e) :
    n.strands = setL m.strands (Strand.goto { st with steps := st.steps + 1, mode := .run } next) := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · split at h
    · rename_i m' write
      cases h
      (simp only [Strands.setStrand_strands, lifecycleWrite_strands write, Machine.emit_strands, hp,
        hc]) <;> rfl
    · cases h

end

/-! ## A step taken whole -/

/-- The machine a row leaves before its control. -/
def rowMachine (x : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) : Machine P :=
  (({ x with store } : Machine P).emit s (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs)

theorem rowMachine_store (x : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    (rowMachine x s store evs).store = store := by
  unfold rowMachine
  (rw [Machine.noteClaims_store, Machine.emit_store]) <;> rfl

theorem rowMachine_counts (x : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent)
    (o : StrandId) : (rowMachine x s store evs).counts o = x.counts o := by
  unfold rowMachine
  (rw [Strands.noteClaims_counts, StepWalk.counts_emit]) <;> rfl

theorem rowMachine_strands (x : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    (rowMachine x s store evs).strands = x.strands := by
  unfold rowMachine
  (rw [Machine.noteClaims_strands, Machine.emit_strands]) <;> rfl

/-- Attribution changes the trace. Claims still come from the physical accesses. -/
theorem stamped_store (x : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) (w : WindowStamp) :
    (x.afterStampedRow s store evs w).store = store := by
  (rw [Machine.afterStampedRow_eq, Machine.noteClaims_store, Machine.emit_store]) <;> rfl

theorem stamped_counts (x : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent)
    (w : WindowStamp) (o : StrandId) : (x.afterStampedRow s store evs w).counts o = x.counts o := by
  (rw [Machine.afterStampedRow_eq, Strands.noteClaims_counts, StepWalk.counts_emit]) <;> rfl

theorem stamped_strands (x : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) (w : WindowStamp) :
    (x.afterStampedRow s store evs w).strands = x.strands := by
  (rw [Machine.afterStampedRow_eq, Machine.noteClaims_strands, Machine.emit_strands]) <;> rfl

/-- `Rel.row` of a row whose record is none. -/
theorem _root_.Kernel.FrameStep.Rel.plainRow {a : Machine P} {s y : StrandId} (h : FrameStep.Rel s a a) {r : StrandReach} {code : Row P} {t : Store} {evs : List RowEvent}
    {ctl : Control P} (ok : execRow r code a.store [] = .ok t evs ctl) : FrameStep.Rel s a (a.afterRow y t evs) := by
  have row := h.row (y := y) (stamp := ⟨none, [], none⟩) ok
  rw [WindowStamp.kinds_none] at row
  exact row

/-- A step is its strand's step, committed. -/
theorem commitOf [Code C P] {c : C} {env : Env} {x x' n : Machine P} {s : StrandId} {e : List Effect}
    (step : stepBy c env x s = some x') (raw : stepStrand c env x s = .next n e) : x' = commit n e := by
  simp only [stepBy, raw] at step
  split at step
  · exact (Option.some.inj step).symm
  · cases step

/-- The row and the control of a step, before it is committed, of a strand that
owes nothing and runs rows. -/
theorem rowRaw [Code C P] {c : C} {env : Env} {x n : Machine P} {s : StrandId} {e : List Effect} {st : Strand P}
    {f : Frame P} {fs : List (Frame P)} (raw : stepStrand c env x s = .next n e)
    (look : x.strand? s = some st) (empty : st.pending = []) (mode : st.mode = .run)
    (frames : st.frames = f :: fs) :
    ∃ store evs ctl, execRow st.reach (Code.rowAt c f.point f.act) x.store [] = .ok store evs ctl ∧
      applyControl env (x.afterStampedRow st.id store evs (rowStamp c x store st f fs ctl))
        (windowStrand { st with steps := st.steps + 1 } fs ctl (windowBoundary c x.store store st f fs ctl))
        f fs ctl
        (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next n e := by
  obtain ⟨hend, ⟨t₀, look₀, active⟩, room⟩ := stepStrand_next_shape raw
  have same : t₀ = st := Option.some.inj (look₀.symm.trans look)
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
      refine ⟨store, evs, ctl, row, ?_⟩
      rw [Machine.afterStampedRow_eq]
      exact raw

/-- A step of a strand that owes nothing and runs rows: its row, then its
control, committed. -/
theorem rowNext [Code C P] {c : C} {env : Env} {x x' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {fs : List (Frame P)} (step : stepBy c env x s = some x')
    (look : x.strand? s = some st) (empty : st.pending = []) (mode : st.mode = .run)
    (frames : st.frames = f :: fs) :
    ∃ store evs ctl m₂ e, execRow st.reach (Code.rowAt c f.point f.act) x.store [] = .ok store evs ctl ∧
      applyControl env (x.afterStampedRow st.id store evs (rowStamp c x store st f fs ctl))
        (windowStrand { st with steps := st.steps + 1 } fs ctl (windowBoundary c x.store store st f fs ctl))
        f fs ctl
        (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m₂ e ∧ x' = commit m₂ e := by
  obtain ⟨n', e, raw⟩ := stepBy_next step
  obtain ⟨store, evs, ctl, row, control⟩ := rowRaw raw look empty mode frames
  exact ⟨store, evs, ctl, n', e, row, control, commitOf step raw⟩

/-- The same, from the row's result. -/
theorem rowNextOf [Code C P] {c : C} {env : Env} {x x' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {fs : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (step : stepBy c env x s = some x') (look : x.strand? s = some st) (empty : st.pending = [])
    (mode : st.mode = .run) (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) x.store [] = .ok store evs ctl) :
    ∃ m₂ e, applyControl env (x.afterStampedRow st.id store evs (rowStamp c x store st f fs ctl))
        (windowStrand { st with steps := st.steps + 1 } fs ctl (windowBoundary c x.store store st f fs ctl))
        f fs ctl
        (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m₂ e ∧ x' = commit m₂ e := by
  obtain ⟨store', evs', ctl', m₂, e, row', ctlStep, done⟩ := rowNext step look empty mode frames
  rw [row] at row'
  injection row' with h1 h2 h3
  subst h1 h2 h3
  exact ⟨m₂, e, ctlStep, done⟩

/-- `rowNextOf` of a control at which no application's record can be made. -/
theorem rowNextOfPlain [Code C P] {c : C} {env : Env} {x x' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {fs : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (step : stepBy c env x s = some x') (look : x.strand? s = some st) (empty : st.pending = [])
    (mode : st.mode = .run) (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) x.store [] = .ok store evs ctl)
    (plain : ctl.endsWindow = false) :
    ∃ m₂ e, applyControl env (rowMachine x st.id store evs) { st with steps := st.steps + 1 } f fs ctl
        (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m₂ e ∧ x' = commit m₂ e := by
  obtain ⟨m₂, e, control, done⟩ := rowNextOf step look empty mode frames row
  rw [rowStamp_plain c x store st f fs plain, windowStrand_plain _ fs _ plain] at control
  exact ⟨m₂, e, control, done⟩

/-- `rowNextOf` from a machine that holds no window record, at a frame in no
call of a supplied window operation. -/
theorem rowNextOfBare [Code C P] {c : C} {env : Env} {x x' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {fs : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (bare : x.unrecorded = x) (named : appliesNoWindow c f fs = true)
    (step : stepBy c env x s = some x') (look : x.strand? s = some st) (empty : st.pending = [])
    (mode : st.mode = .run) (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) x.store [] = .ok store evs ctl) :
    ∃ m₂ e, applyControl env (rowMachine x st.id store evs) { st with steps := st.steps + 1 } f fs ctl
        (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m₂ e ∧ x' = commit m₂ e := by
  obtain ⟨m₂, e, control, done⟩ := rowNextOf step look empty mode frames row
  have none_ := Machine.bare_strand bare look
  rw [rowStamp_unapplied c (Machine.bare_members bare) store none_ named,
    windowBoundary_unapplied c x.store store none_ named, windowStrand_none] at control
  exact ⟨m₂, e, control, done⟩

/-- `rowRaw` where only the machine the control runs at matters, and not what the
strand records of its windows. -/
theorem rowRawWith [Code C P] {c : C} {env : Env} {x n : Machine P} {s : StrandId} {e : List Effect} {st : Strand P}
    {f : Frame P} {fs : List (Frame P)} (raw : stepStrand c env x s = .next n e)
    (look : x.strand? s = some st) (empty : st.pending = []) (mode : st.mode = .run)
    (frames : st.frames = f :: fs) :
    ∃ store evs ctl stamp windows, execRow st.reach (Code.rowAt c f.point f.act) x.store [] = .ok store evs ctl ∧
      applyControl env (x.afterStampedRow st.id store evs stamp) { st with steps := st.steps + 1, windows } f fs ctl
        (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next n e := by
  obtain ⟨store, evs, ctl, row, control⟩ := rowRaw raw look empty mode frames
  exact ⟨store, evs, ctl, _, (windowStrand { st with steps := st.steps + 1 } fs ctl
    (windowBoundary c x.store store st f fs ctl)).windows, row, control⟩

/-- `rowNext` in the form of `rowRawWith`. -/
theorem rowNextWith [Code C P] {c : C} {env : Env} {x x' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {fs : List (Frame P)} (step : stepBy c env x s = some x')
    (look : x.strand? s = some st) (empty : st.pending = []) (mode : st.mode = .run)
    (frames : st.frames = f :: fs) :
    ∃ store evs ctl stamp windows m₂ e,
      execRow st.reach (Code.rowAt c f.point f.act) x.store [] = .ok store evs ctl ∧
      applyControl env (x.afterStampedRow st.id store evs stamp) { st with steps := st.steps + 1, windows } f fs ctl
        (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m₂ e ∧ x' = commit m₂ e := by
  obtain ⟨n', e, raw⟩ := stepBy_next step
  obtain ⟨store, evs, ctl, stamp, windows, row, control⟩ := rowRawWith raw look empty mode frames
  exact ⟨store, evs, ctl, stamp, windows, n', e, row, control, commitOf step raw⟩

/-- `rowNextOf` in the form of `rowRawWith`. -/
theorem rowNextOfWith [Code C P] {c : C} {env : Env} {x x' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {fs : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (step : stepBy c env x s = some x') (look : x.strand? s = some st) (empty : st.pending = [])
    (mode : st.mode = .run) (frames : st.frames = f :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) x.store [] = .ok store evs ctl) :
    ∃ stamp windows m₂ e,
      applyControl env (x.afterStampedRow st.id store evs stamp) { st with steps := st.steps + 1, windows } f fs ctl
        (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m₂ e ∧ x' = commit m₂ e := by
  obtain ⟨m₂, e, control, done⟩ := rowNextOf step look empty mode frames row
  exact ⟨_, (windowStrand { st with steps := st.steps + 1 } fs ctl
    (windowBoundary c x.store store st f fs ctl)).windows, m₂, e, control, done⟩

/-- A step of a strand that owes a step: that step, committed. -/
theorem pendingNext [Code C P] {c : C} {env : Env} {x x' : Machine P} {s : StrandId} {st : Strand P}
    {p : Pending} {ps : List Pending} (step : stepBy c env x s = some x')
    (look : x.strand? s = some st) (owes : st.pending = p :: ps) :
    ∃ n e, pendingStep x { st with steps := st.steps + 1, pending := ps } p = .next n e ∧
      x' = commit n e := by
  obtain ⟨n', e, raw⟩ := stepBy_next step
  have done := commitOf step raw
  obtain ⟨hend, ⟨t₀, look₀, active⟩, room⟩ := stepStrand_next_shape raw
  have same : t₀ = st := Option.some.inj (look₀.symm.trans look)
  rw [same] at active
  rw [stepStrand_pending hend look active room owes] at raw
  exact ⟨n', e, raw, done⟩

/-! ## What the steps a strand owes leave of the origins and activations -/

theorem emitOrigins (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).origins = m.origins := by
  unfold Machine.emit
  split <;> rfl

theorem setObjOrigins (m : Machine P) (o : ObjId) (ob : Obj) : (m.setObj o ob).origins = m.origins := rfl

theorem setObjStore (m : Machine P) (o : ObjId) (ob : Obj) : (m.setObj o ob).store = m.store := rfl

theorem setStrandOrigins (m : Machine P) (st : Strand P) : (m.setStrand st).origins = m.origins := rfl

theorem setStrandActs (m : Machine P) (st : Strand P) : (m.setStrand st).store.acts = m.store.acts := rfl

theorem dropOrigins (m : Machine P) (act : ActId) : (m.dropActivation act).origins = m.origins := rfl

theorem dropActs (m : Machine P) (act : ActId) :
    (m.dropActivation act).store.acts = m.store.acts.filter (· != act) := rfl

theorem dropCounts (m : Machine P) (act : ActId) (o : StrandId) :
    (m.dropActivation act).counts o = m.counts o := rfl

theorem memDrop {l : List ActId} {a act : ActId} : a ∈ l.filter (· != act) ↔ a ∈ l ∧ a ≠ act := by
  simp only [List.mem_filter, bne_iff_ne]

theorem endHandleMoves {m n : Machine P} {s : StrandId} {o : ObjId} {r : Option Place}
    {qs : List Pending} (h : endHandle m s o r = .ok (n, qs)) :
    n.origins = m.origins ∧ n.store.acts = m.store.acts := by
  unfold endHandle at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · dsimp only at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp only [emitOrigins, setObjOrigins], by simp only [Machine.emit_store, setObjStore]⟩
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp only [emitOrigins, setObjOrigins], by simp only [Machine.emit_store, setObjStore]⟩

theorem endHandlesMoves {s : StrandId} {os : List ObjId} {m n : Machine P} {qs : List Pending}
    (h : endHandles m s os = .ok (n, qs)) : n.origins = m.origins ∧ n.store.acts = m.store.acts := by
  induction os generalizing m n qs with
  | nil =>
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons o os ih =>
    rw [endHandles] at h
    split at h
    · contradiction
    · next m' p e =>
      split at h
      · contradiction
      · next m'' q f =>
        cases h
        obtain ⟨o1, a1⟩ := endHandleMoves e
        obtain ⟨o2, a2⟩ := ih f
        exact ⟨o2.trans o1, a2.trans a1⟩

theorem releaseMoves {w : Owned → List ObjId} {m n : Machine P} {s : StrandId} {p : Place}
    {qs : List Pending} (h : release w m s p = .ok (n, qs)) :
    n.origins = m.origins ∧ n.store.acts = m.store.acts := by
  unfold release at h
  split at h
  · next value store _ put =>
    have first : (({ m with store } : Machine P).emit s
        [.access { kind := .consume, place := p }]).origins = m.origins ∧
        (({ m with store } : Machine P).emit s
        [.access { kind := .consume, place := p }]).store.acts = m.store.acts := by
      refine ⟨by simp only [emitOrigins], ?_⟩
      simp only [Machine.emit_store]
      exact FrameStep.put_acts put
    cases value with
    | ref =>
      cases h
      exact first
    | range =>
      cases h
      exact first
    | owned v =>
      obtain ⟨o2, a2⟩ := endHandlesMoves h
      refine ⟨o2.trans ?_, a2.trans ?_⟩
      · split
        · exact first.1
        · exact (emitOrigins _ _ _).trans first.1
      · split
        · exact first.2
        · simp only [Machine.emit_store]
          exact FrameStep.put_acts put
  · contradiction

theorem endOfLifeMoves {m n : Machine P} {s : StrandId} {o : ObjId} {r : Option Place}
    {qs : List Pending} (h : endOfLife m s o r = .ok (n, qs)) :
    n.origins = m.origins ∧ n.store.acts = m.store.acts := by
  unfold endOfLife at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · dsimp only at h
      split at h
      · split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by simp only [emitOrigins, setObjOrigins], by simp only [Machine.emit_store, setObjStore]⟩
        · contradiction
      · split at h
        · contradiction
        · split at h
          · contradiction
          · split at h
            · contradiction
            · next store put =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨by simp only [emitOrigins, setObjOrigins], ?_⟩
              simp only [Machine.emit_store]
              rw [FrameStep.put_acts put, FrameStep.setRoot_acts]
              simp only [Machine.emit_store, setObjStore]

/-- A step a strand owes keeps every origin's counts. -/
theorem pendingOrigins {m n : Machine P} {st : Strand P} {p : Pending} {e : List Effect}
    (h : pendingStep m st p = .next n e) : n.origins = m.origins := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · rename_i m' pend rel
      cases h
      exact (setStrandOrigins _ _).trans (releaseMoves rel).1
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · rename_i m' pend life
      cases h
      exact (setStrandOrigins _ _).trans (endOfLifeMoves life).1
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      exact (setStrandOrigins _ _).trans ((dropOrigins _ _).trans (emitOrigins _ _ _))

theorem pendingCounts {m n : Machine P} {st : Strand P} {p : Pending} {e : List Effect}
    (h : pendingStep m st p = .next n e) (o : StrandId) : n.counts o = m.counts o := by
  unfold Machine.counts
  rw [pendingOrigins h]

/-- A release or an end of life keeps the activations. -/
theorem pendingKeepsActs {m n : Machine P} {st : Strand P} {p : Pending} {e : List Effect}
    (h : pendingStep m st p = .next n e) (notDrop : ∀ act, p ≠ .drop act) :
    n.store.acts = m.store.acts := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · rename_i m' pend rel
      cases h
      exact (setStrandActs _ _).trans (releaseMoves rel).2
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · rename_i m' pend life
      cases h
      exact (setStrandActs _ _).trans (endOfLifeMoves life).2
    · cases h
  | drop act => exact absurd rfl (notDrop act)

/-- A drop ends its activation. -/
theorem dropStepActs {m n : Machine P} {st : Strand P} {act : ActId} {e : List Effect}
    (h : pendingStep m st (.drop act) = .next n e) : n.store.acts = m.store.acts.filter (· != act) := by
  simp only [pendingStep] at h
  split at h
  · cases h
  · cases h
    rw [setStrandActs, dropActs, Machine.emit_store]

end ReplaySteps
end Kernel
