import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.ConcurrencyProof.OwnStep
import Whitefoot.ConcurrencyProof.StepWalk
import Whitefoot.ConcurrencyProof.JoinWrites
import Whitefoot.OwnProofs.Strands

/-! # The record a strand's step sets (#1168)

A step of a strand replaces its record and changes nothing else of the
strands but the new strand a start adds. By the step's kind: a control's
frames and queue above the callers, an owed step's queue, a join's or a
statement's resumption. The steps a strand owes queue no drop.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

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

theorem tail_strands {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (h : applyControl env m1 st f callers (.tail entry args rel) accs eff = .next m₂ e) :
    m₂.strands = setL m1.strands { st with
      frames :=
        { point := entry, act := (f.origin, (m1.counts f.origin).acts), dests := f.dests,
          origin := f.origin } :: callers,
      pending := st.pending ++ (rel.map fun x => (st.reached x.1, x.2)).map
        (fun x => Pending.release x.1 x.2) ++ [Pending.drop f.act] } := by
  simp only [applyControl] at h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  (rw [Strands.setStrand_strands, Strands.setCounts_strands, Machine.emit_strands]) <;> rfl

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
    (rw [Strands.setStrand_strands, Machine.emit_strands, OwnStep.inOrderMembers_strands]) <;> rfl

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
  simp only [applyControl] at h
  split at h
  · rename_i m' pend closed
    cases h
    refine ⟨m', pend, closed, ?_⟩
    (rw [Strands.setStrand_strands, OwnStep.close_strands closed]) <;> rfl
  · cases h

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
      | (cases h; exact .inr (.inl ⟨rfl, _, Strands.setStrand_strands _ _⟩))
  | cons g rest =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; left; simp only [Machine.emit_strands]; done)
      | (cases h
         refine .inr (.inr ⟨g, rest, rfl, ?_⟩)
         have hs := writePairs_strands ‹writePairs _ _ _ _ = .ok _›
         simp only [Strands.setStrand_strands, hs, Machine.dropActivation, Machine.dropActivations,
           Machine.emit_strands])

/-- A scope exit goes on at its successor, owing the releases it names
through the strand's redirects. -/
theorem scopeExit_exact {ends : List Root} {rel : List (Place × (Owned → List ObjId))} {next : P}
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

/-- A control that does not wait, other than an atomic statement's end,
keeps its strand's mode and the object its statement holds, in an
execution that runs every overlap site in order. -/
theorem controlKeeps {ctl : Control P} (now : ctl.waits = false) (notEnd : ∀ n, ctl ≠ .atomicEnd n)
    (order : ∀ o i, env.overlap o i = false)
    (h : applyControl env m1 st f callers ctl accs eff = .next m₂ e) :
    m₂.strands = m1.strands ∨ ∃ X : Strand P, m₂.strands = setL m1.strands X ∧ X.id = st.id ∧
      X.mode = st.mode ∧ X.holding = st.holding ∧ X.readOnly = st.readOnly := by
  cases ctl
  case goto n => exact .inr ⟨_, Strands.goto_strands h, rfl, rfl, rfl, rfl⟩
  case call entry args dests resume => exact .inr ⟨_, Strands.call_strands h, rfl, rfl, rfl, rfl⟩
  case ret results =>
    rcases Strands.ret_strands h with same | ⟨_, _, _, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, _, _, eq⟩
    · exact .inl same
    · exact .inr ⟨_, eq, rfl, rfl, rfl, rfl⟩
    · exact .inr ⟨_, eq, rfl, rfl, rfl, rfl⟩
    · exact .inr ⟨_, eq, rfl, rfl, rfl, rfl⟩
  case tail entry args rel => exact .inr ⟨_, tail_strands h, rfl, rfl, rfl, rfl⟩
  case start => simp [Control.waits] at now
  case join => simp [Control.waits] at now
  case joinOne => simp [Control.waits] at now
  case close => simp [Control.waits] at now
  case atomicBegin => simp [Control.waits] at now
  case endExecution => simp [Control.waits] at now
  case atomicEnd n => exact absurd rfl (notEnd n)
  case overlap members cells next =>
    exact .inr ⟨_, inOrder_strands (order _ _) h, rfl, rfl, rfl, rfl⟩
  case create kind walk value dest next =>
    exact .inr ⟨_, Strands.ctlCreate_strands h, rfl, rfl, rfl, rfl⟩
  case share o dest next => exact .inr ⟨_, Strands.ctlShare_strands h, rfl, rfl, rfl, rfl⟩
  case scopeExit ends rel next => exact .inr ⟨_, scopeExit_exact h, rfl, rfl, rfl, rfl⟩
  case host fn args waits dest writes next =>
    exact .inr ⟨_, hostNow_strands (waits := waits) now h, rfl, rfl, rfl, rfl⟩
  case input dest next => exact .inr ⟨_, input_strands h, rfl, rfl, rfl, rfl⟩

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
      · obtain ⟨_, _, eq⟩ := ends _ mem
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
  obtain ⟨_, _, eq⟩ := ends _ mem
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

end ReplaySteps
end Kernel
