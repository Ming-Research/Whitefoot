module

public import Whitefoot.SafetyPremises.States
public import Whitefoot.SafetyProof.PrefixInduction
public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.DescribeProof.WindowInterval
public import Whitefoot.CallProof.CallWritten

/-! # Entry and subsequent turns of a supplied activation on one history -/

@[expose] public section

namespace Kernel.SuppliedRunsFor
open PrefixInduction DescribeProof

variable {C : Type} [Code C SourcePt] {code : C} {layout : PointLayout SourcePt}
  {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {m₀ m : Machine SourcePt} {s₀ s : StrandId} {st₀ st : Strand SourcePt}
  {f₀ f : Frame SourcePt} {fn : String} {sig : EntrySig (R.setting src)}
  {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}

/-- Keep the caller's choice of execution, in particular the histories
quantified by CloseReturnsFor. The entry can be the current cut. -/
theorem onHistory (formed : start.Formed)
    (h : SuppliedRunsFor (R := R) src env start code layout m₀ s₀ st₀ f₀ m s st f fn sig ty written)
    {before later : List (Machine SourcePt)}
    (ex : Execution (⟨code, start, formed⟩ : Started C) env (m :: later))
    (same : FrameSlot.Same (m₀ :: before) (m :: later) s₀ s st₀ st f₀ f) :
    let c : Started C := ⟨code, start, formed⟩
    ∃ ms i, RunTo c env ms later.length ∧ i ≤ later.length ∧
      ms i = m₀ ∧ prior ms i = before ∧ ms later.length = m ∧ prior ms later.length = later ∧
      RunningFrame c env (ms i) s₀ st₀ f₀ ∧ RunningFrame c env (ms later.length) s st f := by
  obtain ⟨ms, run, last, tail⟩ := indexed ex
  have cut := same.through.ordered
  have within : (m₀ :: before) <:+ ms later.length :: prior ms later.length := by
    rw [last, tail]
    exact cut
  obtain ⟨i, le, first, rest⟩ := SelectedPrefix.suffix within
  refine ⟨ms, i, run, le, first.symm, rest.symm, last, tail, ?_, ?_⟩
  · rw [← first]
    exact ⟨newest_reached (execution_suffix _ _ _ ex cut), h.began.2⟩
  · rw [last]
    exact ⟨newest_reached ex, h.runs.2⟩

/-- Use the execution inside Invocation when no particular return
history has been fixed. Both strand witnesses are the original ones. -/
theorem interval (formed : start.Formed)
    (h : SuppliedRunsFor (R := R) src env start code layout m₀ s₀ st₀ f₀ m s st f fn sig ty written) :
    let c : Started C := ⟨code, start, formed⟩
    ∃ ms i n, RunTo c env ms n ∧ i ≤ n ∧ ms i = m₀ ∧ ms n = m ∧
      RunningFrame c env (ms i) s₀ st₀ f₀ ∧ RunningFrame c env (ms n) s st f ∧
      FrameSlot.Same (ms i :: prior ms i) (ms n :: prior ms n) s₀ s st₀ st f₀ f := by
  obtain ⟨before, later, ex, same⟩ := h.invocation
  have actualRun := (executionFrom_started (c := (⟨code, start, formed⟩ : Started C)) _).mp ex
  obtain ⟨ms, i, run, le, first, rest, last, tail, began, now⟩ := h.onHistory formed actualRun same
  refine ⟨ms, i, later.length, run, le, first, last, began, now, ?_⟩
  rw [first, rest, last, tail]
  exact same

#print axioms interval

end Kernel.SuppliedRunsFor

namespace Kernel.FrameSlot

variable {C P : Type} [Code C P] {c : C} {env : Env} {s : StrandId}
  {m last : Machine P} {prior later : List (Machine P)} {st : Strand P}
  {f : Frame P} {fs : List (Frame P)}

/-- A successful row on the original history. Its stamp and deferred
window work both use the actual stack and the pre-operation store. -/
def RowTurn (c : C) (env : Env) (a b : Machine P) (s : StrandId) (st : Strand P)
    (f : Frame P) (fs : List (Frame P)) : Prop :=
  a.strand? s = some st ∧ st.pending = [] ∧ st.mode = .run ∧ st.frames = f :: fs ∧
  stepBy c env a s = some b ∧
  ∃ store evs ctl n e, execRow st.reach (Code.rowAt c f.point f.act) a.store [] = .ok store evs ctl ∧
    applyControl env (a.afterStampedRow st.id store evs (rowStamp c a store st f fs ctl))
      (windowStrand { st with steps := st.steps + 1 } fs ctl (windowBoundary c a.store store st f fs ctl))
      f fs ctl (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
      .next n e ∧ b = commit n e

/-- Scan only as far as the next row. A prefix may stop before the first
turn or between pending actions. Each pending turn keeps its old tail and
the work inserted at its head, and recurses on a strictly shorter interval. -/
inductive ToRow (c : C) (env : Env) (s : StrandId) (f : Frame P) (fs : List (Frame P))
    (last : Machine P) (later : List (Machine P)) :
    Machine P → List (Machine P) → Strand P → Prop where
  | idle {m : Machine P} {prior : List (Machine P)} {st : Strand P} :
      BeforeDispatch c env s st m prior last later → last.strand? s = some st →
      ToRow c env s f fs last later m prior st
  | row {m a b : Machine P} {prior earlier : List (Machine P)} {st : Strand P} :
      BeforeDispatch c env s st m prior a earlier →
      (m :: prior) <:+ (a :: earlier) → (b :: a :: earlier) <:+ (last :: later) →
      RowTurn c env a b s st f fs → ToRow c env s f fs last later m prior st
  | pending {m a b n : Machine P} {prior earlier : List (Machine P)} {st : Strand P}
      {p : Pending} {ps added : List Pending} {e : List Effect} :
      BeforeDispatch c env s st m prior a earlier →
      (m :: prior) <:+ (a :: earlier) → (b :: a :: earlier) <:+ (last :: later) →
      a.strand? s = some st → stepBy c env a s = some b → st.pending = p :: ps →
      pendingStep a { st with steps := st.steps + 1, pending := ps } p = .next n e →
      b = commit n e → (∀ act, Pending.drop act ∉ added) →
      b.strands = Strands.setL a.strands { st with steps := st.steps + 1, pending := added ++ ps } →
      ToRow c env s f fs last later b (a :: earlier)
        { st with steps := st.steps + 1, pending := added ++ ps } →
      ToRow c env s f fs last later m prior st

theorem toRow {m start : Machine P} {prior : List (Machine P)} {st : Strand P}
    (history : ExecutionFrom c env start (last :: later))
    (sub : (m :: prior) <:+ (last :: later)) (initial : FrameStep.Inv m)
    (found : m.strand? s = some st) (mode : st.mode = .run) (frames : st.frames = f :: fs) :
    ToRow c env s f fs last later m prior st := by
  cases due : st.pending with
  | nil =>
    rcases locate_dispatch initial found mode history sub with
      ⟨look, idle⟩ | ⟨a, b, xs, left, right, look, before, step⟩
    · exact .idle idle look
    exact .row before left right ⟨look, due, mode, frames, step, ReplaySteps.rowNext step look due mode frames⟩
  | cons p ps =>
    have stack : st.frames ≠ [] := by simp [frames]
    rcases locate_pending initial found mode stack due history sub with
      ⟨look, idle⟩ | ⟨a, b, xs, left, right, look, before, step, n, e, added, ran, done, drops, strands⟩
    · exact .idle idle look
    let next := { st with steps := st.steps + 1, pending := added ++ ps }
    have lookup : b.strand? s = some next := by
      rw [Machine.strand?, strands]
      have id : st.id = s := strand?_id look
      exact FrameStep.strand?_setStrand_self a (st := next) id look
    have more : (m :: prior) <:+ (b :: a :: xs) := left.trans (List.suffix_cons _ _)
    have inv := FrameStep.inv_reaches (interval (interval history right).1 more).2 initial
    exact .pending before left right look step due ran done drops strands
      (toRow history right inv lookup mode frames)
termination_by later.length - prior.length
decreasing_by
  have h := left.length_le
  have k := right.length_le
  simp only [List.length_cons] at h k ⊢
  omega

private theorem runningCut {start a : Machine P} {past : List (Machine P)}
    (history : ExecutionFrom c env start (last :: later)) (going : last.ended = none)
    (sub : (a :: past) <:+ (last :: later)) : a.ended = none := by
  cases (interval history sub).2 with
  | refl => exact going
  | step _ _ _ _ step _ => exact ReadyArrivalsProof.running_of_stepAt step

/-- A main return ends the machine. Every other successful return
removes this frame, even if the result still has to be released. -/
private theorem noReturn {a b : Machine P} {store : Store} {events : List RowEvent}
    {results : List Owned} (turn : RowTurn c env a b s st f fs)
    (safe : (s ≠ [] ∨ fs ≠ []) ∨ b.ended = none)
    (live : (FrameSlot.mk s fs.length f.act).live b = true)
    (row : execRow st.reach (Code.rowAt c f.point f.act) a.store [] = .ok store events (.ret results)) :
    False := by
  obtain ⟨look, empty, mode, stack, step, _⟩ := turn
  rcases safe with inner | going
  · obtain ⟨next, found, frames⟩ := pop step look empty mode stack row inner
    simp [FrameSlot.live, frame?, found, frames] at live
  obtain ⟨_, _, n, _, control, rfl⟩ := ReplaySteps.rowNextOfWith step look empty mode stack row
  obtain ⟨next, id, frames, strands⟩ :=
    CallProof.return_frames control (show n.ended = none from going)
  rw [ReplaySteps.stamped_strands] at strands
  have found : n.strand? s = some next := by
    change Strands.strandAt n.strands s = _
    rw [strands]
    exact Strands.strandAt_setL_self (y := st) look id.symm
  simp [FrameSlot.live, frame?, ExitOthers.commit_strand?, found, frames] at live

/-- With a running endpoint, even a main return is excluded. The
pending queue need only be empty at the beginning of this suffix. -/
theorem returnIdle {start : Machine P}
    (initial : FrameStep.Inv m) (found : m.strand? s = some st)
    (empty : st.pending = []) (mode : st.mode = .run) (stack : st.frames = f :: fs)
    (history : ExecutionFrom c env start (last :: later)) (going : last.ended = none)
    (path : (FrameSlot.mk s fs.length f.act).Through (m :: prior) (last :: later))
    (returns : ∀ store out events ctl,
      execRow st.reach (Code.rowAt c f.point f.act) store [] = .ok out events ctl →
      ∃ results, ctl = .ret results) :
    last.strand? s = some st ∧ BeforeDispatch c env s st m prior last later := by
  rcases locate_dispatch initial found mode history path.ordered with idle |
    ⟨a, b, xs, left, right, look, _, step⟩
  · exact idle
  have live := path.present b _ (left.trans (List.suffix_cons b _)) right
  have turn : RowTurn c env a b s st f fs :=
    ⟨look, empty, mode, stack, step, ReplaySteps.rowNext step look empty mode stack⟩
  obtain ⟨_, _, _, _, _, ran, _⟩ := turn.2.2.2.2.2
  obtain ⟨_, eq⟩ := returns _ _ _ _ ran
  rw [eq] at ran
  exact (noReturn turn (.inr (runningCut history going right)) live ran).elim

/-- While a returning frame survives, cleanup can advance the step
counter and change the pending queue, but cannot execute the return.
This conclusion concerns the strand only, not the shared store. -/
private theorem ToRow.staysAt (scan : ToRow c env s f fs last later m prior st)
    (safe : ∀ b past, (b :: past) <:+ (last :: later) →
      (s ≠ [] ∨ fs ≠ []) ∨ b.ended = none)
    (path : (FrameSlot.mk s fs.length f.act).Through (m :: prior) (last :: later))
    (returns : ∀ store out events ctl,
      execRow st.reach (Code.rowAt c f.point f.act) store [] = .ok out events ctl →
      ∃ results, ctl = .ret results) :
    ∃ steps pending, st.steps ≤ steps ∧
      last.strand? s = some { st with steps, pending } := by
  induction scan with
  | @idle _ _ current _ look => exact ⟨current.steps, current.pending, Nat.le_refl _, look⟩
  | row _ left right turn =>
    have live := path.present _ _ (left.trans (List.suffix_cons _ _)) right
    obtain ⟨store, events, ctl, _, _, ran, _⟩ := turn.2.2.2.2.2
    obtain ⟨_, eq⟩ := returns _ store events ctl ran
    rw [eq] at ran
    exact (noReturn turn (safe _ _ right) live ran).elim
  | pending _ left right _ _ _ _ _ _ _ _ ih =>
    have sub := path.restrict (left.trans (List.suffix_cons _ _)) right (List.suffix_refl _)
    obtain ⟨steps, pending, le, look⟩ := ih sub returns
    exact ⟨steps, pending, Nat.le_trans (Nat.le_succ _) le, look⟩

theorem ToRow.stays (scan : ToRow c env s f fs last later m prior st)
    (inner : s ≠ [] ∨ fs ≠ [])
    (path : (FrameSlot.mk s fs.length f.act).Through (m :: prior) (last :: later))
    (returns : ∀ store out events ctl,
      execRow st.reach (Code.rowAt c f.point f.act) store [] = .ok out events ctl →
      ∃ results, ctl = .ret results) :
    ∃ steps pending, st.steps ≤ steps ∧
      last.strand? s = some { st with steps, pending } := by
  exact scan.staysAt (fun _ _ _ => .inl inner) path returns

private theorem resumeReturns {inputs : Inputs} {R : Reader} {src : SourceProgram} {sites : Prelude.LinkedSites}
    {reach : StrandReach} {top : Frame SourcePt} {i : Nat} {name : String}
    {row : ActId → Row SourcePt}
    (prepared : R.codeFor src inputs = some sites)
    (point : top.point = Prelude.resumePt i)
    (selected : Prelude.suppliedRow? sites.definitions (Prelude.resumePt i) = some (name, row)) :
    ∀ store out events ctl,
      execRow reach (Code.rowAt sites top.point top.act) store [] = .ok out events ctl →
      ∃ results, ctl = .ret results := by
  intro store out events ctl ran
  change execRow reach (Prelude.linkedRow sites.definitions sites.sites.rowAt
    top.point top.act) store [] = _ at ran
  rw [point, Prelude.linkedRow_at selected] at ran
  obtain ⟨value, eq⟩ := Prelude.sourceResume_returns (Reader.execution_parts prepared).1 selected ran
  exact ⟨[value], eq⟩

/-- Scan the given history from installation of the resume point,
even when there are still releases to perform at either cut. -/
private theorem resumePrefixAt {R : Reader} {src : SourceProgram} {sites : Prelude.LinkedSites}
    {first a z : Machine SourcePt} {strand : Strand SourcePt}
    {top : Frame SourcePt} {below : List (Frame SourcePt)}
    {past tail : List (Machine SourcePt)} {i : Nat} {name : String}
    {row : ActId → Row SourcePt}
    (prepared : R.codeFor src env.inputs = some sites)
    (point : top.point = Prelude.resumePt i)
    (selected : Prelude.suppliedRow? sites.definitions (Prelude.resumePt i) = some (name, row))
    (initial : FrameStep.Inv a) (found : a.strand? s = some strand)
    (mode : strand.mode = .run)
    (stack : strand.frames = top :: below) (safe : (s ≠ [] ∨ below ≠ []) ∨ z.ended = none)
    (history : ExecutionFrom sites env first (z :: tail))
    (path : (FrameSlot.mk s below.length top.act).Through (a :: past) (z :: tail)) :
    ToRow sites env s top below z tail a past strand ∧
    ∃ steps pending, strand.steps ≤ steps ∧
      z.strand? s = some { strand with steps, pending } := by
  have scan := toRow history path.ordered initial found mode stack
  refine ⟨scan, scan.staysAt (fun _ _ sub => safe.imp_right fun going =>
    runningCut history going sub) path ?_⟩
  exact resumeReturns prepared point selected

theorem resumePrefix {R : Reader} {src : SourceProgram} {sites : Prelude.LinkedSites}
    {first a z : Machine SourcePt} {strand : Strand SourcePt}
    {top : Frame SourcePt} {below : List (Frame SourcePt)}
    {past tail : List (Machine SourcePt)} {i : Nat} {name : String}
    {row : ActId → Row SourcePt}
    (prepared : R.codeFor src env.inputs = some sites)
    (point : top.point = Prelude.resumePt i)
    (selected : Prelude.suppliedRow? sites.definitions (Prelude.resumePt i) = some (name, row))
    (initial : FrameStep.Inv a) (found : a.strand? s = some strand)
    (mode : strand.mode = .run)
    (stack : strand.frames = top :: below) (inner : s ≠ [] ∨ below ≠ [])
    (history : ExecutionFrom sites env first (z :: tail))
    (path : (FrameSlot.mk s below.length top.act).Through (a :: past) (z :: tail)) :
    ToRow sites env s top below z tail a past strand ∧
    ∃ steps pending, strand.steps ≤ steps ∧
      z.strand? s = some { strand with steps, pending } := by
  exact resumePrefixAt prepared point selected initial found mode stack (.inl inner) history path

/-- A supplied resume row can only return. If its activation survives
through the cut, all intervening steps belong to other sources. This
also covers a final row whose result is known without taking its step. -/
theorem resumeIdle {R : Reader} {src : SourceProgram} {sites : Prelude.LinkedSites}
    {first a z : Machine SourcePt} {strand : Strand SourcePt}
    {top : Frame SourcePt} {below : List (Frame SourcePt)}
    {past tail : List (Machine SourcePt)} {i : Nat} {name : String}
    {row : ActId → Row SourcePt}
    (prepared : R.codeFor src env.inputs = some sites)
    (point : top.point = Prelude.resumePt i)
    (selected : Prelude.suppliedRow? sites.definitions (Prelude.resumePt i) = some (name, row))
    (initial : FrameStep.Inv a) (found : a.strand? s = some strand)
    (empty : strand.pending = []) (mode : strand.mode = .run)
    (stack : strand.frames = top :: below) (inner : s ≠ [] ∨ below ≠ [])
    (history : ExecutionFrom sites env first (z :: tail))
    (path : (FrameSlot.mk s below.length top.act).Through (a :: past) (z :: tail)) :
    z.strand? s = some strand ∧ BeforeDispatch sites env s strand a past z tail := by
  have returns : Returning sites s strand top below := by
    refine ⟨empty, mode, stack, inner, ?_⟩
    exact resumeReturns prepared point selected
  rcases locate_dispatch initial found mode history path.ordered with idle |
    ⟨x, y, xs, left, right, look, _, step⟩
  · exact idle
  have live := path.present y _ (left.trans (List.suffix_cons y _)) right
  exact False.elim ((returns.other (env := env) (src := .strand s) look step live).1 rfl)

#print axioms resumePrefix
#print axioms ToRow.stays
#print axioms resumeIdle
#print axioms toRow

end Kernel.FrameSlot

namespace Kernel.SuppliedRunsFor
open FrameSlot Prelude

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {m₀ m : Machine SourcePt} {s₀ s : StrandId} {st₀ st : Strand SourcePt}
  {f₀ f : Frame SourcePt} {fn : String} {sig : EntrySig (R.setting src)}
  {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}

/-- The first dispatch from a running entry has no pending work. Keep both
cuts so the continuation can be scanned on exactly the remaining suffix. -/
theorem entryTurn {C : Type} [Code C SourcePt] {code : C} {layout : PointLayout SourcePt}
    (formed : start.Formed)
    (h : SuppliedRunsFor (R := R) src env start code layout m₀ s₀ st₀ f₀ m s st f fn sig ty written)
    {before later : List (Machine SourcePt)}
    (history : ExecutionFrom code env (startWith code start) (m :: later))
    (sub : (m₀ :: before) <:+ (m :: later)) :
    (m.strand? s₀ = some st₀ ∧ BeforeDispatch code env s₀ st₀ m₀ before m later) ∨
    ∃ a b earlier fs, (m₀ :: before) <:+ (a :: earlier) ∧ (b :: a :: earlier) <:+ (m :: later) ∧
      BeforeDispatch code env s₀ st₀ m₀ before a earlier ∧ RowTurn code env a b s₀ st₀ f₀ fs := by
  obtain ⟨reach, _, found, empty, mode, fs, stack⟩ := h.began
  have initial : FrameStep.Inv (startWith code start : Machine SourcePt) :=
    FrameStep.inv_start (⟨code, start, formed⟩ : Started C)
  rcases locate_dispatch (FrameStep.inv_reaches reach initial) found mode history sub with
    idle | ⟨a, b, earlier, left, right, look, prior, step⟩
  · exact .inl idle
  exact .inr ⟨a, b, earlier, fs, left, right, prior, look, empty, mode, stack, step,
    ReplaySteps.rowNext step look empty mode stack⟩

/-- Classify the first operation at its own pre-row store, which can
differ from the installation store after other strands have run. -/
theorem entryControl {c : LinkedSites} (prepared : R.codeFor src env.inputs = some c)
    (h : SuppliedRunsFor (R := R) src env start c (c.layout (R.layout src))
      m₀ s₀ st₀ f₀ m s st f fn sig ty written)
    {a b : Machine SourcePt} {fs : List (Frame SourcePt)}
    (turn : RowTurn c env a b s₀ st₀ f₀ fs) :
    ∃ out events ctl,
      execRow st₀.reach (Code.rowAt c f₀.point f₀.act) a.store [] = .ok out events ctl ∧
      ((∃ value, ctl = .ret [value]) ∨
        (ownedByNoKind ctl ∧ ctl.memberEntries = [] ∧
          ∃ i after, f₀.point = suppliedPt i ∧
            suppliedRow? c.definitions (resumePt i) = some (fn, after) ∧
            ∀ p ∈ ctl.continuations, p = resumePt i)) := by
  obtain ⟨_, _, _, _, _, out, events, ctl, _, _, ran, _⟩ := turn
  obtain ⟨_, found⟩ := LinkedSites.marked_iff.mp h.first
  refine ⟨out, events, ctl, ran, ?_⟩
  exact linkedRow_control (Reader.execution_parts prepared).1 found
    (site := c.sites.rowAt) (a := f₀.act) ran

#print axioms entryTurn
#print axioms entryControl

end Kernel.SuppliedRunsFor

namespace Kernel.FrameSlot
open Prelude Strands

private theorem continuingStack {P : Type} {env : Env} {m n : Machine P}
    {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
    {next : P} {accs : List Access} {eff e : List Effect}
    (control : PrivateControl f.act next ctl)
    (ran : applyControl env m st f fs ctl accs eff = .next n e) :
    ∃ ps, n.strands = setL m.strands
      { st with frames := { f with point := next } :: fs, pending := ps } := by
  cases control with
  | create => exact ⟨st.pending, ctlCreate_strands ran⟩
  | share => exact ⟨st.pending, ctlShare_strands ran⟩
  | input => exact ⟨st.pending, ctlInput_strands ran⟩
  | close =>
    obtain ⟨_, ps, _, _, eq⟩ := ctlClose_strands ran
    exact ⟨ps ++ st.pending, eq⟩
  | exit => exact ⟨_, ReplaySteps.scopeExit_exact ran⟩

/-- The entry step of a surviving inner frame installed the continuation
of this definition. Keep the window state computed at the operation,
including a scope exit that queues releases before the return. -/
private theorem RowTurn.continuesAt {R : Reader} {src : SourceProgram} {env : Env} {c : LinkedSites}
    {a b : Machine SourcePt} {s : StrandId} {st : Strand SourcePt}
    {f : Frame SourcePt} {fs : List (Frame SourcePt)} {name : String}
    (turn : RowTurn c env a b s st f fs)
    (prepared : R.codeFor src env.inputs = some c)
    (marked : (c.layout (R.layout src)).supplied f.point = some name)
    (safe : (s ≠ [] ∨ fs ≠ []) ∨ b.ended = none) (live : (FrameSlot.mk s fs.length f.act).live b = true) :
    ∃ i after store events ctl ps, f.point = suppliedPt i ∧
      suppliedRow? c.definitions (resumePt i) = some (name, after) ∧
      execRow st.reach (Code.rowAt c f.point f.act) a.store [] = .ok store events ctl ∧
      PrivateControl f.act (resumePt i) ctl ∧
      b.strand? s = some
        { windowStrand { st with steps := st.steps + 1 } fs ctl
            (windowBoundary c a.store store st f fs ctl) with
          frames := { f with point := resumePt i } :: fs, pending := ps } := by
  have look := turn.1
  obtain ⟨store, events, ctl, n, e, row, ran, done⟩ := turn.2.2.2.2.2
  have notRet (v : Owned) (eq : ctl = .ret [v]) : False := by
    rw [eq] at row
    exact noReturn turn safe live row
  obtain ⟨i, _, _, _, _, _, _, _, built, phase, rows, resume⟩ :=
    LinkedSites.rowsFromSupply (Reader.execution_parts prepared).1 marked
  have actual := row
  rw [rows] at actual
  rcases phase with ⟨point, first⟩ | ⟨_, after⟩
  · rcases supply_control built (.inl first) actual with ⟨control, more⟩ | ⟨v, ret⟩
    · rw [ite_eq_left more] at resume
      obtain ⟨after, selected⟩ := LinkedSites.marked_iff.mp resume
      obtain ⟨ps, strands⟩ := continuingStack control ran
      refine ⟨i, after, store, events, ctl, ps, point, selected, row, control, ?_⟩
      rw [done, ExitOthers.commit_strand?]
      change strandAt n.strands s = _
      rw [strands, ReplaySteps.stamped_strands]
      exact strandAt_setL_self (y := st) look rfl
    · exact (notRet v ret).elim
  · obtain ⟨v, ret⟩ := supply_after_returns built after actual
    exact (notRet v ret).elim

theorem RowTurn.continues {R : Reader} {src : SourceProgram} {env : Env} {c : LinkedSites}
    {a b : Machine SourcePt} {s : StrandId} {st : Strand SourcePt}
    {f : Frame SourcePt} {fs : List (Frame SourcePt)} {name : String}
    (turn : RowTurn c env a b s st f fs)
    (prepared : R.codeFor src env.inputs = some c)
    (marked : (c.layout (R.layout src)).supplied f.point = some name)
    (inner : s ≠ [] ∨ fs ≠ []) (live : (FrameSlot.mk s fs.length f.act).live b = true) :
    ∃ i after store events ctl ps, f.point = suppliedPt i ∧
      suppliedRow? c.definitions (resumePt i) = some (name, after) ∧
      execRow st.reach (Code.rowAt c f.point f.act) a.store [] = .ok store events ctl ∧
      PrivateControl f.act (resumePt i) ctl ∧
      b.strand? s = some
        { windowStrand { st with steps := st.steps + 1 } fs ctl
            (windowBoundary c a.store store st f fs ctl) with
          frames := { f with point := resumePt i } :: fs, pending := ps } := by
  exact turn.continuesAt prepared marked (.inl inner) live

#print axioms RowTurn.continues

end Kernel.FrameSlot

namespace Kernel.SuppliedRunsFor
open FrameSlot Prelude

/-- The two possible running cuts of one linked invocation. -/
def Phases (c : LinkedSites) (env : Env) (fn : String) (s₀ : StrandId)
    (m₀ m : Machine SourcePt) (st₀ st : Strand SourcePt) (f₀ f : Frame SourcePt)
    (before later : List (Machine SourcePt)) : Prop :=
    (BeforeDispatch c env s₀ st₀ m₀ before m later ∧ st = st₀ ∧ f = f₀) ∨
    ∃ a b earlier fs i after out events ctl z,
      (m₀ :: before) <:+ (a :: earlier) ∧ (b :: a :: earlier) <:+ (m :: later) ∧
      BeforeDispatch c env s₀ st₀ m₀ before a earlier ∧ RowTurn c env a b s₀ st₀ f₀ fs ∧
      f₀.point = suppliedPt i ∧ suppliedRow? c.definitions (resumePt i) = some (fn, after) ∧
      execRow st₀.reach (Code.rowAt c f₀.point f₀.act) a.store [] = .ok out events ctl ∧
      PrivateControl f₀.act (resumePt i) ctl ∧
      b.strand? s₀ = some z ∧ f = { f₀ with point := resumePt i } ∧
      ToRow c env s₀ f fs m later b (a :: earlier) z ∧
      z.steps ≤ st.steps ∧ st = { z with steps := st.steps, pending := [] }

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {c : LinkedSites} {m₀ m : Machine SourcePt} {s₀ s : StrandId} {st₀ st : Strand SourcePt}
    {f₀ f : Frame SourcePt} {fn : String} {sig : EntrySig (R.setting src)}
    {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {before later : List (Machine SourcePt)}

/-- Decompose the caller's chosen execution at the actual operation.
The last cut is still running, so its row need not have stepped. -/
theorem phasesOfRun
    (h : SuppliedRunsFor (R := R) src env start c (c.layout (R.layout src))
      m₀ s₀ st₀ f₀ m s st f fn sig ty written)
    (formed : start.Formed) (prepared : R.codeFor src env.inputs = some c)
    (history : ExecutionFrom c env (startWith c start) (m :: later))
    (same : FrameSlot.Same (m₀ :: before) (m :: later) s₀ s st₀ st f₀ f) :
    Phases c env fn s₀ m₀ m st₀ st f₀ f before later := by
  unfold Phases
  obtain ⟨_, _, now, empty, _, rest, top⟩ := h.runs
  rw [same.strand] at now
  rcases h.entryTurn formed history same.through.ordered with
    ⟨look, idle⟩ | ⟨a, b, earlier, fs, left, right, prior, turn⟩
  · have eq := Option.some.inj (now.symm.trans look)
    obtain ⟨_, stack⟩ := h.began.2.2.2.2.2
    rw [eq, stack] at top
    exact .inl ⟨idle, eq, (List.cons.inj top).1.symm⟩
  have path := same.through
  have stack := turn.2.2.2.1
  rw [stack, List.tail_cons] at path
  have through := path.restrict (left.trans (List.suffix_cons b _)) right (List.suffix_refl _)
  have live := path.present b _ (left.trans (List.suffix_cons b _)) right
  obtain ⟨i, after, out, events, ctl, ps, point, selected, row, control, installed⟩ :=
    turn.continuesAt prepared h.first (.inr (FrameSlot.runningCut history h.runs.2.1 right)) live
  let g := { f₀ with point := resumePt i }
  let z := { windowStrand { st₀ with steps := st₀.steps + 1 } fs ctl
    (windowBoundary c a.store out st₀ f₀ fs ctl) with frames := g :: fs, pending := ps }
  have found : b.strand? s₀ = some z := installed
  have initial : FrameStep.Inv (startWith c start : Machine SourcePt) :=
    FrameStep.inv_start (⟨c, start, formed⟩ : Started LinkedSites)
  have toEntry := FrameStep.inv_reaches h.began.1 initial
  have inv := FrameStep.inv_reaches
    (FrameSlot.interval (FrameSlot.interval history right).1 (left.trans (List.suffix_cons b _))).2 toEntry
  obtain ⟨scan, steps, pending, le, final⟩ := FrameSlot.resumePrefixAt (top := g) (below := fs)
    prepared rfl selected inv found (show z.mode = .run from turn.2.2.1) rfl (.inr h.runs.2.1) history through
  have eq := Option.some.inj (now.symm.trans final)
  rw [eq] at top empty
  change g :: fs = f :: rest at top
  change pending = [] at empty
  have frame := (List.cons.inj top).1.symm
  refine .inr ⟨a, b, earlier, fs, i, after, out, events, ctl, z, left, right, prior,
    turn, point, selected, row, control, found, frame, ?_, ?_, ?_⟩
  · rw [frame]
    exact scan
  · rw [eq]
    exact le
  · rw [eq, empty]

/-- The inner-frame interface used by the overlap proof. -/
theorem phases
    (h : SuppliedRunsFor (R := R) src env start c (c.layout (R.layout src))
      m₀ s₀ st₀ f₀ m s st f fn sig ty written)
    (formed : start.Formed) (prepared : R.codeFor src env.inputs = some c)
    (history : ExecutionFrom c env (startWith c start) (m :: later))
    (same : FrameSlot.Same (m₀ :: before) (m :: later) s₀ s st₀ st f₀ f)
    (_inner : s₀ ≠ [] ∨ st₀.frames.tail ≠ []) :
    Phases c env fn s₀ m₀ m st₀ st f₀ f before later :=
  h.phasesOfRun formed prepared history same

#print axioms phasesOfRun
#print axioms phases

end Kernel.SuppliedRunsFor
