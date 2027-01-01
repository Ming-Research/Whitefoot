module

public import Whitefoot.DescribeProof.ReportInterval
public import Whitefoot.Prelude.ReaderWindows

/-! # Installed arguments at a window row that returns directly -/

@[expose] public section


namespace Kernel.Prelude

/-- The control follows from the selected definition even on stores
other than the one at installation. Clear and consuming operations
have separate release paths. -/
theorem LinkedSites.window_returning {c : LinkedSites} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization} {row : WindowRow}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some row)
    (kept : row.consumes = false) (direct : (row.op == .clear) = false)
    {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {below : List (Frame SourcePt)}
    (entry : f.point = suppliedPt i) (empty : st.pending = []) (mode : st.mode = .run)
    (stack : st.frames = f :: below) (inner : s ≠ [] ∨ below ≠ []) :
    FrameSlot.Returning c s st f below := by
  refine ⟨empty, mode, stack, inner, ?_⟩
  intro store out ev ctl ran
  rw [entry] at ran
  obtain ⟨_, _, _, _, _, _, _, _, _, result, _, _, _, run⟩ :=
    window_entry (c := c) linked index chosen lookup kept ran
  refine ⟨[result], ?_⟩
  simpa only [WindowExit, direct, Bool.false_eq_true, ↓reduceIte] using run.exit

end Kernel.Prelude

namespace Kernel.Reader
open Prelude StrandLocal

private theorem apart_parameters (act : ActId) {names : List String} (once : names.Nodup) :
    placesApart (names.map (Place.binding act)) = true := by
  induction names with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp once
    rw [List.map_cons, placesApart, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, ih tail⟩
    intro p mem
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
    have ne : x ≠ y := fun eq => absent (eq.symm ▸ hy)
    simp [Place.overlaps, Place.covers, Place.binding, ne, Ne.symm ne]

/-- Separation of the parameter bindings does not depend on how
the operation exits. This also applies before a clear queues releases. -/
theorem installedApart {tc : TypeCells Ty} {app : Application} {sel : Specialization}
    {i : Nat} {target : CallTarget} {sent : List Held} {f : Frame SourcePt} {st : Strand SourcePt}
    (selected : target = suppliedTarget tc app i { sel.fn with name := app.id })
    (count : sent.length = target.params.length)
    (distinct : ((TargetInstallation.bindings target sent).map Prod.fst).Nodup)
    (localArgs : ∀ p ∈ sel.fn.boundary.params,
      st.reached (Place.binding f.act p.name) = Place.binding f.act p.name) :
    placesApart (sel.fn.boundary.params.map fun p =>
      (Place.binding f.act p.name).redirectBy st.reach.redirect) = true := by
  have names : target.params.map Prod.fst = sel.fn.boundary.params.map (·.name) := by
    rw [selected]
    simp only [suppliedTarget, boundaryTarget, List.map_map, Function.comp_def]
  have len : (target.params.map Prod.fst).length ≤ sent.length := by
    simp only [List.length_map, count, Nat.le_refl]
  unfold TargetInstallation.bindings boundArgs at distinct
  rw [List.map_append, List.map_fst_zip len, names] at distinct
  have apart := apart_parameters f.act (List.nodup_append.mp distinct).1
  rw [List.map_map] at apart
  have unchanged : (sel.fn.boundary.params.map fun p =>
      (Place.binding f.act p.name).redirectBy st.reach.redirect) =
      sel.fn.boundary.params.map (fun p => Place.binding f.act p.name) :=
    List.map_inj_left.mpr localArgs
  rw [unchanged]
  exact apart

/-- Follow the frame installed by call or start to its ready row.
The interval can be empty. Isolation is used only for edges of other
sources, and only on the current parameter bindings. -/
theorem window_interval {c : LinkedSites} {env : Env} {tc : TypeCells Ty}
    {app : Application} {sel : Specialization} {i : Nat} {target : CallTarget}
    {sent hs : List Held} {before u out : Store} {es events : List RowEvent} {ctl : Control SourcePt}
    {start m last : Machine SourcePt} {prior later : List (Machine SourcePt)}
    {s y : StrandId} {st endSt : Strand SourcePt} {f g : Frame SourcePt}
    {below rest : List (Frame SourcePt)} {home : StrandId → StrandId}
    (selected : target = suppliedTarget tc app i { sel.fn with name := app.id })
    (count : sent.length = target.params.length)
    (bound : m.store = bindArgs before f.act (TargetInstallation.bindings target sent))
    (distinct : ((TargetInstallation.bindings target sent).map Prod.fst).Nodup)
    (initial : FrameStep.Inv m) (found : m.strand? s = some st)
    (returns : FrameSlot.Returning c s st f below)
    (history : ExecutionFrom c env start (last :: later))
    (same : FrameSlot.Same (m :: prior) (last :: later) s y st endSt f g)
    (own : home f.act.1 = s)
    (localArgs : ∀ p ∈ sel.fn.boundary.params,
      st.reached (Place.binding f.act p.name) = Place.binding f.act p.name)
    (isolation : ∀ a b earlier src,
      (m :: prior) <:+ (a :: earlier) → (b :: a :: earlier) <:+ (last :: later) →
      stepAt c env a src = some b → a.strand? s = some st → src ≠ .strand s → src ≠ .host s →
      SameOn (Readable home s st.holding) a.store b.store)
    (returned : DescribeProof.RanRow c last y endSt g rest out events ctl)
    (taken : ArgumentSteps tc g.act endSt.reach last.store sel.fn.boundary.params hs es u) :
    g = f ∧ endSt = st ∧ hs = sent := by
  have path := same.through
  rw [returns.stack, List.tail_cons] at path
  have final := returns.stays initial found history path
  have look := returned.found
  rw [same.strand] at look
  have eq : endSt = st := Option.some.inj (look.symm.trans final)
  have frames := returned.frames
  rw [eq, returns.stack] at frames
  have frame : g = f := (List.cons.inj frames).1.symm
  rw [eq, frame] at taken
  refine ⟨frame, eq, window_arguments selected count bound distinct ?_ ?_ taken⟩
  · intro p mem
    change last.store.get? (st.reached (Place.binding f.act p.name)) = _
    rw [localArgs p mem]
    apply path.receiver history
    intro a b earlier src left right step _ _
    obtain ⟨here, other, away⟩ := returns.intervening initial found history path left right step
    exact (isolation a b earlier src left right step here other away).root (.binding f.act p.name) own
  · exact installedApart (sel := sel) (f := f) (st := st) selected count distinct localArgs

end Kernel.Reader

namespace Kernel.FrameSlot
open StrandLocal

variable {C P : Type} [Code C P] {c : C} {env : Env} {start m : Machine P}
  {prior : List (Machine P)} {s : StrandId} {st : Strand P} {Z : Root → Prop}

/-- A prefix before the strand runs. Each constructor retains the source
and the exact earlier history, including when two cuts have equal stores. -/
inductive BeforeDispatch {C P : Type} [Code C P] (c : C) (env : Env) (s : StrandId)
    (st : Strand P) (m : Machine P) (prior : List (Machine P)) :
    Machine P → List (Machine P) → Prop where
  | here : BeforeDispatch c env s st m prior m prior
  | other {a b earlier src} :
      BeforeDispatch c env s st m prior a earlier →
      (m :: prior) <:+ (a :: earlier) →
      stepAt c env a src = some b → a.strand? s = some st →
      src ≠ .strand s → src ≠ .host s →
      BeforeDispatch c env s st m prior b (a :: earlier)

/-- Locate the first edge even if other strands change the operands.
The edge may run a pending action instead of a row. -/
theorem locate_dispatch (initial : FrameStep.Inv m) (found : m.strand? s = some st)
    (mode : st.mode = .run) :
    ∀ {last : Machine P} {later : List (Machine P)},
    ExecutionFrom c env start (last :: later) → (m :: prior) <:+ (last :: later) →
    (last.strand? s = some st ∧ BeforeDispatch c env s st m prior last later) ∨
    ∃ a b earlier, (m :: prior) <:+ (a :: earlier) ∧ (b :: a :: earlier) <:+ (last :: later) ∧
      a.strand? s = some st ∧ BeforeDispatch c env s st m prior a earlier ∧
      stepBy c env a s = some b
  | last, [], _, sub => by
    have eq := sub.eq_of_length (by
      have le := sub.length_le
      simp only [List.length_cons, List.length_nil] at le ⊢
      omega)
    cases eq
    exact .inl ⟨found, .here⟩
  | last, prev :: tail, history, sub => by
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · cases eq
      exact .inl ⟨found, .here⟩
    rw [ExecutionFrom] at history
    obtain ⟨⟨src, step⟩, earlier⟩ := history
    have more := List.suffix_cons last (prev :: tail)
    rcases locate_dispatch initial found mode earlier shorter with
      ⟨look, idle⟩ | ⟨a, b, xs, left, right, edge⟩
    · by_cases own : src = .strand s
      · subst src
        exact .inr ⟨prev, last, tail, shorter, List.suffix_refl _, look, idle, step⟩
      have away : src ≠ .host s := by
        rintro rfl
        simp [stepAt, produceStep, look, mode] at step
      refine .inl ⟨?_, .other idle shorter step look own away⟩
      have inv := FrameStep.inv_reaches (interval earlier shorter).2 initial
      have rel := FrameStep.stepAt_rel inv step
      cases src with
      | strand y =>
        exact StrandSteps.restKeeps rel look
          (fun eq => own (congrArg StepSource.strand eq.symm))
      | host y =>
        exact StrandSteps.restKeeps rel look
          (fun eq => away (congrArg StepSource.host eq.symm))
      | terminate =>
        obtain ⟨_, _, _, unchanged, _⟩ := stepAt_terminate step
        rw [Machine.strand?, unchanged]
        exact look
    · exact .inr ⟨a, b, xs, left, right.trans more, edge⟩

/-- A cut can fall in the middle of cleanup. If the head ran, keep
its actual effects and the work inserted ahead of the old tail. A drop
cannot complete a strand with a frame still on its stack. -/
theorem locate_pending {last : Machine P} {later : List (Machine P)}
    {p : Pending} {ps : List Pending}
    (initial : FrameStep.Inv m) (found : m.strand? s = some st)
    (mode : st.mode = .run) (frames : st.frames ≠ []) (due : st.pending = p :: ps)
    (history : ExecutionFrom c env start (last :: later)) (sub : (m :: prior) <:+ (last :: later)) :
    (last.strand? s = some st ∧ BeforeDispatch c env s st m prior last later) ∨
    ∃ a b earlier, (m :: prior) <:+ (a :: earlier) ∧ (b :: a :: earlier) <:+ (last :: later) ∧
      a.strand? s = some st ∧ BeforeDispatch c env s st m prior a earlier ∧
      stepBy c env a s = some b ∧
      ∃ n e, ∃ added : List Pending,
        pendingStep a { st with steps := st.steps + 1, pending := ps } p = .next n e ∧
        b = commit n e ∧ (∀ act, Pending.drop act ∉ added) ∧
        b.strands = Strands.setL a.strands { st with steps := st.steps + 1, pending := added ++ ps } := by
  rcases locate_dispatch initial found mode history sub with idle |
    ⟨a, b, xs, left, right, look, before, step⟩
  · exact .inl idle
  obtain ⟨n, e, ran, done⟩ := ReplaySteps.pendingNext step look due
  refine .inr ⟨a, b, xs, left, right, look, before, step, n, e, ?_⟩
  rw [done]
  rcases ReplaySteps.pending_strands ran with ⟨added, nodrop, _, same⟩ | ⟨_, _, same⟩
  · exact ⟨added, ran, rfl, nodrop, same⟩
  · refine ⟨[], ran, rfl, by simp, ?_⟩
    change n.strands = _
    cases stack : st.frames with
    | nil => exact False.elim (frames stack)
    | cons => simpa [stack] using same

/-- Apply the caller's isolation argument only to the edges preceding
the dispatch, retaining the original cuts for each application. -/
theorem BeforeDispatch.sameOn {last : Machine P} {later whole : List (Machine P)}
    (idle : BeforeDispatch c env s st m prior last later)
    (sub : (last :: later) <:+ whole)
    (keep : ∀ a b earlier src,
      (m :: prior) <:+ (a :: earlier) → (b :: a :: earlier) <:+ whole →
      stepAt c env a src = some b → a.strand? s = some st → src ≠ .strand s → src ≠ .host s →
      SameOn Z a.store b.store) :
    SameOn Z m.store last.store := by
  induction idle with
  | here => exact SameOn.refl _
  | @other a b earlier src _ left step look other away ih =>
    exact (ih ((List.suffix_cons b (a :: earlier)).trans sub)).trans
      (keep a b earlier src left sub step look other away)

/-- Between installation and a later cut either the strand is still
ready at its entry, or its first dispatch is an actual edge of that
history. Only other sources must preserve the indicated roots. -/
theorem first_dispatch (initial : FrameStep.Inv m) (found : m.strand? s = some st)
    (mode : st.mode = .run) {last : Machine P} {later : List (Machine P)}
    (history : ExecutionFrom c env start (last :: later)) (sub : (m :: prior) <:+ (last :: later))
    (keep : ∀ a b earlier src,
      (m :: prior) <:+ (a :: earlier) → (b :: a :: earlier) <:+ (last :: later) →
      stepAt c env a src = some b → a.strand? s = some st → src ≠ .strand s → src ≠ .host s →
      SameOn Z a.store b.store) :
    (last.strand? s = some st ∧ SameOn Z m.store last.store) ∨
    ∃ a b earlier, (m :: prior) <:+ (a :: earlier) ∧ (b :: a :: earlier) <:+ (last :: later) ∧
      a.strand? s = some st ∧ SameOn Z m.store a.store ∧ stepBy c env a s = some b := by
  rcases locate_dispatch initial found mode history sub with
    ⟨look, idle⟩ | ⟨a, b, xs, left, right, look, idle, edge⟩
  · exact .inl ⟨look, idle.sameOn (List.suffix_refl _) keep⟩
  · exact .inr ⟨a, b, xs, left, right, look,
      idle.sameOn ((List.suffix_cons b (a :: xs)).trans right) keep, edge⟩

/-- A different point of the same invocation rules out the idle case.
In particular a pending release need not advance in a fixed number of steps. -/
theorem resume_dispatch {f g : Frame P} {below rest : List (Frame P)}
    {last : Machine P} {later : List (Machine P)} {y : StrandId} {endSt : Strand P}
    {out : Store} {events : List RowEvent} {ctl : Control P}
    (initial : FrameStep.Inv m) (found : m.strand? s = some st)
    (empty : st.pending = []) (mode : st.mode = .run) (stack : st.frames = f :: below)
    (history : ExecutionFrom c env start (last :: later))
    (same : Same (m :: prior) (last :: later) s y st endSt f g)
    (returned : DescribeProof.RanRow c last y endSt g rest out events ctl)
    (different : f.point ≠ g.point)
    (keep : ∀ a b earlier src,
      (m :: prior) <:+ (a :: earlier) → (b :: a :: earlier) <:+ (last :: later) →
      stepAt c env a src = some b → a.strand? s = some st → src ≠ .strand s → src ≠ .host s →
      SameOn Z a.store b.store) :
    ∃ a b earlier, (m :: prior) <:+ (a :: earlier) ∧ (b :: a :: earlier) <:+ (last :: later) ∧
      a.strand? s = some st ∧ SameOn Z m.store a.store ∧ stepBy c env a s = some b ∧
      ∃ t es action, execRow st.reach (Code.rowAt c f.point f.act) a.store [] = .ok t es action := by
  rcases first_dispatch initial found mode history same.through.ordered keep with
    ⟨look, _⟩ | ⟨a, b, xs, left, right, look, preserved, step⟩
  · have endFound := returned.found
    rw [same.strand, look] at endFound
    have frames := returned.frames
    rw [← Option.some.inj endFound, stack] at frames
    exact False.elim (different (congrArg Frame.point (List.cons.inj frames).1))
  · obtain ⟨t, es, action, _, _, ran, _⟩ := ReplaySteps.rowNext step look empty mode stack
    exact ⟨a, b, xs, left, right, look, preserved, step, t, es, action, ran⟩

end Kernel.FrameSlot

namespace Kernel.Prelude
open StrandLocal

/-- Both releasing window operations execute a scope exit at the first
dispatch. The actual continuation returns unit without further edits. -/
theorem LinkedSites.releasing_window {c : LinkedSites} {env : Env} {inv : Inventory}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization}
    (linked : sourceDefinitions inv env.inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (name : sel.fn.name = "clear" ∨ sel.fn.name = "free_empty")
    {start m last : Machine SourcePt} {prior later : List (Machine SourcePt)}
    {s y : StrandId} {st endSt : Strand SourcePt} {f g : Frame SourcePt}
    {below rest : List (Frame SourcePt)} {out : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {Z : Root → Prop}
    (initial : FrameStep.Inv m) (found : m.strand? s = some st)
    (empty : st.pending = []) (mode : st.mode = .run) (stack : st.frames = f :: below)
    (history : ExecutionFrom c env start (last :: later))
    (same : FrameSlot.Same (m :: prior) (last :: later) s y st endSt f g)
    (entry : f.point = suppliedPt i) (resume : g.point = resumePt i)
    (returned : DescribeProof.RanRow c last y endSt g rest out events ctl)
    (keep : ∀ a b earlier src,
      (m :: prior) <:+ (a :: earlier) → (b :: a :: earlier) <:+ (last :: later) →
      stepAt c env a src = some b → a.strand? s = some st → src ≠ .strand s → src ≠ .host s →
      SameOn Z a.store b.store) :
    (ctl = .ret [.unit] ∧ out = last.store ∧ events = []) ∧
    ∃ a b earlier, (m :: prior) <:+ (a :: earlier) ∧ (b :: a :: earlier) <:+ (last :: later) ∧
      a.strand? s = some st ∧ SameOn Z m.store a.store ∧ stepBy c env a s = some b ∧
      ∃ t es ends walks, execRow st.reach (Code.rowAt c (suppliedPt i) f.act) a.store [] =
        .ok t es (.scopeExit ends walks (resumePt i)) := by
  have different : f.point ≠ g.point := by rw [entry, resume]; intro h; cases h
  obtain ⟨a, b, xs, left, right, here, preserved, step, t, es, action, ran⟩ :=
    FrameSlot.resume_dispatch initial found empty mode stack history same returned different keep
  have ret := returned.ran
  rw [entry] at ran
  rw [resume] at ret
  rcases name with clear | free
  · have lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some winClear := by
      rw [clear]
      rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, run⟩ :=
      window_entry (c := c) linked index chosen lookup rfl ran
    have exit := run.exit
    have isClear : (winClear.op == .clear) = true := rfl
    simp only [WindowExit, isClear, ↓reduceIte] at exit
    obtain ⟨_, _, rfl⟩ := exit
    exact ⟨clear_resume linked index chosen clear ret, a, b, xs, left, right, here, preserved,
      step, t, es, _, _, ran⟩
  · obtain ⟨_, _, _, _, _, _, _, rfl, after⟩ := free_entry (c := c) linked index chosen free ran
    exact ⟨unit_resume linked after ret, a, b, xs, left, right, here, preserved,
      step, t, es, _, _, ran⟩

end Kernel.Prelude
