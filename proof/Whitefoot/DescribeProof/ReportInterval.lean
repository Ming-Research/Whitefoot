import Whitefoot.DescribeProof.Others
import Whitefoot.DescribeStatements.Began
import Whitefoot.FrameHistory
import Whitefoot.Prelude.ReportStep

/-! # A report from the input instruction through the returning frame -/

namespace Kernel.FrameSlot

variable {C P : Type} [Code C P] {c : C} {env : Env} {start n : Machine P}
  {prior : List (Machine P)} {slot : FrameSlot} {q : Place}

/-- Transport a receiver value over an interval on one execution.
Only steps after the producing step need to preserve this place. -/
theorem Through.receiver : ∀ {last : Machine P} {tail : List (Machine P)},
    ExecutionFrom c env start (last :: tail) →
    slot.Through (n :: prior) (last :: tail) →
    (∀ a b earlier src, (n :: prior) <:+ (a :: earlier) → (b :: a :: earlier) <:+ (last :: tail) →
      stepAt c env a src = some b → slot.live a = true → slot.live b = true →
      b.store.get? q = a.store.get? q) →
    last.store.get? q = n.store.get? q
  | last, [], _, path, _ => by
    have eq := path.ordered.eq_of_length (by
      have le := path.ordered.length_le
      simp only [List.length_cons, List.length_nil] at le ⊢
      omega)
    cases eq
    rfl
  | last, prev :: tail, history, path, keep => by
    rcases List.suffix_cons_iff.mp path.ordered with eq | shorter
    · cases eq
      rfl
    rw [ExecutionFrom] at history
    obtain ⟨⟨src, step⟩, earlier⟩ := history
    have sub := List.suffix_cons last (prev :: tail)
    have edge := keep prev last tail src shorter (List.suffix_refl _) step
      (path.present prev tail shorter sub) (path.present last _ path.ordered (List.suffix_refl _))
    exact edge.trans (Through.receiver earlier (path.restrict (List.suffix_refl _) shorter sub)
      fun a b xs y left right => keep a b xs y left (right.trans sub))

/-- Discharge receiver preservation for intervening steps of other
sources using their actual L4 isolation. The home is that of the
redirected binding, which can differ from the frame's own origin. -/
theorem Through.binding {Ty : Type} [DecidableEq Ty] {R : SeqRun C P Ty}
    {last : Machine P} {tail : List (Machine P)} {act : ActId} {name : String}
    (history : ExecutionFrom R.code R.env start (last :: tail))
    (path : slot.Through (n :: prior) (last :: tail))
    (root : q.root = .binding act name) (home : R.order.home act.1 = slot.strand)
    (intervening : ∀ a b earlier src,
      (n :: prior) <:+ (a :: earlier) → (b :: a :: earlier) <:+ (last :: tail) →
      stepAt R.code R.env a src = some b →
      R.Reached a ∧ R.AgreedRun a ∧ R.Edge a src b ∧ R.Goes a src b ∧
        src ≠ .strand slot.strand ∧ src ≠ .host slot.strand) :
    last.store.get? q = n.store.get? q := by
  apply path.receiver history
  intro a b earlier src left right step active _
  obtain ⟨reach, agreed, edge, goes, other, away⟩ := intervening a b earlier src left right step
  obtain ⟨st, found, g, mem, _⟩ := live_frame active
  have kept := DescribeProof.Others.source_keeps reach agreed edge goes other away found
    (List.ne_nil_of_mem mem)
  refine kept.get? q.path (r := q.root) ?_
  rw [root]
  exact home

end Kernel.FrameSlot

namespace Kernel.Prelude

/-- The row receives exactly the value at the pre-step input index.
The preservation premise concerns individual intervening steps while
this frame lives. In particular it cannot cover a pop followed by reuse. -/
theorem LinkedSites.report_interval {c : LinkedSites} {env : Env} {inv : Inventory}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization}
    (linked : sourceDefinitions inv env.inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (name : UsesReport sel.fn.name)
    {start m n last : Machine SourcePt} {prior later : List (Machine SourcePt)}
    {s y : StrandId} {st endSt : Strand SourcePt} {f g : Frame SourcePt}
    {below rest : List (Frame SourcePt)} {out : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (history : ExecutionFrom c env start (last :: later))
    (suffix : (n :: m :: prior) <:+ (last :: later))
    (same : FrameSlot.Same (m :: prior) (last :: later) s y st endSt f g)
    (found : m.strand? s = some st) (empty : st.pending = []) (mode : st.mode = .run)
    (stack : st.frames = f :: below) (entry : f.point = suppliedPt i)
    (step : stepBy c env m s = some n)
    (resume : g.point = resumePt i)
    (redirect : endSt.reached (resultPlace g.act) = st.reached (resultPlace f.act))
    (keep : let slot := FrameSlot.mk s st.frames.tail.length f.act
      let q := st.reached (resultPlace f.act)
      ∀ a b earlier src, (n :: m :: prior) <:+ (a :: earlier) → (b :: a :: earlier) <:+ (last :: later) →
        stepAt c env a src = some b → slot.live a = true → slot.live b = true →
        b.store.get? q = a.store.get? q)
    (returned : DescribeProof.RanRow c last y endSt g rest out events ctl) :
    let q := st.reached (resultPlace f.act)
    let report := env.inputs.inputValue f.origin (m.counts f.origin).inputs
    GuardAllocation.between? (m.counts f.origin) (n.counts f.origin) = none ∧
    ∃ value t hs es u, ctl = .ret [value] ∧ last.store.get? q = some report ∧
      last.store.put q none = some t ∧
      ArgumentSteps (executionCells inv env.inputs) g.act endSt.reach t sel.fn.boundary.params hs es u ∧
      execRow endSt.reach (withReport env.inputs sel.fn.name hs report) u
        (.access { kind := .consume, place := q } none :: es) = .ok out events (.ret [value] : Control SourcePt) := by
  have ran := returned.ran
  rw [resume] at ran
  obtain ⟨first, value, report, t, hs, es, u, retEq, got, put, args, body⟩ :=
    report_resume (c := c) linked index chosen name ran
  have row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok m.store [] (.input (resultPlace f.act) (resumePt i)) := by
    rw [entry, first]
    rfl
  obtain ⟨wrote, _, _, changed, _⟩ := input_dispatch step found empty mode stack row
  have part := same.through.restrict (List.suffix_cons _ _) suffix (List.suffix_refl _)
  have kept := part.receiver (q := st.reached (resultPlace f.act)) history keep
  unfold Strand.reached at redirect
  rw [redirect] at got put body
  have eq := Option.some.inj (got.symm.trans (kept.trans wrote))
  subst report
  exact ⟨changed, value, t, hs, es, u, retEq, got, put, args, body⟩

end Kernel.Prelude
