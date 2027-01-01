module

public import Whitefoot.SafetyProof.ReaderFrames
public import Whitefoot.DescribeProof.Moments

/-! # The selected step out of the row preceding an arrival -/

@[expose] public section


namespace Kernel.LandsOn
open PrefixInduction DescribeProof ReadyArrivalsProof JointInduction

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
  {n : Nat} {s : StrandId} {f : Frame SourcePt}

/-- The frame reads its own activation on this suffix of the execution. -/
theorem readsAt (h : LandsOn w permits src env start received ms ss n)
    {m : Machine SourcePt} {xs : List (Machine SourcePt)} (sub : (m :: xs) <:+ ms n :: prior ms n)
    (ready : Ready m s f) : f.readAct = f.act := by
  obtain ⟨i, _, rfl, _, turn⟩ := h.suffix sub
  obtain ⟨_, st, found, _, _, _, callers, frames⟩ := ready
  exact turn.inputs.free.stack turn.inputs.path.reaches found f (by rw [frames]; exact List.mem_cons_self)

/-- Keep the actual choice of source and the transport over this edge,
including when the arrival is several turns after the row. -/
theorem leftOn (h : LandsOn w permits src env start received ms ss n)
    (ready : Ready (ms n) s f) (arrives : Reader.Arrives (ms n :: prior ms n) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src (prior ms n) s f.readAct made earlier g strand store events c) :
    ∃ i < n, made = ms i ∧ earlier = prior ms i ∧ ss i = .strand s ∧
      stepBy (R.started src start received) env made s = some (ms (i + 1)) ∧
      CaptureEdge (w.realized src env start received) made (.strand s) (ms (i + 1)) ∧
      g.act = f.readAct ∧ (ms (i+1) :: made :: earlier) <:+ (ms n :: prior ms n) := by
  have path := h.inputs.path
  have own := (h.readsAt (row.before.trans (List.suffix_cons _ _)) row.ready).symm.trans row.own
  obtain ⟨next, _, sub, _, live, changed⟩ :=
    left_changed (actual path.run) ⟨row.before, row.ready, row.own, row.last⟩ (arrives_any arrives) ready.1
  obtain ⟨j, le, eq, tail⟩ := SelectedPrefix.suffix sub
  subst next
  cases j with
  | zero => cases tail
  | succ i =>
    rw [prior] at tail
    obtain ⟨rfl, rfl⟩ := List.cons.inj tail
    have lt : i < n := le
    have step := path.taken i lt
    have source : ss i = .strand s := by
      apply Classical.byContradiction
      intro other
      have away := not_supplied (R := (w.realized src env start received).selected ms ss n)
        row.running (ready_away row.ready row.running) step
      exact changed (record_kept (h.inputs.reached lt) row.running other away step live)
    have edge := h.inputs.kept i lt
    rw [source] at step edge
    exact ⟨i, lt, rfl, rfl, source, step, edge, own, sub⟩

end Kernel.LandsOn

namespace Kernel.Realized
open PrefixInduction DescribeProof DescribeProof.Others ReadyArrivalsProof

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty}
  {ms : Nat → Machine P} {ss : Nat → StepSource} {n : Nat} {s : StrandId} {st : Strand P}

/-- Recover the actual last step and its strict source at any nonempty cut. -/
theorem InputsOn.suffixStep (h : R.InputsOn ms ss n) :
    let Q := R.selected ms ss n
    ∀ u v xs, Execution Q.code Q.env (v :: u :: xs) → (v :: u :: xs) <:+ ms n :: prior ms n →
      ∃ src, stepAt Q.code Q.env u src = some v ∧ Q.Goes u src v ∧
        (u :: xs) <:+ ms n :: prior ms n ∧ Q.Reached u ∧ Q.AgreedRun u ∧ Q.Edge u src v := by
  dsimp only
  intro u v xs _ sub
  obtain ⟨j, le, eq, tail⟩ := SelectedPrefix.suffix sub
  subst v
  cases j with
  | zero => cases tail
  | succ i =>
    rw [prior] at tail
    obtain ⟨rfl, rfl⟩ := List.cons.inj tail
    have lt : i < n := le
    exact ⟨ss i, h.path.taken i lt, ⟨i, lt, rfl, rfl, rfl⟩,
      (List.suffix_cons _ _).trans sub, h.reached lt, (h.arrival (Nat.le_of_lt lt)).agreed,
      h.edge lt⟩

/-- Every intervening step uses the same selected relation. In particular
the source facts for the last step only use turns strictly before n. -/
theorem InputsOn.runsSince (h : R.InputsOn ms ss n) {x : Machine P} {later : List (Machine P)} {act : ActId}
    (found0 : x.strand? s = some st) (mode0 : st.mode = .run)
    {g : Frame P} {callers : List (Frame P)} (frames0 : st.frames = g :: callers) (own : g.act = act) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) → (y :: before) <:+ ms n :: prior ms n →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ∀ h, h.act = act → ¬ Ready n s h) →
      ∃ st', y.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧
        (∀ b, RootSince (.binding act b) st.pending st'.pending x.store y.store) ∧
        ∃ new : List Event, y.trace = x.trace ++ new.toArray ∧ (∀ e ∈ new, Elsewhere act e) ∧
          ∀ p walk, Pending.release p walk ∈ st.pending → OwedOrMade st'.pending new p walk := by
  exact runs_since_on (R := R.selected ms ss n) (L := fun u xs => (u :: xs) <:+ ms n :: prior ms n)
    h.suffixStep found0 mode0 frames0 own

#print axioms InputsOn.runsSince
#print axioms Kernel.LandsOn.leftOn

end Kernel.Realized

namespace Kernel.LandsOn
open PrefixInduction DescribeProof ReadyArrivalsProof

/-- The joining row identifies a join of all children. Through the wait
use only edges in this history, up to the next arrival of the activation. -/
theorem joinInterval {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (h : LandsOn w permits src env start received ms ss n) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready (ms n) s f) (arrives : Reader.Arrives (ms n :: prior ms n) s f) :
    JoinInterval R src (ms n) (prior ms n) s f := by
  intro u xs g st store events next v row sub
  obtain ⟨i, lt, rfl, rfl, _, step, _, own, after⟩ := h.leftOn ready arrives row
  have eq : v :: ms i :: prior ms i = ms (i+1) :: ms i :: prior ms i :=
    (List.suffix_of_suffix_length_le sub after (by simp)).eq_of_length (by simp)
  obtain rfl := (List.cons.inj eq).1
  obtain ⟨st1, callers, found, mode, frames, pend, going⟩ :=
    Arrivals.waits_after row.ready row.running row.row step
  have all := Arrivals.joinsAll_on (g := g) (h.inputs.reached lt) rfl (fun _ _ _ _ _ => rfl)
    row.ready row.running row.row
  have quiet : ∀ y rest, (y :: rest) <:+ prior ms n → (ms i :: prior ms i).length ≤ rest.length →
      ¬ Ready y s { g with children := [], point := next } := by
    intro y rest shorter size there
    exact row.last y rest shorter (by simp only [List.length_cons] at size; omega) _
      ((h.readsAt (shorter.trans (List.suffix_cons _ _)) there).trans own) there
  obtain ⟨_, same, trace⟩ :=
    Arrivals.join_since_on (Q := (w.realized src env start received).selected ms ss n)
      (L := fun y rest => (y :: rest) <:+ ms n :: prior ms n) rfl h.inputs.suffixStep
      found going pend mode frames (fun fn j b node point => all fn j b node point)
      (prior ms n) (ms n) (actual h.inputs.path.run) (List.suffix_refl _) after ready.1 quiet
  exact ⟨st1, found, same, trace⟩

/-- The row, pending releases, joins and frame identifiers all come from this prefix. -/
theorem momentBack {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (h : LandsOn w permits src env start received ms ss n) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready (ms n) s f) (arrives : Reader.Arrives (ms n :: prior ms n) s f)
    {t : MomentView} {ends : List Root} (moment : R.Moment src (ms n) (prior ms n) s f t ends)
    (state : State (R.setting src)) (x : String) : BindingBack (ms n) f t ends state x := by
  refine moment_back_of_steps (env := env) (received := received) ⟨?_, ?_, ?_, ?_, h.joinInterval ready arrives⟩ ready moment state x
  · rw [h.readsAt (List.suffix_refl _) ready]
    obtain ⟨live, st, found, _, _, _, _, frames⟩ := ready
    have ids := (h.inputs.frameIds (Nat.le_refl n) live (List.mem_of_find?_eq_some found)).2
    exact (ids f (by rw [frames]; exact List.mem_cons_self)).trans (ExitOthers.strand_id found)
  · intro u xs st g sub found mem
    obtain ⟨i, _, rfl, _, turn⟩ := h.suffix sub
    exact turn.inputs.free.stack turn.inputs.path.reaches found g mem
  · intro u xs g st store events c row
    obtain ⟨i, lt, rfl, rfl, _, step, _, _, sub⟩ := h.leftOn ready arrives row
    exact ⟨ExitHistory.recording (h.inputs.reached lt), SeqRun.ReachedOver.unrecorded (h.inputs.reached lt), ms (i+1), sub, step⟩
  · intro u xs st g callers found mode frames own sub none_
    exact h.inputs.runsSince found mode frames own (prior ms n) (ms n) (actual h.inputs.path.run)
      (List.suffix_refl _) sub ready.1 none_

#print axioms joinInterval
#print axioms momentBack

end Kernel.LandsOn
