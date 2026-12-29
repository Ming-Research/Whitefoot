import Whitefoot.CallProof.FrameMoves
import Whitefoot.OwnProofs.ExitTrace
import Whitefoot.OwnProofs.StateHeld

/-!
# The activations a step begins

A step of a realized run leaves each strand with the frames of activations
that were running, but for one that a call, a start or a self-tail transfer
begins. Where no row transfers, its strand executes the row at its entry next
(`step_frames`); after a transfer it first makes the releases and the end of
the activation replaced. No binding of the activation begun holds a reference
into itself (`begun_outside`): it holds the arguments the row passed, and a row
passes a call and a transfer places outside the activation it begins, and a
start only values (`StackOrder.arguments`).
-/

namespace Kernel.BegunFrames

open ExitHistory Strands

variable {C P : Type} {m n : Machine P} {st : Strand P} {f : Frame P} {fs : List (Frame P)}

/-- An activation of some frame of the machine. -/
def Had (m : Machine P) (a : ActId) : Prop := ∃ x ∈ m.strands, ∃ g ∈ x.frames, g.act = a

/-- Each frame of one list is of an activation that has a frame in the other. -/
def Within (gs fs : List (Frame P)) : Prop := ∀ g ∈ gs, ∃ g' ∈ fs, g'.act = g.act

theorem Within.refl (fs : List (Frame P)) : Within fs fs := fun g mem => ⟨g, mem, rfl⟩

theorem Within.head {g : Frame P} (same : g.act = f.act) : Within (g :: fs) (f :: fs) := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | later
  · exact ⟨f, List.mem_cons_self, same.symm⟩
  · exact ⟨x, List.mem_cons_of_mem _ later, rfl⟩

theorem Within.had {gs : List (Frame P)} (inside : Within gs st.frames) (mem : st ∈ m.strands) :
    ∀ g ∈ gs, Had m g.act := by
  intro g hg
  obtain ⟨g', hg', same⟩ := inside g hg
  exact ⟨st, mem, g', hg', same⟩

/-- A strand executes the row at the entry of an activation next that the
machine had not numbered, over frames of the list. -/
def Entered (m : Machine P) (y : Strand P) (fs : List (Frame P)) : Prop :=
  ∃ g rest, y.frames = g :: rest ∧ y.id = g.act.1 ∧ y.mode = .run ∧ y.pending = [] ∧ y.completed = false ∧
    ¬ FrameStep.Allocated m g.act ∧ Within rest fs

/-- What the counts have numbered depends on the counts alone. -/
theorem allocated_counts {m' : Machine P} (same : ∀ o, m'.counts o = m.counts o) {a : ActId}
    (h : FrameStep.Allocated m' a) : FrameStep.Allocated m a :=
  ⟨by rw [← same]; exact h.1, fun o i pre => by rw [← same]; exact h.2 o i pre⟩

theorem call_unnumbered (o : StrandId) : ¬ FrameStep.Allocated m (o, (m.counts o).acts) :=
  fun h => Nat.lt_irrefl _ h.1

theorem start_unnumbered (o : StrandId) : ¬ FrameStep.Allocated m (o ++ [(m.counts o).started], 0) :=
  fun h => Nat.lt_irrefl _ (h.2 o _ (List.prefix_refl _))

/-- A move that begins no activation keeps the frames' activations. -/
theorem move_within [Code C P] {c : C} {new : ActId → Prop} {gs : List (Frame P)} {md md' : Mode P}
    (move : CallProof.Move c new fs md gs md') (none_ : ∀ a, ¬ new a) : Within gs fs := by
  cases move with
  | still => exact .refl _
  | leave => exact .head rfl
  | leaveNone => exact .refl _
  | next => exact .head rfl
  | enter => exact .head rfl
  | call _ begun => exact (none_ _ begun).elim
  | inOrder _ all =>
    intro g mem
    rcases List.mem_append.mp mem with member | below
    · exact (none_ _ (all g member).2.2).elim
    · rcases List.mem_cons.1 below with rfl | rest
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ⟨g, List.mem_cons_of_mem _ rest, rfl⟩
  | ret => exact fun g mem => ⟨g, List.mem_cons_of_mem _ mem, rfl⟩
  | tail _ begun => exact (none_ _ begun).elim

/-- What a control of a realized run other than a self-tail transfer does to
the frames of the strands. -/
theorem control_frames {env : Env} {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (noTail : ∀ entry args rel, ctl ≠ .tail entry args rel)
    (ok : (ctl.realizable || ctl.concurrent) = true) (stack : st.frames = f :: fs) (owes : st.pending = [])
    (mode : st.mode = .run) (goes : st.completed = false) (origin : f.origin = st.id)
    (hc : applyControl env m st f fs ctl accs eff = .next n e) :
    ∀ y ∈ n.strands, y ∈ m.strands ∨ Within y.frames st.frames ∨ Entered m y st.frames := by
  have one : ∀ {X : Strand P}, n.strands = setL m.strands X →
      (Within X.frames st.frames ∨ Entered m X st.frames) →
      ∀ y ∈ n.strands, y ∈ m.strands ∨ Within y.frames st.frames ∨ Entered m y st.frames := by
    intro X eq good y mem
    rw [eq] at mem
    rcases CallProof.out_set mem with rfl | old
    · exact .inr good
    · exact .inl old
  have head : ∀ {g : Frame P}, g.act = f.act → Within (g :: fs) st.frames := by
    intro g same
    rw [stack]
    exact .head same
  cases ctl
  case goto => exact one (goto_strands hc) (.inl (head rfl))
  case scopeExit =>
    obtain ⟨_, eq⟩ := scopeExit_strands hc
    exact one eq (.inl (head rfl))
  case ret =>
    rcases ret_strands hc with same | ⟨_, _, _, eq⟩ | ⟨_, _, _, eq⟩ | ⟨g, rest, below, eq⟩
    · intro y mem
      rw [same] at mem
      exact .inl mem
    · exact one eq (.inl fun _ mem => by cases mem)
    · exact one eq (.inl fun _ mem => by cases mem)
    · refine one eq (.inl fun x mem => ⟨x, ?_, rfl⟩)
      rw [stack, below]
      exact List.mem_cons_of_mem _ mem
  case call => exact one (call_strands hc) (.inr ⟨_, _, rfl, origin.symm, mode, owes, goes, call_unnumbered _, head rfl⟩)
  case tail => exact (noTail _ _ _ rfl).elim
  case start entry args dest p walk =>
    simp only [applyControl] at hc
    cases hc
    intro y mem
    rcases CallProof.out_set mem with rfl | old
    · exact .inr (.inl (head rfl))
    · rw [Machine.emit_strands, setCounts_strands] at old
      rcases List.mem_append.mp old with old | born
      · exact .inl old
      · obtain rfl := List.mem_singleton.mp born
        exact .inr (.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, start_unnumbered _, fun _ mem => by cases mem⟩)
  case join => exact one (join_strands hc) (.inl (head rfl))
  case joinOne =>
    obtain ⟨_, _, _, _, _, eq⟩ := joinOne_strands hc
    exact one eq (.inl (head rfl))
  case create => exact one (ctlCreate_strands hc) (.inl (head rfl))
  case close =>
    obtain ⟨_, _, _, _, eq⟩ := ctlClose_strands hc
    exact one eq (.inl (head rfl))
  case share => exact one (ctlShare_strands hc) (.inl (head rfl))
  case atomicBegin =>
    obtain ⟨_, eq⟩ := ctlAtomicBegin_strands hc
    exact one eq (.inl (.refl _))
  case atomicEnd =>
    obtain ⟨_, eq⟩ := ctlAtomicEnd_strands hc
    exact one eq (.inl (head rfl))
  case input => exact one (ctlInput_strands hc) (.inl (head rfl))
  case host =>
    obtain ⟨_, eq, _⟩ := ctlHost_strands hc
    exact one eq (.inl (head rfl))
  case endExecution =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
    · cases hc
      intro y mem
      rw [setCounts_strands, Machine.emit_strands] at mem
      exact .inl mem
  all_goals simp [Control.realizable, Control.concurrent] at ok

variable {Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {K : Machine P → Prop} {src : StepSource}

/-- After a step that runs no self-tail transfer, each frame of a strand is of
an activation that had a frame, but for one the strand has just entered, which
the machine had not numbered. -/
theorem step_frames (reach : R.ReachedWith K m)
    (noTail : ∀ {s : StrandId} {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent} {entry : P}
        {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))},
      RunningFrame R.code R.env m s st f → st.completed = false →
        R.result m st f ≠ .ok u es (.tail entry args rel))
    (step : stepAt R.code R.env m src = some n) :
    ∀ y ∈ n.strands, (∀ g ∈ y.frames, Had m g.act) ∨
      ∃ g rest, y.frames = g :: rest ∧ y.id = g.act.1 ∧ y.mode = .run ∧ y.pending = [] ∧ y.completed = false ∧
        ¬ FrameStep.Allocated m g.act ∧ ∀ g' ∈ rest, Had m g'.act := by
  intro y mem
  rcases CallProof.step_moves step y mem with old | ⟨x, hx, moved⟩
  · exact .inl fun g hg => ⟨y, old, g, hg, rfl⟩
  by_cases opens : ∃ a, CallProof.Opens m src x a
  · obtain ⟨_, _, _, owes, mode, s, rfl, found⟩ := opens
    obtain ⟨z, eff, raw⟩ := stepBy_next step
    obtain rfl := ReplaySteps.commitOf step raw
    obtain ⟨hend, ⟨x', found', goes⟩, room⟩ := stepStrand_next_shape raw
    obtain rfl := Option.some.inj (found.symm.trans found')
    rw [stepStrand_row hend found goes room owes mode] at raw
    unfold rowStep at raw
    have same : ({ x with steps := x.steps + 1 } : Strand P).reach = x.reach := rfl
    rw [same] at raw
    cases stack : x.frames with
    | nil => simp [stack] at raw
    | cons f callers =>
      have run : RunningFrame R.code R.env m s x f := ⟨reach.2.2.1, hend, found, owes, mode, callers, stack⟩
      cases res : execRow x.reach (Code.rowAt R.code f.point f.act) m.store [] with
      | stuck why => simp [stack, res] at raw
      | ok store es ctl =>
        simp only [stack, res] at raw
        obtain ⟨_, _, _, hz⟩ := realizes_at reach.1 run
        rw [res] at hz
        obtain ⟨_, _, _, _, acts, _⟩ := stepRealizes_ok hz
        simp only [stepActs, Bool.and_eq_true] at acts
        have aligned := rootAligned_ready reach hend hx
        simp only [ExitHistory.Ready, mode] at aligned
        have origin := (aligned f (by rw [stack]; exact List.mem_cons_self)).2.1
        have within : ∀ {gs : List (Frame P)}, Within gs (f :: callers) → ∀ g ∈ gs, Had m g.act :=
          fun inside => Within.had (st := x) (by rw [stack]; exact inside) hx
        rcases control_frames (m := m.afterRow x.id store es)
            (st := { x with steps := x.steps + 1, frames := f :: callers })
            (fun _ _ _ is => noTail run goes (by rw [← is]; exact res)) (controlMatches_realizable acts.2) rfl owes
            mode goes origin raw y mem with old | inside | ⟨g, rest, eq, id, run', none_, goes', new, inside⟩
        · rw [Machine.afterRow_strands] at old
          exact .inl fun g hg => ⟨y, old, g, hg, rfl⟩
        · exact .inl (within inside)
        · exact .inr ⟨g, rest, eq, id, run', none_, goes',
            fun h => new (allocated_counts (fun o => (Machine.afterRow_counts _ _ _ _ o).symm) h), within inside⟩
  · have none_ : ∀ a, ¬ CallProof.Opens m src x a := fun a h => opens ⟨a, h⟩
    left
    rcases moved with ⟨move, _⟩ | ⟨_, _, _, _, _, _, _, begun, _⟩
    · exact (move_within move none_).had hx
    · exact (none_ _ begun).elim

/-- The row's control passes a call and a self-tail transfer places outside the
activation it begins, and a start values. -/
theorem row_arguments {s : StrandId} {u : Store} {es : List RowEvent} {ctl : Control P} (reach : R.ReachedWith K m)
    (run : RunningFrame R.code R.env m s st f) (res : R.result m st f = .ok u es ctl) :
    StackOrder.Passed m.counts f.origin ctl := by
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 run
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨_, a, node, hat, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b, body, hi, hn, rfl⟩ := nodeAt?_some hat
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have lt := (List.getElem?_eq_some_iff.mp hn).1
  exact StackOrder.arguments (StepRow.whole
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
      store := u, events := es, ctl, runs := reach.bare, running := run, point, body
      atNode := hn, state := Realized.stateAt_of body hi
      out := Realized.outAt_of (R := R) body (pass.atNode lt).after, result := res })

/-- A binding event of the fresh activation carries only outside places.
This also applies before the activation has reached its first ready row. -/
theorem begun_outside_trace (reach : R.ReachedWith K m)
    (step : stepAt R.code R.env m src = some n) (live : n.ended = none) {a : ActId}
    (new : ¬ FrameStep.Allocated m a) {x : String} {i : Nat} {ts : List Place} {base : RefSupport}
    (last : lastBind n.trace (.binding a x) = some (i, ts, base)) :
    ts.all (outsideAct a) = true ∧ base.places.all (outsideAct a) = true := by
  have before := FrameSteps.unrecorded reach a new
  cases src with
  | host _ =>
    have quiet := FrameSteps.production_silent step fun _ _ _ _ _ found mode =>
      (HostCalls.supplied_waiting reach.1 reach.2.2.1 (List.mem_of_find?_eq_some found) mode).1
    have none_ := (quiet (.binding a x)).trans (before x)
    rw [show lastBind n.trace (.binding a x) = _ from last] at none_
    cases none_
  | terminate =>
    obtain ⟨_, ended, _⟩ := stepAt_terminate step
    rw [ended] at live
    cases live
  | strand s =>
    obtain ⟨z, eff, raw⟩ := stepBy_next step
    obtain rfl := ReplaySteps.commitOf step raw
    rcases FrameSteps.step_quiet reach raw a with quiet | ⟨_, _, _, _, _, _, _, run, res, passes, passed⟩ |
        ⟨y, mem, g, here, eq⟩
    · have none_ := (quiet x).trans (before x)
      rw [show lastBind z.trace (.binding a x) = _ from last] at none_
      cases none_
    · obtain ⟨w, mem, targets, support⟩ := passed before x _ ts base last
      have outside := row_arguments reach run res
      rcases passes with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
      · rw [← support]
        exact outside _ mem ts targets
      · have none_ : w.targets = none := outside _ mem
        rw [none_] at targets
        cases targets
      · rw [← support]
        exact outside _ mem ts targets
    · refine absurd ⟨?_, ?_⟩ new
      · rw [eq]
        exact StackOrder.counted reach mem here
      · rw [eq, ← StackOrder.frameOrigin reach mem g here]
        exact (FrameStep.inv_reaches reach.2.2.1 (FrameStep.inv_start R.code)).frames y mem g here

/-- No binding of an activation a step begins holds a reference into it. -/
theorem begun_outside {now : Prop} (reach : R.ReachedWith K m) (after : R.ReachedOver now K n)
    (step : stepAt R.code R.env m src = some n) (live : n.ended = none) {a : ActId}
    (new : ¬ FrameStep.Allocated m a) {x : String} {v : Held} {ts : List Place}
    (get : n.store.root? (.binding a x) = some v) (refs : v.targets = some ts) :
    ts.all (outsideAct a) = true ∧ v.support.places.all (outsideAct a) = true := by
  obtain ⟨_, _, last, _⟩ := recordedAt after _ _ _ get refs
  exact begun_outside_trace reach step live new last

end Kernel.BegunFrames
