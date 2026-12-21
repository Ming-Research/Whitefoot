import Whitefoot.OwnProofs.ExitLanding
import Whitefoot.OwnProofs.ExitPending

/-!
# The roots tracked at every frame

While a join or an atomic header waits, the row has already run. Track
its output at the point where the strand will resume. Such a strand has
no queued work. A strand with a pending release is at its actual point.
Every root a valid reference selects is tracked, whatever its kind. The
local roots, which the exit proofs read, follow.
-/

namespace Kernel.ExitHistory

open Strands

variable {C P Ty : Type} [DecidableEq Ty] {R : Realized C P Ty}
  {s : StrandId} {fs : List (Frame P)} {f : Frame P} {xs : List (Strand P)}
  {m n : Machine P} {st : Strand P} {e : List Effect} {u v : Store}

/-- Every frame of a strand belongs to it and is tracked at its point. -/
def Frames (R : Realized C P Ty) (u : Store) (s : StrandId) (fs : List (Frame P)) :=
  ∀ g ∈ fs, g.act.1 = s ∧ g.origin = s ∧ RootAligned R u g

private theorem Frames.cons (tail : Frames R u s fs) (id : f.act.1 = s)
    (origin : f.origin = s) (h : RootAligned R u f) : Frames R u s (f :: fs) := by
  intro g mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact ⟨id, origin, h⟩
  · exact tail g rest

private theorem Frames.nil : Frames R u s ([] : List (Frame P)) := by
  intro _ h
  cases h

private theorem Frames.preserve (h : Frames R u s fs)
    (keep : ∀ g ∈ fs, g.act.1 = s → ∀ name r, RootPoints v g.act name r → RootPoints u g.act name r) :
    Frames R v s fs := by
  intro g hg
  obtain ⟨id, origin, before⟩ := h g hg
  refine ⟨id, origin, ?_⟩
  intro fn j b a pt hb ha
  exact (before fn j b a pt hb ha).keep (keep g hg id)

private theorem Frames.keep (h : Frames R u s fs) (keep : Keeps u v) :
    Frames R v s fs := h.preserve fun g _ _ => keep g.act

private theorem Frames.keepExcept {act : ActId} (h : Frames R u s fs) (keep : KeepsExcept act u v)
    (apart : ∀ g ∈ fs, g.act.1 = s → g.act ≠ act) : Frames R v s fs :=
  h.preserve fun g hg id => keep g.act (apart g hg id)

/-- The frames of a strand that waits, with the top one at the point where
the strand resumes. -/
def resume (p : P) : List (Frame P) → List (Frame P)
  | [] => []
  | g :: rest => { g with point := p } :: rest

/-- A strand whose row has run is tracked at the point where it goes on:
its frames while it runs, and the resumed frames while it waits at a join or
an atomic statement, without queued work. -/
def Ready (R : Realized C P Ty) (u : Store) (st : Strand P) : Prop :=
  match st.mode with
  | .run => Frames R u st.id st.frames
  | .joining _ _ p | .atomic _ _ _ p =>
    st.pending = [] ∧ Frames R u st.id (resume p st.frames)
  | .host .. => False

private theorem Ready.run (mode : st.mode = .run) (h : Frames R u st.id st.frames) :
    Ready R u st := by simpa only [Ready, mode] using h

private theorem Ready.running (h : Ready R u st) (mode : st.mode = .run) :
    Frames R u st.id st.frames := by simpa only [Ready, mode] using h

private theorem Ready.pending (h : Ready R u st) (nonempty : st.pending ≠ []) : st.mode = .run := by
  unfold Ready at h
  cases mode : st.mode <;> simp [mode, nonempty] at h ⊢

private theorem Ready.preserve (h : Ready R u st)
    (keep : ∀ a : ActId, a.1 = st.id → ∀ name r, RootPoints v a name r → RootPoints u a name r) :
    Ready R v st := by
  unfold Ready at *
  cases mode : st.mode <;> simp only [mode] at h
  all_goals first
    | exact h.preserve fun g _ => keep g.act
    | exact ⟨h.1, h.2.preserve fun g _ => keep g.act⟩
    | exact False.elim h

private def All (R : Realized C P Ty) (u : Store) (xs : List (Strand P)) :=
  ∀ y ∈ xs, Ready R u y

/-- The strand that took the step will be replaced in the list. -/
private def Others (R : Realized C P Ty) (u : Store) (xs : List (Strand P)) (s : StrandId) :=
  ∀ y ∈ xs, y.id ≠ s → Ready R u y

private theorem All.others (h : All R u xs) (s : StrandId) : Others R u xs s :=
  fun y mem _ => h y mem

private theorem Others.keep (h : Others R u xs s) (keep : Keeps u v) :
    Others R v xs s :=
  fun y mem ne => (h y mem ne).preserve fun a _ => keep a

private theorem Others.keepExcept {act : ActId} (h : Others R u xs s) (keep : KeepsExcept act u v)
    (apart : ∀ y ∈ xs, y.id ≠ s → ∀ a : ActId, a.1 = y.id → a ≠ act) : Others R v xs s :=
  fun y mem ne => (h y mem ne).preserve fun a ha => keep a (apart y mem ne a ha)

private theorem Others.set (h : Others R u xs s) (same : st.id = s) (now : Ready R u st) :
    All R u (setL xs st) := by
  intro y mem
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
  change Ready R u (if z.id == st.id then st else z)
  split
  · exact now
  · rename_i no
    exact h z hz (fun eq => no (beq_iff_eq.mpr (eq.trans same.symm)))

private theorem Others.start (h : Others R u xs s) (new : Ready R u st) :
    Others R u (xs ++ [st]) s := by
  intro z mem ne
  rcases List.mem_append.mp mem with old | born
  · exact h z old ne
  · obtain rfl := List.mem_singleton.mp born
    exact new

private theorem installed (x : Machine P) (y : Strand P) : (x.setStrand y).store = x.store := rfl

private theorem counts_store (x : Machine P) (id : StrandId) (c : Counts) :
    (x.setCounts id c).store = x.store := rfl

private theorem emit_end (x : Machine P) (id : StrandId) (ks : List EvKind) :
    (x.emit id ks).ended = x.ended := by
  unfold Machine.emit
  split <;> rfl

private theorem returned {env : Env} {r : List Owned} {accs : List Access} {eff : List Effect}
    (old : Others R m.store m.strands st.id) (mode : st.mode = .run)
    (below : Frames R m.store st.id fs)
    (hc : applyControl env m st f fs (.ret r) accs eff = .next n e) (live : n.ended = none) :
    All R n.store n.strands := by
  have keep := Keeps.plain (StackOrder.ret_store .refl hc)
  have rest := old.keep keep
  have tail := below.keep keep
  cases fs <;> simp only [applyControl] at hc
  all_goals
    repeat' split at hc
    all_goals first
      | (cases hc; done)
      | (cases hc; rw [emit_end] at live; cases live)
      | (cases hc; rw [setStrand_strands]; exact rest.set rfl (Ready.run mode tail))
      | (cases hc; rw [setStrand_strands, Machine.lastReturn_strands]
         exact rest.set rfl (Ready.run mode tail))
      | (rename_i hw; have same := lifecycleWrite_strands hw
         cases hc
         rw [setStrand_strands, same]
         exact rest.set rfl (Ready.run mode tail))
      | (rename_i hw; have same := writePairs_strands hw
         cases hc
         simp only [setStrand_strands, same, Machine.dropActivation, Machine.dropActivations,
           Machine.emit_strands]
         exact rest.set rfl (Ready.run mode tail))

private theorem origin_ne_child (o : StrandId) (k : Nat) : o ≠ o ++ [k] := by
  intro eq
  have len : o.length = (o ++ [k]).length := congrArg List.length eq
  rw [List.length_append, List.length_singleton] at len
  omega

variable [Code C P] {before : Machine P}

private theorem control {env : Env} {ctl : Control P} {accs : List Access} {eff : List Effect}
    (reach : R.Reached before) (old : Others R m.store m.strands st.id)
    (mode : st.mode = .run) (empty : st.pending = []) (stack : st.frames = f :: fs)
    (id : f.act.1 = st.id) (origin : f.origin = st.id) (below : Frames R m.store st.id fs)
    (land : Landing R m.store f ctl) (passed : StackOrder.Passed m.counts f.origin ctl)
    (fresh : ∀ h ∈ f :: fs, h.act ≠ (f.origin, (m.counts f.origin).acts))
    (unborn : ∀ y ∈ m.strands, y.id ≠ f.origin ++ [(m.counts f.origin).started])
    (hc : applyControl env m st f fs ctl accs eff = .next n e) (live : n.ended = none) :
    All R n.store n.strands := by
  have goes (p : P) (h : RootAligned R m.store {f with point := p}) :=
    below.cons (f := {f with point := p}) id origin h
  cases ctl
  case goto p =>
    simp only [applyControl] at hc
    cases hc
    rw [setStrand_strands]
    exact old.set rfl (Ready.run mode (goes p land))
  case scopeExit ends rel p =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
      simp only [installed, setStrand_strands]
      split <;> try simp only [Machine.emit_strands, Machine.emit_store]
      all_goals
        exact old.set rfl (Ready.run mode (goes p land))
    · cases hc
  case ret => exact returned old mode below hc live
  case call entry args dests p =>
    simp only [applyControl] at hc
    cases hc
    let g : Frame P :=
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin }
    have outside : StackOrder.ArgumentsOutside g.act args := passed
    have keeps : KeepsExcept g.act m.store (bindArgs m.store g.act args) := Keeps.bind
    have top := Entry.aligned (u := m.store) (f := g) land.2 reach outside
    have mine : ∀ h ∈ {f with point := p} :: fs, h.act.1 = st.id → h.act ≠ g.act := by
      intro h hh _
      rcases List.mem_cons.mp hh with rfl | hh
      · exact fresh f List.mem_cons_self
      · exact fresh h (List.mem_cons_of_mem f hh)
    have frames := ((goes p land.1).keepExcept keeps mine).cons (f := g) origin origin top
    simp only [installed, counts_store, Machine.emit_store, setStrand_strands,
      setCounts_strands, Machine.emit_strands]
    exact (old.keepExcept keeps (fun y _ ne a ha eq =>
      ne (ha.symm.trans ((congrArg Prod.fst eq).trans origin)))).set rfl (Ready.run mode frames)
  case start entry args dest p walk =>
    simp only [applyControl] at hc
    cases hc
    let child := f.origin ++ [(m.counts f.origin).started]
    let g : Frame P := { point := entry, act := (child, 0), origin := child }
    let y : Strand P := { id := child, frames := [g], resultTo := dest, resultRelease := walk }
    have outside : StackOrder.ArgumentsOutside g.act args := passed g.act
    have keeps : KeepsExcept g.act m.store (bindArgs m.store g.act args) := Keeps.bind
    have top := Entry.aligned (u := m.store) (f := g) land.2 reach outside
    have born : Ready R (bindArgs m.store g.act args) y :=
      Ready.run rfl (Frames.nil.cons (f := g) rfl rfl top)
    have mine : ∀ h ∈ {f with point := p, children := f.children ++ [child]} :: fs,
        h.act.1 = st.id → h.act ≠ g.act := by
      intro h _ same eq
      exact origin_ne_child f.origin (m.counts f.origin).started
        (origin.trans (same.symm.trans (congrArg Prod.fst eq)))
    have frames := ((below.cons (f := {f with point := p, children := f.children ++ [child]})
      id origin land.1).keepExcept keeps mine)
    simp only [installed, counts_store, Machine.emit_store, setStrand_strands,
      setCounts_strands, Machine.emit_strands]
    exact ((old.keepExcept keeps (fun z hz _ a ha eq =>
      unborn z hz (ha.symm.trans (congrArg Prod.fst eq)))).start born).set rfl (Ready.run mode frames)
  case join p =>
    simp only [applyControl] at hc
    cases hc
    rw [setStrand_strands]
    refine old.set ?_ ?_
    · rfl
    exact ⟨empty, below.cons (f := {f with point := p, children := []}) id origin land⟩
  case joinOne dest p =>
    simp only [applyControl] at hc
    split at hc
    · rename_i i hi
      cases hc
      rw [setStrand_strands]
      refine old.set ?_ ?_
      · rfl
      exact ⟨empty, below.cons (f := {f with point := p, children := f.children.filter (· != i)})
        id origin land⟩
    · cases hc
  case create kind walk value dest p =>
    simp only [applyControl] at hc
    split at hc
    · rename_i y hy
      cases hc
      have keep : Keeps m.store y.store := by
        apply Keeps.plain
        refine .put_plain ?_ (create_ok_store hy) (by intro w eq; cases eq; rfl)
        exact .put_plain .refl (Store.put_root _ _ _) (by intro w eq; cases eq; rfl)
      rw [setStrand_strands, setCounts_strands, create_strands hy]
      exact (old.keep keep).set rfl (Ready.run mode ((goes p land).keep keep))
    · cases hc
  case share o dest p =>
    simp only [applyControl] at hc
    split at hc
    · rename_i y hy
      cases hc
      have keep := Keeps.plain (StackOrder.Plain.share .refl hy)
      rw [setStrand_strands, OwnStep.share_strands hy]
      exact (old.keep keep).set rfl (Ready.run mode ((goes p land).keep keep))
    · cases hc
  case atomicBegin o hd p =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
    · split at hc
      · rename_i y hy
        cases hc
        rw [installed, StackOrder.begin_store hy, setStrand_strands, OwnStep.begin_strands hy]
        refine old.set ?_ ?_
        · rfl
        simp only [Ready, stack, resume]
        exact ⟨empty, goes p land⟩
      · cases hc
  case atomicEnd p =>
    simp only [applyControl] at hc
    split at hc
    · rename_i y ys hy
      cases hc
      rw [installed, StackOrder.complete_store _ hy, setStrand_strands, OwnStep.complete_strands _ hy]
      exact old.set rfl (Ready.run mode (goes p land))
    · cases hc
  all_goals exact False.elim land

omit [Code C P] in
private theorem pending {p : Pending} (old : Others R m.store m.strands st.id)
    (mode : st.mode = .run) (frames : Frames R m.store st.id st.frames)
    (due : Due R st.id st.frames (p :: st.pending))
    (step : pendingStep m st p = .next n e) : All R n.store n.strands := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at step
    split at step
    · rename_i y ys hy
      cases step
      have keep := Keeps.plain (StackOrder.Plain.release .refl hy)
      rw [installed, setStrand_strands, release_strands hy]
      exact (old.keep keep).set rfl (Ready.run mode (frames.keep keep))
    · cases step
  | endOfLife o recv =>
    have missing : recv = none := due 0 _ _ rfl
    subst recv
    simp only [pendingStep] at step
    split at step
    · rename_i y ys hy
      cases step
      have same : y.store = m.store := by
        simp only [endOfLife] at hy
        repeat' split at hy
        all_goals first
          | (cases hy; done)
          | (cases hy; rw [Machine.emit_store] <;> rfl)
      rw [installed, same, setStrand_strands, endOfLife_strands hy]
      exact old.set rfl (Ready.run mode frames)
    · cases step
  | drop act =>
    simp only [pendingStep] at step
    split at step
    · cases step
    · cases step
      have keep : Keeps m.store (m.store.dropActivation act) := Keeps.plain (.drop .refl act)
      simp only [installed, setStrand_strands, Machine.dropActivation, Machine.dropActivations,
        Machine.emit_strands, Machine.emit_store]
      exact (old.keep keep).set rfl (Ready.run mode (frames.keep keep))

private theorem row {es : List RowEvent} {ctl : Control P} {accs : List Access} {eff : List Effect}
    (h : All R m.store m.strands) (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: fs) (res : R.result m st f = .ok u es ctl)
    (hc : applyControl R.env (m.afterRow st.id u es) { st with steps := st.steps + 1, frames := f :: fs }
      f fs ctl accs eff = .next n e) (live : n.ended = none) : All R n.store n.strands := by
  have found := run.2.2.1
  have empty := run.2.2.2.1
  have mode := run.2.2.2.2.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have all := (h st mem).running mode
  have order := StackOrder.activationOrder reach mem
  rw [stack] at all order
  obtain ⟨id, origin, input⟩ := all f List.mem_cons_self
  have below : Frames R u st.id fs := by
    have tail : Frames R m.store st.id fs := fun g hg => all g (List.mem_cons_of_mem f hg)
    apply tail.preserve
    intro g hg _
    have lt := ((List.pairwise_cons.mp order).1 g hg).2
    exact other_row reach run res (fun eq => Nat.ne_of_lt lt (congrArg Prod.snd eq))
  have old : Others R u m.strands st.id := by
    intro y hy ne
    apply (h y hy).preserve
    intro a ha
    exact other_row reach run res (fun eq => ne (ha.symm.trans ((congrArg Prod.fst eq).trans id)))
  obtain ⟨land, passed⟩ := row_landing reach run res input
  have count : (m.afterRow st.id u es).counts = m.counts := funext (Machine.afterRow_counts _ _ _ _)
  refine control (st := { st with steps := st.steps + 1, frames := f :: fs })
    reach ?_ mode empty rfl id origin ?_ ?_ ?_ ?_ ?_ hc live
  · rw [Machine.afterRow_store, Machine.afterRow_strands]
    exact old
  · rw [Machine.afterRow_store]
    exact below
  · rw [Machine.afterRow_store]
    exact land
  · rw [count]
    exact passed
  · rw [count]
    intro h hh eq
    have lt := StackOrder.counted reach mem (show h ∈ st.frames by rw [stack]; exact hh)
    rw [eq] at lt
    exact absurd lt (Nat.lt_irrefl _)
  · intro z hz eq
    rw [Machine.afterRow_strands] at hz
    rw [count] at eq
    have inv := FrameStep.inv_reaches reach.2.2.1 (FrameStep.inv_start R.code)
    have reserved := inv.ids z hz
    rw [eq] at reserved
    exact Nat.lt_irrefl _ (reserved f.origin (m.counts f.origin).started (List.prefix_refl _))

private theorem strand (h : All R m.store m.strands) (reach : R.Reached m)
    (step : stepStrand R.code R.env m s = .next n e) (live : n.ended = none) :
    All R n.store n.strands := by
  obtain ⟨hend, ⟨st, hs, hc⟩, hex⟩ := stepStrand_next_shape step
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  have ready := h st mem
  have old := h.others st.id
  cases hp : st.pending with
  | cons p ps =>
    have due := due_at reach hs
    rw [hp] at due
    have mode := ready.pending (by rw [hp]; simp)
    rw [stepStrand_pending hend hs hc hex hp] at step
    exact pending (st := {st with steps := st.steps + 1, pending := ps})
      old mode (ready.running mode) due step
  | nil =>
    rcases shape.mode with mode | ⟨g, rest, ids, next, hfr, mode, _⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, mode, _, _⟩
    · rw [stepStrand_row hend hs hc hex hp mode] at step
      unfold rowStep at step
      have hr : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      rw [hr] at step
      cases hfr : st.frames with
      | nil => simp [hfr] at step
      | cons f callers =>
        have run : RunningFrame R.code R.env m s st f :=
          ⟨reach.2.2.1, hend, hs, hp, mode, callers, hfr⟩
        cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, res] at step
        | ok store es ctl =>
          simp only [hfr, res] at step
          exact row h reach run hfr res step live
    · have keep := Keeps.plain (StackOrder.joining_store hend hs hc hex hp mode .refl
        (StackOrder.result_plain reach) step)
      obtain ⟨y, set, same, _, _, _, _, _, _, running, frames⟩ :=
        joining_strands hend hs hc hex hp mode hfr step
      simp only [Ready, mode, hfr, resume] at ready
      rw [set]
      apply (old.keep keep).set same
      apply Ready.run running
      rw [same, frames]
      exact ready.2.keep keep
    · rw [StackOrder.atomic_store hend hs hc hex hp mode step]
      simp only [Ready, mode, hfr, resume] at ready
      simp only [stepStrand, hend, hs, hc, hex, hp, mode, Bool.false_eq_true, ↓reduceIte,
        atomicStep] at step
      repeat' split at step
      all_goals first
        | (cases step; done)
        | (cases step
           simp only [setStrand_strands, Machine.emit_strands, Strand.goto, hfr]
           refine old.set ?_ ?_
           · rfl
           first | exact ready.2 | exact ⟨rfl, ready.2⟩)

private theorem reached (reach : R.Reached m) :
    m.ended = none → All R m.store m.strands := by
  refine reaches_invariant (fun x => x.ended = none → All R x.store x.strands) ?_ ?_ reach.2.2.1
  · intro _ x hx
    simp only [Machine.start, List.mem_singleton] at hx
    subst hx
    apply Ready.run rfl
    refine Frames.nil.cons rfl rfl ?_
    intro fn j b a pt hb ha g hg valid name p
    obtain ⟨held, ts, get, ht, _⟩ := p
    obtain ⟨_, _, _, _, rfl⟩ := Machine.start_root?_some get
    cases ht
  intro x y src path h step live
  cases src with
  | host => exact (StrandsShape.no_production (reached_strands reach.1 path) step).elim
  | terminate =>
    obtain ⟨_, ended, _⟩ := stepAt_terminate step
    rw [ended] at live
    cases live
  | strand id =>
    change stepBy R.code R.env x id = some y at step
    obtain ⟨z, eff, hs⟩ := stepBy_next step
    unfold stepBy at step
    simp only [hs] at step
    split at step
    · obtain rfl := Option.some.inj step
      have hr : R.Reached x := ⟨reach.1, reach.2.1, path, reach.2.2.2⟩
      exact strand (n := z) (h (stepStrand_next_shape hs).1) hr hs live
    · cases step

/-- At every machine that has run, a strand that goes on is tracked at the
point where it goes on, for every root its valid references select. -/
theorem rootAligned_ready (reach : R.Reached m) (live : m.ended = none) (mem : st ∈ m.strands) :
    Ready R m.store st :=
  reached reach live st mem

/-- A strand with a release queued is at its actual point. -/
theorem rootAligned_pending (reach : R.Reached m) (live : m.ended = none)
    (mem : st ∈ m.strands) (due : st.pending ≠ []) : ∀ g ∈ st.frames, RootAligned R m.store g := by
  have ready := reached reach live st mem
  exact fun g hg => ((ready.running (ready.pending due)) g hg).2.2

/-- The roots the analysis keeps for the references a row leaves, of every
kind. -/
theorem rootTracked_row (d : RowRun C P Ty) : RootTracks d.store d.f.act d.output := by
  obtain ⟨_, live, found, _, mode, callers, frames⟩ := d.running
  have ready := reached d.reached live d.st (List.mem_of_find?_eq_some found)
  have frame := (ready.running mode) d.f (by rw [frames]; exact List.mem_cons_self)
  exact run_tracks d (frame.2.2 d.fn d.j d.b d.input d.point d.body d.state)

theorem tracked_row (d : RowRun C P Ty) : Tracks d.store d.f.act d.output :=
  (rootTracked_row d).tracks

theorem aligned_pending (reach : R.Reached m) (live : m.ended = none)
    (mem : st ∈ m.strands) (due : st.pending ≠ []) : ∀ g ∈ st.frames, Aligned R m.store g :=
  fun g hg => (rootAligned_pending reach live mem due g hg).tracks

/-- Every frame of a strand of a machine a realized run reaches is an
activation of that strand. -/
theorem frame_ids (reach : R.Reached m) (live : m.ended = none) (mem : st ∈ m.strands) :
    ∀ g ∈ st.frames, g.act.1 = st.id := by
  intro g hg
  have ready := reached reach live st mem
  unfold Ready at ready
  have viaResume : ∀ p : P, Frames R m.store st.id (resume p st.frames) → g.act.1 = st.id := by
    intro p fr
    cases hf : st.frames with
    | nil => rw [hf] at hg; cases hg
    | cons h rest =>
      rw [hf] at hg fr
      rcases List.mem_cons.mp hg with rfl | hr
      · exact (fr { g with point := p } (List.mem_cons_self ..)).1
      · exact (fr g (List.mem_cons_of_mem _ hr)).1
  cases hm : st.mode with
  | run =>
    simp only [hm] at ready
    exact (ready g hg).1
  | joining ids cells p =>
    simp only [hm] at ready
    exact viaResume p ready.2
  | atomic o h seen p =>
    simp only [hm] at ready
    exact viaResume p ready.2
  | host k d w p r =>
    simp only [hm] at ready

end Kernel.ExitHistory
