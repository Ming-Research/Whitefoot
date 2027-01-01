module

public import Whitefoot.DescribeStatements.Began
public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.DescribeProof.Others

/-!
# The step that starts an activation (part L8, #1992)

An activation executes a row for the first time at the start of the program,
or in the machine the row of a call or a start leads to (`first_began`). A step
keeps the activation of each frame of each strand but for the frame a call
puts on its strand and the frame of a strand a start adds, which execute their
first rows next (`step_frames`). So every frame of a strand is of an activation
that has executed a row, or does so next (`frames_arrived`). A self-tail
transfer and an overlap site begin activations too. No row of a described
program begins a site (`DescribePremises.unlaunched`). That no row transfers
is a hypothesis here: chapter 8's acceptance gives it at a described machine
(`EntryRows.never_tails`).
-/

@[expose] public section


namespace Kernel

namespace DescribeProof

open Strands (setL strandAt)

section Steps

variable {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId}

theorem Began.stores {n : Machine P} {g : Frame P} (h : Began c m m' s g) (same : n.store = m'.store)
    (trace : n.trace = m'.trace) : Began c m n s g := by
  cases h with
  | call row stored valid => exact .call row (same.trans stored) (by rw [trace]; exact valid)
  | start row stored valid => exact .start row (same.trans stored) (by rw [trace]; exact valid)

/-- Each frame of the record `y` is of an activation a frame of `x` is of, and
both records are of one strand. -/
def ActsKept (x y : Strand P) : Prop := y.id = x.id ∧ ∀ g ∈ y.frames, ∃ h ∈ x.frames, h.act = g.act

theorem ActsKept.refl (x : Strand P) : ActsKept x x := ⟨rfl, fun g hg => ⟨g, hg, rfl⟩⟩

theorem ActsKept.top {x X : Strand P} {f h : Frame P} {callers : List (Frame P)} (frames : x.frames = f :: callers)
    (id_ : X.id = x.id) (now : X.frames = h :: callers) (same : f.act = h.act) : ActsKept x X := by
  refine ⟨id_, fun g hg => ?_⟩
  rw [now] at hg
  rcases List.mem_cons.1 hg with rfl | hg
  · exact ⟨f, by rw [frames]; exact List.mem_cons_self, same⟩
  · exact ⟨g, by rw [frames]; exact List.mem_cons_of_mem _ hg, rfl⟩

theorem ActsKept.goto {x X : Strand P} (h : ActsKept x X) (n : P) : ActsKept x (X.goto n) := by
  unfold Strand.goto
  split
  · rename_i f rest eq
    refine ⟨h.1, fun g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h.2 f (by rw [eq]; exact List.mem_cons_self)
    · exact h.2 g (by rw [eq]; exact List.mem_cons_of_mem _ hg)
  · exact h

/-- What a step gives of a record `y` it leaves: its activations are those of a
record before, or its top frame is of an activation the step starts, and it
executes a row next. -/
def FramesFrom (c : C) (m m' : Machine P) (y : Strand P) : Prop :=
  (∃ x ∈ m.strands, ActsKept x y) ∨
    ∃ g below, y.frames = g :: below ∧ y.completed = false ∧ y.pending = [] ∧ y.mode = .run ∧
      Began c m m' y.id g ∧ ∀ h ∈ below, ∃ x ∈ m.strands, x.id = y.id ∧ ∃ k ∈ x.frames, k.act = h.act

theorem from_set {x X : Strand P} (look : m.strand? s = some x) (hs : m'.strands = setL m.strands X)
    (kept : ActsKept x X) : ∀ y ∈ m'.strands, FramesFrom c m m' y := by
  intro y hy
  rw [hs] at hy
  rcases HostCalls.mem_setL hy with rfl | ⟨old, _⟩
  · exact .inl ⟨x, List.mem_of_find?_eq_some look, kept⟩
  · exact .inl ⟨y, old, .refl y⟩

theorem from_same (hs : m'.strands = m.strands) : ∀ y ∈ m'.strands, FramesFrom c m m' y :=
  fun y hy => .inl ⟨y, hs ▸ hy, .refl y⟩

/-- A call binds each reference it passes, and nothing ends one after. -/
theorem call_valid {m₂ : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {entry resume : P}
    {args : List (String × Held)} {dests : List Place} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m st f callers (.call entry args dests resume) accs eff = .next m₂ e)
    (record : m.record = true) {x : String} {v : Held} {ts : List Place} (mem : (x, v) ∈ args)
    (refers : v.targets = some ts) :
    refValid m₂.trace (.binding (f.origin, (m.counts f.origin).acts) x) = true := by
  simp only [applyControl] at h
  cases h
  exact bindEvents_valid
    ({ m with store := bindArgs m.store (f.origin, (m.counts f.origin).acts) args } : Machine P) _ _ args _ record
    (.inr ⟨x, v, ts, mem, refers, rfl⟩)

/-- Events emitted after one are those emitted at the machine that has it. -/
theorem emit_after (n : Machine P) (record : n.record = true) (y : StrandId) (k : EvKind) (ks : List EvKind) :
    (n.emit y (k :: ks)).trace = (({ n with
      trace := n.trace.push { strand := y, kind := k, origin := n.originOf y } } : Machine P).emit y ks).trace := by
  simp only [Machine.emit, record, ↓reduceIte, List.map_cons]
  exact history_cons _ _ _

/-- A start binds each reference it passes, and nothing ends one after. -/
theorem start_valid {m₂ : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {entry next : P}
    {args : List (String × Held)} {dest : Option Place} {walk : Option (Owned → List ObjId)} {accs : List Access}
    {eff e : List Effect}
    (h : applyControl env m st f callers (.start entry args dest next walk) accs eff = .next m₂ e)
    (record : m.record = true) {x : String} {v : Held} {ts : List Place} (mem : (x, v) ∈ args)
    (refers : v.targets = some ts) :
    refValid m₂.trace (.binding (f.origin ++ [(m.counts f.origin).started], 0) x) = true := by
  let child := f.origin ++ [(m.counts f.origin).started]
  let n : Machine P := ({ m with
      store := bindArgs m.store (child, 0) args
      strands := m.strands ++ [{ id := child
                                 frames := [{ point := entry, act := (child, 0), origin := child }]
                                 resultTo := dest
                                 resultRelease := walk }] } : Machine P).setCounts f.origin
    { m.counts f.origin with started := (m.counts f.origin).started + 1 }
  have same : m₂.trace = (n.emit st.id (.start child :: bindEvents (child, 0) args)).trace := by
    simp only [applyControl] at h
    cases h
    rfl
  rw [same, emit_after n record]
  exact bindEvents_valid _ _ _ args _ record (.inr ⟨x, v, ts, mem, refers, rfl⟩)

/-- What a start's control does to the store and the records. -/
theorem start_grown {m₂ : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {entry next : P}
    {args : List (String × Held)} {dest : Option Place} {walk : Option (Owned → List ObjId)} {accs : List Access}
    {eff e : List Effect}
    (h : applyControl env m st f callers (.start entry args dest next walk) accs eff = .next m₂ e) :
    m₂.store = bindArgs m.store (f.origin ++ [(m.counts f.origin).started], 0) args ∧
      m₂.strands = setL (m.strands ++
          [{ id := f.origin ++ [(m.counts f.origin).started]
             frames := [{ point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0)
                          origin := f.origin ++ [(m.counts f.origin).started] }]
             resultTo := dest
             resultRelease := walk }])
        { st with
          frames := { f with
            point := next
            children := f.children ++ [f.origin ++ [(m.counts f.origin).started]] } :: callers } := by
  simp only [applyControl] at h
  cases h
  refine ⟨Machine.emit_store _ _ _, ?_⟩
  (rw [Strands.setStrand_strands, Machine.emit_strands, Strands.setCounts_strands]) <;> rfl

/-- A step of a strand waiting at an atomic statement keeps its frames'
activations. -/
theorem atomic_kept {m₂ : Machine P} {st : Strand P} {e : List Effect} {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : P} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .atomic o hd seen next) (h : stepStrand c env m s = .next m₂ e) :
    ∃ X : Strand P, m₂.strands = setL m.strands X ∧ ActsKept st X := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  simp only [atomicStep] at h
  split at h
  · split at h
    · cases h
      exact Strands.pick (Machine.emit_strands _ _ _) ⟨rfl, fun g hg => ⟨g, hg, rfl⟩⟩
    · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact Strands.pick (Machine.emit_strands _ _ _) (ActsKept.goto ⟨rfl, fun g hg => ⟨g, hg, rfl⟩⟩ _)
      · split at h
        · cases h
          exact Strands.pick rfl ⟨rfl, fun g hg => ⟨g, hg, rfl⟩⟩
        · cases h

/-- A strand's own step: one case split over every kind of step. -/
theorem own_frames (noTail : ∀ {s st f callers store events entry args rel},
      ¬ RanRow c m s st f callers store events (.tail entry args rel))
    (noSite : ∀ {s st f callers store events ms cells next},
      ¬ RanRow c m s st f callers store events (.overlap ms cells next))
    (step : stepBy c env m s = some m') : ∀ y ∈ m'.strands, FramesFrom c m m' y := by
  obtain ⟨m₂, e, raw⟩ := stepBy_next step
  rw [ReplaySteps.commitOf step raw]
  suffices all : ∀ y ∈ m₂.strands, FramesFrom c m m₂ y by
    intro y hy
    refine (all y hy).imp_right ?_
    rintro ⟨g, below, frames, done, owes, mode, began, rest⟩
    exact ⟨g, below, frames, done, owes, mode, began.stores rfl rfl, rest⟩
  obtain ⟨hend, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
  have same : ∀ {X : Strand P}, X.id = x.id → X.frames = x.frames → ActsKept x X :=
    fun id_ frames => ⟨id_, fun g hg => ⟨g, frames ▸ hg, rfl⟩⟩
  cases hp : x.pending with
  | cons p rest =>
    rw [stepStrand_pending hend look active room hp] at raw
    rcases ReplaySteps.pending_strands raw with ⟨pend, _, _, hs⟩ | ⟨act, _, hs⟩
    · exact from_set look hs (same rfl rfl)
    · exact from_set look hs (same rfl rfl)
  | nil =>
    cases hm : x.mode with
    | joining ids cells next =>
      refine from_set look (ReplaySteps.joining_strands hend look active room hp hm raw) (.goto (same ?_ ?_) _) <;> rfl
    | host k dest writes next produced =>
      refine from_set look (ReplaySteps.resume_strands hend look active room hp hm raw) (.goto (same ?_ ?_) _) <;> rfl
    | atomic o hd seen next =>
      obtain ⟨X, hs, kept⟩ := atomic_kept hend look active room hp hm raw
      exact from_set look hs kept
    | run =>
      obtain rfl := ReplaySteps.foundId look
      rw [stepStrand_row hend look active room hp hm] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      rename_i f callers frames
      have frames : x.frames = f :: callers := frames
      split at raw
      · cases raw
      rename_i store events ctl ran
      have row : RanRow c m x.id x f callers store events ctl :=
        ⟨⟨hend, x, look, active, hp, hm, callers, frames⟩, look, frames, ran⟩
      obtain ⟨accs, eff, raw⟩ : ∃ (accs : List Access) (eff : List Effect),
          applyControl env (m.afterRow x.id store events) { x with steps := x.steps + 1 } f callers ctl accs eff =
            .next m₂ e := ⟨_, _, raw⟩
      have keep : ∀ {X : Strand P}, m₂.strands = setL (m.afterRow x.id store events).strands X → ActsKept x X →
          ∀ y ∈ m₂.strands, FramesFrom c m m₂ y :=
        fun hs kept => from_set look (hs.trans (by rw [Machine.afterRow_strands])) kept
      cases ctl with
      | goto n => exact keep (Strands.goto_strands raw) (.top frames rfl rfl rfl)
      | call entry args dests resume =>
        have hs := Strands.call_strands raw
        have stored := call_store raw
        have valid : m.record = true → ∀ y v ts, (y, v) ∈ args → v.targets = some ts →
            refValid m₂.trace (.binding (f.origin, (m.counts f.origin).acts) y) = true := by
          intro record y v ts mem refers
          have now := call_valid raw (afterRow_record record _ _ _) mem refers
          rwa [Machine.afterRow_counts] at now
        rw [Machine.afterRow_strands] at hs
        rw [Machine.afterRow_store] at stored
        rw [Machine.afterRow_counts] at hs stored
        intro y hy
        rw [hs] at hy
        rcases HostCalls.mem_setL hy with rfl | ⟨old, _⟩
        · refine .inr ⟨_, _, rfl, active, hp, hm, .call row stored valid, fun h hh => ?_⟩
          refine ⟨x, List.mem_of_find?_eq_some look, rfl, ?_⟩
          rcases List.mem_cons.1 hh with rfl | hh
          · exact ⟨f, by rw [frames]; exact List.mem_cons_self, rfl⟩
          · exact ⟨h, by rw [frames]; exact List.mem_cons_of_mem _ hh, rfl⟩
        · exact .inl ⟨y, old, .refl y⟩
      | ret results =>
        rcases Strands.ret_strands raw with hs | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨g, rest, eq, hs⟩
        · exact from_same (hs.trans (Machine.afterRow_strands _ _ _ _))
        · exact keep hs ⟨rfl, fun _ hg => absurd hg List.not_mem_nil⟩
        · exact keep hs ⟨rfl, fun _ hg => absurd hg List.not_mem_nil⟩
        · exact keep hs ⟨rfl, fun h hh => ⟨h, by rw [frames, eq]; exact List.mem_cons_of_mem _ hh, rfl⟩⟩
      | tail entry args rel => exact (noTail row).elim
      | start entry args dest next walk =>
        obtain ⟨stored, hs⟩ := start_grown raw
        have valid : m.record = true → ∀ y v ts, (y, v) ∈ args → v.targets = some ts →
            refValid m₂.trace (.binding (f.origin ++ [(m.counts f.origin).started], 0) y) = true := by
          intro record y v ts mem refers
          have now := start_valid raw (afterRow_record record _ _ _) mem refers
          rwa [Machine.afterRow_counts] at now
        rw [Machine.afterRow_strands] at hs
        rw [Machine.afterRow_store] at stored
        rw [Machine.afterRow_counts] at hs stored
        intro y hy
        rw [hs] at hy
        rcases HostCalls.mem_setL hy with rfl | ⟨old, _⟩
        · exact .inl ⟨x, List.mem_of_find?_eq_some look, .top frames rfl rfl rfl⟩
        · rcases List.mem_append.1 old with old | new
          · exact .inl ⟨y, old, .refl y⟩
          · obtain rfl := List.mem_singleton.1 new
            exact .inr ⟨_, _, rfl, rfl, rfl, rfl, .start row stored valid, fun _ hh => absurd hh List.not_mem_nil⟩
      | join next => exact keep (Strands.join_strands raw) (.top frames rfl rfl rfl)
      | joinOne dest next =>
        obtain ⟨_, _, _, _, _, hs⟩ := Strands.joinOne_strands raw
        exact keep hs (.top frames rfl rfl rfl)
      | overlap members cells next => exact (noSite row).elim
      | create kind walk value dest next => exact keep (Strands.ctlCreate_strands raw) (.top frames rfl rfl rfl)
      | share o dest next => exact keep (Strands.ctlShare_strands raw) (.top frames rfl rfl rfl)
      | close handle dest next =>
        obtain ⟨_, _, _, hs⟩ := ReplaySteps.close_strands raw
        exact keep hs (.top frames rfl rfl rfl)
      | scopeExit ends rel next => exact keep (ReplaySteps.scopeExit_exact raw) (.top frames rfl rfl rfl)
      | atomicBegin o hd next =>
        obtain ⟨_, hs⟩ := Strands.ctlAtomicBegin_strands raw
        exact keep hs (same rfl rfl)
      | atomicEnd next =>
        obtain ⟨_, _, _, hs⟩ := ReplaySteps.atomicEnd_pend raw
        exact keep hs (.top frames rfl rfl rfl)
      | host fn args waits dest writes next =>
        cases hw : waits
        · exact keep (ReplaySteps.hostNow_strands hw raw) (.top frames rfl rfl rfl)
        · obtain ⟨X, hs, kept⟩ : ∃ X : Strand P,
              m₂.strands = setL (m.afterRow x.id store events).strands X ∧ ActsKept x X := by
            subst hw
            simp only [applyControl] at raw
            repeat' split at raw
            all_goals first
              | (cases raw; done)
              | contradiction
              | (cases raw
                 exact Strands.pick (by rw [Machine.emit_strands, Strands.setCounts_strands]) (.top frames rfl rfl rfl))
          exact keep hs kept
      | input dest next => exact keep (ReplaySteps.input_strands raw) (.top frames rfl rfl rfl)
      | endExecution fn args status =>
        have hs : m₂.strands = (m.afterRow x.id store events).strands := by
          simp only [applyControl] at raw
          split at raw
          · cases raw
          · cases raw
            simp only [Strands.setCounts_strands, Machine.emit_strands]
        exact from_same (hs.trans (Machine.afterRow_strands _ _ _ _))

/-- The host's production of an outcome keeps each strand's frames. -/
theorem host_frames (step : produceStep env m s = some m') : ∀ y ∈ m'.strands, FramesFrom c m m' y := by
  unfold produceStep at step
  split at step
  · cases step
  rename_i a found
  split at step <;> try contradiction
  rename_i k dest writes pt mode
  split at step <;> try contradiction
  dsimp only at step
  split at step <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok w =>
    change (Except.ok (w.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases step
    have strands : (w.markHost m.trace.size).strands = m.strands := by
      show w.strands = m.strands
      rw [writePairs_strands hpairs, Machine.emit_strands]
    refine from_set (X := { a with mode := .host k dest writes pt (some (env.inputs.hostOutcome a.origin k)) }) found
      ?_ ⟨rfl, fun g hg => ⟨g, hg, rfl⟩⟩
    show setL (w.markHost m.trace.size).strands _ = _
    rw [strands]

/-- A step keeps the activation of each frame, but for the one it starts. -/
theorem step_frames (noTail : ∀ {s st f callers store events entry args rel},
      ¬ RanRow c m s st f callers store events (.tail entry args rel))
    (noSite : ∀ {s st f callers store events ms cells next},
      ¬ RanRow c m s st f callers store events (.overlap ms cells next))
    {from_ : StepSource} (step : stepAt c env m from_ = some m') : ∀ y ∈ m'.strands, FramesFrom c m m' y := by
  cases from_ with
  | strand s => exact own_frames noTail noSite step
  | host s =>
    simp only [stepAt] at step
    split at step
    · exact host_frames step
    · cases step
  | terminate => exact from_same (HeldLive.terminateStrands step)

/-- Each frame of each strand is of an activation that executed a row in an
earlier machine, or does so next. -/
theorem frames_arrived
    : ∀ (prior : List (Machine P)) (m : Machine P),
      (∀ n later, (n :: later) <:+ prior → ∀ {s st f callers store events entry args rel},
        ¬ RanRow c n s st f callers store events (.tail entry args rel)) →
      (∀ n later, (n :: later) <:+ prior → ∀ {s st f callers store events ms cells next},
        ¬ RanRow c n s st f callers store events (.overlap ms cells next)) →
      Execution c env (m :: prior) → m.ended = none →
      ∀ y ∈ m.strands, ∀ g ∈ y.frames,
        ∃ n later h, (n :: later) <:+ (m :: prior) ∧ Ready n y.id h ∧ h.act = g.act
  | [], m, _, _, ex, live, y, hy, g, hg => by
    have start : m = Machine.start c := ex
    have nd := strandIds_nodup (newest_reached ex)
    have eq := hy
    rw [start] at eq
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at eq
    subst eq
    obtain rfl := List.mem_singleton.1 hg
    exact ⟨m, [], _, List.suffix_refl _, ReadyArrivalsProof.ready_of_mem nd hy live rfl rfl rfl rfl, rfl⟩
  | m0 :: before, m, noTail, noSite, ex, live, y, hy, g, hg => by
    obtain ⟨⟨from_, step⟩, ex0⟩ := execution_tail ex
    have ih := frames_arrived before m0
      (fun n later sub => noTail n later (sub.trans (List.suffix_cons _ _)))
      (fun n later sub => noSite n later (sub.trans (List.suffix_cons _ _))) ex0 (ReadyArrivalsProof.running_of_stepAt step)
    have old : ∀ x ∈ m0.strands, x.id = y.id → ∀ k ∈ x.frames, k.act = g.act →
        ∃ n later h, (n :: later) <:+ (m :: m0 :: before) ∧ Ready n y.id h ∧ h.act = g.act := by
      intro x hx id_ k hk act_
      obtain ⟨n, later, h, sub, ready, eq⟩ := ih x hx k hk
      exact ⟨n, later, h, sub.trans (List.suffix_cons _ _), id_ ▸ ready, eq.trans act_⟩
    rcases step_frames (noTail m0 before (List.suffix_refl _)) (noSite m0 before (List.suffix_refl _)) step y hy with
      ⟨x, hx, id_, kept⟩ | ⟨h, below, frames, done, owes, mode, _, rest⟩
    · obtain ⟨k, hk, act_⟩ := kept g hg
      exact old x hx id_.symm k hk act_
    · rw [frames] at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨m, _, g, List.suffix_refl _,
          ReadyArrivalsProof.ready_of_mem (strandIds_nodup (newest_reached ex)) hy live done owes mode frames, rfl⟩
      · obtain ⟨x, hx, id_, k, hk, act_⟩ := rest g hg
        exact old x hx id_ k hk act_

end Steps

section Source

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart}
  {received : entryStart.Formed}

theorem RanRow.realized {w : Witness R} {permits : HostPermits}
    {m : Machine SourcePt} (h : RunsAt w permits src env entryStart received m)
    {s : StrandId} {st : Strand SourcePt}
    {f : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt} (row : RanRow (R.started src entryStart received) m s st f callers store events ctl) :
    ∃ fn j, w.nodeOf f.point = some (fn, j) ∧
      stepRealizes (R.cells src) (w.ownVal m f) (R.bodies src) w.nodeOf (R.answers src) fn j m.store f.act
        (rowStoreBefore (R.started src entryStart received) m st f) st.frames (.ok store events ctl) = true := by
  obtain ⟨live, st', found', _, owes, mode, _, _⟩ := row.ready
  obtain rfl := Option.some.inj (found'.symm.trans row.found)
  obtain ⟨fn, j, node, real⟩ := realizes_at h.source.1
    (Realized.run_running.mpr <| show RunningFrame (R.started src entryStart received) env m s st' f from
      ⟨h.reaches, live, row.found, owes, mode, callers, row.frames⟩)
  have ran : execRow st'.reach (Code.rowAt (w.realized src env entryStart received).run.code f.point f.act) m.store [] =
      .ok store events ctl := row.ran
  rw [ran] at real
  exact ⟨fn, j, node, real⟩

theorem never_overlaps {w : Witness R} {permits : HostPermits}
    {m : Machine SourcePt} (h : RunsAt w permits src env entryStart received m)
    {s : StrandId} {st : Strand SourcePt}
    {f : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store} {events : List RowEvent}
    {ms : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt} :
    ¬ RanRow (R.started src entryStart received) m s st f callers store events (.overlap ms cells next) := fun row => by
  obtain ⟨_, _, _, real⟩ := row.realized h
  exact PlainPoints.overlap_unrealized real

/-- First arrivals depend on frame identity and the absence of launches
and tail transfers in the prefix. They need no restriction on reads. -/
private theorem first_began_of_frames {m made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (ownAt : ∀ n later, (n :: later) <:+ (m :: made :: earlier) →
      ∀ {i g}, Ready n i g → g.readAct = g.act)
    (plain : ∀ n later, (n :: later) <:+ (made :: earlier) →
      ∀ {i st g rest store events ms cells next},
        ¬ RanRow (R.started src entryStart received) n i st g rest store events (.overlap ms cells next))
    (ex : Execution (R.started src entryStart received) env (m :: made :: earlier)) {s : StrandId}
    {f : Frame SourcePt} (ready : Ready m s f)
    (noTail : ∀ n later, (n :: later) <:+ (made :: earlier) → ∀ {s st f callers store events entry args rel},
      ¬ RanRow (R.started src entryStart received) n s st f callers store events (.tail entry args rel))
    (first : R.lastPoint src (made :: earlier) s f = none) : Began (R.started src entryStart received) made m s f := by
  obtain ⟨⟨from_, step⟩, ex0⟩ := execution_tail ex
  have own := ownAt _ _ (List.suffix_refl _) ready
  obtain ⟨live, st, found, _, _, _, rest, frames⟩ := ready
  have id_ : st.id = s := ReplaySteps.foundId found
  rcases step_frames (noTail made earlier (List.suffix_refl _)) (plain _ _ (List.suffix_refl _)) step st
    (List.mem_of_find?_eq_some found) with ⟨x, hx, same, kept⟩ | ⟨g, below, frames', _, _, _, began, _⟩
  · obtain ⟨k, hk, act_⟩ := kept f (by rw [frames]; exact List.mem_cons_self)
    obtain ⟨n, later, g, sub, there, eq⟩ := frames_arrived earlier made
      (fun n later sub => noTail n later (sub.trans (List.suffix_cons _ _)))
      (fun n later sub => plain n later (sub.trans (List.suffix_cons _ _))) ex0
      (ReadyArrivalsProof.running_of_stepAt step) x hx k hk
    rw [← same, id_] at there
    refine absurd first (arrived_before ex sub there ?_)
    rw [own, ownAt _ _ (sub.trans (List.suffix_cons _ _)) there, eq, act_]
  · rw [frames] at frames'
    injection frames' with top _
    rw [top, ← id_]
    exact began

/-- An activation that executes its first row in a machine after the start was
started by the step to that machine, where no row before transferred. -/
theorem first_began {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m) {made : Machine SourcePt}     {earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (m :: made :: earlier)) {s : StrandId}
    {f : Frame SourcePt} (ready : Ready m s f)
    (noTail : ∀ n later, (n :: later) <:+ (made :: earlier) → ∀ {s st f callers store events entry args rel},
      ¬ RanRow (R.started src entryStart received) n s st f callers store events (.tail entry args rel))
    (first : R.lastPoint src (made :: earlier) s f = none) : Began (R.started src entryStart received) made m s f :=
  first_began_of_frames (fun _ _ sub => Others.read_ready (h.suffix ex sub))
    (fun _ _ sub => never_overlaps (h.earlier ex sub)) ex ready noTail first

theorem ready_act_of_unlaunched {w : Witness R} {permits : HostPermits}
    (h : SitePremises w permits src env entryStart received)
    (quiet : LaunchesNone (R.started src entryStart received) env)
    {m : Machine SourcePt} (reach : Reaches (R.started src entryStart received) env
      (Machine.start (R.started src entryStart received)) m)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) : f.readAct = f.act := by
  obtain ⟨_, st, found, _, _, _, rest, frames⟩ := ready
  exact plainPoints (c := R.started src entryStart received) (sourceJudged h.accepts)
    h.contexts.sites (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once reach
    (fun u _ => PlainPoints.launchFree_of_none quiet u) st (List.mem_of_find?_eq_some found) f
    (by rw [frames]; exact List.mem_cons_self)

theorem first_began_of_unlaunched {w : Witness R} {permits : HostPermits}
    (h : SitePremises w permits src env entryStart received)
    (quiet : LaunchesNone (R.started src entryStart received) env)
    {m made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (m :: made :: earlier)) {s : StrandId}
    {f : Frame SourcePt} (ready : Ready m s f)
    (noTail : ∀ n later, (n :: later) <:+ (made :: earlier) → ∀ {s st f callers store events entry args rel},
      ¬ RanRow (R.started src entryStart received) n s st f callers store events (.tail entry args rel))
    (first : R.lastPoint src (made :: earlier) s f = none) : Began (R.started src entryStart received) made m s f := by
  refine first_began_of_frames (fun n later sub => ready_act_of_unlaunched h quiet
    (newest_reached (execution_suffix _ n later ex sub))) ?_ ex ready noTail first
  intro n later sub i st g rest store events ms cells next row
  have reach := newest_reached (execution_suffix _ n later (execution_tail ex).2 sub)
  obtain ⟨live, st', found, _, owes, mode, _, _⟩ := row.ready
  obtain rfl := Option.some.inj (found.symm.trans row.found)
  exact quiet n i st' g ⟨reach, live, row.found, owes, mode, rest, row.frames⟩
    store events ms cells next row.ran

/-- The one frame that executes a row next at the start of the program. -/
theorem first_start {m : Machine SourcePt} (ex : Execution (R.started src entryStart received) env [m])
    {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) : m = Machine.start (R.started src entryStart received) ∧ s = [] ∧
      f = R.entryFrame src entryStart := by
  have start : m = Machine.start (R.started src entryStart received) := ex
  obtain ⟨_, st, found, _, _, _, rest, frames⟩ := ready
  have mem := List.mem_of_find?_eq_some found
  have id_ : st.id = s := ReplaySteps.foundId found
  rw [start] at mem
  simp only [Machine.start, Machine.startAt, List.mem_singleton] at mem
  subst mem
  injection frames with top _
  exact ⟨start, id_.symm, top.symm⟩

end Source

end DescribeProof

end Kernel
