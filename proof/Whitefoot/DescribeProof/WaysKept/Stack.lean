module

public import Whitefoot.ConcurrencyProof.StrandSteps
public import Whitefoot.DescribeProof.Others
public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.DescribeProof.ClauseReads.RootsLeft
public import Whitefoot.OwnProofs.HostLands

/-! # The activations below a waiting caller

A step changes the activations of a strand's stack at its top alone: a row's
control replaces the running activation, ends it or begins one above it, and a
step that executes no row leaves the stack (`step_acts`). So between two
machines of an execution where the strand came to no row of an activation, that
activation and those below it stay on the stack (`below_kept`). Each activation
of the strand that is in the store is on its stack or owed its end, so where an
activation has called one with a body, what was in the store of its strand's
activations is in it still when the call ends (`called_live`). -/

@[expose] public section


namespace Kernel
namespace WaysKept

open DescribeProof Others ReadyArrivalsProof

/-- The activations on a strand's stack, the running one first. -/
def stackActs {P : Type} (x : Strand P) : List ActId := x.frames.map (·.act)

section Step

variable {C P : Type} [Code C P] {c : C} {env : Env}

/-- What a step leaves of the stack of `x` in a record `y`: all but the top, and
all where it executes no row. -/
def StackKept (x y : Strand P) : Prop :=
  (stackActs x).tail <:+ stackActs y ∧ (¬ (x.pending = [] ∧ x.mode = .run) → stackActs y = stackActs x)

theorem StackKept.same {x y : Strand P} (h : stackActs y = stackActs x) : StackKept x y :=
  ⟨by rw [h]; exact List.tail_suffix _, fun _ => h⟩

/-- The waiting frames themselves survive, including their saved points. -/
def FramesKept (x y : Strand P) : Prop :=
  x.frames.tail <:+ y.frames ∧ (¬ (x.pending = [] ∧ x.mode = .run) → stackActs y = stackActs x)

theorem FramesKept.same {x y : Strand P} (h : y.frames = x.frames) : FramesKept x y :=
  ⟨by rw [h]; exact List.tail_suffix _, fun _ => congrArg (List.map Frame.act) h⟩

/-- A step's result `n` that ends the execution or sets a record of the
strand of `x` that keeps its stack. -/
def Sets (x : Strand P) (n : Machine P) : Prop :=
  n.ended.isSome = true ∨ ∃ (M : Machine P) (y : Strand P), n = M.setStrand y ∧ y.id = x.id ∧ FramesKept x y

private theorem goto_acts (y : Strand P) (p : P) : (y.goto p).id = y.id ∧ stackActs (y.goto p) = stackActs y := by
  unfold Strand.goto stackActs
  split
  · rename_i eq
    simp only [eq, List.map_cons, and_self]
  · exact ⟨rfl, rfl⟩

theorem Sets.goto {x y : Strand P} {M : Machine P} (p : P) (id : y.id = x.id)
    (frames : y.frames = x.frames) : Sets x (M.setStrand (y.goto p)) :=
  .inr ⟨M, y.goto p, rfl, (goto_acts y p).1.trans id, by
    refine ⟨?_, fun _ => (goto_acts y p).2.trans (congrArg (List.map Frame.act) frames)⟩
    rw [← frames]
    unfold Strand.goto
    split
    · rename_i eq
      rw [eq]
      exact List.suffix_cons _ _
    · exact List.tail_suffix _⟩

private theorem emitEnded (m : Machine P) (s : StrandId) (ks : List EvKind) : (m.emit s ks).ended = m.ended := by
  unfold Machine.emit
  split <;> rfl

private theorem pendingSets {m n : Machine P} {st : Strand P} {p : Pending} {e : List Effect}
    (h : pendingStep m st p = .next n e) :
    ∃ (M : Machine P) (y : Strand P), n = M.setStrand y ∧ y.id = st.id ∧ y.frames = st.frames := by
  cases p <;> simp only [pendingStep] at h <;> repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, _, rfl, rfl, rfl⟩)

/-- A control keeps the stack below the running activation. -/
private theorem controlSets {m n : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m st f callers ctl accs eff = .next n e) :
    n.ended.isSome = true ∨ ∃ (M : Machine P) (y : Strand P), n = M.setStrand y ∧ y.id = st.id ∧
      (callers <:+ y.frames ∨ y.frames = st.frames) := by
  cases ctl <;> simp only [applyControl] at h <;> repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact .inr ⟨_, _, rfl, rfl, .inl (List.suffix_refl _)⟩)
    | (cases h; exact .inr ⟨_, _, rfl, rfl, .inl (List.suffix_cons _ _)⟩)
    | (cases h; exact .inr ⟨_, _, rfl, rfl, .inl ((List.suffix_cons _ _).trans (List.suffix_cons _ _))⟩)
    | (cases h; exact .inr ⟨_, _, rfl, rfl, .inr rfl⟩)
    | (cases h
       refine .inr ⟨_, _, rfl, rfl, .inl ?_⟩
       exact (List.suffix_cons _ _).trans (List.suffix_append _ _))
    | (cases h
       refine .inl ?_
       first
         | (rw [emitEnded]; rfl)
         | (show (Machine.emit _ _ _).ended.isSome = true
            rw [emitEnded]; rfl))

private theorem atomicSets {m n : Machine P} {st : Strand P} {o : ObjId} {h : Atomic} {seen : List (Held × Nat)}
    {next : P} {e : List Effect} (hs : atomicStep m st o h seen next = .next n e) : Sets st n := by
  simp only [atomicStep] at hs
  repeat' split at hs
  all_goals first
    | (cases hs; done)
    | (cases hs; exact .inr ⟨_, _, rfl, rfl, .same rfl⟩)
    | (cases hs; exact Sets.goto _ rfl rfl)

private theorem strandSets {m n : Machine P} {s : StrandId} {x : Strand P} {e : List Effect}
    (look : m.strand? s = some x) (h : stepStrand c env m s = .next n e) : Sets x n := by
  obtain ⟨open_, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape h
  obtain rfl : x' = x := Option.some.inj (look'.symm.trans look)
  cases hp : x'.pending with
  | cons p rest =>
    rw [stepStrand_pending open_ look active room hp] at h
    obtain ⟨M, y, eq, id, acts⟩ := pendingSets h
    exact .inr ⟨M, y, eq, id, .same acts⟩
  | nil =>
    simp only [stepStrand, open_, look, active, room, hp, Bool.false_eq_true, ↓reduceIte] at h
    cases hm : x'.mode with
    | run =>
      simp only [hm] at h
      unfold rowStep at h
      split at h
      · cases h
      · rename_i f callers frames
        have frames : x'.frames = f :: callers := frames
        split at h
        · cases h
        · dsimp only at h
          rcases controlSets h with done | ⟨M, y, eq, id, kept⟩
          · exact .inl done
          · refine .inr ⟨M, y, eq, id, ?_, fun no => (no ⟨hp, hm⟩).elim⟩
            have tail : x'.frames.tail = callers := by
              rw [frames]
              rfl
            rcases kept with kept | same
            · rw [tail]
              exact kept
            · have same : y.frames = x'.frames := same
              rw [same]
              exact List.tail_suffix _
    | joining ids cells next =>
      simp only [hm] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact Sets.goto _ rfl rfl)
    | host k dest writes next produced =>
      simp only [hm] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact Sets.goto _ rfl rfl)
    | atomic o hd seen next =>
      simp only [hm] at h
      rcases atomicSets h with done | ⟨M, y, eq, id, kept⟩
      · exact .inl done
      · exact .inr ⟨M, y, eq, id, kept.1, fun _ => kept.2 fun run => by
          have run : Mode.atomic o hd seen next = .run := run.2
          cases run⟩

/-- A step that ends nothing keeps the stack of each strand: all of it where the
strand executes no row in it, and all but its top where it does. -/
theorem step_frames {u v : Machine P} {src : StepSource} {s : StrandId} {x : Strand P}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v) (live : v.ended = none)
    (get : u.strand? s = some x) : ∃ y, v.strand? s = some y ∧ FramesKept x y := by
  cases src with
  | terminate =>
    have ended := terminate_ended step
    rw [live] at ended
    cases ended
  | strand t =>
    by_cases same : s = t
    · subst same
      obtain ⟨n, e, raw⟩ := stepBy_next (show stepBy c env u s = some v from step)
      obtain rfl : v = commit n e := by
        have step : stepBy c env u s = some v := step
        unfold stepBy at step
        simp only [raw] at step
        split at step
        · exact (Option.some.inj step).symm
        · cases step
      rcases strandSets get raw with done | ⟨M, y, rfl, id, kept⟩
      · have live : n.ended = none := live
        rw [live] at done
        cases done
      · obtain ⟨t', found, _⟩ := StrandSteps.stepCount reach (src := .strand s) step get (fun ne => (ne rfl).elim)
        have mem : t' ∈ Strands.setL M.strands y := (Strands.strandAt_some (xs := Strands.setL M.strands y) found).1
        have tid : t'.id = s := (Strands.strandAt_some (xs := Strands.setL M.strands y) found).2
        have yid : y.id = s := id.trans (strand?_id get)
        refine ⟨t', found, ?_⟩
        obtain ⟨z, _, eq⟩ := List.mem_map.mp mem
        split at eq
        · rw [← eq]
          exact kept
        · rename_i other
          rw [← eq] at tid
          exact absurd (by simpa using tid.trans yid.symm) other
    · exact ⟨x, StrandSteps.otherKeeps reach step get same, .same rfl⟩
  | host t =>
    by_cases same : s = t
    · subst same
      obtain ⟨st, k, dest, writes, next, n, _, found, _, _, made, rfl⟩ := Strands.stepAt_host step
      obtain rfl := Option.some.inj (found.symm.trans get)
      have kept : n.strand? s = some st := by
        unfold Machine.strand?
        rw [Strands.produce_strands made]
        exact get
      have sid : st.id = s := strand?_id get
      exact ⟨_, FrameStep.strand?_setStrand_self n sid kept, .same rfl⟩
    · exact ⟨x, StrandSteps.otherKeeps reach step get same, .same rfl⟩

theorem step_acts {u v : Machine P} {src : StepSource} {s : StrandId} {x : Strand P}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v) (live : v.ended = none)
    (get : u.strand? s = some x) : ∃ y, v.strand? s = some y ∧ StackKept x y := by
  obtain ⟨y, found, kept⟩ := step_frames reach step live get
  refine ⟨y, found, ?_, kept.2⟩
  simpa only [stackActs, List.map_tail] using kept.1.map Frame.act

/-- From the machine `x` to a later one that runs, before which strand `s` came
to no row of `act`, the activations from `act` down stay on its stack. -/
theorem below_kept {x : Machine P} {later : List (Machine P)} {s : StrandId} {act : ActId} {below : List ActId}
    (first : ∃ X, x.strand? s = some X ∧ (act :: below) <:+ stackActs X) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution c env (y :: before) → y.ended = none →
      (x :: later) <:+ (y :: before) →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ∀ h, h.act = act → ¬ Ready n s h) →
      (∀ n rest, (n :: rest) <:+ before → ∀ X, n.strand? s = some X → X.frames ≠ [] → X.completed = false) →
      ∃ Y, y.strand? s = some Y ∧ (act :: below) <:+ stackActs Y := by
  intro before
  induction before with
  | nil =>
    intro y _ _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact first
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex live sub none_ active
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact first
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have running := running_of_stepAt step
    obtain ⟨Y0, found, on⟩ := ih y0 earlier running shorter
      (fun n rest sub' => none_ n rest (sub'.trans (List.suffix_cons _ _)))
      (fun n rest sub' => active n rest (sub'.trans (List.suffix_cons _ _)))
    obtain ⟨Y, found', kept⟩ := step_acts (newest_reached earlier) step live found
    refine ⟨Y, found', ?_⟩
    by_cases row : Y0.pending = [] ∧ Y0.mode = .run
    · cases frames : Y0.frames with
      | nil =>
        unfold stackActs at on
        rw [frames] at on
        exact absurd (List.suffix_nil.mp on) (List.cons_ne_nil _ _)
      | cons h rest =>
        have whole : stackActs Y0 = h.act :: rest.map (·.act) := by
          unfold stackActs
          rw [frames]
          rfl
        rw [whole] at on
        rcases List.suffix_cons_iff.mp on with top | under
        · injection top with own _
          have far : later.length ≤ before.length := by
            have := shorter.length_le
            simp only [List.length_cons] at this
            omega
          exact absurd ⟨running, Y0, found,
            active y0 before (List.suffix_refl _) Y0 found (by rw [frames]; exact List.cons_ne_nil _ _),
            row.1, row.2, rest, frames⟩ (none_ y0 before (List.suffix_refl _) far h own.symm)
        · refine under.trans ?_
          have tail := kept.1
          rw [whole] at tail
          exact tail
    · rw [kept.2 row]
      exact on

end Step

section Source

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

/-- Both a body call and a waiting host call keep the caller on the stack. -/
def Suspends : Control SourcePt → Prop
  | .call .. | .host _ _ true .. => True
  | _ => False

/-- An activation of the caller's strand that the store had when the caller
suspended is in the store of a later machine that runs, before
which the caller executed no row again. -/
theorem called_live (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (sub : prior <:+ ms) {s : StrandId}
    {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events c) (suspended : Suspends c)
    {n : Machine SourcePt} {later : List (Machine SourcePt)} (before : (n :: later) <:+ prior)
    (after : earlier.length < later.length) (live : n.ended = none) {a : ActId} (mine : a.1 = act.1)
    (there : a ∈ made.store.acts) : a ∈ n.store.acts := by
  have good : ∀ n, Reaches (R.started src start received) env (Machine.start (R.started src start received)) n →
      (w.realized src env start received).run.Reached n ∧ (w.realized src env start received).run.AgreedRun n := fun n reach => (h.runsAt free reach).owned
  have within := before.trans sub
  have exn := execution_suffix ms n later ex within
  have inside : (made :: earlier) <:+ (n :: later) := by
    refine List.suffix_of_suffix_length_le row.before before ?_
    simp only [List.length_cons]
    omega
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  obtain ⟨reached, run⟩ := good made reach
  have plain : ∀ (x : Machine SourcePt) (rest : List (Machine SourcePt)), (x :: rest) <:+ ms → ∀ f, Ready x s f →
      f.readAct = f.act := fun x rest sub' f ready =>
    read_ready (h.runsAt free (newest_reached (execution_suffix ms x rest ex sub'))).toLandsAt ready
  have own : g.act = act := (plain made earlier (row.before.trans sub) g row.ready).symm.trans row.own
  obtain ⟨going, st, found, done, pending, mode, callers, frames⟩ := id row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  have mem : strand ∈ made.strands := List.mem_of_find?_eq_some found
  have sid : strand.id = s := ExitOthers.strand_id found
  have top : g ∈ strand.frames := by
    rw [frames]
    exact List.mem_cons_self
  have on : act.1 = s := by
    rw [← own]
    exact (ExitHistory.frame_ids reached going mem g top).trans sid
  by_cases outer : CallerAct (w.realized src env start received).run a
  · -- The activation of the entry's caller is in every store.
    exact (FrameReach.lends_reaches (newest_reached exn) outer).2.1
  -- The activation is on the caller's stack when it calls.
  have listed : a ∈ act :: callers.map (·.act) := by
    have count := (CountSteps.counted (Realized.run_rowsKeepHandles h.memberFree (h.ownership.handles free))
      (Realized.run_hostValues h.memberFree (h.ownership.quiet free)) (Realized.run_exits h.memberFree (h.ownership.walks free))
      (Realized.run_starts h.memberFree (h.ownership.starts free)) reached run).resolve_right fun ended => by
        rw [going] at ended
        cases ended.1
    obtain ⟨y, hy, id, covers⟩ := ((count.cover a there).resolve_left outer).resolve_left (fun aside => aside.2 rfl)
    have same : y = strand := by
      have look := OtherRoots.strand_of reached hy
      change a.1 = y.id at id
      rw [← id, mine, on] at look
      exact Option.some.inj (look.symm.trans found)
    subst same
    rcases covers with ⟨f, hf, rfl⟩ | owed | ⟨finished, _⟩
    · rw [← own, ← List.map_cons (f := fun x : Frame SourcePt => x.act), ← frames]
      exact List.mem_map.2 ⟨f, hf, rfl⟩
    · rw [pending] at owed
      cases owed
    · rw [done] at finished
      cases finished
  -- A body adds a frame. A host wait keeps the stack at the same depth.
  obtain ⟨n1, sub1, from_, step⟩ := next_machine (n :: later) made earlier exn inside
    (by simp only [List.length_cons]; omega)
  have running : n1.ended = none := RootsLive.runs_before exn live sub1
  have first : ∃ X, n1.strand? s = some X ∧ (act :: callers.map (·.act)) <:+ stackActs X := by
    by_cases mine : from_ = .strand s
    · subst mine
      have from_ := RootsLive.step_from (R := w.realized src env start received)
        (h.runsAt free (newest_reached (execution_suffix (n :: later) n1 (made :: earlier) exn sub1))).landed reach found step
      obtain ⟨n', e, control, eq⟩ := rowStep_of_stepFrom from_ pending mode frames row.row
      have set_ : ∀ {X : Strand SourcePt},
          n'.strands = Strands.setL (made.afterRow s store events).strands X → X.id = s → n1.strand? s = some X := by
        intro X strands id
        refine SharesKept.own_strand from_ ?_ id
        rw [eq]
        show n'.strands = _
        rw [strands, Machine.afterRow_strands]
      cases c <;> try (solve | cases suspended)
      case call =>
        refine ⟨_, set_ (Strands.call_strands control) sid, ?_⟩
        unfold stackActs
        rw [← own]
        exact List.suffix_cons _ _
      case host fn args waits dest writes next =>
        cases waits with
        | false => cases suspended
        | true =>
          simp only [applyControl, ↓reduceIte] at control
          split at control
          · cases control
          · cases control
            refine ⟨{ strand with
              steps := strand.steps + 1
              frames := { g with point := next } :: callers
              mode := .host ((made.afterRow s store events).counts g.origin).hostCalls dest writes next none },
              set_ ?_ sid, ?_⟩
            · (rw [Strands.setStrand_strands, Machine.emit_strands, Strands.setCounts_strands]) <;> rfl
            · unfold stackActs
              rw [← own]
              exact List.suffix_refl _
    · obtain ⟨Y, found', kept⟩ := step_acts reach step running found
      by_cases stays : n1.strand? s = some strand
      · refine ⟨strand, stays, ?_⟩
        unfold stackActs
        rw [frames, ← own]
        exact List.suffix_refl _
      · have away : ¬ strand.atHost := ready_away row.ready found
        exact absurd ((record_kept reached found mine (not_supplied (R := (w.realized src env start received).run) found away step) step
          running).trans found) stays
  obtain ⟨Y, found', kept⟩ := below_kept first later n exn live sub1
    (fun x rest sub' size f own' ready => row.last x rest ((sub'.trans (List.suffix_cons _ _)).trans before)
      (by simp only [List.length_cons] at size; omega) f
      ((plain x rest ((sub'.trans (List.suffix_cons _ _)).trans within) f ready).trans own') ready)
    (fun x rest sub' X look busy => by
      have reach := newest_reached (execution_suffix ms x rest ex ((sub'.trans (List.suffix_cons _ _)).trans within))
      have shape := (reached_strands (good x reach).1.1 (good x reach).1.2.2.1).2.2 X (List.mem_of_find?_eq_some look)
      cases ended : X.completed with
      | false => rfl
      | true => exact absurd (shape.done ended) busy)
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (kept.subset listed)
  exact HostLands.frames_live (good n (newest_reached exn)).1 (List.mem_of_find?_eq_some found') f hf

end Source

end WaysKept
end Kernel
