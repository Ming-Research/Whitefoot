module

public import Whitefoot.DescribeProof.EntryRecords
public import Whitefoot.CallProof.Standing
public import Whitefoot.DescribeProof.CallPath
public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.DescribeProof.Returns.EntryCopies
public import Whitefoot.OwnProofs.StartBegun
public import Whitefoot.OwnProofs.StartStep

/-!
# How an activation of an execution began (part L8)

What a function was given is what its activation began with, and an arrival's
entry is the store in which its activation arrived first. `began` finds, for a
frame of the newest machine, the machine in which its activation began: the
program's start, the machine after a call, or the machine after a row that
started the strand, or after a replacement finishes cleanup. The
strand has more frames than wait under the frame at every machine up to the
newest (`ReachesAbove`), which is what chapter 7's statements about an
activation take. `entry_begins` gives that the entry store is that machine's.
-/

@[expose] public section


namespace Kernel

namespace ClauseReads

open DescribeProof ReadyArrivalsProof

/-- A strand that runs rows and owes nothing executes its running frame's row
next. -/
theorem ready_of_running {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P} {s : StrandId}
    {st : Strand P} {f : Frame P}
    (run : RunningFrame c env m s st f) : Ready m s f := by
  obtain ⟨reach, live, found, pending, mode, rest, frames⟩ := run
  refine ⟨live, st, found, ?_, pending, mode, rest, frames⟩
  cases done : st.completed with
  | false => rfl
  | true =>
    have none_ := (FrameReach.struct_reaches reach).done st (List.mem_of_find?_eq_some found) done
    unfold FrameReach.owned FrameReach.keys at none_
    rw [frames] at none_
    simp at none_

section Origin

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The activation `a` of strand `s` executes its first row next at `n₁`, a
machine of the execution `ms`. A replacement may already have a frame in
earlier machines while its strand clears the outgoing activation. -/
structure Begins (ms : List (Machine P)) (s : StrandId) (a : ActId) (n₁ : Machine P) (earlier : List (Machine P)) :
    Prop where
  sub : (n₁ :: earlier) <:+ ms
  ready : ∃ g : Frame P, Ready n₁ s g ∧ g.act = a
  first : ∀ made older, (made :: older) <:+ earlier → ∀ g, Ready made s g → g.act ≠ a

/-- How the activation `a` of strand `s` began, which is in the strand's stack
at `n`, the newest machine of the execution `ms`, with `d` frames below it. -/
inductive Began (R : Realized C P Ty) (ms : List (Machine P)) (n : Machine P) (s : StrandId) (a : ActId) (d : Nat) :
    Prop
  | first (begins : Begins ms s a (Machine.start R.code) []) (strand : s = [])
      (act : a = (Code.entryStart (P := P) R.code).act) (depth : d = 0)
      (path : ReachesAbove R.code R.env s d (Machine.start R.code) n)
  | called {made n₁ : Machine P} {earlier : List (Machine P)} {st₀ : Strand P} {g₀ : Frame P} {callers : List (Frame P)}
      {store : Store} {evs : List RowEvent} {entry resume : P} {args : List (String × Held)} {dests : List Place}
      (begins : Begins ms s a n₁ (made :: earlier)) (from_ : R.run.StepFrom made s st₀ n₁) (pending : st₀.pending = [])
      (mode : st₀.mode = .run) (stack : st₀.frames = g₀ :: callers)
      (row : R.result made st₀ g₀ = .ok store evs (.call entry args dests resume))
      (act : a = (g₀.origin, (made.counts g₀.origin).acts)) (depth : d = st₀.frames.length)
      (path : ReachesAbove R.code R.env s d n₁ n)
  | replaced {n₁ : Machine P} {earlier : List (Machine P)} {y : Strand P} {g : Frame P}
      {below : List (Frame P)} (sub : (n₁ :: earlier) <:+ ms)
      (cleared : Clearing R.code R.env g n₁ earlier y) (ready : Ready n₁ y.id g)
      (frames : y.frames = g :: below) (strand : s = y.id) (act : a = g.act) (depth : d = below.length)
      (path : ReachesAbove R.code R.env s d n₁ n)
  | started {n₁ : Machine P} {earlier : List (Machine P)} (begins : Begins ms s a n₁ earlier)
      (owned : ∀ x v, n₁.store.root? (.binding a x) = some v → ∃ w, v = .owned w)

omit [Code C P] [DecidableEq Ty] in
theorem Begins.extend {ms : List (Machine P)} {s : StrandId} {a : ActId} {n₁ n : Machine P}
    {earlier : List (Machine P)} (h : Begins ms s a n₁ earlier) : Begins (n :: ms) s a n₁ earlier :=
  ⟨h.sub.trans (List.suffix_cons _ _), h.ready, h.first⟩

variable {R : Realized C P Ty}

/-- A step after which the frame has as many frames below it keeps how it
began. -/
theorem Began.extend {ms : List (Machine P)} {m n : Machine P} {s : StrandId} {a : ActId} {d : Nat} {src : StepSource}
    (h : Began R ms m s a d) (step : stepAt R.code R.env m src = some n)
    (deep : ∀ st, n.strand? s = some st → d < st.frames.length) : Began R (n :: ms) n s a d := by
  cases h with
  | first begins strand act depth path => exact .first begins.extend strand act depth (above_append path step deep)
  | called begins from_ pending mode stack row act depth path =>
    exact .called begins.extend from_ pending mode stack row act depth (above_append path step deep)
  | replaced sub cleared ready frames strand act depth path =>
    exact .replaced (sub.trans (List.suffix_cons _ _)) cleared ready frames strand act depth
      (above_append path step deep)
  | started begins owned => exact .started begins.extend owned

/-- The activation of a frame that executes a row next is allocated. -/
theorem ready_there {c : C} {env : Env} {m : Machine P} (reach : Reaches c env (Machine.start c) m) {s : StrandId}
    {f : Frame P} (ready : Ready m s f) : (∃ x, m.strand? s = some x) ∧ FrameStep.Allocated m f.act := by
  obtain ⟨_, st, found, _, _, _, rest, frames⟩ := ready
  have w := FrameReach.struct_reaches reach
  refine ⟨⟨st, found⟩, w.inv.acts _ (w.alive st (List.mem_of_find?_eq_some found) _ ?_)⟩
  unfold FrameReach.owned FrameReach.keys
  rw [frames]
  exact List.mem_append_left _ List.mem_cons_self

/-- Freshness is needed at installation. Earlier ready frames already
had an allocation and a strand there. -/
theorem first_of_fresh {c : C} {env : Env} {m : Machine P} {prior : List (Machine P)}
    {s : StrandId} {a : ActId} (ex : Execution c env (m :: prior))
    (fresh : m.strand? s = none ∨ ¬ FrameStep.Allocated m a) :
    ∀ n earlier, (n :: earlier) <:+ (m :: prior) → ∀ g, Ready n s g → g.act ≠ a := by
  intro n earlier sub g ready same
  have there := ready_there (newest_reached (execution_suffix _ n earlier ex sub)) ready
  rw [same] at there
  obtain ⟨⟨x, found⟩, allocated⟩ := there_from prior m ex sub there
  rcases fresh with absent | new
  · rw [found] at absent
    cases absent
  · exact new allocated

/-- Every machine between installation and the first ready frame still
has work pending on this strand. Other strands may step in between. -/
theorem clearing_first {c : C} {env : Env} {g : Frame P} {m : Machine P} {prior : List (Machine P)}
    {y : Strand P} (path : Clearing c env g m prior y) (ex : Execution c env (m :: prior)) :
    ∀ n earlier, (n :: earlier) <:+ prior → ∀ f, Ready n y.id f → f.act ≠ g.act := by
  induction path with
  | installed _ _ _ row =>
    exact first_of_fresh (execution_tail ex).2 (.inr (EntryRecords.transfer_fresh row))
  | @more m n prior x y src path due _ _ same _ ih =>
    have earlier := (execution_tail ex).2
    rw [same]
    intro u l sub f ready
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      have here := strand?_of_nodup (strandIds_nodup (newest_reached earlier)) (EntryRecords.clearing_top path).1
      obtain ⟨_, z, found, _, empty, _⟩ := ready
      obtain rfl := Option.some.inj (here.symm.trans found)
      exact (due empty).elim
    · exact ih earlier u l shorter f ready

theorem begins_after_clearing {c : C} {env : Env} {g : Frame P} {m : Machine P}
    {ms prior : List (Machine P)} {y : Strand P} (path : Clearing c env g m prior y)
    (ex : Execution c env (m :: prior)) (sub : (m :: prior) <:+ ms) (ready : Ready m y.id g) :
    Begins ms y.id g.act m prior :=
  ⟨sub, ⟨g, ready, rfl⟩, clearing_first path ex⟩

/-- The strand a row starts has one frame, whose activation the machine after
the row begins with owned values. -/
private theorem started_strand {m n : Machine P} {t s : StrandId} {st x : Strand P} (h : R.run.StepFrom m t st n)
    (live : n.ended = none) (absent : m.strand? s = none) (found : n.strand? s = some x)
    (starts : CallWrites.Starts R.run m st) :
    ∃ g : Frame P, x.frames = [g] ∧ RunningFrame R.code R.env n s x g ∧
      ∀ y v, n.store.root? (.binding g.act y) = some v → ∃ w, v = .owned w := by
  obtain ⟨pending, mode, f, cs, store, evs, entry, args, dest, next, walk, stack, res⟩ := starts
  have run := SharesKept.running_of h pending mode stack
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of h.1 run res
  let d : RowDone C P Ty := SharesKept.contextOf h.1 h.2.2.2.2.2.1 run stack res at'
  obtain ⟨S, X, mc, e, eq, strands, ⟨sid, spend, smode, sframes⟩, ⟨xid, _, _⟩, stored, _⟩ :=
    RowControl.start_machine (d := d) h stack rfl
  obtain ⟨_, _, given⟩ := RowControl.start_args (d := d) rfl
  have owned := given.owned
  have found' : Strands.strandAt (Strands.setL (m.strands ++ [S]) X) s = some x := by
    have all : n.strands = Strands.setL (m.strands ++ [S]) X := by
      rw [eq]
      show (mc.setStrand X).strands = _
      rw [Strands.setStrand_strands, strands]
      rfl
    rw [← all]
    exact found
  have absent' : Strands.strandAt m.strands s = none := absent
  have mine : t ≠ s := by
    intro same
    rw [← same, h.2.2.1] at absent
    cases absent
  rw [Strands.strandAt_setL, HoldingChanges.strandAt_append_right absent'] at found'
  obtain ⟨z, hz, now⟩ := Option.map_eq_some_iff.mp found'
  obtain ⟨mem, id⟩ := Strands.strandAt_some hz
  obtain rfl := List.mem_singleton.mp mem
  have other : (z.id == X.id) = false := by
    refine beq_false_of_ne fun same => mine ?_
    rw [← id, same, xid]
    exact (ExitOthers.strand_id h.2.2.1).symm
  rw [other] at now
  have same : z = x := now
  subst same
  refine ⟨_, sframes, ⟨Realized.run_at.mp h.next_reached.2.2.1, live, found, spend, smode, [], sframes⟩, fun y v held => ?_⟩
  have stored : n.store = bindArgs store (RowControl.child d, 0) args := by
    rw [eq]
    exact stored
  rw [stored] at held
  rcases bindArgs_roots _ _ _ _ (ov_root?_mem held) with old | ⟨z, u, mem, eq⟩
  · have none_ : store.root? (.binding (RowControl.child d, 0) y) = none :=
      StatementBindings.fresh_root h.1 res (fun inside =>
        Nat.lt_irrefl _ (h.1.2.2.1.placed.2.2.child _ _ inside)) y
    unfold Store.root? at none_
    have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp none_) _ old
    simp at no
  · obtain ⟨_, rfl⟩ := Prod.mk.inj eq
    exact owned _ mem

omit [DecidableEq Ty] in
private theorem direct_unallocated {c : C} {m n : Machine P} {s : StrandId} {g : Frame P}
    (row : DescribeProof.Began c m n s g) : ¬ FrameStep.Allocated m g.act := by
  cases row
  · exact BegunFrames.call_unnumbered _
  · exact BegunFrames.start_unnumbered _

/-- A frame either has an actual first ready machine or is still waiting
for cleanup after its installation. -/
theorem began : ∀ (before : List (Machine P)) (n : Machine P), Execution R.code R.env (n :: before) →
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
    (∀ k l, (k :: l) <:+ before → ∀ {s st f callers store events ms cells next},
      ¬ RanRow R.code k s st f callers store events (.overlap ms cells next)) →
    (∀ k l, (k :: l) <:+ (n :: before) → R.Reached k ∧ R.AgreedRun k) → n.ended = none →
=======
    (∀ k l, (k :: l) <:+ before → CallWrites.Direct R.code R.env k) →
    (∀ k l, (k :: l) <:+ (n :: before) → R.run.Reached k ∧ R.run.AgreedRun k) → n.ended = none →
>>>>>>> de7dcff8b2
    ∀ {s : StrandId} {x : Strand P}, n.strand? s = some x → ∀ {pre : List (Frame P)} {k : Frame P}
      {below : List (Frame P)}, x.frames = pre ++ k :: below →
      Began R (n :: before) n s k.act below.length ∨
        (pre = [] ∧ x.pending ≠ [] ∧ x.mode = .run ∧ x.completed = false ∧ Clearing R.code R.env k n before x) := by
  intro before
  induction before with
  | nil =>
    intro n ex _ all live s x found pre k below shape
    have start : n = Machine.start R.code := ex
    subst start
    have mem : x ∈ [({ id := [], frames := [StartState.frame R.code] } : Strand P)] := List.mem_of_find?_eq_some found
    have sid : x.id = s := ExitOthers.strand_id found
    obtain rfl := List.mem_singleton.mp mem
    have shape : [StartState.frame R.code] = pre ++ k :: below := shape
    cases pre with
    | cons z pre =>
      obtain ⟨_, tail⟩ := List.cons.inj shape
      simp at tail
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      left
      refine .first ⟨List.suffix_refl _, ⟨StartState.frame R.code, ?_, rfl⟩, fun _ _ sub => absurd (List.suffix_nil.mp sub) (List.cons_ne_nil _ _)⟩ sid.symm rfl
        rfl (.refl _)
      rw [← sid]
      have here := (all _ _ (List.suffix_refl _)).1.2.2.1
      exact ready_of_running (Realized.run_running.mp (StartState.running (R := R.run) here))
  | cons m before ih =>
    intro n ex noSite all live s x found pre k below shape
    obtain ⟨⟨src, step⟩, older⟩ := execution_tail ex
    obtain ⟨reach, run⟩ := all m before (List.suffix_cons _ _)
    have next := (all n (m :: before) (List.suffix_refl _)).1
    have sub : ∀ k l, (k :: l) <:+ (m :: before) → R.run.Reached k ∧ R.run.AgreedRun k :=
      fun k l sub => all k l (sub.trans (List.suffix_cons _ _))
    have mem := List.mem_of_find?_eq_some found
    have change := step_frames (noSite m before (List.suffix_refl _)) step x mem
    have still : ∀ {y : Strand P} {pre' : List (Frame P)} {k' : Frame P}, m.strand? s = some y →
        y.frames = pre' ++ k' :: below → k'.act = k.act →
        Began R (n :: m :: before) n s k.act below.length ∨
          (pre = [] ∧ x.pending ≠ [] ∧ x.mode = .run ∧ x.completed = false ∧ Clearing R.code R.env k n (m :: before) x) := by
      intro y pre' k' there shape' same
      rcases ih m older (fun u l sub' => noSite u l (sub'.trans (List.suffix_cons _ _))) sub
          (running_of_stepAt step) there shape' with prior | ⟨rfl, due, mode, active, clearing⟩
      · left
        rw [← same]
        refine prior.extend step fun st found' => ?_
        obtain rfl := Option.some.inj (found.symm.trans found')
        rw [shape, List.length_append, List.length_cons]
        omega
      have old : FrameStep.Allocated m k.act := CallProof.frame_allocated reach.2.2.1
        (List.mem_of_find?_eq_some there) (CallProof.mem_framed.mpr ⟨k', by rw [shape']; simp, same⟩)
      rcases change with ⟨z, hz, ⟨id_, _⟩, frozen⟩ | ⟨g, rest, top, _, _, installed, lower⟩
      · have atZ := strand?_of_nodup (strandIds_nodup reach.2.2.1) hz
        rw [← id_, ExitOthers.strand_id found] at atZ
        obtain rfl : y = z := Option.some.inj (there.symm.trans atZ)
        obtain ⟨frames, running, done⟩ := frozen due mode
        have top : x.frames = k' :: below := frames.trans shape'
        have len := congrArg List.length (shape.symm.trans top)
        simp only [List.length_append, List.length_cons] at len
        obtain rfl : pre = [] := List.length_eq_zero_iff.mp (by omega)
        have eq : k = k' := (List.cons.inj (show k :: below = k' :: below from shape.symm.trans top)).1
        subst k'
        have active' := (done (by rw [shape']; simp)).trans active
        have path : Clearing R.code R.env k n (m :: before) x := .more clearing due step mem id_ frames
        by_cases empty : x.pending = []
        · exact .inl (.replaced (List.suffix_refl _) path
            (ready_of_mem (strandIds_nodup next.2.2.1) mem live active' empty running top)
            top (ExitOthers.strand_id found).symm rfl rfl (.refl _))
        exact .inr ⟨rfl, empty, running, active', path⟩
      · cases pre with
        | nil =>
          have eg : g = k := (List.cons.inj (show g :: rest = k :: below from top.symm.trans shape)).1
          subst g
          exfalso
          rcases installed with ⟨_, direct⟩ | transferred
          · exact direct_unallocated direct old
          · exact EntryRecords.transfer_fresh transferred old
        | cons h ps =>
          have tail := (List.cons.inj (show g :: rest = h :: (ps ++ k :: below) from top.symm.trans shape)).2
          obtain ⟨z, hz, id_, empty, _⟩ := lower k (by rw [tail]; simp)
          have atZ := strand?_of_nodup (strandIds_nodup reach.2.2.1) hz
          rw [id_, ExitOthers.strand_id found] at atZ
          obtain rfl : y = z := Option.some.inj (there.symm.trans atZ)
          exact (due empty).elim
    cases src with
    | host t =>
      obtain ⟨z, _, _, _, _, _, here, _, _, _, _, strands⟩ := HostCalls.produced_strands step
      have now : Strands.strandAt n.strands s = some x := found
      rw [strands, Strands.strandAt_setL] at now
      obtain ⟨y, there, eq⟩ := Option.map_eq_some_iff.mp now
      split at eq
      · rename_i same
        subst eq
        have id : t = s := by
          rw [← ExitOthers.strand_id here, ← ExitOthers.strand_id there]
          exact (beq_iff_eq.mp same).symm
        rw [id] at here
        exact still here shape rfl
      · subst eq
        exact still there shape rfl
    | terminate =>
      have e := terminate_ended step
      rw [live] at e
      cases e
    | strand t =>
      have byStep : stepBy R.code R.env m t = some n := step
      obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit byStep
      obtain ⟨_, ⟨st, here, _⟩, _⟩ := stepStrand_next_shape taken
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
      have from_ : R.StepFrom m t st n := ⟨reach, run.agree, here, byStep, run.share, run, next.edge reach.2.2.1 byStep⟩
      obtain ⟨⟨X, now, move⟩, starts⟩ := CallWrites.step_strands from_
=======
      have from_ : R.run.StepFrom m t st n :=
        ⟨reach, run.agree, here, byStep, run.share, run, next.edge reach.2.2.1 step, step⟩
      obtain ⟨⟨X, now, move⟩, starts⟩ := CallWrites.step_strands from_ ((direct m before (List.suffix_refl _)).onRun R)
>>>>>>> de7dcff8b2
      by_cases same : s = t
      · subst s
        have eqX : x = X := Option.some.inj (found.symm.trans now)
        subst x
        cases move with
        | same frames _ => exact still here (frames.symm.trans shape) rfl
        | @top f g cs was top act _ _ =>
          rw [top] at shape
          cases pre with
          | nil =>
            have pair : g = k ∧ cs = below := List.cons.inj shape
            obtain ⟨eg, ec⟩ := pair
            subst k below
            rcases act with same | ⟨_, _, _, _, _, run, row, fresh, _⟩
            · exact still (pre' := []) here was same.symm
            have unallocated : ¬ FrameStep.Allocated m g.act := by
              rw [fresh]
              exact BegunFrames.call_unnumbered _
            rcases change with ⟨z, hz, ⟨_, kept⟩, _⟩ | ⟨h, rest, frames, done, mode, installed, _⟩
            · exact (unallocated (CallProof.frame_allocated reach.2.2.1 hz
                (CallProof.mem_framed.mpr (kept g (by rw [top]; simp))))).elim
            have eh : h = g := (List.cons.inj (frames.symm.trans top)).1
            subst h
            rcases installed with ⟨empty, _⟩ | replaced
            · obtain ⟨u, e, ctl, eq⟩ := from_.control run.2.2.2.1 run.2.2.2.2.1 was row
              have strands := Strands.tail_strands ctl
              rw [Machine.afterRow_strands] at strands
              have seen : Strands.strandAt n.strands t = some X := now
              rw [eq] at seen
              change Strands.strandAt u.strands t = some X at seen
              rw [strands, Strands.strandAt_setL] at seen
              have there : Strands.strandAt m.strands t = some st := here
              simp only [there, Option.map_some, beq_self_eq_true, ↓reduceIte] at seen
              rw [← Option.some.inj seen] at empty
              simp at empty
            exact .inr ⟨rfl, replaced.pending, mode, done, .installed step mem frames replaced⟩
          | cons z pre =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj shape
            exact still (pre' := _ :: pre) here was rfl
        | push pending mode was res pushed _ act _ _ =>
          rw [pushed] at shape
          cases pre with
          | nil =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj shape
            obtain ⟨_, y, g₁, running, began⟩ := CallWrites.call_entered from_ pending mode was res
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
            obtain rfl : X = y := Option.some.inj (found.symm.trans running.2.2.1)
            obtain ⟨rest, frames⟩ := running.2.2.2.2.2
            obtain ⟨rfl, _⟩ := List.cons.inj (pushed.symm.trans frames)
            left
            refine .called ⟨List.suffix_refl _, ⟨_, ready_of_running running, rfl⟩, first_of_fresh older (.inr ?_)⟩ from_
=======
            have actual : RunningFrame R.code R.env n s y g₁ := ⟨Realized.run_at.mp running.1, running.2⟩
            obtain rfl : x = y := Option.some.inj (found.symm.trans running.2.2.1)
            obtain ⟨rest, frames⟩ := running.2.2.2.2.2
            obtain ⟨rfl, _⟩ := List.cons.inj (pushed.symm.trans frames)
            refine .called ⟨List.suffix_refl _, ⟨_, ready_of_running actual, rfl⟩, fun made older eq => .inr ?_⟩ from_
>>>>>>> de7dcff8b2
              pending mode was res began (by rw [was]; rfl) (.refl _)
            rw [began]
            exact fun old => Nat.lt_irrefl _ old.1
          | cons z pre =>
            obtain ⟨rfl, tail⟩ := List.cons.inj shape
            cases pre with
            | nil =>
              obtain ⟨rfl, rfl⟩ := List.cons.inj tail
              exact still (pre' := []) here was act.symm
            | cons z pre =>
              obtain ⟨rfl, rfl⟩ := List.cons.inj tail
              exact still (pre' := _ :: pre) here was rfl
        | pop _ _ _ was popped _ =>
          rw [popped] at shape
          exact still (pre' := _ :: pre) here (was.trans (by rw [shape]; rfl)) rfl
      · cases there : m.strand? s with
        | some y =>
          obtain rfl : x = y := Option.some.inj (found.symm.trans (CallWrites.other_record from_ same there))
          exact still there shape rfl
        | none =>
          obtain ⟨g, frames, running, owned⟩ := started_strand (R := R) from_ live there found (starts s x there found)
          rw [frames] at shape
          cases pre with
          | cons z pre =>
            obtain ⟨_, tail⟩ := List.cons.inj shape
            simp at tail
          | nil =>
            obtain ⟨rfl, _⟩ := List.cons.inj shape
            left
            refine .started ⟨List.suffix_refl _, ⟨_, ready_of_running running, rfl⟩, first_of_fresh older (.inl there)⟩ owned

end Origin

/-! ## The entry store -/

section Entry

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
=======
private theorem entry_kept {s : StrandId} {a : ActId} {n₁ : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {E : Store} (first : ∃ r, (R.recordsOf src (n₁ :: earlier)).bind (·.get (s, a)) = some r ∧ r.entry = E) :
    ∀ (later : List (Machine SourcePt)) (n : Machine SourcePt),
      Execution (R.started src start received) env (n :: later) → (n₁ :: earlier) <:+ (n :: later) →
      ∃ r, (R.recordsOf src (n :: later)).bind (·.get (s, a)) = some r ∧ r.entry = E := by
  intro later
  induction later with
  | nil =>
    intro n _ sub
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · rw [← eq]
      exact first
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons m before ih =>
    intro n ex sub
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · rw [← eq]
      exact first
    obtain ⟨r, record, entry⟩ := ih m (execution_tail ex).2 shorter
    have nd := strandIds_nodup (newest_reached ex)
    obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) before m
    have hw' : R.recordsOf src (m :: before) = some w := hw
    rw [hw', Option.bind_some] at record
    have e : R.recordsOf src (n :: m :: before) = _ := recordsAt_cons (m := n) hw
    rw [e, Option.bind_some]
    by_cases arr : ∃ z ∈ stepArrivals m n, (s, a) = (z.strand, z.frame.readAct)
    · obtain ⟨z, hz, eq⟩ := arr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      rw [into_get_self _ w (stepArrivals_strands nd) hz, step_get_self, record]
      exact ⟨_, rfl, entry⟩
    · rw [into_get_other _ w fun z hz eq => arr ⟨z, hz, eq⟩]
      exact ⟨r, record, entry⟩

/-- The first ready machine records the entry even if another strand
runs before the first row of this activation. -/
theorem begins_record {n : Machine SourcePt} (h : LandsAt w permits src env start received n)
    {later : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (n :: later))
    {s : StrandId} {a : ActId} {n₁ : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (begins : Begins (n :: later) s a n₁ earlier) :
    ∃ r, (R.recordsOf src (n₁ :: earlier)).bind (·.get (s, a)) = some r ∧ r.entry = n₁.store := by
  obtain ⟨sub, ⟨g, now, act⟩, fresh⟩ := begins
  have ex₁ := execution_suffix _ n₁ earlier ex sub
  have own₁ : g.readAct = a := (Others.read_ready (h.suffix ex sub) now).trans act
  have nd := strandIds_nodup (newest_reached ex₁)
  obtain ⟨_, st, found, _, _, _, rest, frames⟩ := id now
  cases earlier with
  | nil =>
    obtain ⟨z, hz, strand, frame⟩ := startArrivals_of found frames
    have e : R.recordsOf src [n₁] = _ := recordsAt_one (joinOf := (R.symbolic src).joinOf)
      (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) n₁
    rw [← own₁, ← strand, ← frame, e, Option.bind_some, into_get_self _ [] (startArrivals_strands nd) hz,
      step_get_self]
    exact ⟨_, rfl, rfl⟩
  | cons made older =>
    obtain ⟨⟨from_, step⟩, ex₀⟩ := execution_tail ex₁
    have reach := newest_reached ex₀
    have new : ¬ ((∃ x, made.strand? s = some x) ∧ FrameStep.Allocated made a) := by
      rintro ⟨⟨x, there⟩, old⟩
      rcases fresh made older rfl with absent | unborn
      · rw [there] at absent
        cases absent
      · exact unborn old
    have changed : ¬ n₁.strand? s = made.strand? s := by
      intro same
      refine new ?_
      rw [← act]
      exact ready_there reach (ready_of_same (running_of_stepAt step) now same)
    obtain ⟨z, hz, strand, frame⟩ := stepArrives reach step now changed
    obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) older made
    have none_ : w.get (s, a) = none := by
      cases got : w.get (s, a) with
      | none => rfl
      | some r =>
        exfalso
        obtain ⟨made', earlier', k, ⟨sub', ready', own', _⟩, _, _⟩ :=
          left_from (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
            (opens := (R.symbolic src).opens) older made ex₀ s a r (by rw [hw]; exact got)
        have reach' := newest_reached (execution_suffix _ made' earlier' ex₀ sub')
        have there := ready_there reach' ready'
        rw [← Others.read_ready ((h.suffix ex sub).suffix ex₁ (sub'.trans (List.suffix_cons _ _))) ready', own'] at there
        exact new (there_from older made ex₀ sub' there)
    have e : R.recordsOf src (n₁ :: made :: older) = _ := recordsAt_cons (m := n₁) hw
    rw [← own₁, ← strand, ← frame] at none_ ⊢
    rw [e, Option.bind_some, into_get_self _ w (stepArrivals_strands nd) hz, step_get_self, none_]
    exact ⟨_, rfl, rfl⟩

/-- An activation with no previous record starts exactly at its fresh
machine. The two descriptions need only share the execution. -/
theorem same_first {n m k : Machine SourcePt} (h : LandsAt w permits src env start received n)
    {later before prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (n :: later))
    {s : StrandId} {f : Frame SourcePt}
    (begins : Begins (n :: later) s f.readAct m before)
    (sub : (k :: prior) <:+ (n :: later)) (ready : Ready k s f) (first : R.lastPoint src prior s f = none) :
    m = k := by
  rcases Nat.lt_trichotomy before.length prior.length with lt | eq | gt
  · have older := List.suffix_of_suffix_length_le begins.sub ((List.suffix_cons _ _).trans sub)
      (by simpa only [List.length_cons] using Nat.succ_le_of_lt lt)
    cases prior with
    | nil => cases lt
    | cons y ys =>
      have runs := (execution_tail (execution_suffix _ k _ ex sub)).2
      obtain ⟨r, record, _⟩ := entry_kept (begins_record h ex begins) ys y runs older
      simp [Reader.lastPoint, recordKey, record] at first
  · exact (List.cons.inj ((List.suffix_of_suffix_length_le begins.sub sub
      (by simp [eq])).eq_of_length (by simp [eq]))).1
  · have older := List.suffix_of_suffix_length_le sub ((List.suffix_cons _ _).trans begins.sub)
      (by simpa only [List.length_cons] using Nat.succ_le_of_lt gt)
    cases before with
    | nil => cases gt
    | cons y ys =>
      have runs := (execution_tail (execution_suffix _ m _ ex begins.sub)).2
      have there := ready_there (newest_reached (execution_suffix _ k _ ex sub)) ready
      rw [← Others.read_ready (h.suffix ex sub) ready] at there
      obtain ⟨⟨st, found⟩, old⟩ := there_from ys y runs older there
      rcases begins.fresh y ys rfl with missing | fresh
      · rw [found] at missing
        cases missing
      · exact (fresh old).elim

>>>>>>> de7dcff8b2
/-- **The entry store of an activation** is that of the machine it began
in. -/
theorem entry_begins {n : Machine SourcePt} (h : LandsAt w permits src env start received n) {later : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (n :: later)) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready n s f) {n₁ : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (begins : Begins (n :: later) s f.act n₁ earlier) : (R.reading src n later s f).entry = n₁.store := by
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
  obtain ⟨sub, ⟨g, now, act⟩, unseen⟩ := begins
  have ex₁ := execution_suffix _ n₁ earlier ex sub
  have own : f.readAct = f.act := Others.read_ready h ready
  have own₁ : g.readAct = f.act := (Others.read_ready (h.suffix ex sub) now).trans act
  have nd := strandIds_nodup (newest_reached ex₁)
  obtain ⟨_, st, found, _, _, _, rest, frames⟩ := id now
  have first : ∃ r, (R.recordsOf src (n₁ :: earlier)).bind (·.get (s, f.act)) = some r ∧ r.entry = n₁.store := by
    cases earlier with
    | nil =>
      obtain ⟨z, hz, strand, frame⟩ := startArrivals_of found frames
      have e : R.recordsOf src [n₁] = _ := recordsAt_one (joinOf := (R.symbolic src).joinOf)
        (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) n₁
      rw [← own₁, ← strand, ← frame, e, Option.bind_some, into_get_self _ [] (startArrivals_strands nd) hz,
        step_get_self]
      exact ⟨_, rfl, rfl⟩
    | cons made older =>
      obtain ⟨⟨from_, step⟩, ex₀⟩ := execution_tail ex₁
      have reach := newest_reached ex₀
      have changed : ¬ n₁.strand? s = made.strand? s := fun same =>
        unseen made older (List.suffix_refl _) g (ready_of_same (running_of_stepAt step) now same) act
      obtain ⟨z, hz, strand, frame⟩ := stepArrives reach step now changed
      obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
        (opens := (R.symbolic src).opens) older made
      have none_ : w.get (s, f.act) = none := by
        cases got : w.get (s, f.act) with
        | none => rfl
        | some r =>
          exfalso
          obtain ⟨made', earlier', k, ⟨sub', ready', own', _⟩, _, _⟩ :=
            left_from (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
              (opens := (R.symbolic src).opens) older made ex₀ s f.act r (by rw [hw]; exact got)
          exact unseen made' earlier' sub' k ready'
            ((Others.read_ready ((h.suffix ex sub).suffix ex₁ (sub'.trans (List.suffix_cons _ _))) ready').symm.trans own')
      have e : R.recordsOf src (n₁ :: made :: older) = _ := recordsAt_cons (m := n₁) hw
      rw [← own₁, ← strand, ← frame] at none_ ⊢
      rw [e, Option.bind_some, into_get_self _ w (stepArrivals_strands nd) hz, step_get_self, none_]
      exact ⟨_, rfl, rfl⟩
  obtain ⟨r, record, entry⟩ := EntryRecords.entry_kept_since first later n ex sub
=======
  have own : f.readAct = f.act := Others.read_ready h ready
  obtain ⟨r, record, entry⟩ := entry_kept (begins_record h ex begins) later n ex begins.sub
>>>>>>> de7dcff8b2
  rw [← own] at record
  unfold Reader.reading arrivalRead recordKey
  simp only [record, Option.map_some, Option.getD_some]
  exact entry

end Entry

end ClauseReads
end Kernel
