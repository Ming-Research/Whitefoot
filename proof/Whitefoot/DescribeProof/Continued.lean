module

public import Whitefoot.CallProof.FrameMoves
public import Whitefoot.DescribeProof.Since

/-!
# Where an activation's next row stands (part L8, #2123)

An activation comes to its next row at a point the control of its last row names
to go on at (`next_point`), whatever its callees, its strand and the others did
between the two: a frame below a callee stands at the point it resumes at, and a
strand that waits names the point it goes on at (`targets`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof

open CallProof Others

/-! ## The points a strand's activations go on at -/

section Targets

variable {C P : Type} {act : ActId} {Q : P → Prop} {new : ActId → Prop} {fs gs : List (Frame P)} {md md' : Mode P}

/-- Each activation of a strand with its frames and mode, and the point it goes on
at. -/
def targets (md : Mode P) : List (Frame P) → List (ActId × P)
  | [] => []
  | f :: fs => (f.act, (next? md).getD f.point) :: fs.map fun g => (g.act, g.point)

variable (act Q) in
/-- Where the activation goes on `Q` holds, if the strand has it. -/
def GoesOnAt (md : Mode P) (fs : List (Frame P)) : Prop := ∀ x ∈ targets md fs, x.1 = act → Q x.2

theorem GoesOnAt.same (on : GoesOnAt act Q md fs) (goes : next? md' = next? md) : GoesOnAt act Q md' fs := by
  cases fs with
  | nil => exact fun x mem => absurd mem List.not_mem_nil
  | cons f fs =>
    unfold GoesOnAt targets at on ⊢
    rw [goes]
    exact on

theorem goes_none : GoesOnAt act Q md ([] : List (Frame P)) := fun _ mem => absurd mem List.not_mem_nil

theorem goes_head {f : Frame P} (head : f.act = act → Q ((next? md).getD f.point))
    (below : ∀ g ∈ fs, g.act = act → Q g.point) : GoesOnAt act Q md (f :: fs) := by
  intro x mem own
  rcases List.mem_cons.1 mem with rfl | mem
  · exact head own
  · obtain ⟨g, there, rfl⟩ := List.mem_map.1 mem
    exact below g there own

theorem GoesOnAt.below {f : Frame P} (on : GoesOnAt act Q md (f :: fs)) : ∀ g ∈ fs, g.act = act → Q g.point :=
  fun g there own => on (g.act, g.point) (List.mem_cons_of_mem _ (List.mem_map_of_mem there)) own

theorem goes_run (all : ∀ g ∈ fs, g.act = act → Q g.point) : GoesOnAt act Q .run fs := by
  cases fs with
  | nil => exact goes_none
  | cons f fs => exact goes_head (all f List.mem_cons_self) fun g there => all g (List.mem_cons_of_mem _ there)

variable [Code C P] {c : C}

/-- A move of a strand whose head is not the activation's leaves where it goes on. -/
theorem move_on (move : Move c new fs md gs md') (on : GoesOnAt act Q md fs) (known : ¬ new act)
    (apart : md = .run → ∀ f rest, fs = f :: rest → f.act ≠ act) : GoesOnAt act Q md' gs := by
  have opened : ∀ {b : ActId}, new b → b = act → False := fun h e => known (e ▸ h)
  cases move with
  | still goes _ _ => exact on.same goes
  | leave goes =>
    refine goes_head (fun own => ?_) on.below
    have head := on _ List.mem_cons_self own
    rw [goes] at head
    exact head
  | leaveNone => exact goes_none
  | next _ _ => exact goes_head (fun own => (apart rfl _ _ rfl own).elim) on.below
  | enter _ _ _ _ _ _ => exact goes_head (fun own => (apart rfl _ _ rfl own).elim) on.below
  | call _ fresh =>
    refine goes_head (fun own => (opened fresh own).elim) fun g there own => ?_
    rcases List.mem_cons.1 there with rfl | there
    · exact (apart rfl _ _ rfl own).elim
    · exact on.below g there own
  | inOrder _ all =>
    refine goes_run fun g there own => ?_
    rcases List.mem_append.1 there with there | there
    · exact (opened (all g there).2.2.1 own).elim
    · rcases List.mem_cons.1 there with rfl | there
      · exact (apart rfl _ _ rfl own).elim
      · exact on.below g there own
  | ret _ => exact goes_run on.below
  | tail _ fresh => exact goes_head (fun own => (opened fresh own).elim) on.below

theorem born_on {y : Strand P} (born : Born c new fs y) (known : ¬ new act) : GoesOnAt act Q y.mode y.frames := by
  obtain ⟨_, f, rest, g, _, frames, _, fresh, _⟩ := born
  rw [frames]
  exact goes_head (fun own => absurd (own ▸ fresh) known) fun _ there => absurd there List.not_mem_nil

omit [Code C P] in
/-- After its row an activation goes on where the row's control says. -/
theorem row_on {f : Frame P} {ctl : Control P} (move : RowMove new ctl f fs gs md) (known : ¬ new f.act)
    (others : ∀ g ∈ fs, g.act ≠ f.act) : GoesOnAt f.act (· ∈ ctl.continuations) md gs := by
  have opened : ∀ {b : ActId}, new b → b = f.act → False := fun h e => known (e ▸ h)
  have below : ∀ g ∈ fs, g.act = f.act → g.point ∈ ctl.continuations := fun g there own =>
    absurd own (others g there)
  cases move with
  | next mem _ => exact goes_head (fun _ => mem) below
  | enter mem goes _ _ _ _ =>
    refine goes_head (fun _ => ?_) below
    rw [goes]
    exact mem
  | call eq fresh =>
    refine goes_head (fun own => (opened fresh own).elim) fun g there own => ?_
    rcases List.mem_cons.1 there with rfl | there
    · rw [eq]
      exact List.mem_cons_self
    · exact below g there own
  | inOrder eq all =>
    refine goes_run fun g there own => ?_
    rcases List.mem_append.1 there with there | there
    · exact (opened (all g there).2.2.1 own).elim
    · rcases List.mem_cons.1 there with rfl | there
      · rw [eq]
        exact List.mem_cons_self
      · exact below g there own
  | ret _ => exact goes_run below
  | tail _ fresh => exact goes_head (fun own => (opened fresh own).elim) below

end Targets

/-! ## Between two rows of an activation -/

section Steps

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {act : ActId}

omit [DecidableEq Ty] in
/-- A strand with a record in the machine is the strand of its name there. -/
theorem strand_listed (reach : Reaches R.code R.env (Machine.start R.code) m) {x : Strand P} (mem : x ∈ m.strands)
    (id_ : x.id = s) : m.strand? s = some x := by
  rw [← id_]
  exact strand?_of_nodup (strandIds_nodup reach) mem

/-- After the step of its row an activation goes on where the row's control says. -/
theorem goes_row (reach : R.run.Reached m) (found : m.strand? s = some st) (due : st.pending = []) (mode : st.mode = .run)
    {g : Frame P} {callers : List (Frame P)} (frames : st.frames = g :: callers) {store : Store}
    {events : List RowEvent} {ctl : Control P}
    (row : execRow st.reach (Code.rowAt R.code g.point g.act) m.store [] = .ok store events ctl)
    (step : stepBy R.code R.env m s = some m') (changed : ¬ m'.strand? s = m.strand? s) :
    ∃ st', m'.strand? s = some st' ∧ GoesOnAt g.act (· ∈ ctl.continuations) st'.mode st'.frames := by
  obtain ⟨store', events', ctl', stamp, windows, m2, effects, row', control, eq⟩ :=
    ReplaySteps.rowNextWith step found due mode frames
  obtain ⟨rfl, rfl, rfl⟩ := RowResult.ok.inj (row.symm.trans row')
  obtain ⟨x, X, _, _, here, _, _⟩ := HeldLive.ownStep step
  refine ⟨X, here, ?_⟩
  have id_ := ExitOthers.strand_id here
  have there : X ∈ m2.strands := by
    have mem := List.mem_of_find?_eq_some here
    rw [eq] at mem
    exact mem
  have listed := List.mem_of_find?_eq_some found
  have own : g ∈ st.frames := by
    rw [frames]
    exact List.mem_cons_self
  have known : ¬ ¬ FrameStep.Allocated m g.act := fun no => no
    (reach.2.2.1.inv.acts _
      (frameActivationsExist C P R.code R.env m s st (Realized.run_at.mp reach.2.2.1) found g own))
  have others : ∀ k ∈ callers, k.act ≠ g.act := by
    have order := StackOrder.activationOrder reach listed
    rw [frames] at order
    intro k hk same
    have lt := ((List.pairwise_cons.mp order).1 k hk).2
    rw [same] at lt
    exact Nat.lt_irrefl _ lt
  rcases control_ran (c := R.code) (new := fun a => ¬ FrameStep.Allocated m a)
      (st := { st with steps := st.steps + 1, windows }) frames mode ⟨_, _, _, _, row⟩ (fun a no al => no
        ⟨by rw [ReplaySteps.stamped_counts]; exact al.1, FrameStep.reservedGrow al.2 fun y =>
          Nat.le_of_eq (by rw [ReplaySteps.stamped_counts])⟩) control X there with old | ⟨moved, _⟩ | ⟨born, _⟩
  · rw [ReplaySteps.stamped_strands] at old
    exact absurd (here.trans (strand_listed (Realized.run_at.mp reach.2.2.1) old id_).symm) changed
  · exact row_on moved known others
  · exact born_on born known

/-- Until it comes to a row again an activation goes on where it did. -/
theorem goes_since {Q : P → Prop} {x : Machine P} {later : List (Machine P)} (known : FrameStep.Allocated x act)
    (found0 : x.strand? s = some st) (on0 : GoesOnAt act Q st.mode st.frames) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) → R.Landed y →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ∀ h, h.act = act → ¬ Ready n s h) →
      FrameStep.Allocated y act ∧ ∃ st', y.strand? s = some st' ∧ GoesOnAt act Q st'.mode st'.frames := by
  intro before
  induction before with
  | nil =>
    intro y _ _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact ⟨known, st, found0, on0⟩
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex lands sub live none_
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact ⟨known, st, found0, on0⟩
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    obtain ⟨lands0, reach, agreed, _⟩ := lands.back (newest_reached earlier) step
    have live0 := running_of_stepAt step
    obtain ⟨old, st1, found, on⟩ :=
      ih y0 earlier lands0 shorter live0 fun n rest sub' => none_ n rest (sub'.trans (List.suffix_cons _ _))
    have waits : ∀ g, g.act = act → ¬ Ready y0 s g := by
      refine none_ y0 before (List.suffix_refl _) ?_
      have := shorter.length_le
      simp only [List.length_cons] at this
      omega
    have reached := newest_reached ex
    refine ⟨FrameReach.allocated_grows reach.2.2.1.inv step old, ?_⟩
    by_cases host : from_ = .host s
    · subst host
      obtain ⟨z, k, dest, writes, next, _, hz, mem, id_, _, mode, strands⟩ := HostCalls.produced_strands step
      obtain rfl := Option.some.inj (found.symm.trans hz)
      refine ⟨{ st1 with mode := .host k dest writes next (some (R.env.inputs.hostOutcome st1.origin k)) },
        strand_listed reached ?_ id_, on.same (by rw [mode]; rfl)⟩
      rw [strands]
      exact List.mem_map.2 ⟨st1, mem, by simp⟩
    by_cases mine : from_ = .strand s
    · subst mine
      by_cases head : st1.mode = .run ∧ ∃ g rest, st1.frames = g :: rest ∧ g.act = act
      · obtain ⟨mode, g, rest, frames, own⟩ := head
        obtain ⟨st2, found', mode', frames', _⟩ := own_step (R := R.run) reach agreed found mode frames (waits g own) step
        refine ⟨st2, found', ?_⟩
        rw [mode, frames] at on
        rw [mode', frames']
        exact on
      · obtain ⟨u, effects, raw⟩ := stepBy_next step
        have eq : y = commit u effects := ReplaySteps.commitOf step raw
        obtain ⟨_, X, _, _, here, _, _⟩ := HeldLive.ownStep step
        refine ⟨X, here, ?_⟩
        have there : X ∈ u.strands := by
          have mem := List.mem_of_find?_eq_some here
          rw [eq] at mem
          exact mem
        rcases strand_moves (c := R.code) (new := fun a => ¬ FrameStep.Allocated y0 a) found
            (fun _ no _ _ _ => no) raw X there with same | ⟨move, _⟩ | born
        · obtain rfl := Option.some.inj
            (found.symm.trans (strand_listed (Realized.run_at.mp reach.2.2.1) same (ExitOthers.strand_id here)))
          exact on
        · exact move_on move on (fun no => no old) fun mode g rest frames own =>
            head ⟨mode, g, rest, frames, own⟩
        · exact born_on born fun no => no old
    · exact ⟨st1, (record_kept reach found mine host step live).trans found, on⟩

end Steps

/-! ## The next row -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- An activation comes to its next row at a point where the control of its last
row goes on, by an arrival of any kind. `n1` is the machine after the step of that
row. -/
theorem next_point_any {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : ∃ a ∈ arrivalsAt (fromStart (m :: prior)) ((m :: prior).length - 1), a.strand = s ∧ a.frame = f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} (left : LeftFrom prior s f.readAct made earlier g) :
    ∃ n1 strand store events ctl, (n1 :: made :: earlier) <:+ (m :: prior) ∧
      stepBy (R.started src start received) env made s = some n1 ∧ n1.ended = none ∧ made.strand? s = some strand ∧
      execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events ctl ∧
      f.point ∈ ctl.continuations := by
  have coming : ∀ (n : Machine SourcePt) (rest : List (Machine SourcePt)), (n :: rest) <:+ (m :: prior) →
      ∀ k : Frame SourcePt, Ready n s k → k.readAct = k.act := fun n rest sub k there =>
    read_ready (h.suffix ex sub) there
  have sub0 := left.1.trans (List.suffix_cons m prior)
  have own : g.act = f.act := ((coming made earlier sub0 g left.2.1).symm.trans left.2.2.1).trans
    (coming m prior (List.suffix_refl _) f ready)
  obtain ⟨n1, from_, sub, step, live1, changed⟩ := left_changed ex left arrives ready.1
  have owned := (h.earlier ex left.1).source
  obtain ⟨_, strand, running, _, due, mode, callers, frames⟩ := id left.2.1
  have mine : stepBy (R.started src start received) env made s = some n1 := by
    by_cases same : from_ = .strand s
    · subst same
      exact step
    · have away := not_supplied (R := (w.realized src env start received).run) running (ready_away left.2.1 running) step
      exact absurd (record_kept (R := (w.realized src env start received).run) owned running same away step live1) changed
  obtain ⟨store, events, ctl, row⟩ :=
    row_ran (newest_reached (execution_suffix (m :: prior) made earlier ex sub0)) step live1 left.2.1 running changed
  refine ⟨n1, strand, store, events, ctl, sub, mine, live1, running, row, ?_⟩
  obtain ⟨st1, found1, on1⟩ :=
    goes_row (R := w.realized src env start received) owned running due mode frames row mine changed
  have known : FrameStep.Allocated n1 g.act := by
    refine FrameReach.allocated_grows owned.2.2.1.inv step ?_
    refine owned.2.2.1.inv.acts _
      (frameActivationsExist _ _ (R.started src start received) env made s strand (Realized.run_at.mp owned.2.2.1) running g ?_)
    rw [frames]
    exact List.mem_cons_self
  obtain ⟨_, st2, found2, on2⟩ :=
    goes_since (R := w.realized src env start received) known found1 on1 prior m ex h.landed sub ready.1
      fun n rest sub' size k same there => left.2.2.2 n rest sub' (by simp only [List.length_cons] at size; omega) k
        (((coming n rest (sub'.trans (List.suffix_cons _ _)) k there).trans (same.trans own)).trans
          (coming m prior (List.suffix_refl _) f ready).symm) there
  obtain ⟨_, st3, found3, _, _, mode3, callers3, frames3⟩ := ready
  obtain rfl := Option.some.inj (found2.symm.trans found3)
  rw [mode3, frames3] at on2
  exact on2 _ List.mem_cons_self own.symm

theorem next_point {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} (left : LeftFrom prior s f.readAct made earlier g) :
    ∃ n1 strand store events ctl, (n1 :: made :: earlier) <:+ (m :: prior) ∧
      stepBy (R.started src start received) env made s = some n1 ∧ n1.ended = none ∧ made.strand? s = some strand ∧
      execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events ctl ∧
      f.point ∈ ctl.continuations :=
  next_point_any h ex ready (arrives_any arrives) left

end DescribeProof

end Kernel
