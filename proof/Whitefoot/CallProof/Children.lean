module

public import Whitefoot.CallProof.FrameMoves
public import Whitefoot.OwnProofs.HostCalls
public import Whitefoot.ReadyArrivals
public import Whitefoot.StateCode

/-!
# Where an activation's contexts come from

A frame names the contexts its activation started and has not joined
(`Frame.children`). A step adds one to a frame only by the row of a start the
frame executes (`kids_back`), and that row gives the context the place its
result goes to. So a context a frame of a reached machine has was begun by one
row of the frame's activation, and the frame has had it ever since
(`started_at`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

@[expose] public section


namespace Kernel
namespace CallProof

variable {C P : Type} {act : ActId} {t : StrandId}

/-- Activation `act` started the context `t` and has not joined it. -/
def Started (m : Machine P) (act : ActId) (t : StrandId) : Prop :=
  ∃ y ∈ m.strands, ∃ g ∈ y.frames, g.act = act ∧ t ∈ g.children

/-- One of the frames is the activation's and names the context. -/
def Holding (act : ActId) (t : StrandId) (fs : List (Frame P)) : Prop := ∃ g ∈ fs, g.act = act ∧ t ∈ g.children

theorem Holding.cons {f : Frame P} {fs : List (Frame P)} (h : Holding act t fs) : Holding act t (f :: fs) := by
  obtain ⟨g, mem, rest⟩ := h
  exact ⟨g, List.mem_cons_of_mem _ mem, rest⟩

/-- A frame moved to another point holds what it held. -/
theorem Holding.at {f : Frame P} {fs : List (Frame P)} {n : P} (h : Holding act t ({ f with point := n } :: fs)) :
    Holding act t (f :: fs) := by
  obtain ⟨g, mem, own, kid⟩ := h
  rcases List.mem_cons.1 mem with rfl | mem
  · exact ⟨f, List.mem_cons_self, own, kid⟩
  · exact ⟨g, List.mem_cons_of_mem _ mem, own, kid⟩

/-- A frame that names no context, on top, holds none. -/
theorem Holding.under {f : Frame P} {fs : List (Frame P)} (h : Holding act t (f :: fs)) (none_ : f.children = []) :
    Holding act t fs := by
  obtain ⟨g, mem, own, kid⟩ := h
  rcases List.mem_cons.1 mem with rfl | mem
  · rw [none_] at kid
    exact absurd kid List.not_mem_nil
  · exact ⟨g, mem, own, kid⟩

theorem Holding.beneath {gs fs : List (Frame P)} (h : Holding act t (gs ++ fs)) (none_ : ∀ g ∈ gs, g.children = []) :
    Holding act t fs := by
  obtain ⟨g, mem, own, kid⟩ := h
  rcases List.mem_append.1 mem with mem | mem
  · rw [none_ g mem] at kid
    exact absurd kid List.not_mem_nil
  · exact ⟨g, mem, own, kid⟩

/-- A frame of another activation, on top, holds none for this one. -/
theorem Holding.beside {f : Frame P} {fs : List (Frame P)} (h : Holding act t (f :: fs)) (apart : f.act ≠ act) :
    Holding act t fs := by
  obtain ⟨g, mem, own, kid⟩ := h
  rcases List.mem_cons.1 mem with rfl | mem
  · exact absurd own apart
  · exact ⟨g, mem, own, kid⟩

section
variable [Code C P] {c : C} {env : Env} {new : ActId → Prop}

/-- A move of a strand whose head is not the activation's adds it no context. -/
theorem move_kids {fs gs : List (Frame P)} {md md' : Mode P} (move : Move c new fs md gs md')
    (apart : md = .run → ∀ f rest, fs = f :: rest → f.act ≠ act) (held : Holding act t gs) : Holding act t fs := by
  cases move with
  | still _ _ _ => exact held
  | leave _ => exact held.at
  | leaveNone => exact held
  | @next f fs _ _ _ _ _ =>
    have other : f.act ≠ act := apart rfl f fs rfl
    exact Holding.cons (Holding.beside held other)
  | @enter f fs _ _ _ _ _ _ _ _ _ _ _ =>
    have other : f.act ≠ act := apart rfl f fs rfl
    exact Holding.cons (Holding.beside held other)
  | call _ _ => exact (held.under rfl).at
  | inOrder _ all => exact (held.beneath fun g mem => (all g mem).2.2.2.1).at
  | ret _ => exact held.cons
  | tail _ _ => exact (held.under rfl).cons

omit [Code C P] in
/-- The row of a frame adds it a context only by a start. -/
theorem row_kids {ctl : Control P} {f : Frame P} {fs gs : List (Frame P)} {md : Mode P}
    (move : RowMove new ctl f fs gs md) (held : Holding act t gs) :
    Holding act t (f :: fs) ∨ ∃ entry args dest next walk, ctl = .start entry args dest next walk := by
  have goes : ∀ {p : P} {kids : List StrandId}, KidsAfter ctl f kids →
      Holding act t ({ f with point := p, children := kids } :: fs) →
      Holding act t (f :: fs) ∨ ∃ entry args dest next walk, ctl = .start entry args dest next walk := by
    rintro p kids after ⟨g, mem, own, kid⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact (after t kid).imp_left fun old => ⟨f, List.mem_cons_self, own, old⟩
    · exact .inl ⟨g, List.mem_cons_of_mem _ mem, own, kid⟩
  cases move with
  | next _ after => exact goes after held
  | enter _ _ _ _ _ after => exact goes after held
  | call _ _ => exact .inl (held.under rfl).at
  | inOrder _ all => exact .inl (held.beneath fun g mem => (all g mem).2.2.2.1).at
  | ret _ => exact .inl held.cons
  | tail _ _ => exact .inl (held.under rfl).cons

/-- A step in which an activation comes to have a context is the row of a start
by it. -/
theorem kids_back {m m' : Machine P} {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some m') (held : Started m' act t) (new_ : ¬ Started m act t) :
    ∃ s st g store events entry args dest next walk z, src = .strand s ∧ Ready m s g ∧ m.strand? s = some st ∧
      g.act = act ∧
      execRow st.reach (Code.rowAt c g.point g.act) m.store [] = .ok store events (.start entry args dest next walk) ∧
      m.strand? t = none ∧ m'.strand? t = some z ∧ z.resultTo = dest ∧ m'.strand? s ≠ m.strand? s := by
  obtain ⟨y, there, held⟩ := held
  have old : ∀ x ∈ m.strands, ¬ Holding act t x.frames := fun x mem held => new_ ⟨x, mem, held⟩
  -- The strand that stepped is the only one another record of can hold it.
  have set : ∀ {x X : Strand P}, x ∈ m.strands → m'.strands = Strands.setL m.strands X →
      (Holding act t X.frames → Holding act t x.frames) → False := by
    intro x X mem eq back
    rw [eq] at there
    rcases out_set there with rfl | there
    · exact old x mem (back held)
    · exact old y there held
  cases src with
  | terminate =>
    have same : m'.strands = m.strands := by
      simp only [stepAt, terminateStep] at step
      repeat' split at step
      all_goals first
        | (cases step; done)
        | (cases step; rfl)
    rw [same] at there
    exact absurd held (old y there)
  | host s =>
    obtain ⟨x, _, _, _, _, _, _, mem, _, _, _, eq⟩ := HostCalls.produced_strands step
    exact (set mem eq id).elim
  | strand s =>
    have step : stepBy c env m s = some m' := step
    obtain ⟨u, effects, raw⟩ := stepBy_next step
    have eq : m' = commit u effects := ReplaySteps.commitOf step raw
    obtain ⟨going, ⟨x, here, live⟩, _⟩ := stepStrand_next_shape raw
    have ended : m.ended = none := by
      cases e : m.ended with
      | none => rfl
      | some _ => rw [e] at going; cases going
    have listed := List.mem_of_find?_eq_some here
    have id_ : x.id = s := ReplaySteps.foundId here
    cases owes : x.pending with
    | cons p ps =>
      obtain ⟨u', _, pend, eq'⟩ := ReplaySteps.pendingNext step here owes
      have strands : m'.strands = u'.strands := by
        rw [eq']
        rfl
      rcases ReplaySteps.pending_strands pend with ⟨_, _, _, e⟩ | ⟨_, _, e⟩
      · exact (set listed (strands.trans e) id).elim
      · exact (set listed (strands.trans e) id).elim
    | nil =>
      by_cases head : x.mode = .run ∧ ∃ g rest, x.frames = g :: rest ∧ g.act = act
      · obtain ⟨mode, g, callers, frames, own⟩ := head
        obtain ⟨store, events, ctl, stamp, windows, m2, more, row, control, eq2⟩ :=
          ReplaySteps.rowNextWith step here owes mode frames
        have strands : m'.strands = m2.strands := by
          rw [eq2]
          rfl
        by_cases start : ∃ entry args dest next walk, ctl = .start entry args dest next walk
        · obtain ⟨entry, args, dest, next, walk, rfl⟩ := start
          obtain ⟨S, e, named, single, to, _⟩ := Strands.start_strands control
          rw [ReplaySteps.stamped_strands] at e
          rw [ReplaySteps.stamped_counts] at named
          have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
          have absent : ∀ z ∈ m.strands, z.id ≠ S.id := by
            intro z mem same
            have reserved := inv.ids z mem
            rw [same, named] at reserved
            exact Nat.lt_irrefl _ (reserved _ _ (List.prefix_refl _))
          have mine : t = S.id := by
            have there := there
            rw [strands, e] at there
            rcases out_set there with rfl | there
            · obtain ⟨k, mem, own', kid⟩ := held
              rcases List.mem_cons.1 mem with rfl | mem
              · rcases List.mem_append.1 kid with kid | kid
                · exact (old x listed ⟨g, by rw [frames]; exact List.mem_cons_self, own', kid⟩).elim
                · exact List.mem_singleton.1 kid
              · exact (old x listed ⟨k, by rw [frames]; exact List.mem_cons_of_mem _ mem, own', kid⟩).elim
            · rcases List.mem_append.1 there with there | there
              · exact absurd held (old y there)
              · obtain rfl := List.mem_singleton.1 there
                obtain ⟨k, mem, _, kid⟩ := held
                rw [single] at mem
                obtain rfl := List.mem_singleton.1 mem
                exact absurd kid List.not_mem_nil
          have fresh : m.strand? t = none := by
            rw [mine]
            exact List.find?_eq_none.mpr fun z mem => by simpa using absent z mem
          have found : m'.strand? t = some S := by
            have at_ : Strands.strandAt m'.strands S.id = some S := by
              rw [strands, e, Strands.strandAt_setL, Strands.strandAt_append_new absent]
              have ne : S.id ≠ x.id := fun same => absent x listed same.symm
              simp [ne]
            rw [mine]
            exact at_
          refine ⟨s, x, g, store, events, entry, args, dest, next, walk, S, rfl,
            ⟨ended, x, here, live, owes, mode, callers, frames⟩, here, own, row, fresh, found, to, fun same => ?_⟩
          -- The record the strand has after the start holds the context.
          have there := there
          rw [strands, e] at there
          rcases out_set there with eqY | there
          · have now : Strands.strandAt m'.strands s = some y := by
              rw [strands, e, Strands.strandAt_setL, Strands.strandAt_append_some (y := x) here, eqY]
              simp
            have eq' : y = x := Option.some.inj (now.symm.trans (same.trans here))
            exact old x listed (by rw [← eq']; exact held)
          · rcases List.mem_append.1 there with there | there
            · exact old y there held
            · obtain rfl := List.mem_singleton.1 there
              obtain ⟨k, mem, _, kid⟩ := held
              rw [single] at mem
              obtain rfl := List.mem_singleton.1 mem
              exact absurd kid List.not_mem_nil
        · have there := there
          rw [strands] at there
          rcases control_ran (c := c) (new := fun _ => True) (st := { x with steps := x.steps + 1, windows }) frames mode
              ⟨_, _, _, _, row⟩ (fun _ _ => trivial) control y there with there | ⟨moved, _⟩ | ⟨born, _⟩
          · rw [ReplaySteps.stamped_strands] at there
            exact absurd held (old y there)
          · rcases row_kids moved held with held | start'
            · rw [← frames] at held
              exact absurd held (old x listed)
            · exact absurd start' start
          · obtain ⟨_, _, _, k, _, single, ⟨_, none_, _⟩, _⟩ := born
            obtain ⟨k', mem, _, kid⟩ := held
            rw [single] at mem
            obtain rfl := List.mem_singleton.1 mem
            rw [none_] at kid
            exact absurd kid List.not_mem_nil
      · have there := there
        rw [eq] at there
        rcases strand_moves (c := c) (new := fun _ => True) here (fun _ _ _ _ _ => trivial) raw y there with
          there | ⟨move, _⟩ | born
        · exact absurd held (old y there)
        · exact absurd (move_kids move (fun mode f rest frames own => head ⟨mode, f, rest, frames, own⟩) held)
            (old x listed)
        · obtain ⟨_, _, _, k, _, single, ⟨_, none_, _⟩, _⟩ := born
          obtain ⟨k', mem, _, kid⟩ := held
          rw [single] at mem
          obtain rfl := List.mem_singleton.1 mem
          rw [none_] at kid
          exact absurd kid List.not_mem_nil

/-- The machine before the start of a context an activation has, with the
machine after it, since which the activation has had the context. -/
theorem started_at : ∀ (before : List (Machine P)) (m : Machine P), Execution c env (m :: before) → Started m act t →
    ∃ n' n later from_, (n' :: n :: later) <:+ (m :: before) ∧ stepAt c env n from_ = some n' ∧ ¬ Started n act t ∧
      ∀ x rest, (x :: rest) <:+ (m :: before) → later.length < rest.length → Started x act t
  | [], m, ex, held => by
    obtain rfl : m = Machine.start c := ex
    obtain ⟨y, mem, g, frame, _, kid⟩ := held
    obtain rfl := List.mem_singleton.1 mem
    obtain rfl := List.mem_singleton.1 frame
    exact absurd kid List.not_mem_nil
  | m0 :: before, m, ex, held => by
    obtain ⟨⟨from_, step⟩, earlier⟩ : (∃ from_, stepAt c env m0 from_ = some m) ∧ Execution c env (m0 :: before) := ex
    by_cases old : Started m0 act t
    · obtain ⟨n', n, later, from', sub, step', none_, all⟩ := started_at before m0 earlier old
      refine ⟨n', n, later, from', sub.trans (List.suffix_cons _ _), step', none_, fun x rest sub' size => ?_⟩
      rcases List.suffix_cons_iff.mp sub' with eq | shorter
      · injection eq with same _
        rw [same]
        exact held
      · exact all x rest shorter size
    · refine ⟨m, m0, before, from_, List.suffix_refl _, step, old, fun x rest sub' size => ?_⟩
      rcases List.suffix_cons_iff.mp sub' with eq | shorter
      · injection eq with same _
        rw [same]
        exact held
      · have := shorter.length_le
        simp only [List.length_cons] at this
        omega

end

end CallProof
end Kernel
