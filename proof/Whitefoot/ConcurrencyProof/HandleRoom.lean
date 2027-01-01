module

public import Whitefoot.ConcurrencyProof.Guards
public import Whitefoot.ConcurrencyProof.HandleCounts
public import Whitefoot.ConcurrencyProof.HandleCells
public import Whitefoot.ConcurrencyProof.IndependentReads

/-! # A step beside another finds the handles it uses (#1964)

Two steps that may be exchanged as drained steps may both use the handles of
one object (`DrainedLabel.Apart`): one of them only adds a handle to it or
ends one. Where neither creates the object or ends its life, the machine the
other step leaves counts a handle of the object, and at least as many as the
first step ends (`uses_handle`). So the first step can be taken there with the
count of the machine it was taken from, and the other way round
(`StepsIgnoreHandleCounts`).

The count of a live object is the number of handles the machine holds
(`HandlesCountedIn`). A step that ends handles is the completion of the
atomic statement its strand holds the object for, or ends handles the store
held (`ends_shape`). Each place where the store held one holds it after the
step or after the other one (`handleStays`), so the store after the other one
holds as many as the step ends (`HandleCells.count_le`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.HandleRoom

open HandleCount HandleCells IndependentReads

variable {C P : Type}

/-! ## The steps that end handles -/

/-- A control that ends a handle is a close, or completes the statement its
strand holds an object for, and does not end the execution. -/
theorem control_ends {env : Env} {m n : Machine P} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff es : List Effect} {o : ObjId}
    (none : eff.count (.handleEnd o) = 0) (calm : Effect.ending ∉ eff)
    (h : applyControl env m st f fs ctl accs eff = .next n es) (pos : 0 < es.count (.handleEnd o)) :
    Effect.ending ∉ es ∧ ((∃ p q next, ctl = .close p q next) ∨
      ∃ next, ctl = .atomicEnd next ∧ es.count (.handleEnd o) = st.holding.count o) := by
  have quiet : (es = eff ∨ ∃ more, es = eff ++ more ∧ HandleCounts.NoEnds more) → False := by
    rintro (e | ⟨more, e, no⟩)
    · rw [e, none] at pos
      exact Nat.lt_irrefl 0 pos
    · rw [e, List.count_append, none, no o] at pos
      exact Nat.lt_irrefl 0 pos
  cases ctl
  case close p q next =>
    refine ⟨fun mem => ?_, .inl ⟨p, q, next, rfl⟩⟩
    simp only [applyControl] at h
    split at h
    · cases h
      rcases List.mem_append.mp mem with mem | mem
      · exact calm mem
      · split at mem <;> simp at mem
    · cases h
  case atomicEnd next =>
    simp only [applyControl] at h
    split at h
    · cases h
      refine ⟨fun mem => ?_,
        .inr ⟨next, rfl, by rw [List.count_append, none, HandleCounts.count_ends, Nat.zero_add]⟩⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact calm mem
      · obtain ⟨_, _, e⟩ := List.mem_map.mp mem
        cases e
    · cases h
  case ret results =>
    refine (quiet ?_).elim
    cases fs <;> (simp only [applyControl] at h; repeat' split at h)
    all_goals first
      | (cases h; done)
      | (cases h; exact .inl rfl)
      | (cases h; exact .inr ⟨_, rfl, HandleCounts.noEnding⟩)
  all_goals
    refine (quiet ?_).elim
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact .inl rfl)
      | (cases h; exact .inr ⟨_, rfl, HandleCounts.noHost⟩)
      | (cases h; exact .inr ⟨_, rfl, HandleCounts.noExit⟩)

theorem close_ended {m n : Machine P} {s : StrandId} {hs : List ObjId} {p q : Place} {ps : List Pending}
    (ok : Kernel.close m s hs p q = .ok (n, ps)) : n.ended = m.ended := by
  simp only [Kernel.close] at ok
  split at ok
  · exact (Settled.endHandle ok).ended.trans (Machine.ended_of_kept (EndOf.emit_kept _ _ _))
  · cases ok
  · cases ok

/-- `X` holds what `x` holds outside the store, and is to join the strands it
is to join. -/
structure Rests (x X : Strand P) : Prop where
  id : X.id = x.id
  result : X.result = x.result
  holding : X.holding = x.holding
  mode : X.mode = x.mode
  kids : ∀ t, (X.frames.any fun f => f.children.contains t) = x.frames.any fun f => f.children.contains t

/-- A step that ends handles of an object adds none and does not end the
execution. It ends those its strand holds through its statement, or it changes
nothing outside the store that holds handles. -/
theorem ends_shape [Code C P] {c : C} {env : Env} {u k : Machine P} {s : StrandId} {es : List Effect} {o : ObjId}
    (raw : stepStrand c env u s = .next k es) (pos : 0 < es.count (.handleEnd o)) :
    (∀ a, ¬ Guards.RowAdds c u s a) ∧ Effect.ending ∉ es ∧ ∃ x, u.strand? s = some x ∧
      (es.count (.handleEnd o) = x.holding.count o ∨
        (k.ended = none ∧ ∃ X, k.strands = Strands.setL u.strands X ∧ Rests x X)) := by
  obtain ⟨hend, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
  have zero : ∀ {fs : List Effect}, HandleCounts.NoEnds fs → 0 < fs.count (.handleEnd o) → False :=
    fun no h => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_eq h (no o))
  cases hp : x.pending with
  | cons q rest =>
    refine ⟨?_, ?_, x, look, ?_⟩
    · rintro a ⟨x', _, _, _, _, _, look', empty, _⟩
      cases look.symm.trans look'
      rw [hp] at empty
      cases empty
    · rw [stepStrand_pending hend look active room hp] at raw
      intro mem
      cases q with
      | release p walk =>
        simp only [pendingStep] at raw
        split at raw
        · cases raw
          split at mem
          · obtain ⟨_, _, e⟩ := List.mem_map.mp mem
            cases e
          · cases mem
        · cases raw
      | endOfLife i r =>
        simp only [pendingStep] at raw
        split at raw
        · cases raw
          cases mem
        · cases raw
      | drop act =>
        simp only [pendingStep] at raw
        split at raw
        · cases raw
        · cases raw
          cases mem
    · right
      rw [stepStrand_pending hend look active room hp] at raw
      cases q with
      | release p walk =>
        simp only [pendingStep] at raw
        split at raw
        · rename_i m' pend freed
          cases raw
          exact ⟨(Settled.release freed).ended.trans hend, _, (Strands.setStrand_strands _ _).trans
            (congrArg (fun l => Strands.setL l _) (release_strands freed)), ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩
        · cases raw
      | endOfLife i r =>
        simp only [pendingStep] at raw
        split at raw
        · cases raw
          exact (zero HandleCounts.noNone pos).elim
        · cases raw
      | drop act =>
        simp only [pendingStep] at raw
        split at raw
        · cases raw
        · cases raw
          exact (zero HandleCounts.noNone pos).elim
  | nil =>
    cases hm : x.mode with
    | run =>
      rw [stepStrand_row hend look active room hp hm] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      · rename_i f fs frames
        have frames : x.frames = f :: fs := frames
        split at raw
        · cases raw
        · rename_i t evs ctl run
          have run : execRow x.reach (Code.rowAt c f.point f.act) u.store [] = .ok t evs ctl := run
          obtain ⟨calm, cs⟩ := control_ends (HandleCounts.noAccesses _ o) (fun mem => by
            obtain ⟨_, _, e⟩ := List.mem_map.mp mem
            cases e) raw pos
          refine ⟨?_, calm, x, look, ?_⟩
          · rintro a ⟨x', f', fs', t', evs', ctl', look', _, _, frames', run', adds⟩
            cases look.symm.trans look'
            cases frames.symm.trans frames'
            cases run.symm.trans run'
            rcases adds with ⟨_, _, _, e, _⟩ | ⟨_, _, _, e, _⟩ <;>
              rcases cs with ⟨_, _, _, e'⟩ | ⟨_, e', _⟩ <;> cases e.symm.trans e'
          · rcases cs with ⟨p, q, next, rfl⟩ | ⟨_, _, count⟩
            · obtain ⟨m', pend, _, strands⟩ := ReplaySteps.close_strands raw
              refine .inr ⟨?_, _, strands.trans (congrArg (fun l => Strands.setL l _)
                ((Machine.noteClaims_strands _ _).trans (Machine.emit_strands _ _ _))), ⟨rfl, rfl, rfl, rfl, fun v => ?_⟩⟩
              · simp only [applyControl] at raw
                split at raw
                · rename_i closed
                  cases raw
                  exact (close_ended closed).trans ((Machine.ended_of_kept (EndOf.noteClaims_kept _ _)).trans
                    ((Machine.ended_of_kept (EndOf.emit_kept _ _ _)).trans hend))
                · cases raw
              · rw [frames]
                rfl
            · exact .inl count
    | joining ids cells next =>
      exfalso
      simp only [stepStrand, hend, look, active, room, Bool.false_eq_true, ↓reduceIte] at raw
      rw [hp, hm] at raw
      dsimp only at raw
      repeat' split at raw
      all_goals first
        | (cases raw; done)
        | (cases raw; exact zero HandleCounts.noNone pos)
    | host i dest writes next produced =>
      exfalso
      simp only [stepStrand, hend, look, active, room, Bool.false_eq_true, ↓reduceIte] at raw
      rw [hp, hm] at raw
      dsimp only at raw
      repeat' split at raw
      all_goals first
        | (cases raw; done)
        | (cases raw; exact zero HandleCounts.noHost pos)
    | atomic i a seen next =>
      exfalso
      simp only [stepStrand, hend, look, active, room, Bool.false_eq_true, ↓reduceIte] at raw
      rw [hp, hm] at raw
      dsimp only at raw
      simp only [atomicStep] at raw
      repeat' split at raw
      all_goals first
        | (cases raw; done)
        | (cases raw; exact zero HandleCounts.noNone pos)
        | (cases raw; exact zero HandleCounts.noShared pos)

/-! ## The handles held outside the store -/

/-- The handles of `o` that `m` holds in results not joined, in the status its
end delivers and through atomic statements. -/
def rest (m : Machine P) (o : ObjId) : Nat :=
  ((m.strands.filter fun st => m.joinsLater st.id).flatMap fun st =>
      st.result.toList.flatMap Held.handleList).count o +
    ((if m.endedByHost then 0 else (returnedHandles m.ended).count o) +
      (m.strands.filter fun st => st.holding.contains o || st.mode.begun o).length)

theorem held_eq (m : Machine P) (o : ObjId) : handlesHeld m o = (storeHandles m.store).count o + rest m o := by
  unfold handlesHeld rest storeHandles
  exact (Nat.add_assoc _ _ _).trans (Nat.add_assoc _ _ _)

/-- A step that sets one record to one that `Rests`, and does not end the
execution, keeps what is held outside the store. -/
theorem rest_same {m n : Machine P} {s : StrandId} {x X : Strand P} (ids : (m.strands.map (·.id)).Nodup)
    (look : m.strand? s = some x) (strands : n.strands = Strands.setL m.strands X) (r : Rests x X)
    (em : m.ended = none) (en : n.ended = none) (o : ObjId) : rest n o = rest m o := by
  let g : Strand P → Strand P := fun t => if t.id == X.id then X else t
  have strands : n.strands = m.strands.map g := strands
  have same : ∀ t ∈ m.strands, Rests t (g t) := by
    intro t ht
    show Rests t (if t.id == X.id then X else t)
    by_cases eq : (t.id == X.id) = true
    · rw [ite_eq_left eq]
      have eq : t.id = x.id := (beq_iff_eq.mp eq).trans r.id
      rw [ReplayOwed.sameId ids ht (List.mem_of_find?_eq_some look) eq]
      exact r
    · rw [ite_eq_right eq]
      exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have joins : ∀ v, n.joinsLater v = m.joinsLater v := by
    intro v
    unfold Machine.joinsLater
    rw [strands]
    refine ReplayOwed.anyMap fun t ht => ?_
    rw [(same t ht).mode, (same t ht).kids v]
  have pred : (fun st : Strand P => n.joinsLater st.id) = fun st => m.joinsLater st.id :=
    funext fun st => joins st.id
  have results : ((n.strands.filter fun st => n.joinsLater st.id).flatMap fun st =>
      st.result.toList.flatMap Held.handleList) =
      ((m.strands.filter fun st => m.joinsLater st.id).flatMap fun st =>
        st.result.toList.flatMap Held.handleList) := by
    rw [pred, strands]
    refine ReplayOwed.filterFlat fun t ht => ?_
    rw [(same t ht).id, (same t ht).result]
    exact ⟨rfl, rfl⟩
  have holders : (n.strands.filter fun st => st.holding.contains o || st.mode.begun o).length =
      (m.strands.filter fun st => st.holding.contains o || st.mode.begun o).length := by
    rw [strands]
    refine ReplayOwed.filterLength fun t ht => ?_
    rw [(same t ht).mode, (same t ht).holding]
  have none : ∀ k : Machine P, k.ended = none →
      (if k.endedByHost then 0 else (returnedHandles k.ended).count o) = 0 := by
    intro k e
    rw [e]
    split <;> rfl
  unfold rest
  rw [results, holders, none n en, none m em]

/-- A strand that holds an object or has begun a statement on it holds a
handle of it. -/
theorem held_by_strand {m : Machine P} {x : Strand P} {o : ObjId} (mem : x ∈ m.strands)
    (holds : HeldLive.Holds x o) : 0 < handlesHeld m o := by
  have here : x ∈ m.strands.filter fun st => st.holding.contains o || st.mode.begun o :=
    List.mem_filter.mpr ⟨mem, by simpa using holds⟩
  have pos := List.length_pos_of_mem here
  rw [held_eq]
  unfold rest
  omega

variable [Code C P] {c : C} {env : Env} {m : Machine P} {a b : StepSource} {p p' u u' n : Machine P} {o : ObjId}

/-! ## Where a handle stays -/

theorem overlaps_of_covers {x y q : Place} (hx : x.covers q = true) (hy : y.covers q = true) :
    x.overlaps y = true := by
  obtain ⟨rx, lx⟩ := ov_covers_iff.mp hx
  obtain ⟨ry, ly⟩ := ov_covers_iff.mp hy
  show (x.covers y || y.covers x) = true
  rw [Bool.or_eq_true]
  exact (List.prefix_or_prefix_of_prefix lx ly).imp (fun l => ov_covers_iff.mpr ⟨ry.symm.trans rx, l⟩)
    fun l => ov_covers_iff.mpr ⟨rx.symm.trans ry, l⟩

/-- A place that holds a handle before a step holds it after the step, or
where the step beside it was taken alone: a write that covers the place is of
one of them only, and so is a change of the activation whose binding it is. -/
theorem handleStays (h : Beside c env a b p p' u u' n) {q : Place} (get : u.store.get? q = handleOf o) :
    u'.store.get? q = handleOf o ∨ n.store.get? q = handleOf o := by
  by_cases moved : StepSquare.Wrote (stepEvents u u') q ∨
      ∃ act name, q.root = .binding act name ∧ ¬ (act ∈ u.store.acts ↔ act ∈ u'.store.acts)
  · right
    have same : p.store.observe q = p'.store.observe q := by
      refine StepSquare.observes h.reach h.other ?_ fun act name root => Classical.byContradiction fun d => ?_
      · rintro ⟨e', he', y, ky, wy, cy⟩
        rcases moved with ⟨e, he, x, kx, wx, cx⟩ | ⟨act, name, root, d⟩
        · have := (h.apart e he e' he' x y kx ky (overlaps_of_covers cx cy)).1
          rw [wx] at this
          cases this
        · refine (h.spares.2 e' he').2.2.2.2.1 act (StepSquare.stepActs_of_changed d) name ?_
          unfold Event.names
          rw [ky]
          exact (ov_covers_iff.mp cy).1.symm.trans root
      · have mem : act ∈ p.stepActs p' b.concerns := StepSquare.stepActs_of_changed d
        rcases moved with ⟨e, he, x, kx, _, cx⟩ | ⟨act', name', root', d'⟩
        · refine h.names e he act mem name ?_
          unfold Event.names
          rw [kx]
          exact (ov_covers_iff.mp cx).1.symm.trans root
        · cases root.symm.trans root'
          exact h.acts (StepSquare.stepActs_of_changed d') mem
    exact same_handle (congrArg Prod.snd (h.flip (fun m => m.store.observe q) same.symm)).symm get
  · left
    have same : u.store.observe q = u'.store.observe q :=
      StepSquare.observes h.reachU h.step (fun w => moved (.inl w)) fun act name root =>
        Classical.byContradiction fun d => moved (.inr ⟨act, name, root, d⟩)
    exact same_handle (congrArg Prod.snd same) get

/-! ## The object lives -/

/-- The step neither creates object `o` nor ends its life. -/
def Lives (m n : Machine P) (o : ObjId) : Prop :=
  ∀ e ∈ stepEvents m n, e.kind ≠ .create o ∧ ∀ b, e.kind ≠ .endOfLife o b

theorem alive_of {m n : Machine P}
    (same : (n.obj? o).map (fun x => (x.kind, x.live)) = (m.obj? o).map (fun x => (x.kind, x.live)))
    (alive : HeldLive.Alive m o) : HeldLive.Alive n o := by
  obtain ⟨ob, look, live⟩ := alive
  have at_ : (n.obj? o).map (fun x => (x.kind, x.live)) = some (ob.kind, ob.live) := by
    rw [same, look]
    rfl
  obtain ⟨ob', look', e⟩ := Option.map_eq_some_iff.mp at_
  exact ⟨ob', look', (congrArg Prod.snd e).trans live⟩

theorem reachN (h : Beside c env a b p p' u u' n) : Reaches c env (Machine.start c) n := by
  rcases h.sides with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact h.reach.tail h.other
  · exact h.reach

theorem counted_at (premises : HandlePremises c env) (reach : Reaches c env.unordered (Machine.start c) m)
    (alive : HeldLive.Alive m o) : m.outstanding o = handlesHeld m o := by
  obtain ⟨ob, look, live⟩ := alive
  rw [outstanding_some look]
  exact premises.counted m reach o ob look live

theorem gains_loud {k : EvKind} (h : Guards.gains o k = true) : Guards.loud k = true := by
  cases k <;> first | rfl | cases h

theorem ends_eq (k : EvKind) : Guards.ends o k = (k == EvKind.handleEnd o) := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  constructor
  · intro h
    cases k <;> first | (cases h; done) | exact congrArg EvKind.handleEnd (of_decide_eq_true h)
  · rintro rfl
    exact Guards.self

theorem ends_countP : ((stepEvents u u').map (·.kind)).countP (Guards.ends o) = stepEnds u u' o := by
  rw [List.countP_map]
  exact congrArg (fun f => (stepEvents u u').countP f) (funext fun e => ends_eq e.kind)

/-- A strand's step that ends handles of an object that lives on lowers its
count by them. -/
theorem ends_balance {s : StrandId} (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u (.strand s) = some u') (quiet : ∀ k, ¬ Guards.RowAdds c u s k) (lives : Lives u u' o)
    (pos : 0 < stepEnds u u' o) :
    HeldLive.Alive u o ∧ HeldLive.Alive u' o ∧ u'.outstanding o + stepEnds u u' o = u.outstanding o := by
  have kept := (lifeKept reach step lives).1
  obtain ⟨adds, _, count⟩ := Guards.stepLog reach step
  cases look : u.obj? o with
  | none =>
    exfalso
    have gone : u'.obj? o = none := by
      rw [look] at kept
      exact Option.map_eq_none_iff.mp kept
    obtain ⟨k, es, e, t, _⟩ := StepOrders.stepTally (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
      step (by simp)
    have ends : stepEnds u u' o = es.count (.handleEnd o) := by
      rw [e]
      exact HandleCounts.stepEnds_of t o
    have balance := t.objects o
    have goneK : k.obj? o = none := by
      rw [e] at gone
      exact gone
    unfold StepCounts.endedOf at balance
    rw [look, goneK] at balance
    simp only [Option.map_none, Option.getD_none] at balance
    omega
  | some ob =>
    obtain ⟨ob', look', _, balance⟩ := count o ob look
    have gains : ((stepEvents u u').map (·.kind)).countP (Guards.gains o) = 0 := by
      refine Guards.none_counted fun k hk => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      cases g : Guards.gains o e.kind with
      | false => rfl
      | true =>
        obtain ⟨s', src, which⟩ := adds e he (gains_loud g)
        cases src
        rcases which with row | ⟨_, _, _, _, _, _, _, _, _, _, k⟩
        · exact (quiet _ row).elim
        · rw [k] at g
          cases g
    rw [gains, ends_countP] at balance
    have live : ob.live = true := by
      cases l : ob.live with
      | true => rfl
      | false =>
        have zero := (OtherStep.Inv.path reach (.start c)).dead o ob look l
        omega
    refine ⟨⟨ob, look, live⟩, alive_of kept ⟨ob, look, live⟩, ?_⟩
    rw [outstanding_some look', outstanding_some look]
    exact balance

/-- A step of a source other than the host's termination that ends handles of
an object that lives on is a strand's, adds none and does not end the
execution. -/
theorem ends_strand (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u a = some u')
    (live : a ≠ .terminate) (pos : 0 < stepEnds u u' o) :
    ∃ s k es, a = .strand s ∧ stepStrand c env u s = .next k es ∧ u' = commit k es ∧
      stepEnds u u' o = es.count (.handleEnd o) := by
  cases a with
  | terminate => exact absurd rfl live
  | host s =>
    exfalso
    simp only [stepAt] at step
    split at step
    · obtain ⟨k, e, t⟩ :=
        StepCounts.produceTally (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record step
      have ends : stepEnds u u' o = 0 := by
        rw [e]
        exact (HandleCounts.stepEnds_of t o).trans (HandleCounts.noHost o)
      omega
    · cases step
  | strand s =>
    have step : stepBy c env u s = some u' := step
    obtain ⟨k, es, raw⟩ := stepBy_next step
    have done := ReplaySteps.commitOf step raw
    refine ⟨s, k, es, rfl, raw, done, ?_⟩
    rw [done]
    exact StepOrders.handleEnds reach raw o

/-- A step that ends a handle does not end the execution. -/
theorem ends_calm (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u a = some u')
    (live : a ≠ .terminate) (pos : 0 < stepEnds u u' o) : ∀ e ∈ stepEvents u u', e.ending = false := by
  obtain ⟨s, k, es, rfl, raw, done, ends⟩ := ends_strand reach step live pos
  obtain ⟨_, calm, _⟩ := ends_shape raw (o := o) (by omega)
  have counted := (stepCountsFromEvents C P c env u u' _ reach step).2.2
  have one := (StepCounts.strandTally (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record raw).ends
  have total : u'.ends = k.ends + es.count .ending := congrArg Machine.ends done
  have none : es.count .ending = 0 := List.count_eq_zero.mpr calm
  have zero : (stepEvents u u').countP Event.ending = 0 := by omega
  intro e he
  simpa using List.countP_eq_zero.mp zero e he

/-- `ends_balance` of any source. -/
theorem ends_own (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u a = some u')
    (live : a ≠ .terminate) (lives : Lives u u' o) (pos : 0 < stepEnds u u' o) :
    u'.outstanding o + stepEnds u u' o = u.outstanding o := by
  obtain ⟨s, k, es, rfl, raw, _, ends⟩ := ends_strand reach step live pos
  exact (ends_balance reach step (ends_shape raw (o := o) (by omega)).1 lives pos).2.2

/-- An object with a handle keeps one over a step that ends its last handle at
most where it ends none. -/
theorem count_after (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u a = some u')
    (pos : 0 < u.outstanding o) (kept : 0 < stepEnds u u' o → 0 < u'.outstanding o) : 0 < u'.outstanding o := by
  by_cases ends : 0 < stepEnds u u' o
  · exact kept ends
  cases look : u.obj? o with
  | none => simp [Machine.outstanding, look] at pos
  | some ob =>
    obtain ⟨ob', look', _, balance⟩ := (Guards.stepLog reach step).2.2 o ob look
    rw [outstanding_some look] at pos
    rw [outstanding_some look']
    have none : ((stepEvents u u').map (·.kind)).countP (Guards.ends o) = stepEnds u u' o := ends_countP
    omega

/-! ## The handles a step finds beside another -/

/-- Beside a step that neither creates an object nor ends its life, one that
does neither finds the handles of it that it ends. -/
theorem ends_le (premises : HandlePremises c env) (h : Beside c env.unordered a b p p' u u' n)
    (mine : Lives u u' o) (theirs : Lives p p' o) (pos : 0 < stepEnds u u' o) :
    stepEnds u u' o ≤ n.outstanding o := by
  obtain ⟨s, k, es, rfl, raw, done, ends⟩ := ends_strand h.reachU h.step h.live pos
  · obtain ⟨quiet, _, x, look, shape⟩ := ends_shape raw (o := o) (by omega)
    obtain ⟨aliveU, aliveU', balance⟩ := ends_balance h.reachU h.step quiet mine pos
    have aliveN : HeldLive.Alive n o := alive_of
      (h.flip (fun m => (m.obj? o).map fun x => (x.kind, x.live)) (lifeKept h.reach h.other theirs).1) aliveU
    rw [counted_at premises (reachN h) aliveN]
    rcases shape with count | ⟨going', X, strands, same⟩
    · have short := (Guards.fine_reaches h.reachU x (List.mem_of_find?_eq_some look)).held
      have le : x.holding.count o ≤ 1 := List.nodup_iff_count.mp short o
      have there : n.strand? s = some x := (h.flip (fun m => m.strand? s) h.strand).trans look
      have holds : 0 < x.holding.count o := by omega
      have pos' := held_by_strand (List.mem_of_find?_eq_some there) (.inl (List.count_pos_iff.mp holds))
      omega
    · have strands' : u'.strands = Strands.setL u.strands X := by
        rw [done]
        exact strands
      have ended' : u'.ended = none := by
        rw [done]
        exact going'
      have same := rest_same (distinct_of_reaches h.reachU).strands look strands' same
        (StepSquare.going h.step) ended' o
      have before := counted_at premises h.reachU aliveU
      have after := counted_at premises (h.reachU.tail h.step) aliveU'
      have le := count_le (o := o) _ (Reachability.reached h.reachU).1.1
        (Reachability.reached (h.reachU.tail h.step)).1.1 (Reachability.reached (reachN h)).1.1 (Nat.le_refl _)
        fun q get => handleStays h get
      rw [held_eq] at before after ⊢
      omega

/-- An access of the row a strand's step executes is an access of the step. -/
theorem row_events {s : StrandId} (reach : Reaches c env (Machine.start c) u) (step : stepBy c env u s = some u')
    {x : Strand P} {f : Frame P} {fs : List (Frame P)} {t : Store} {evs : List RowEvent} {ctl : Control P}
    (look : u.strand? s = some x) (empty : x.pending = []) (mode : x.mode = .run) (frames : x.frames = f :: fs)
    (run : execRow x.reach (Code.rowAt c f.point f.act) u.store [] = .ok t evs ctl) {y : Access}
    (hy : y ∈ RowEvent.accesses evs) : ∃ e ∈ stepEvents u u', e.kind = .access ((rowStamp c u t x f fs ctl).access y) := by
  let stamp := rowStamp c u t x f fs ctl
  let running := windowStrand { x with steps := x.steps + 1 } fs ctl stamp.localBoundary
  have record := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  obtain ⟨k, es, act, rfl⟩ := ReplaySteps.rowNextOf step look empty mode frames run
  have base := Guards.emit_kinds ({ u with store := t } : Machine P) x.id (stamp.kinds evs) record
  have noted := Guards.noted (RowEvent.accesses evs)
    (({ u with store := t } : Machine P).emit x.id (stamp.kinds evs))
  have row : Guards.kinds (u.afterStampedRow x.id t evs stamp) =
      Guards.kinds u ++ stamp.kinds evs := by
    rw [Machine.afterStampedRow_eq]
    refine Eq.trans ?_ base
    exact congrArg (fun l : Array Event => l.toList.map (·.kind)) noted.1
  have recorded : (u.afterStampedRow x.id t evs stamp).record = true := by
    rw [Machine.afterStampedRow_eq]
    exact noted.2.1.trans ((Guards.Log.emit_record _ _ _).trans record)
  obtain ⟨ks, d, _⟩ := Guards.controlLog (st := running) mode
    (Guards.fine_reaches reach x (List.mem_of_find?_eq_some look)).held frames act
  have all : Guards.kinds (commit k es) = Guards.kinds u ++ (stamp.kinds evs ++ ks) := by
    rw [← List.append_assoc, ← row]
    exact d.log recorded
  have kind : EvKind.access (stamp.access y) ∈ (stepEvents u (commit k es)).map (·.kind) := by
    rw [Guards.step_kinds all]
    exact List.mem_append_left _ (stamp.mem.mpr ⟨y, hy, rfl⟩)
  obtain ⟨e, he, k⟩ := List.mem_map.mp kind
  exact ⟨e, he, k⟩

/-- A frame selects a handle at a place it reads. -/
theorem selected_read {s : Store} {st : Strand P} {f : Frame P} {source : Place → Prop}
    (h : SelectsHandle s st f source o) : ∃ q w, source q ∧ s.get? q = some w ∧ o ∈ w.handleList := by
  cases h with
  | selected read _ get has _ => exact ⟨_, _, read, get, has⟩
  | frozen _ read _ get has => exact ⟨_, _, read, get, has⟩

theorem use_cases {k : EvKind} {v : Bool} (use : k.objectUse = some (o, v)) :
    Guards.loud k = true ∨ k = .create o ∨ (∃ b, k = .endOfLife o b) ∨ k = .handleEnd o ∨
      k = .close o ∨ k = .atomicEnd o := by
  cases k <;> first
    | (cases use; done)
    | (cases use; exact .inl rfl)
    | (cases use; exact .inr (.inl rfl))
    | (cases use; exact .inr (.inr (.inl ⟨_, rfl⟩)))
    | (cases use; exact .inr (.inr (.inr (.inl rfl))))
    | (cases use; exact .inr (.inr (.inr (.inr (.inl rfl)))))
    | (cases use; exact .inr (.inr (.inr (.inr (.inr rfl)))))

/-- A step that uses an object without creating it, ending its life or ending
a handle of it reads a handle of it in the store or is of the atomic statement
its strand has begun on it. -/
theorem use_source (premises : HandlePremises c env) (reach : Reaches c env.unordered (Machine.start c) u)
    (step : stepAt c env.unordered u a = some u') (mine : Lives u u' o) (pos : ¬ 0 < stepEnds u u' o)
    {e : Event} (he : e ∈ stepEvents u u') {v : Bool} (use : e.kind.objectUse = some (o, v)) :
    (∃ q w, u.store.get? q = some w ∧ o ∈ w.handleList ∧
      ∃ e' ∈ stepEvents u u', ∃ y, e'.kind = .access y ∧ y.place.covers q = true) ∨
      ∃ x, u.strand? a.concerns = some x ∧ HeldLive.Holds x o := by
  obtain ⟨adds, paired, _⟩ := Guards.stepLog reach step
  have noEnd : EvKind.handleEnd o ∉ (stepEvents u u').map (·.kind) := by
    intro mem
    obtain ⟨e', he', k⟩ := List.mem_map.mp mem
    exact pos (List.countP_pos_iff.mpr ⟨e', he', by rw [k]; exact beq_self_eq_true _⟩)
  have here : e.kind ∈ (stepEvents u u').map (·.kind) := List.mem_map.mpr ⟨e, he, rfl⟩
  have loud : Guards.loud e.kind = true := by
    rcases use_cases use with l | k | ⟨b', k⟩ | k | k | k
    · exact l
    · exact absurd k (mine e he).1
    · exact absurd k ((mine e he).2 b')
    · rw [k] at here
      exact absurd here noEnd
    · rw [k] at here
      exact absurd (paired o (.inl here)) noEnd
    · rw [k] at here
      exact absurd (paired o (.inr here)) noEnd
  obtain ⟨s, src, which⟩ := adds e he loud
  subst src
  rcases which with ⟨x, f, fs, t, evs, ctl, look, empty, mode, frames, run, adds⟩ |
      ⟨x, _, hd, seen, next, look, mode, _, named, _, k⟩
  · left
    have by_ : stepBy c env.unordered u s = some u' := step
    have id : x.id = s := ReplaySteps.foundId look
    have sources := (premises.sourced u' (reach.tail step)).1 u x f fs t evs ctl
      ⟨reach, u', by rw [id]; exact by_, .refl _⟩ (List.mem_of_find?_eq_some look) mode empty frames run
    have selects : SelectsHandle u.store x f (ReadIn (RowEvent.accesses evs)) o := by
      have chosen := sources.2.2.2.1
      rcases adds with ⟨i, _, _, rfl, k⟩ | ⟨_, _, _, rfl, i, named, k⟩
      · rw [k] at use
        cases use
        exact chosen
      · rw [k] at use
        cases use
        exact (chosen _ named).1
    obtain ⟨q, w, read, get, has⟩ := selected_read selects
    obtain ⟨e', he', k'⟩ := row_events reach step look empty mode frames run read
    exact ⟨q, w, get, has, e', he', _, k', ov_covers_refl q⟩
  · right
    rw [k] at use
    cases use
    exact ⟨x, look, .inr (by rw [mode]; exact List.contains_iff_mem.mpr named)⟩

/-- An object the store holds a handle of counts one. -/
theorem counts_stored (premises : HandlePremises c env) (reach : Reaches c env.unordered (Machine.start c) m)
    {q : Place} {w : Held} (get : m.store.get? q = some w) (has : o ∈ w.handleList) : 0 < m.outstanding o := by
  obtain ⟨w', mem, there⟩ := Store.handleAtRoot get has
  have alive : HeldLive.Alive m o := premises.stored m reach (q.root, w') mem o there
  have stored := count_pos get has
  rw [counted_at premises reach alive, held_eq]
  omega

/-- An object a strand holds through an atomic statement counts a handle. -/
theorem counts_begun (premises : HandlePremises c env) (reach : Reaches c env.unordered (Machine.start c) m)
    {s : StrandId} {x : Strand P} (look : m.strand? s = some x) (holds : HeldLive.Holds x o) :
    0 < m.outstanding o := by
  have mem := List.mem_of_find?_eq_some look
  have alive := HeldLive.All.along reach (.start c) (fun w to _ => premises.counted w to) (.initial c) x mem o holds
  rw [counted_at premises reach alive]
  exact held_by_strand mem holds

/-- An object that a step uses and neither creates nor ends the life of has a
handle where the step is taken. -/
theorem uses_here (premises : HandlePremises c env) (reach : Reaches c env.unordered (Machine.start c) u)
    (step : stepAt c env.unordered u a = some u') (live : a ≠ .terminate) (mine : Lives u u' o)
    {e : Event} (he : e ∈ stepEvents u u') {v : Bool} (use : e.kind.objectUse = some (o, v)) :
    0 < u.outstanding o := by
  by_cases pos : 0 < stepEnds u u' o
  · have := ends_own reach step live mine pos
    omega
  rcases use_source premises reach step mine pos he use with ⟨q, w, get, has, _⟩ | ⟨x, look, holds⟩
  · exact counts_stored premises reach get has
  · exact counts_begun premises reach look holds

/-- Of an object that neither of two steps beside each other creates or ends
the life of, a step that uses it finds a handle where the other was taken, and
as many as it ends. -/
theorem uses_handle (premises : HandlePremises c env) (h : Beside c env.unordered a b p p' u u' n)
    (mine : Lives u u' o) (theirs : Lives p p' o) {e : Event} (he : e ∈ stepEvents u u') {v : Bool}
    (use : e.kind.objectUse = some (o, v)) : 0 < n.outstanding o ∧ stepEnds u u' o ≤ n.outstanding o := by
  by_cases pos : 0 < stepEnds u u' o
  · have le := ends_le premises h mine theirs pos
    exact ⟨Nat.lt_of_lt_of_le pos le, le⟩
  refine ⟨?_, Nat.le_trans (Nat.le_of_not_lt pos) (Nat.zero_le _)⟩
  rcases use_source premises h.reachU h.step mine pos he use with
    ⟨q, w, get, has, e', he', y, k', over⟩ | ⟨x, look, holds⟩
  · have same : p'.store.get? q = p.store.get? q := (h.place he' k').2.2 q over
    exact counts_stored premises (reachN h) ((h.flip (fun m => m.store.get? q) same).trans get) has
  · exact counts_begun premises (reachN h) ((h.flip (fun m => m.strand? a.concerns) h.strand).trans look) holds

end Kernel.HandleRoom
