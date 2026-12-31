module

public import Whitefoot.OwnProofs.Common
public import Whitefoot.ConcurrencyProof.StandingFrames
public import Whitefoot.ConcurrencyProof.MemberLineage.Launch
public import Whitefoot.LaunchViewsProof

/-! # The source of a new member's index

The child counter advances with the member index even in an in-order run.
A new record therefore cannot cover a previously standing frame. -/

@[expose] public section


namespace Kernel.WaitOrigins

open Lineage FrameReach LaunchViews

variable {P C : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
  {o y : StrandId} {k : MemberKey} {src : StepSource}

structure Batch (o : StrandId) (site i len : Nat) (taken : Bool) (m n : Machine P) : Prop where
  count : (n.counts o).started = (m.counts o).started + len
  added : ∀ d ∈ n.members, d ∈ m.members ∨ Recorded o (m.counts o).started len site i taken d

theorem Batch.nil (o : StrandId) (site i : Nat) (taken : Bool) (m : Machine P) :
    Batch o site i 0 taken m m := ⟨rfl, fun _ h => .inl h⟩

theorem Batch.cons {site i len : Nat} {taken : Bool} {u : Machine P}
    (rest : Batch o site (i+1) len taken u n)
    (count : (u.counts o).started = (m.counts o).started + 1)
    (more : u.members = m.members ++ [(o ++ [(m.counts o).started], ⟨o, site, i, taken⟩)]) :
    Batch o site i (len+1) taken m n := by
  refine ⟨by rw [rest.count, count]; omega, ?_⟩
  intro d hd
  rw [Recorded.cons]
  rcases rest.added d hd with old | new
  · rw [more] at old
    rcases List.mem_append.mp old with old | first
    · exact .inl old
    · exact .inr (.inl (List.mem_singleton.mp first))
  · rw [count] at new
    exact .inr (.inr new)

private theorem taken (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (es : List (P × List (String × Held))) (i : Nat) (m : Machine P),
      Batch o site i es.length true m (startMembers m s o site cells r i es).1
  | [], i, m => .nil o site i true m
  | (p, args) :: es, i, m => by
    rw [startMembers_cons]
    refine (taken s o site cells r es (i+1) (startNext m s o site cells r i p args)).cons ?_ ?_
    · rw [FrameReach.startNext_counts, ite_eq_left rfl]
    · exact FrameSample.emit_members _ _ _

private theorem ordered (o : StrandId) (site : Nat) :
    ∀ (es : List (P × List (String × Held))) (i : Nat) (m : Machine P),
      Batch o site i es.length false m (inOrderMembers m o site i es).1
  | [], i, m => .nil o site i false m
  | (p, args) :: es, i, m => by
    rw [inOrderMembers_cons]
    refine (ordered o site es (i+1) (inOrderNext m o site i args)).cons ?_ rfl
    rw [inOrderNext_counts, ite_eq_left rfl]

theorem Batch.emit {site i len : Nat} {taken : Bool} (a : Batch o site i len taken m n)
    (s : StrandId) (ks : List EvKind) : Batch o site i len taken m (n.emit s ks) := by
  refine ⟨by rw [StepWalk.counts_emit, a.count], ?_⟩
  rw [FrameSample.emit_members]
  exact a.added

private theorem overlap {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {es : List (P × List (String × Held))} {cs : List Cell} {q : P} {as : List Access}
    {eff e : List Effect}
    (h : applyControl env m st f fs (.overlap es cs q) as eff = .next n e) :
    ∃ b, Batch f.origin (m.counts f.origin).sites 0 es.length b m n := by
  let u := m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }
  have same : (u.counts f.origin).started = (m.counts f.origin).started := by
    unfold u
    rw [countsSet, ite_eq_left rfl]
  unfold applyControl at h
  dsimp only at h
  split at h
  · cases h
    have a := taken st.id f.origin (m.counts f.origin).sites cs st.reach es 0 u
    exact ⟨true, a.count.trans (by rw [same]), fun d hd => by rw [← same]; exact a.added d hd⟩
  · cases h
    have a := ordered f.origin (m.counts f.origin).sites es 0 u
    let fs := (inOrderMembers u f.origin (m.counts f.origin).sites 0 es).2
    have a := a.emit st.id ((fs.zip es).flatMap fun (g, (_, args)) => bindEvents g.act args)
    exact ⟨false, a.count.trans (by rw [same]), fun d hd => by rw [← same]; exact a.added d hd⟩

/-- The new child has the number of its entry in the list, and that number
has already been charged to the parent. -/
theorem fresh (step : stepAt c env m src = some n) (mem : (y,k) ∈ n.members) (new : (y,k) ∉ m.members) :
    ∃ st f es cs q, src = .strand st.id ∧ AtSite c m st f es cs q ∧
      k.origin = f.origin ∧ k.site = (m.counts f.origin).sites ∧
      y = f.origin ++ [(m.counts f.origin).started + k.index] ∧
      (m.counts f.origin).started + k.index < (n.counts f.origin).started ∧ n.ended = m.ended := by
  rcases stepAt_launches step with ⟨_, _, same⟩ | ⟨st, f, es, cs, q, rfl, site, _⟩
  · exact (new (same ▸ mem)).elim
  refine ⟨st, f, es, cs, q, rfl, site, ?_⟩
  obtain ⟨look, empty, mode, ⟨fs, frames⟩, t, evs, row⟩ := site
  obtain ⟨u, e, control, rfl⟩ := ReplaySteps.rowNextOfPlain
    (show stepBy c env m st.id = some n from step) look empty mode frames row rfl
  obtain ⟨b, batch⟩ := overlap control
  have kept : (ReplaySteps.rowMachine m st.id t evs).kept = m.kept :=
    ((EndOf.noteClaims_kept _ _).trans (EndOf.emit_kept _ _ _)).trans rfl
  have old : (y,k) ∉ (ReplaySteps.rowMachine m st.id t evs).members := by
    rw [Machine.members_of_kept kept]
    exact new
  obtain ⟨i, lt, eq⟩ := (batch.added _ mem).resolve_left old
  rw [ReplaySteps.rowMachine_counts, Nat.zero_add] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  refine ⟨rfl, rfl, rfl, ?_, (EndOf.overlap_kept control).1.trans (Machine.ended_of_kept kept)⟩
  change (m.counts f.origin).started + i < (u.counts f.origin).started
  rw [batch.count, ReplaySteps.rowMachine_counts]
  exact Nat.add_lt_add_left lt _

theorem reserved (reach : Reaches c env (Machine.start c) m) :
    ∀ d ∈ m.members, Reserved m d.1 := by
  refine reaches_invariant (fun u => ∀ d ∈ u.members, Reserved u d.1) ?_ ?_ reach
  · intro d hd
    simp [Machine.start, Machine.startAt] at hd
  · rintro a b z before ih step ⟨x, key⟩ mem
    have inv := FrameStep.inv_reaches before (FrameStep.inv_start c)
    have grow := (FrameStep.stepAt_rel inv step).grow
    by_cases old : (x,key) ∈ a.members
    · exact FrameStep.reservedGrow (ih _ old) fun t => (grow t).2
    obtain ⟨st, f, _, _, _, _, site, _, _, rfl, lt, _⟩ := fresh step mem old
    obtain ⟨look, _, _, ⟨_, frames⟩, _⟩ := site
    have used := inv.frames st (List.mem_of_find?_eq_some look) f (by rw [frames]; exact List.mem_cons_self)
    exact FrameStep.reservedChild (FrameStep.reservedGrow used fun t => (grow t).2) lt

theorem earlier (step : stepAt c env m src = some n) (act : ActId) (alive : act ∈ m.store.acts)
    (reach : Reaches c env (Machine.start c) m) (mem : (y,k) ∈ n.members) (pre : y <+: act.1) :
    (y,k) ∈ m.members := by
  apply Classical.byContradiction
  intro new
  obtain ⟨_, f, _, _, _, _, _, _, _, rfl, _, _⟩ := fresh step mem new
  have lt := ((struct_reaches reach).inv.acts act alive).2 f.origin _ pre
  omega

end Kernel.WaitOrigins
