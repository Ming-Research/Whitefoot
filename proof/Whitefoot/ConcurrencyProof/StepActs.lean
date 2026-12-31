module

public import Whitefoot.ConcurrencyProof.FrameReads
public import Whitefoot.ConcurrencyProof.StrandOrigins

/-! # The activations a step begins, ends and leaves

At a reached machine the activation of each frame of each strand exists
(`frameActivationsExist`), from the invariant of `StrandOrigins.lean`.

`Begins` says what a step does to the activations by the counts it raises:
each number by which it raised its origin's count of activations or of starts
is an activation it began (`begun_exist`), and it begins no other and ends
only one it drops. It is one instance of the walk over every kind of step
(`StepWalk.lean`).

So two machines that agree on what a step reads compare the same activations
over it (`stepActs_same`), given that the step is taken alike
(`FrameRepeats`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

/-- The activation of every frame of every strand of a reached machine
exists. -/
theorem frameActivationsExist : FrameActivationsExist := by
  intro C P _ c env m s st reach hs f hf
  exact StrandOrigins.frameLive reach hs hf

namespace StepActs

open FrameStep FrameReads

variable {P : Type} {a m n m' n' : Machine P} {s : StrandId} {o : StrandId} {act : ActId}

/-! ## Operations that begin and end no activation -/

/-- `n` has the counts and the activations of `m`. -/
def Even (m n : Machine P) : Prop := n.origins = m.origins ∧ n.store.acts = m.store.acts

theorem Even.refl (m : Machine P) : Even m m := ⟨rfl, rfl⟩

theorem Even.trans {u : Machine P} (h : Even m n) (k : Even n u) : Even m u := ⟨k.1.trans h.1, k.2.trans h.2⟩

theorem Even.counts (h : Even m n) (o : StrandId) : n.counts o = m.counts o := by
  unfold Machine.counts
  rw [h.1]

theorem even_emit (m : Machine P) (y : StrandId) (ks : List EvKind) : Even m (m.emit y ks) :=
  ⟨ReplaySteps.emitOrigins _ _ _, by rw [Machine.emit_store]⟩

theorem even_write {y : StrandId} {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite m y hs p v = .ok n) : Even m n := by
  refine ⟨?_, ReplayEffects.lifecycleWrite_acts ok⟩
  simp only [lifecycleWrite] at ok
  split at ok
  · cases ok
    exact ReplaySteps.emitOrigins _ _ _
  · cases ok

theorem even_create {y : StrandId} {hs : List ObjId} {x : ObjId} {k : ObjKind} {w : Owned → List ObjId}
    {v : Owned} {p : Place} (ok : Kernel.create m y hs x k w v p = .ok n) : Even m n := by
  refine ⟨?_, ReplayEffects.create_acts ok⟩
  simp only [Kernel.create] at ok
  exact (even_write ok).1.trans (ReplaySteps.emitOrigins _ _ _)

theorem even_share {y : StrandId} {hs : List ObjId} {x : ObjId} {p : Place}
    (ok : Kernel.share m y hs x p = .ok n) : Even m n := by
  obtain ⟨ob, _, _, ok⟩ : ∃ ob, m.obj? x = some ob ∧ (ob.handles != 0) = true ∧
      lifecycleWrite ((m.setObj x { ob with handles := ob.handles + 1 }).emit y [.share x]) y hs p
        (.owned (.handle x)) = .ok n := by
    unfold Kernel.share at ok
    split at ok
    · rename_i ob ho
      split at ok
      · rename_i live
        exact ⟨ob, ho, live, ok⟩
      · cases ok
    · cases ok
  exact (show Even m _ from even_emit (m.setObj x _) y [.share x]).trans (even_write ok)

theorem even_begin {y : StrandId} {x : ObjId} (ok : beginStatement m y x = .ok n) : Even m n := by
  refine ⟨?_, (StrandOrigins.calm_begin ok).2⟩
  simp only [beginStatement] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact ReplaySteps.emitOrigins _ _ _)

theorem even_begins {y : StrandId} {xs : List ObjId} (ok : beginStatements m y xs = .ok n) : Even m n :=
  beginStatements_keeps (R := fun u => Even m u) (fun _ kept one => kept.trans (even_begin one)) (.refl _) ok

theorem even_complete {y : StrandId} : ∀ {is : List ObjId} {m n : Machine P} {ps : List Pending},
    completeStatement m y is = .ok (n, ps) → Even m n
  | [], m, n, ps, ok => by
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact .refl _
  | i :: is, m, n, ps, ok => by
    cases h1 : endHandle (m.emit y [.atomicEnd i]) y i none with
    | error e => simp [completeStatement, h1] at ok
    | ok r1 =>
      obtain ⟨m1, p⟩ := r1
      cases h2 : completeStatement m1 y is with
      | error e => simp [completeStatement, h1, h2] at ok
      | ok r2 =>
        obtain ⟨m2, q⟩ := r2
        simp only [completeStatement, h1, h2, Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact ((even_emit m y _).trans (ReplaySteps.endHandleMoves h1)).trans (even_complete h2)

theorem even_close {y : StrandId} {hs : List ObjId} {h d : Place} {ps : List Pending}
    (ok : Kernel.close m y hs h d = .ok (n, ps)) : Even m n := by
  refine ⟨?_, (StrandOrigins.calm_close ok).1.2⟩
  simp only [Kernel.close] at ok
  split at ok
  · exact (ReplaySteps.endHandleMoves ok).1.trans (ReplaySteps.emitOrigins _ _ _)
  · cases ok
  · cases ok

theorem even_reduceCell {y : StrandId} {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell m y r acts cl = .ok n) : Even m n := by
  simp only [reduceCell] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | exact (even_emit _ _ _).trans (even_write ok)
    | (cases ok; exact even_emit _ _ _)

theorem even_reduceCells {y : StrandId} {r : StrandReach} {acts : List ActId} {cells : List Cell} {m n : Machine P}
    {i : Nat} (ok : reduceCells m y r acts i cells = .ok n) : Even m n :=
  reduceCells_keeps (R := Even m) ok (fun _ _ => even_emit _ _ _)
    (fun _ _ _ _ h first => h.trans (even_reduceCell first))

theorem even_results {y : StrandId} {r : StrandReach} :
    ∀ {ids : List StrandId} {m n : Machine P}, joinResults m y r ids = .ok n → Even m n
  | [], m, n, ok => by
    simp only [joinResults, Except.ok.injEq] at ok
    rw [ok]
    exact .refl _
  | i :: is, m, n, ok => by
    simp only [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact even_results ok
      | (rename_i hw; exact (even_write hw).trans (even_results ok))

/-! ## The activations the raised counts number -/

/-- The activation is one origin `o` numbers between the counts `k` and `k'`:
of its own, or the first of a strand it starts. -/
def Born (o : StrandId) (k k' : Counts) (act : ActId) : Prop :=
  (act.1 = o ∧ k.acts ≤ act.2 ∧ act.2 < k'.acts) ∨
    ∃ i, k.started ≤ i ∧ i < k'.started ∧ act = (o ++ [i], 0)

namespace Born

variable {k k' k'' : Counts}

theorem congr (acts : k''.acts = k'.acts) (started : k''.started = k'.started) (h : Born o k k' act) :
    Born o k k'' act := by
  unfold Born at h ⊢
  rw [acts, started]
  exact h

theorem split (h : Born o k k'' act) : Born o k k' act ∨ Born o k' k'' act := by
  rcases h with ⟨e, lo, hi⟩ | ⟨i, lo, hi, e⟩
  · rcases Nat.lt_or_ge act.2 k'.acts with lt | ge
    · exact .inl (.inl ⟨e, lo, lt⟩)
    · exact .inr (.inl ⟨e, ge, hi⟩)
  · rcases Nat.lt_or_ge i k'.started with lt | ge
    · exact .inl (.inr ⟨i, lo, lt, e⟩)
    · exact .inr (.inr ⟨i, ge, hi, e⟩)

theorem low (h : Born o k' k'' act) (acts : k.acts ≤ k'.acts) (started : k.started ≤ k'.started) :
    Born o k k'' act := by
  rcases h with ⟨e, lo, hi⟩ | ⟨i, lo, hi, e⟩
  · exact .inl ⟨e, Nat.le_trans acts lo, hi⟩
  · exact .inr ⟨i, Nat.le_trans started lo, hi, e⟩

theorem high (h : Born o k k' act) (acts : k'.acts ≤ k''.acts) (started : k'.started ≤ k''.started) :
    Born o k k'' act := by
  rcases h with ⟨e, lo, hi⟩ | ⟨i, lo, hi, e⟩
  · exact .inl ⟨e, lo, Nat.lt_of_lt_of_le hi acts⟩
  · exact .inr ⟨i, lo, Nat.lt_of_lt_of_le hi started, e⟩

theorem none (h : Born o k k act) : False := by
  rcases h with ⟨_, lo, hi⟩ | ⟨i, lo, hi, _⟩ <;> omega

theorem call (acts : k'.acts = k.acts + 1) (started : k'.started = k.started) :
    Born o k k' act ↔ act = (o, k.acts) := by
  constructor
  · rintro (⟨e, lo, hi⟩ | ⟨i, lo, hi, _⟩)
    · exact Prod.ext e (show act.2 = k.acts by omega)
    · omega
  · rintro rfl
    exact .inl ⟨rfl, Nat.le_refl _, by rw [acts]; exact Nat.lt_succ_self _⟩

theorem start (acts : k'.acts = k.acts) (started : k'.started = k.started + 1) :
    Born o k k' act ↔ act = (o ++ [k.started], 0) := by
  constructor
  · rintro (⟨_, lo, hi⟩ | ⟨i, lo, hi, e⟩)
    · omega
    · rw [e, show i = k.started by omega]
  · rintro rfl
    exact .inr ⟨_, Nat.le_refl _, by rw [started]; exact Nat.lt_succ_self _, rfl⟩

/-- No machine has such an activation before the counts rise. -/
theorem fresh (h : Born o (m.counts o) k' act) : ¬ Allocated m act := by
  rintro ⟨below, reserved⟩
  rcases h with ⟨e, lo, _⟩ | ⟨i, lo, _, rfl⟩
  · rw [e] at below
    omega
  · have : i < (m.counts o).started := reserved o i (List.prefix_refl _)
    omega

end Born

/-- What strand `s`'s step from `a` has done to the activations at `m`. -/
structure Begins (s : StrandId) (a m : Machine P) : Prop where
  grow : (a.counts (a.originOf s)).acts ≤ (m.counts (a.originOf s)).acts ∧
    (a.counts (a.originOf s)).started ≤ (m.counts (a.originOf s)).started
  new : ∀ act ∈ m.store.acts, act ∈ a.store.acts ∨
    Born (a.originOf s) (a.counts (a.originOf s)) (m.counts (a.originOf s)) act
  made : ∀ act, Born (a.originOf s) (a.counts (a.originOf s)) (m.counts (a.originOf s)) act →
    act ∈ m.store.acts ∨ Drops a s act
  kept : ∀ act ∈ a.store.acts, act ∈ m.store.acts ∨ Drops a s act

namespace Begins

theorem refl (s : StrandId) (a : Machine P) : Begins s a a :=
  ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, fun _ h => .inl h, fun _ h => h.none.elim, fun _ h => .inl h⟩

theorem same (h : Begins s a m) (list : n.store.acts = m.store.acts)
    (acts : (n.counts (a.originOf s)).acts = (m.counts (a.originOf s)).acts)
    (started : (n.counts (a.originOf s)).started = (m.counts (a.originOf s)).started) : Begins s a n := by
  refine ⟨by rw [acts, started]; exact h.grow, fun act ha => ?_, fun act b => ?_, fun act ha => ?_⟩
  · rw [list] at ha
    exact (h.new act ha).imp id (Born.congr acts started)
  · rw [list]
    exact h.made act (b.congr acts.symm started.symm)
  · rw [list]
    exact h.kept act ha

theorem even (h : Begins s a m) (e : Even m n) : Begins s a n :=
  h.same e.2 (by rw [e.counts]) (by rw [e.counts])

theorem recount (h : Begins s a m) (ho : a.originOf s = o) {k : Counts} (acts : k.acts = (m.counts o).acts)
    (started : k.started = (m.counts o).started) : Begins s a (m.setCounts o k) := by
  subst ho
  exact h.same rfl (by rw [StepWalk.counts_setCounts]; exact acts)
    (by rw [StepWalk.counts_setCounts]; exact started)

theorem drop (h : Begins s a m) (d : Drops a s act) : Begins s a (m.dropActivation act) := by
  have either : ∀ x, x ∈ m.store.acts → x ∈ (m.dropActivation act).store.acts ∨ Drops a s x := by
    intro x hx
    by_cases e : x = act
    · exact .inr (e ▸ d)
    · exact .inl (mem_drop.mpr ⟨hx, e⟩)
  exact ⟨h.grow, fun x hx => h.new x (mem_drop.mp hx).1, fun x b => (h.made x b).elim (either x) .inr,
    fun x hx => (h.kept x hx).elim (either x) .inr⟩

/-- One activation more, the only one the raised counts number. -/
theorem next (h : Begins s a m) (list : n.store.acts = act :: m.store.acts)
    (acts : (m.counts (a.originOf s)).acts ≤ (n.counts (a.originOf s)).acts)
    (started : (m.counts (a.originOf s)).started ≤ (n.counts (a.originOf s)).started)
    (only : ∀ x, Born (a.originOf s) (m.counts (a.originOf s)) (n.counts (a.originOf s)) x ↔ x = act) :
    Begins s a n := by
  have keep : ∀ x, x ∈ m.store.acts → x ∈ n.store.acts := fun x hx => by
    rw [list]
    exact List.mem_cons_of_mem _ hx
  refine ⟨⟨Nat.le_trans h.grow.1 acts, Nat.le_trans h.grow.2 started⟩, fun x hx => ?_, fun x b => ?_,
    fun x hx => (h.kept x hx).imp (keep x) id⟩
  · rw [list] at hx
    rcases List.mem_cons.mp hx with e | hx
    · exact .inr (((only x).mpr e).low h.grow.1 h.grow.2)
    · exact (h.new x hx).imp id fun b => b.high acts started
  · rcases b.split (k' := m.counts (a.originOf s)) with b | b
    · exact (h.made x b).imp (keep x) id
    · rw [(only x).mp b, list]
      exact .inl List.mem_cons_self

theorem call (h : Begins s a m) (ho : a.originOf s = o) (list : n.store.acts = (o, (m.counts o).acts) :: m.store.acts)
    (acts : (n.counts o).acts = (m.counts o).acts + 1) (started : (n.counts o).started = (m.counts o).started) :
    Begins s a n := by
  subst ho
  exact h.next list (by omega) (by omega) fun _ => Born.call acts started

theorem start (h : Begins s a m) (ho : a.originOf s = o)
    (list : n.store.acts = (o ++ [(m.counts o).started], 0) :: m.store.acts)
    (acts : (n.counts o).acts = (m.counts o).acts)
    (started : (n.counts o).started = (m.counts o).started + 1) : Begins s a n := by
  subst ho
  exact h.next list (by omega) (by omega) fun _ => Born.start acts started

theorem launch (ho : a.originOf s = o) (y : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat), Begins s a m →
      Begins s a (startMembers m y o site cells r i entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [startMembers_cons]
    refine launch ho y site cells r rest _ (i + 1) (h.start ho (StrandOrigins.startNext_acts _ _ _ _ _ _ _ _ _) ?_
      (StrandOrigins.startNext_counts _ _ _ _ _ _ _ _ _))
    unfold startNext
    rw [StepWalk.counts_emit]
    unfold startBase
    rw [StepWalk.counts_setCounts]

theorem inOrder (ho : a.originOf s = o) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat), Begins s a m →
      Begins s a (inOrderMembers m o site i entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [inOrderMembers_cons]
    refine inOrder ho site rest _ (i + 1) (h.start ho (n := inOrderNext m o site i args) (bindArgs_roots _ _ _).1
      ?_ ?_)
    · simp only [inOrderNext, StepWalk.counts_setCounts]
    · simp only [inOrderNext, StepWalk.counts_setCounts]

end Begins

/-- Every kind of step begins the activations its counts number. -/
theorem actsWalk {C : Type} [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (Begins (P := P) s) where
  pending := by
    intro a n x st p es h hs ok hid hp _ _ _ _
    cases p with
    | release q w =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      rename_i ran
      cases ok
      exact (h.even (ReplaySteps.releaseMoves ran)).even ⟨rfl, rfl⟩
    | endOfLife o r =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      rename_i ran
      cases ok
      exact (h.even (ReplaySteps.endOfLifeMoves ran)).even ⟨rfl, rfl⟩
    | drop act =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      cases ok
      exact ((h.even (even_emit _ _ _)).drop ⟨x, hs, .inl ⟨_, hp⟩⟩).even ⟨rfl, rfl⟩
  row := by
    intro a r code t evs ctl y h ok _
    obtain ⟨_, _, acts, _⟩ := rowAlike (b := a.store) code ok fun _ _ => ⟨⟨rfl, Iff.rfl⟩, rfl⟩
    obtain ⟨os, e⟩ := noteClaims_objects (RowEvent.accesses evs)
      (({ a with store := t } : Machine P).emit y (evs.map RowEvent.toEvKind))
    rw [e]
    refine h.even ⟨ReplaySteps.emitOrigins _ _ _, ?_⟩
    show (Machine.emit _ _ _).store.acts = _
    rw [Machine.emit_store]
    exact acts
  set := fun h _ _ _ _ _ _ _ _ => h.even ⟨rfl, rfl⟩
  emit := fun h _ _ => h.even (even_emit _ _ _)
  ended := fun h => h.even ⟨rfl, rfl⟩
  drop := fun h d _ => h.drop d
  write := fun h ok _ => h.even (even_write ok)
  counts := fun h ho acts started _ => h.recount ho acts started
  call := by
    intro a m y o args h ho _
    refine h.call ho (n := StrandOrigins.begun m y o args) (StrandOrigins.begun_facts m y o args).2 ?_ ?_
    · unfold StrandOrigins.begun
      rw [StepWalk.counts_setCounts]
    · unfold StrandOrigins.begun
      rw [StepWalk.counts_setCounts]
  start := by
    intro a m y o entry args dest walk h ho _ _
    refine h.start ho (n := StrandOrigins.startOne m y o entry args dest walk) ?_ ?_ ?_
    · unfold StrandOrigins.startOne
      rw [Machine.emit_store]
      exact (bindArgs_roots _ _ _).1
    · unfold StrandOrigins.startOne
      rw [StepWalk.counts_emit, StepWalk.counts_setCounts]
    · unfold StrandOrigins.startOne
      rw [StepWalk.counts_emit, StepWalk.counts_setCounts]
  launch := fun h ho _ => Begins.launch ho _ _ _ _ _ _ _ h
  inOrder := fun h ho _ => Begins.inOrder ho _ _ _ _ h
  create := fun h ho ok _ _ _ => (h.even (even_create ok)).recount ho (by simp [StepWalk.create_counts ok])
    (by simp [StepWalk.create_counts ok])
  share := fun h ok _ _ => h.even (even_share ok)
  close := fun h ok _ _ _ _ _ _ _ _ _ _ => (h.even (even_close ok)).even ⟨rfl, rfl⟩
  begin := fun h ok _ => h.even (even_begin ok)
  complete := fun h ok _ _ _ _ _ _ _ _ => (h.even (even_complete ok)).even ⟨rfl, rfl⟩
  reduce := fun h ok _ => h.even (even_reduceCells ok)
  results := fun h ok _ => h.even (even_results ok)
  commit := fun h => h.even ⟨rfl, rfl⟩
  note := fun h => h.even ⟨rfl, rfl⟩

theorem actsHost (s : StrandId) : HostWalk s (Begins (P := P) s) where
  mark := fun h => h.even ⟨rfl, rfl⟩
  produced := fun _ h _ _ _ => h.even ⟨rfl, rfl⟩
  hostEnded := fun h => h.even ⟨rfl, rfl⟩

section Step

variable {C : Type} [Code C P] {c : C} {env : Env} {src : StepSource}

theorem begins (step : stepAt c env m src = some m') : Begins src.concerns m m' :=
  (actsWalk c env src.concerns).source (actsHost src.concerns) (Begins.refl _ _) step

/-- Each activation the step's counts number exists after the step, or is one
the step dropped again. -/
theorem begun_exist (step : stepAt c env m src = some m')
    (b : Born (m.originOf src.concerns) (m.counts (m.originOf src.concerns))
      (m'.counts (m.originOf src.concerns)) act) :
    act ∈ m'.store.acts ∨ Gone src.concerns m m' act :=
  ((begins step).made act b).imp id fun d => ⟨d, fun al => absurd al b.fresh⟩

/-- So the step compares each of them. -/
theorem born_compared (inv : Inv m) (step : stepAt c env m src = some m')
    (b : Born (m.originOf src.concerns) (m.counts (m.originOf src.concerns))
      (m'.counts (m.originOf src.concerns)) act) : act ∈ m.stepActs m' src.concerns := by
  rcases begun_exist step b with yes | gone
  · have no : act ∉ m.store.acts := fun h => b.fresh (inv.acts act h)
    unfold Machine.stepActs
    exact List.mem_append_left _ (List.mem_filter.mpr
      ⟨List.mem_append_right _ yes, contains_bne_iff.mpr fun h => no (h.mpr yes)⟩)
  · exact gone_acts inv gone

/-! ## The activations two machines compare over one step -/

/-- Whether strand `s` goes on running the activation. -/
def stays (m' : Machine P) (s : StrandId) (act : ActId) : Bool :=
  m'.ended.isNone && m'.store.acts.contains act &&
    match m'.strand? s with
    | some st' => st'.frames.any (·.act == act)
    | none => false

theorem stays_iff : stays m' s act = true ↔ m'.ended = none ∧ act ∈ m'.store.acts ∧
    ∃ st', m'.strand? s = some st' ∧ ∃ g ∈ st'.frames, g.act = act := by
  unfold stays
  cases hs : m'.strand? s with
  | none => simp
  | some st' => simp [and_assoc]

/-- An activation a step drops is one it compares, unless the strand goes on
running it. -/
theorem compared_of_drops (d : Drops m s act) (off : stays m' s act = false) : act ∈ m.stepActs m' s := by
  obtain ⟨x, hx, d⟩ := d
  unfold Machine.stepActs
  refine List.mem_append_right _ ?_
  rw [hx]
  dsimp only
  rcases d with ⟨rest, hp⟩ | ⟨hp, ids, cells, next, hm, t, ht, rfl⟩ | ⟨hp, hm, f, rest, hf, rfl⟩
  · rw [hp]
    exact List.mem_singleton.mpr rfl
  · rw [hp, hm]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  · rw [hp, hm, hf]
    show f.act ∈ if stays m' s f.act = true then [] else [f.act]
    rw [off]
    exact List.mem_singleton.mpr rfl

/-- Neither machine need be one an execution reaches: the first keeps the
invariant of a step, and the strand's frames run in activations that exist
after the second step. -/
theorem stepActs_among {env' : Env} (inv : Inv m)
    (there : ∀ y, n'.strand? src.concerns = some y → ∀ g ∈ y.frames, g.act ∈ n'.store.acts)
    (stepM : stepAt c env m src = some m')
    (stepN : stepAt c env' n src = some n') (strand : n.strand? src.concerns = m.strand? src.concerns)
    (counts : n.counts (m.originOf src.concerns) = m.counts (m.originOf src.concerns))
    (strand' : (n'.strand? src.concerns).map (·.frames) = (m'.strand? src.concerns).map (·.frames))
    (counts' : n'.counts (m.originOf src.concerns) = m'.counts (m.originOf src.concerns))
    (ended' : n'.ended = m'.ended) : ∀ act ∈ n.stepActs n' src.concerns, act ∈ m.stepActs m' src.concerns := by
  have origin : n.originOf src.concerns = m.originOf src.concerns := by
    unfold Machine.originOf
    rw [strand]
  have live : ∀ {act : ActId}, stays m' src.concerns act = true → stays n' src.concerns act = true := by
    intro act h
    obtain ⟨going, _, st', hs, g, hg, e⟩ := stays_iff.mp h
    rw [hs, Option.map_some] at strand'
    obtain ⟨y, hy, frames⟩ := Option.map_eq_some_iff.mp strand'
    have hg : g ∈ y.frames := by rwa [frames]
    exact stays_iff.mpr ⟨ended'.trans going, e ▸ there y hy g hg, y, hy, g, hg, e⟩
  intro act h
  unfold Machine.stepActs at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨side, diff⟩ := List.mem_filter.mp h
    have diff : ¬ (act ∈ n.store.acts ↔ act ∈ n'.store.acts) := contains_bne_iff.mp diff
    by_cases hn : act ∈ n.store.acts
    · have out : act ∉ n'.store.acts := fun h => diff ⟨fun _ => h, fun _ => hn⟩
      have d : Drops n src.concerns act := ((begins stepN).kept act hn).resolve_left out
      unfold Drops at d
      rw [strand] at d
      refine compared_of_drops d (Bool.eq_false_iff.mpr fun h => out ?_)
      exact (stays_iff.mp (live h)).2.1
    · have hn' : act ∈ n'.store.acts :=
        Classical.byContradiction fun no => diff ⟨fun h => absurd h hn, fun h => absurd h no⟩
      have b := ((begins stepN).new act hn').resolve_left hn
      rw [origin, counts, counts'] at b
      exact born_compared inv stepM b
  · unfold Machine.stepActs
    refine List.mem_append_right _ ?_
    rw [strand] at h
    cases hs : m.strand? src.concerns with
    | none =>
      rw [hs] at h
      exact h
    | some st =>
      rw [hs] at h
      obtain ⟨id, frames, mode, pending⟩ := st
      cases pending with
      | cons p ps => cases p <;> exact h
      | nil =>
        cases mode with
        | run =>
          cases frames with
          | nil => exact h
          | cons f fs =>
            have h : act ∈ if stays n' src.concerns f.act = true then [] else [f.act] := h
            show act ∈ if stays m' src.concerns f.act = true then [] else [f.act]
            split at h
            · cases h
            · rename_i no
              rw [ite_eq_right fun yes => no (live yes)]
              exact h
        | _ => exact h

theorem stepActs_sub {env' : Env} (reachM : Reaches c env (Machine.start c) m)
    (reachN : Reaches c env' (Machine.start c) n) (stepM : stepAt c env m src = some m')
    (stepN : stepAt c env' n src = some n') (strand : n.strand? src.concerns = m.strand? src.concerns)
    (counts : n.counts (m.originOf src.concerns) = m.counts (m.originOf src.concerns))
    (strand' : (n'.strand? src.concerns).map (·.frames) = (m'.strand? src.concerns).map (·.frames))
    (counts' : n'.counts (m.originOf src.concerns) = m'.counts (m.originOf src.concerns))
    (ended' : n'.ended = m'.ended) : ∀ act ∈ n.stepActs n' src.concerns, act ∈ m.stepActs m' src.concerns :=
  stepActs_among (inv_reaches reachM (inv_start c))
    (fun _ hy _ hg => StrandOrigins.frameLive (reachN.tail stepN) hy hg) stepM stepN strand counts strand' counts' ended'

/-- Two machines that agree on what a step reads compare the same activations
over it. -/
theorem stepActs_same (frame : FrameRepeats) (reachM : Reaches c env.unordered (Machine.start c) m)
    (reachN : Reaches c env.unordered (Machine.start c) n) (stepM : stepAt c env.unordered m src = some m')
    (ag : ReadsAgree env.unordered m n m' src.concerns) (stepN : stepAt c env.unordered n src = some n') :
    ∀ act, act ∈ n.stepActs n' src.concerns ↔ act ∈ m.stepActs m' src.concerns := by
  obtain ⟨u, hu, _, strand', counts', ended', _⟩ := frame C P c env m m' n src reachM reachN trivial stepM ag
  obtain rfl : u = n' := Option.some.inj (hu.symm.trans stepN)
  have origin : n.originOf src.concerns = m.originOf src.concerns := by
    unfold Machine.originOf
    rw [ag.strand]
  have frames := congrArg (Option.map Strand.frames) strand'
  exact fun act => ⟨stepActs_sub reachM reachN stepM stepN ag.strand ag.counts frames counts' ended' act,
    stepActs_sub reachN reachM stepN stepM ag.strand.symm (by rw [origin]; exact ag.counts.symm) frames.symm
      (by rw [origin]; exact counts'.symm) ended'.symm act⟩

end Step

end StepActs
end Kernel
