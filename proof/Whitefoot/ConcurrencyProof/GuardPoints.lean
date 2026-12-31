module

public import Whitefoot.ConcurrencyProof.Guards
public import Whitefoot.ConcurrencyProof.IndependentReads
public import Whitefoot.ConcurrencyProof.ReplayOwed
public import Whitefoot.ConcurrencyProof.StepHistory
public import Whitefoot.ConcurrencyProof.StrandTrace

/-!
# The step at which an atomic statement takes effect (#779)

Where no guard of the code names a one-word cell (`GuardsNameNoWord`), a
strand that waits at an atomic statement takes one kind of step, the
statement's point: no other strand holds the object, and the guard's test, all
of whose reads are of the store, is true (`point`). The step's events are the
statement's effect and those reads, and it changes the strand's own record,
the trace and the count of shared effects alone (`Point`). So every other step
finds after it what it reads, the test of another guard aside (`agrees`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.GuardPoints

open StepSquare

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n u' : Machine P} {x y : Strand P} {s : StrandId}
  {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P} {b : StepSource} {reads : List Access}

/-- The strand waits at an atomic statement. -/
def Waits (m : Machine P) (s : StrandId) : Prop :=
  ∃ x o hd seen next, m.strand? s = some x ∧ x.mode = .atomic o hd seen next

/-- A strand that waits at no statement tests no guard. -/
theorem reads_none (no : ¬ Waits m s) : m.guardReads s = none := by
  unfold Machine.guardReads
  cases look : m.strand? s with
  | none => rfl
  | some x =>
    cases owes : x.pending with
    | cons p ps => cases mode : x.mode <;> simp only [owes, mode]
    | nil =>
      cases mode : x.mode with
      | atomic o hd seen next => exact absurd ⟨x, o, hd, seen, next, look, mode⟩ no
      | _ => simp only [owes, mode]

/-- Where no guard names a word, a statement begun has none. -/
theorem noWords (guards : GuardsNameNoWord c) (reach : Reaches c env (Machine.start c) m)
    (look : m.strand? s = some x) (mode : x.mode = .atomic o hd seen next) : hd.words = [] ∧ seen = [] := by
  obtain ⟨le, m₀, m₁, y, f, callers, store, evs, _, _, ran, _⟩ :=
    StepHistory.beganAt reach s x o hd seen next look mode
  have none_ : hd.words = [] := guards f.point f.act y.reach m₀.store store evs o hd next ran.row
  refine ⟨none_, List.eq_nil_of_length_eq_zero ?_⟩
  rw [none_] at le
  exact Nat.le_zero.mp le

/-- The accesses of a guard's test are reads. -/
theorem test_reads {hs : List ObjId} (t : Test) : ∀ {s : Store} {acc out : List Access} {v : Bool},
    evalTest hs t s acc = .ok (v, out) → (∀ x ∈ acc, x.kind = .read) → ∀ x ∈ out, x.kind = .read := by
  induction t with
  | read p k ih =>
    intro s acc out v ok prior
    obtain ⟨_, _, h, _, ok⟩ := test_read ok
    refine ih h ok fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact prior x hx
    · rw [List.mem_singleton.mp hx]
  | result b =>
    intro s acc out v ok prior
    simp only [evalTest, Except.ok.injEq, Prod.mk.injEq] at ok
    rw [← ok.2]
    exact prior
  | outside why =>
    intro s acc out v ok
    simp only [evalTest] at ok
    cases ok

/-- What the point of strand `s`'s statement, whose target is object `o` and
whose header is `hd`, finds at `m` and leaves at `n`, its guard's test reading
`reads`. -/
structure Point (m n : Machine P) (s : StrandId) (o : ObjId) (hd : Atomic) (reads : List Access) : Prop where
  guard : m.guardReads s = some { objects := hd.held o, words := [], reads }
  alone : ∀ i ∈ hd.held o, ∀ z ∈ m.strands, z.id ≠ s → i ∉ z.holding
  reading : ∀ a ∈ reads, a.kind = .read
  kinds : (stepEvents m n).map (·.kind) = hd.effects o ++ reads.map EvKind.access
  acts : m.stepActs n s = []
  store : n.store = m.store
  objects : ∀ k, n.obj? k = m.obj? k
  walks : ∀ k, n.walk? k = m.walk? k
  counts : ∀ z, n.counts z = m.counts z
  others : ∀ t, t ≠ s → n.strand? t = m.strand? t
  ended : n.ended = none

/-- What the machine the point builds is to the one it is taken from. -/
theorem pointOf {X : Strand P} {es : List Effect} (record : m.record = true) (going : m.ended = none)
    (look : m.strand? s = some x) (owes : x.pending = []) (mode : x.mode = .atomic o hd [] next)
    (words : hd.words = []) (tested : evalTest (hd.held o) (hd.test []) m.store [] = .ok (true, reads))
    (alone : ∀ i ∈ hd.held o, ∀ z ∈ m.strands, z.id ≠ s → i ∉ z.holding) (named : X.id = s) :
    Point m (commit ((m.emit s (hd.effects o ++ reads.map EvKind.access)).setStrand X) es) s o hd reads := by
  have store : (commit ((m.emit s (hd.effects o ++ reads.map EvKind.access)).setStrand X) es).store = m.store :=
    FrameStep.emit_store _ _ _
  refine {
    guard := ?_
    alone := alone
    reading := test_reads _ tested fun x hx => by cases hx
    kinds := Guards.step_kinds (show Guards.kinds (m.emit s _) = _ from Guards.emit_kinds m s _ record)
    acts := ?_
    store := store
    objects := fun k => ReplayOwed.emit_obj _ _ _ k
    walks := fun k => ?_
    counts := fun z => ?_
    others := fun t ne => ?_
    ended := ?_ }
  · unfold Machine.guardReads
    rw [look]
    simp only [owes, mode, words, List.length_nil, Nat.le_refl, ↓reduceIte, List.map_nil, tested]
  · unfold Machine.stepActs
    rw [look, store]
    simp only [owes, mode, List.append_nil]
    refine List.filter_eq_nil_iff.mpr fun act _ => ?_
    simp
  · show (m.emit s _).walk? k = _
    unfold Machine.emit
    split <;> rfl
  · show (m.emit s _).counts z = _
    unfold Machine.emit
    split <;> rfl
  · show ((m.emit s _).setStrand _).strand? t = _
    rw [FrameStep.strand?_setStrand_other _ (by rw [named]; exact ne)]
    unfold Machine.strand?
    rw [Machine.emit_strands]
  · show (m.emit s _).ended = none
    unfold Machine.emit
    split <;> exact going

theorem point (guards : GuardsNameNoWord c) (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m (.strand s) = some n) (look : m.strand? s = some x)
    (mode : x.mode = .atomic o hd seen next) : ∃ reads, Point m n s o hd reads := by
  obtain ⟨words, rfl⟩ := noWords guards reach look mode
  have owes : x.pending = [] := Classical.byContradiction fun h => by
    have := StepKeeps.owesRuns reach look h
    rw [mode] at this
    cases this
  obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env m s = some n)
  obtain ⟨hend, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = x' := Option.some.inj (look.symm.trans look')
  have record := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  rw [ReplaySteps.commitOf step raw]
  have named : x.id = s := ReplaySteps.foundId look
  subst named
  simp only [stepStrand, hend, look, active, room, Bool.false_eq_true, ↓reduceIte] at raw
  rw [owes, mode] at raw
  dsimp only at raw
  simp only [atomicStep, words, List.length_nil, List.getElem?_nil, List.map_nil] at raw
  split at raw
  · cases raw
  · rename_i free
    have alone : ∀ i ∈ hd.held o, ∀ z ∈ m.strands, z.id ≠ x.id → i ∉ z.holding := fun i named z hz ne held =>
      free (List.any_eq_true.mpr ⟨i, named, List.any_eq_true.mpr ⟨z, hz, by
        rw [Bool.and_eq_true]
        exact ⟨bne_iff_ne.mpr ne, List.contains_iff_mem.mpr held⟩⟩⟩)
    split at raw
    · cases raw
    · rename_i reads tested
      cases raw
      refine ⟨reads, pointOf record hend look owes mode words tested alone ?_⟩
      unfold Strand.goto
      split <;> rfl
    · simp at raw

namespace Point

variable (G : Point m n s o hd reads)
include G

/-- An event of the point is the statement's effect or a read of its test. -/
theorem event {e : Event} (he : e ∈ stepEvents m n) :
    (∃ i ∈ hd.held o, ∃ point, e.kind = .atomicEffect i point) ∨ ∃ a ∈ reads, e.kind = .access a := by
  have mem : e.kind ∈ (stepEvents m n).map (·.kind) := List.mem_map_of_mem he
  rw [G.kinds] at mem
  rcases List.mem_append.mp mem with h | h
  · exact .inl (Atomic.effects_of h)
  · obtain ⟨a, ha, k⟩ := List.mem_map.mp h
    exact .inr ⟨a, ha, k.symm⟩

/-- Each read of the test has its event. -/
theorem read {a : Access} (ha : a ∈ reads) : ∃ e ∈ stepEvents m n, e.kind = .access a := by
  have mem : EvKind.access a ∈ (stepEvents m n).map (·.kind) := by
    rw [G.kinds]
    exact List.mem_append_right _ (List.mem_map_of_mem ha)
  obtain ⟨e, he, k⟩ := List.mem_map.mp mem
  exact ⟨e, he, k⟩

/-- The point is a shared effect. -/
theorem effect : ∃ e ∈ stepEvents m n, e.kind = .atomicEffect o true := by
  have mem : EvKind.atomicEffect o true ∈ (stepEvents m n).map (·.kind) := by
    rw [G.kinds]
    exact List.mem_append_left _ List.mem_cons_self
  obtain ⟨e, he, k⟩ := List.mem_map.mp mem
  exact ⟨e, he, k⟩

/-- The point writes nothing. -/
theorem still {e : Event} (he : e ∈ stepEvents m n) {a : Access} (k : e.kind = .access a) : a.writes = false := by
  rcases G.event he with ⟨_, _, _, h⟩ | ⟨a', ha, h⟩
  · rw [h] at k
    cases k
  · rw [h] at k
    cases k
    unfold Access.writes
    rw [G.reading _ ha]
    rfl

/-- The bindings out of scope stay. -/
theorem bindings (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m (.strand s) = some n)
    (r : Root) : r ∈ n.endedBindings ↔ r ∈ m.endedBindings := by
  refine (scopes reach step fun act name _ mem => ?_).trans (iff_of_eq ?_)
  · rw [show m.stepActs n (StepSource.strand s).concerns = [] from G.acts] at mem
    cases mem
  · have fold : ∀ (es : List Event) (x : Prop), (∀ e ∈ es, ¬ e.rebinds r ∧ ¬ Closes r e) →
        es.foldl (outAfter r) x = x := by
      intro es
      induction es with
      | nil => exact fun _ _ => rfl
      | cons e es ih =>
        intro x h
        have one : outAfter r x e = x := by
          obtain ⟨a, b⟩ := h e List.mem_cons_self
          exact propext ⟨fun q => q.elim (·.1) fun q => absurd q b, fun q => .inl ⟨q, a⟩⟩
        rw [List.foldl_cons, one]
        exact ih x fun e he => h e (List.mem_cons_of_mem _ he)
    refine fold _ _ fun e he => ?_
    rcases G.event he with ⟨_, _, _, k⟩ | ⟨a, ha, k⟩
    · constructor
      · unfold Event.rebinds
        rw [k]
        exact id
      · unfold Closes
        rw [k]
        simp
    · constructor
      · unfold Event.rebinds
        rw [k]
        rintro ⟨w, _⟩
        rw [G.reading _ ha] at w
        cases w
      · unfold Closes
        rw [k]
        simp

/-- What a step of a strand that waits at no statement reads is after the
point as it was. -/
theorem agrees (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m (.strand s) = some n)
    (active : ∀ x, m.strand? s = some x → x.completed = false)
    (other : stepAt c env m b = some u') (live : b ≠ .terminate) (ne : b.concerns ≠ s)
    (plain : ¬ Waits m b.concerns) (calm : ∀ i, terminatesBy env i = false) :
    ReadsAgree env m n u' b.concerns where
  ended := G.ended.trans (going step).symm
  record := (FrameStep.inv_reaches (reach.tail step) (FrameStep.inv_start c)).record.trans
    (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record.symm
  strand := .of_eq (G.others _ ne)
  counts := G.counts _
  joined := fun y look t ht => .of_eq <| G.others t fun eq => by
    subst eq
    have owes : y.pending = [] := Classical.byContradiction fun h => by
      have := StepKeeps.owesRuns reach look h
      rw [this] at ht
      simp [Mode.joins] at ht
    obtain ⟨z, hz⟩ := (StrandOrigins.everyone reach _ y look).kids t
      (List.mem_append_right _ (IndependentReads.joins_mem ht))
    have done := (StrandTrace.joinsFirst (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record other
      live look owes ht).1 z hz
    rw [active z hz] at done
    cases done
  children := fun y look f hf t ht => by
    obtain ⟨z, hz⟩ := (StrandOrigins.everyone reach _ y look).kids t
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, ht⟩))
    exact StepKeeps.resultKept reach step hz
  places := fun _ _ _ _ => by
    rw [G.store]
    exact ⟨rfl, rfl, fun _ _ => rfl⟩
  activations := fun act _ => by
    rw [G.store]
    exact ⟨Iff.rfl, fun name => ⟨rfl, G.bindings reach step _⟩⟩
  claims := fun _ _ _ w _ _ => by rw [G.objects]
  added := fun _ _ k _ => by rw [G.objects]
  used := fun _ _ k _ => by
    rw [G.objects, G.walks]
    exact ⟨rfl, rfl⟩
  guard := fun g hg => by
    rw [reads_none plain] at hg
    cases hg
  terminates := fun i _ => by rw [calm, calm]

end Point

end Kernel.GuardPoints
