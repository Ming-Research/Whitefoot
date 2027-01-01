module

public import Whitefoot.ConcurrencyProof.DeterminismSteps
public import Whitefoot.ConcurrencyProof.Exchange
public import Whitefoot.ConcurrencyProof.FrameObjects
public import Whitefoot.ConcurrencyProof.FrameRows
public import Whitefoot.ConcurrencyProof.FrameSites
public import Whitefoot.ConcurrencyProof.RecountSide

/-!
# The frame of reads at every step (#1963)

`FrameRepeated.repeats` joins the three classes of step (`sourceClass`): a
step is taken alike from every machine that agrees on what it reads. It asks
of the two machines only `FrameSample.Framed`, which a machine an execution
reaches has, and keeps where its handles are counted otherwise
(`FrameRepeated.recount`). It is stated of a code that names no window
operation, whose machines hold no window record. `FrameRepeated.lifted` takes
it to every code, since a step commutes with leaving the records out
(`stepAt_unrecorded`). So `frameRepeats` and `frameRepeatsRecounted` are
two uses of it, and the exchange of two independent steps (`Exchange.lean`)
follows.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace FrameRepeated

open FrameSample

variable {C P : Type} {m n m' : Machine P}

/-- A step is taken alike from every machine that agrees on what it reads. -/
theorem repeats [Code C P] [RecordFree C P] {c : C} {env : Env} {s : StepSource} (rm : Framed m) (rn : Framed n)
    (step : stepAt c env.unordered m s = some m') (ag : ReadsAgree env.unordered m n m' s.concerns) :
    Repeats c env m m' n s := by
  cases cls : sourceClass c m s with
  | rows => exact FrameRows.repeats rm rn cls step ag
  | objects => exact FrameObjects.repeats rm rn cls step ag
  | sites => exact FrameSites.repeats rm rn cls step ag

/-- What the frame asks of a machine counts no handle. -/
theorem recount (h : Framed m) (up down : ObjId → Nat) : Framed (m.recount up down) where
  inv := h.inv.congr rfl rfl rfl rfl
  roots := h.roots
  acts := h.acts
  numbered := by
    intro o ob mem
    obtain ⟨⟨i, x⟩, old, e⟩ := List.mem_map.mp mem
    obtain rfl : i = o := congrArg Prod.fst e
    exact h.numbered i x old
  bare := congrArg (fun k : Machine P => k.recount up down) h.bare

/-! ## With the window records left out -/

theorem events_unrecorded {env : Env} [Code C P] {c : C} {s : StepSource} (inv : FrameStep.Inv m)
    (step : stepAt c env m s = some m') :
    stepEvents m.unrecorded m'.unrecorded = unrecorded (stepEvents m m') := by
  obtain ⟨es, tr⟩ := (FrameStep.stepAt_rel inv step).trace
  have there : m'.unrecorded.trace.toList = m.unrecorded.trace.toList ++ unrecorded es := by
    show unrecorded m'.trace.toList = unrecorded m.trace.toList ++ unrecorded es
    rw [← tr, unrecorded_append]
  unfold stepEvents
  rw [there, ← tr, ← Array.length_toList, ← Array.length_toList, List.drop_left, List.drop_left]

theorem acts_unrecorded (s : StrandId) : m.unrecorded.stepActs m'.unrecorded s = m.stepActs m' s := by
  unfold Machine.stepActs
  rw [m.unrecorded_strand?, m'.unrecorded_strand?]
  cases m.strand? s with
  | none => rfl
  | some st => cases m'.strand? s <;> rfl

theorem guard_unrecorded (s : StrandId) : m.unrecorded.guardReads s = m.guardReads s := by
  unfold Machine.guardReads
  rw [m.unrecorded_strand?]
  cases m.strand? s <;> rfl

theorem held_unrecorded (s : StrandId) (i : ObjId) :
    (∃ x ∈ m.unrecorded.strands, x.id ≠ s ∧ i ∈ x.holding) ↔ ∃ x ∈ m.strands, x.id ≠ s ∧ i ∈ x.holding := by
  constructor
  · rintro ⟨x, mem, held⟩
    obtain ⟨y, there, rfl⟩ := List.mem_map.mp mem
    exact ⟨y, there, held⟩
  · rintro ⟨x, mem, held⟩
    exact ⟨x.unrecorded, List.mem_map_of_mem mem, held⟩

theorem hosts_unrecorded (l : List Event) : ((unrecorded l).filter Event.host) = l.filter Event.host := by
  rw [← unrecorded_filter Event.host Event.host_clear]
  exact unrecorded_of_plain fun e he => Event.plain_of_host (List.mem_filter.mp he).2

/-- The access of an event is that of the event with the records left out, but
for the holders it defers the loss of a slot for. -/
theorem access_unrecorded {k : EvKind} {a : Access} (h : k.clear = .access a) :
    ∃ b, k = .access b ∧ a = { b with deferred := [] } := by
  cases k with
  | access b => exact ⟨b, rfl, (EvKind.access.inj h).symm⟩
  | _ => cases h

/-- Machines that agree on what a step reads agree with the records left out. -/
theorem agree {env : Env} {s : StrandId} (ag : ReadsAgree env m n m' s)
    (events : stepEvents m.unrecorded m'.unrecorded = unrecorded (stepEvents m m')) :
    ReadsAgree env m.unrecorded n.unrecorded m'.unrecorded s where
  ended := ag.ended
  record := ag.record
  strand := by
    rw [n.unrecorded_strand?, m.unrecorded_strand?]
    exact congrArg (Option.map Strand.unrecorded) ag.strand
  counts := by
    rw [m.unrecorded_originOf]
    exact ag.counts
  joined := by
    intro st found t joins
    obtain ⟨x, there, rfl⟩ := Option.map_eq_some_iff.mp ((m.unrecorded_strand? s).symm.trans found)
    rw [n.unrecorded_strand?, m.unrecorded_strand?]
    exact congrArg (Option.map Strand.unrecorded) (ag.joined x there t joins)
  children := by
    intro st found f hf t ht
    obtain ⟨x, there, rfl⟩ := Option.map_eq_some_iff.mp ((m.unrecorded_strand? s).symm.trans found)
    rw [n.unrecorded_strand?, m.unrecorded_strand?, Option.map_map, Option.map_map]
    exact ag.children x there f hf t ht
  places := by
    intro e he a kind
    rw [events] at he
    obtain ⟨d, inside, rfl⟩ := mem_unrecorded he
    obtain ⟨b, kind, rfl⟩ := access_unrecorded kind
    exact ag.places d inside b kind
  activations := by
    intro act mem
    rw [acts_unrecorded] at mem
    exact ag.activations act mem
  claims := by
    intro e he a w kind root
    rw [events] at he
    obtain ⟨d, inside, rfl⟩ := mem_unrecorded he
    obtain ⟨b, kind, rfl⟩ := access_unrecorded kind
    exact ag.claims d inside b w kind root
  added := by
    intro e he o use
    rw [events] at he
    obtain ⟨d, inside, rfl⟩ := mem_unrecorded he
    exact ag.added d inside o ((EvKind.objectUse_clear d.kind).symm.trans use)
  used := by
    intro e he o use
    rw [events] at he
    obtain ⟨d, inside, rfl⟩ := mem_unrecorded he
    exact ag.used d inside o ((EvKind.objectUse_clear d.kind).symm.trans use)
  guard := by
    intro g found
    rw [guard_unrecorded] at found
    obtain ⟨held, rest⟩ := ag.guard g found
    exact ⟨fun i hi => (held_unrecorded s i).trans ((held i hi).trans (held_unrecorded s i).symm), rest⟩
  terminates := by
    intro i lt
    rw [events, hosts_unrecorded] at lt
    exact ag.terminates i lt

/-- A step of any code is taken alike from every machine that agrees on what
it reads, where the two machines are framed once their records are left out. -/
theorem lifted [Code C P] {c : C} {env : Env} {s : StepSource} (fm : Framed m.unrecorded) (fn : Framed n.unrecorded)
    (im : FrameStep.Inv m) (in_ : FrameStep.Inv n) (step : stepAt c env.unordered m s = some m')
    (ag : ReadsAgree env.unordered m n m' s.concerns) :
    ∃ n', stepAt c env.unordered n s = some n' ∧ EventsAlike (stepEvents n n') (stepEvents m m') ∧
      SameStrand (n'.strand? s.concerns) (m'.strand? s.concerns) ∧
      n'.counts (m.originOf s.concerns) = m'.counts (m.originOf s.concerns) ∧
      n'.ended = m'.ended ∧
      (∀ q, (∃ e ∈ stepEvents m m', ∃ a, e.kind = .access a ∧ a.writes = true ∧ a.place.covers q = true) →
        n'.store.get? q = m'.store.get? q) ∧
      (∀ act ∈ m.stepActs m' s.concerns, (act ∈ n'.store.acts ↔ act ∈ m'.store.acts) ∧
        ∀ name, n'.store.root? (.binding act name) = m'.store.root? (.binding act name) ∧
          (Root.binding act name ∈ n'.endedBindings ↔ Root.binding act name ∈ m'.endedBindings)) ∧
      (∀ e ∈ stepEvents m m', ∀ o, e.kind = .create o → n'.obj? o = m'.obj? o ∧ n'.walk? o = m'.walk? o) ∧
      (∀ y, (y ∈ m'.members → y ∈ m.members ∨ y ∈ n'.members) ∧
        (y ∈ n'.members → y ∈ n.members ∨ y ∈ m'.members)) ∧
      ∀ e ∈ stepEvents m m', ∀ t, e.kind = .start t → SameStrand (n'.strand? t) (m'.strand? t) := by
  have made := events_unrecorded im step
  have stepM : stepAt (Recordless.mk c) env.unordered m.unrecorded s = some m'.unrecorded :=
    (stepAt_unrecorded c env.unordered m s).trans (congrArg (Option.map Machine.unrecorded) step)
  obtain ⟨x, stepN, events, strand, counts, ended, places, acts, creates, members, started⟩ :=
    repeats fm fn stepM (agree ag made)
  obtain ⟨n', stepn, rfl⟩ := stepAt_of_unrecorded stepN
  have keep : ∀ e ∈ stepEvents m m', e.kind.records = false →
      e.clear ∈ stepEvents m.unrecorded m'.unrecorded := by
    intro e he none_
    rw [made]
    exact clear_mem he none_
  refine ⟨n', stepn, ?_, ?_, ?_, ended, ?_, ?_, ?_, members, ?_⟩
  · rw [made, events_unrecorded in_ stepn] at events
    exact (alike_unrecorded _).symm.trans (events.trans (alike_unrecorded _))
  · rw [n'.unrecorded_strand?, m'.unrecorded_strand?] at strand
    exact strand
  · rw [m.unrecorded_originOf] at counts
    exact counts
  · rintro q ⟨e, he, a, kind, writes, covers⟩
    exact places q ⟨e.clear, keep e he (by rw [kind]; rfl), { a with deferred := [] }, congrArg EvKind.clear kind,
      writes, covers⟩
  · intro act mem
    exact acts act (by rw [acts_unrecorded]; exact mem)
  · intro e he o kind
    exact creates e.clear (keep e he (by rw [kind]; rfl)) o (congrArg EvKind.clear kind)
  · intro e he t kind
    have same := started e.clear (keep e he (by rw [kind]; rfl)) t (congrArg EvKind.clear kind)
    rw [n'.unrecorded_strand?, m'.unrecorded_strand?] at same
    exact same

end FrameRepeated

open FrameSample in
theorem frameRepeats : FrameRepeats := by
  intro C P _ c env m m' n s rm rn _ step ag
  exact FrameRepeated.lifted (.reached rm.start_unrecorded) (.reached rn.start_unrecorded)
    (FrameStep.inv_reaches rm (FrameStep.inv_start c)) (FrameStep.inv_reaches rn (FrameStep.inv_start c)) step ag

open FrameSample in
theorem frameRepeatsRecounted : FrameRepeatsRecounted := by
  intro C P _ c env m m' n s up down rm rn step ag
  exact FrameRepeated.lifted (FrameRepeated.recount (.reached rm.start_unrecorded) up down)
    (.reached rn.start_unrecorded) ((FrameStep.inv_reaches rm (FrameStep.inv_start c)).congr rfl rfl rfl rfl)
    (FrameStep.inv_reaches rn (FrameStep.inv_start c)) step ag

theorem stepsExchangeDiamond : StepsExchangeDiamond := stepsExchangeDiamond_of frameRepeats eventsStayWithTheirStrand

theorem stepsExchange : StepsExchange := stepsExchange_of frameRepeats eventsStayWithTheirStrand

end Kernel
