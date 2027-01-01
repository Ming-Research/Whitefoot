module

public import Whitefoot.ConcurrencyProof.Guards
public import Whitefoot.ConcurrencyProof.HeldApart
public import Whitefoot.ConcurrencyProof.MemberStands
public import Whitefoot.ConcurrencyProof.OwedReceivers
public import Whitefoot.ConcurrencyProof.StateOrder

/-!
# The accesses to an object's state (#1932)

Proves `StatementUsesOrdered` and `StatesOrdered` from the order of statements
in `StateOrder.lean`.

One step is the point of a statement (`Taking`), or completes one
(`completing`), or makes neither event and changes no holding. So a strand
holds an object exactly from the last `atomicEffect` of the object to its
`atomicEnd` (`statements`), which gives what a trace says of the statements on
an object and of its life (`history`).

Every access of a step to a state is made by a strand that reaches the state,
is the write of the state's creation, or belongs to the cleanup of an object
whose life the strand ended (`accesses`). A strand that reaches the state is
under the one that holds it with no context between, so every use of its step
up to the end of a statement is in that statement (`reached_in`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace StateOrder

open HandlePlaces StepUses StepHistory HandleOrder
open StrandTrace (inside mem_events)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {m n m₀ m₁ : Machine P} {src : StepSource} {s : StrandId} {x : Strand P} {o o' : ObjId}
  {i j k t : Nat} {d e e' z : Event} {a : Access}

/-! ## The events of one step -/

theorem emitted (recs : m.record = true) (y : StrandId) (ks : List EvKind) :
    stepEvents m (m.emit y ks) = ks.map fun k => ({ strand := y, kind := k, origin := m.originOf y } : Event) :=
  StepCounts.stepEvents_append (PlaceFrame.emit_trace m y ks recs)

theorem unchanged (m : Machine P) : stepEvents m m = [] :=
  StepCounts.stepEvents_append (List.append_nil _).symm

/-- The events of a step by their place in the trace. -/
theorem event_at (pre : m.trace.toList <+: n.trace.toList) (q : Nat) :
    n.trace[m.trace.size + q]? = (stepEvents m n)[q]? := by
  obtain ⟨es, eq⟩ := pre
  rw [StepCounts.stepEvents_append eq.symm]
  exact StrandTrace.at_append eq.symm q

theorem step_pre (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) :
    m.trace.toList <+: n.trace.toList :=
  prefix_of_reaches reach (.step _ _ _ _ step (.refl _))

/-- The start makes no event of a statement and ends no life. -/
theorem event_late (reach : Reaches c env (Machine.start c) n) (hi : n.trace[i]? = some e)
    (kind : (∃ p, e.kind = .atomicEffect o p) ∨ e.kind = .atomicEnd o ∨ ∃ r, e.kind = .endOfLife o r) :
    (Machine.start c : Machine P).trace.size ≤ i :=
  of_step reach hi fun _ mem eq => by
    obtain ⟨_, _, _, ⟨_, _, _, made | made⟩ | ⟨_, _, _, _, _, made⟩⟩ := Machine.start_event mem <;>
      rcases kind with ⟨_, h⟩ | h | ⟨_, h⟩ <;> cases made.symm.trans (eq.trans h)

/-- The record a step sets is the one its strand has after it. -/
theorem set_look {u : Machine P} {X : Strand P} (strands : u.strands = m.strands) (look : m.strand? s = some x)
    (id : x.id = X.id) : (u.setStrand X).strand? s = some X := by
  have here : Strands.strandAt u.strands s = some x := by
    rw [strands]
    exact look
  show Strands.strandAt (Strands.setL u.strands X) s = some X
  exact Strands.strandAt_setL_self here id

/-- An event of a step that takes effect names the object at its place among
those the statement holds. -/
theorem effects_at {h : Atomic} {t : ObjId} {p : Bool} : ∀ {q : Nat},
    (h.effects t)[q]? = some (.atomicEffect o p) → (h.held t)[q]? = some o
  | 0, eq => by
    simp only [Atomic.effects, List.getElem?_cons_zero, Option.some.injEq, EvKind.atomicEffect.injEq] at eq
    simp only [Atomic.held, List.getElem?_cons_zero, eq.1]
  | q + 1, eq => by
    simp only [Atomic.effects, List.getElem?_cons_succ, List.getElem?_map] at eq
    obtain ⟨i, at_, is⟩ := Option.map_eq_some_iff.mp eq
    cases is
    exact at_

/-- The step from `m` to `n` is the point of a statement of strand `s` that
names `o`. -/
structure Taking (m n : Machine P) (s : StrandId) (o : ObjId) : Prop where
  free : ∀ y ∈ m.strands, o ∉ y.holding
  holds : ∃ X, n.strand? s = some X ∧ o ∈ X.holding
  /-- One event of the step is the statement's effect on `o`, and each access
  of the step comes after it. -/
  effect : ∃ t z, m.trace.size ≤ t ∧ n.trace[t]? = some z ∧ (∃ p, z.kind = .atomicEffect o p) ∧ z.strand = s ∧
    (∀ i e a, m.trace.size ≤ i → n.trace[i]? = some e → e.kind = .access a → t ≤ i) ∧
    ∀ i e p, m.trace.size ≤ i → n.trace[i]? = some e → e.kind = .atomicEffect o p → i = t
  /-- The step completes nothing. -/
  calm : ∀ i e, m.trace.size ≤ i → n.trace[i]? = some e → ∀ o', e.kind ≠ .atomicEnd o'

/-- A step of a strand at a guard that makes an event other than a word's read
is the point of its statement, for each object the statement names. -/
theorem taking (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m (.strand s) = some n)
    (look : m.strand? s = some x) {t₀ : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P}
    (mode : x.mode = .atomic t₀ h seen next) (named : o ∈ h.held t₀)
    (made : ∃ e ∈ stepEvents m n, ∀ a, e.kind = .access a → ∀ w, a.place.root ≠ .word w) : Taking m n s o := by
  have recs := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  have pre := step_pre reach step
  have hid : x.id = s := StepWalk.found_id look
  have fit := (StepKeeps.sound reach s x look).fit
  have owes : x.pending = [] := Classical.byContradiction fun some => by
    have := fit.owing some
    rw [mode] at this
    cases this
  have empty : x.holding = [] := fit.idle o (by rw [mode]; exact List.contains_iff_mem.mpr named)
  obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env m s = some n)
  have eq := ReplaySteps.commitOf step raw
  subst eq
  obtain ⟨hend, ⟨y, look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = y := Option.some.inj (look.symm.trans look')
  simp only [stepStrand, hend, look, active, room, owes, mode, Bool.false_eq_true, ↓reduceIte, atomicStep] at raw
  obtain ⟨e, mem, other⟩ := made
  split at raw
  · rename_i p here
    exfalso
    split at raw
    · rename_i w v root _ _
      cases raw
      change e ∈ stepEvents m (m.emit x.id [.access { kind := .read, place := p }]) at mem
      rw [emitted recs] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact other _ rfl w root
    · cases raw
  · split at raw
    · cases raw
    · rename_i alone
      split at raw
      · cases raw
      · rename_i reads tested
        cases raw
        have trace : ∀ q, (m.emit x.id (h.effects t₀ ++ reads.map EvKind.access)).trace[m.trace.size + q]? =
            ((h.effects t₀ ++ reads.map EvKind.access).map fun k =>
              ({ strand := x.id, kind := k, origin := m.originOf x.id } : Event))[q]? := by
          intro q
          rw [← emitted recs]
          exact event_at ⟨_, (PlaceFrame.emit_trace m x.id _ recs).symm⟩ q
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro w hw held
          by_cases same : w.id = x.id
          · have found := strand?_of_nodup (strandIds_nodup reach) hw
            rw [same, hid] at found
            obtain rfl : w = x := Option.some.inj (found.symm.trans look)
            rw [empty] at held
            cases held
          · refine alone (List.any_eq_true.mpr ⟨o, named, List.any_eq_true.mpr ⟨w, hw, ?_⟩⟩)
            exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr same, List.contains_iff_mem.mpr held⟩
        · refine ⟨_, set_look (Machine.emit_strands _ _ _) look (by rw [StepWalk.goto_id]), ?_⟩
          rw [StepWalk.goto_holding]
          exact named
        · have at_ : ∀ {i : Nat} {e : Event}, m.trace.size ≤ i →
              (m.emit x.id (h.effects t₀ ++ reads.map EvKind.access)).trace[i]? = some e →
              (h.effects t₀ ++ reads.map EvKind.access)[i - m.trace.size]? = some e.kind := by
            intro i e low hi
            have here := trace (i - m.trace.size)
            rw [Nat.add_sub_cancel' low, hi, List.getElem?_map] at here
            obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp here.symm
            exact hk
          have early : ∀ {q : Nat} {o' : ObjId} {p : Bool},
              (h.effects t₀ ++ reads.map EvKind.access)[q]? = some (.atomicEffect o' p) →
              (h.effects t₀)[q]? = some (.atomicEffect o' p) := by
            intro q o' p eq
            by_cases less : q < (h.effects t₀).length
            · rwa [List.getElem?_append_left less] at eq
            · rw [List.getElem?_append_right (Nat.le_of_not_lt less)] at eq
              obtain ⟨_, _, is⟩ := List.mem_map.mp (List.mem_of_getElem? eq)
              cases is
          obtain ⟨p, there⟩ := Atomic.effect_mem named
          obtain ⟨q, hq⟩ := List.getElem?_of_mem there
          have inside_ : q < (h.effects t₀).length := (List.getElem?_eq_some_iff.mp hq).1
          have found := trace q
          rw [List.getElem?_map, List.getElem?_append_left inside_, hq, Option.map_some] at found
          refine ⟨m.trace.size + q, _, Nat.le_add_right _ _, found, ⟨p, rfl⟩, hid, ?_, ?_⟩
          · intro i e a low hi kind
            refine Nat.le_of_not_lt fun less => ?_
            have here := at_ low hi
            rw [List.getElem?_append_left (by omega), kind] at here
            obtain ⟨_, _, _, is⟩ := Atomic.effects_of (List.mem_of_getElem? here)
            cases is
          · intro i e p' low hi kind
            have here := at_ low hi
            rw [kind] at here
            have one := effects_at (early here)
            have two := effects_at hq
            have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp one).1 (h.held_nodup t₀)).mp (one.trans two.symm)
            omega
        · intro i e low hi o' kind
          have mem := mem_events low hi
          change e ∈ stepEvents m (m.emit x.id (h.effects t₀ ++ reads.map EvKind.access)) at mem
          rw [emitted recs] at mem
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
          rcases List.mem_append.mp hk with hk | hk
          · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of hk
            cases kind
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
            cases kind
      · exfalso
        split at raw
        · cases raw
          change e ∈ stepEvents m m at mem
          rw [unchanged] at mem
          cases mem
        · cases raw

/-- A step of a strand that runs the control `atomicEnd` leaves it holding
nothing. -/
theorem completing (step : stepAt c env m (.strand s) = some n)
    (look : m.strand? s = some x) {f : Frame P} {callers : List (Frame P)}
    {store : Store} {evs : List RowEvent} {next : P} (ran : Ran c m x f callers store evs (.atomicEnd next)) :
    ∃ X, n.strand? s = some X ∧ X.holding = [] := by
  obtain ⟨b, es, control, eq⟩ :=
    ReplaySteps.rowNextOfPlain (step : stepBy c env m s = some n) look ran.owes ran.mode ran.frames
      ran.row rfl
  subst eq
  have strands₀ : (ReplaySteps.rowMachine m x.id store evs).strands = m.strands := by
    unfold ReplaySteps.rowMachine
    (rw [Machine.noteClaims_strands, Machine.emit_strands]) <;> rfl
  generalize ReplaySteps.rowMachine m x.id store evs = u at control strands₀
  simp only [applyControl] at control
  split at control
  · rename_i v ps done
    cases control
    have strands : v.strands = m.strands := (OwnStep.complete_strands _ done).trans strands₀
    exact ⟨_, set_look strands look rfl, rfl⟩
  · cases control

/-! ## What the two events of a statement come from -/

theorem effect_at (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (low : m.trace.size ≤ j) (hj : n.trace[j]? = some e) {p : Bool}
    (kind : e.kind = .atomicEffect o p) :
    ∃ s x t h seen next, src = .strand s ∧ m.strand? s = some x ∧ x.mode = .atomic t h seen next ∧
      o ∈ h.held t ∧ Taking m n s o := by
  have uses : e.kind.usesObject o = true := by rw [kind]; simp [EvKind.usesObject, EvKind.objectUse]
  obtain ⟨s, x, before, rfl, look, here, _⟩ := origin reach step low hj uses
  have from' := here.src
  rw [kind] at from' uses
  cases from' with
  | idle h =>
    rw [h o] at uses
    cases uses
  | effect mode named =>
    refine ⟨s, x, _, _, _, _, rfl, look, mode, named, taking reach step look mode named ⟨e, mem_events low hj, fun a eq => ?_⟩⟩
    rw [kind] at eq
    cases eq

theorem end_at (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (low : m.trace.size ≤ j) (hj : n.trace[j]? = some e) (kind : e.kind = .atomicEnd o) :
    ∃ s x, src = .strand s ∧ m.strand? s = some x ∧ o ∈ x.holding ∧
      ∃ X, n.strand? s = some X ∧ X.holding = [] := by
  have uses : e.kind.usesObject o = true := by rw [kind]; simp [EvKind.usesObject, EvKind.objectUse]
  obtain ⟨s, x, before, rfl, look, here, _⟩ := origin reach step low hj uses
  have from' := here.src
  rw [kind] at from' uses
  cases from' with
  | idle h =>
    rw [h o] at uses
    cases uses
  | complete held ran => exact ⟨s, x, rfl, look, held, completing step look ran⟩

/-- No access of a step follows a completion of a statement on an object. -/
theorem access_first (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (hk : n.trace[k]? = some d) (kind : d.kind = .access a) :
    ∀ l w, m.trace.size ≤ l → l < k → n.trace[l]? = some w → ∀ o', w.kind ≠ .atomicEnd o' := by
  intro l w low' less hl o' ends
  rcases ended_tail reach step low' hl ends less hk with ⟨_, is⟩ | ⟨_, is⟩ <;>
    · rw [kind] at is
      cases is

/-! ## The strand that holds an object -/

/-- A strand that holds `o` made the last `atomicEffect o` and has made no
`atomicEnd o` since; and the strand of each `atomicEffect o` still holds `o`,
or has made an `atomicEnd o` since. -/
structure Statements (m : Machine P) (o : ObjId) : Prop where
  held : ∀ y ∈ m.strands, o ∈ y.holding → ∃ (t : Nat) (z : Event), m.trace[t]? = some z ∧
    (∃ p, z.kind = .atomicEffect o p) ∧ z.strand = y.id ∧ ∀ (d : Nat) (w : Event), t ≤ d → m.trace[d]? = some w → w.kind ≠ .atomicEnd o
  taken : ∀ (t : Nat) (z : Event), m.trace[t]? = some z → (∃ p, z.kind = .atomicEffect o p) →
    (∃ y ∈ m.strands, o ∈ y.holding ∧ y.id = z.strand) ∨
    ∃ (d : Nat) (w : Event), t < d ∧ m.trace[d]? = some w ∧ w.kind = .atomicEnd o ∧ w.strand = z.strand

/-- Where the strands of `A` and of `B` that hold `o` are the same but for one
strand, whichever it is, the one that holds `o` in `B` holds it in `A`. -/
theorem same_holder {A B : List (Strand P)}
    (apart : ∀ x ∈ B, ∀ y ∈ B, x.id ≠ y.id → ∀ o ∈ x.holding, o ∉ y.holding)
    (same : ∀ r, (∃ x ∈ A, x.id ≠ r ∧ o ∈ x.holding) ↔ ∃ x ∈ B, x.id ≠ r ∧ o ∈ x.holding)
    {y : Strand P} (hy : y ∈ B) (held : o ∈ y.holding) : ∃ w ∈ A, o ∈ w.holding ∧ w.id = y.id := by
  obtain ⟨w, hw, _, holds⟩ := (same (y.id ++ [0])).mpr ⟨y, hy, by simp, held⟩
  refine ⟨w, hw, holds, Classical.byContradiction fun ne => ?_⟩
  obtain ⟨v, hv, ne', holds'⟩ := (same y.id).mp ⟨w, hw, ne, holds⟩
  exact apart v hv y hy ne' o holds' held

/-- A strand that has a holding after a step of another strand had it before. -/
theorem other_record (step : stepAt c env m src = some n) {y : Strand P} (hy : y ∈ n.strands)
    (other : y.id ≠ src.concerns) (held : o ∈ y.holding) : y ∈ m.strands := by
  rcases HeldLive.stepRecords step with ⟨_, X, _, _, here, _, each⟩ | same
  · rcases each y hy with old | rfl | born
    · exact old
    · exact absurd (StepWalk.found_id here) other
    · rw [born.holding] at held
      cases held
  · exact same ▸ hy

theorem statements_step (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (old : Statements m o) : Statements n o := by
  have pre := step_pre reach step
  have next := reach.tail step
  have back {t : Nat} {z : Event} (ht : n.trace[t]? = some z) (less : t < m.trace.size) : m.trace[t]? = some z :=
    (getElem?_of_prefix pre less).symm.trans ht
  have distinct : ∀ {r : StrandId} {y Y : Strand P}, y ∈ n.strands → y.id = r → n.strand? r = some Y → y = Y := by
    intro r y Y hy id look
    exact Option.some.inj ((id ▸ strand?_of_nodup (strandIds_nodup next) hy).symm.trans look)
  by_cases takes : ∃ i e, m.trace.size ≤ i ∧ n.trace[i]? = some e ∧ ∃ p, e.kind = .atomicEffect o p
  · obtain ⟨i, e, low, hi, _, kind⟩ := takes
    obtain ⟨s, x, _, _, _, _, rfl, look, _, _, T⟩ := effect_at reach step low hi kind
    obtain ⟨t₀, z, low₀, hz, zk, zs, _, once⟩ := T.effect
    obtain ⟨X, here, holds⟩ := T.holds
    constructor
    · intro y hy held
      have id : y.id = s := Classical.byContradiction fun other =>
        T.free y (other_record step hy other held) held
      exact ⟨t₀, z, hz, zk, zs.trans id.symm, fun d w le hd => T.calm d w (Nat.le_trans low₀ le) hd o⟩
    · intro t z' ht kind
      by_cases less : t < m.trace.size
      · rcases old.taken t z' (back ht less) kind with ⟨y, hy, held, _⟩ | ⟨d, w, lt, hd, rest⟩
        · exact absurd held (T.free y hy)
        · exact .inr ⟨d, w, lt, at_longer pre hd, rest⟩
      · obtain ⟨p, kind⟩ := kind
        obtain rfl := once t z' p (Nat.le_of_not_lt less) ht kind
        cases Option.some.inj (hz.symm.trans ht)
        exact .inl ⟨X, List.mem_of_find?_eq_some here, holds, (StepWalk.found_id here).trans zs.symm⟩
  · have never {t : Nat} {z : Event} (ht : n.trace[t]? = some z)
        (kind : ∃ p, z.kind = .atomicEffect o p) :
        t < m.trace.size := Nat.lt_of_not_le fun low => takes ⟨t, z, low, ht, kind⟩
    by_cases ends : ∃ i e, m.trace.size ≤ i ∧ n.trace[i]? = some e ∧ e.kind = .atomicEnd o
    · obtain ⟨i, e, low, hi, kind⟩ := ends
      obtain ⟨s, x, rfl, look, had, X, here, none⟩ := end_at reach step low hi kind
      have mem := List.mem_of_find?_eq_some look
      have id : x.id = s := StepWalk.found_id look
      constructor
      · intro y hy held
        exfalso
        by_cases other : y.id = s
        · obtain rfl := distinct hy other here
          rw [none] at held
          cases held
        · exact heldApart reach x mem y (other_record step hy other held) (fun eq => other (eq.symm.trans id))
            o had held
      · intro t z ht kind'
        have less := never ht kind'
        rcases old.taken t z (back ht less) kind' with ⟨y, hy, held, strand⟩ | ⟨d, w, lt, hd, rest⟩
        · have same : x.id = y.id := Classical.byContradiction fun ne => heldApart reach x mem y hy ne o had held
          refine .inr ⟨i, e, Nat.lt_of_lt_of_le less low, hi, kind, ?_⟩
          exact ((own_use step low hi (by rw [kind]; rfl)).1.trans id.symm).trans (same.trans strand)
        · exact .inr ⟨d, w, lt, at_longer pre hd, rest⟩
    · have quiet : ¬ StepKeeps.Told m n o := by
        rintro ⟨e, he, kind | kind⟩ <;>
          obtain ⟨i, low, hi⟩ := HandleOrder.step_index he
        · exact takes ⟨i, e, low, hi, kind⟩
        · exact ends ⟨i, e, low, hi, kind⟩
      have same := fun r => StepKeeps.holders (r := r) reach step quiet
      constructor
      · intro y hy held
        obtain ⟨w, hw, holds, id⟩ := same_holder (heldApart next) (fun r => (same r).symm) hy held
        obtain ⟨t, z, ht, kind, strand, open'⟩ := old.held w hw holds
        refine ⟨t, z, at_longer pre ht, kind, strand.trans id, fun d v le hd is => ?_⟩
        by_cases less : d < m.trace.size
        · exact open' d v le (back hd less) is
        · exact ends ⟨d, v, Nat.le_of_not_lt less, hd, is⟩
      · intro t z ht kind
        rcases old.taken t z (back ht (never ht kind)) kind with ⟨y, hy, held, strand⟩ | ⟨d, w, lt, hd, rest⟩
        · obtain ⟨w, hw, holds, id⟩ := same_holder (heldApart reach) same hy held
          exact .inl ⟨w, hw, holds, id.trans strand⟩
        · exact .inr ⟨d, w, lt, at_longer pre hd, rest⟩

theorem statements (reach : Reaches c env (Machine.start c) m) : ∀ o, Statements m o := by
  refine reaches_invariant (fun m : Machine P => ∀ o, Statements m o) ?_
    (fun _ _ _ reach old step o => statements_step reach step (old o)) reach
  intro o
  constructor
  · intro y hy held
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    cases held
  · intro t z ht kind
    exact absurd (inside ht) (Nat.not_lt.mpr (event_late (env := env) (.refl _) ht (.inl kind)))

/-! ## The life of an object -/

/-- Each event of a longer trace that is not the start's is of a step whose
premises hold. -/
theorem turn_at (T : Turn c env J V den m n src) (first : (Machine.start c : Machine P).trace.size ≤ i)
    (hi : n.trace[i]? = some e) :
    ∃ m₀ m₁ s, StepOn c env n m₀ m₁ s ∧ Turn c env J V den m₀ m₁ s ∧ m₀.trace.size ≤ i ∧
      m₁.trace[i]? = some e ∧ m₀.trace.size ≤ m.trace.size := by
  by_cases less : i < m.trace.size
  · obtain ⟨m₀, m₁, s, on, low, here⟩ := locate T.reach i e first ((getElem?_of_prefix T.pre less).symm.trans hi)
    exact ⟨m₀, m₁, s, ⟨on.before, on.step, on.after.tail T.step⟩, T.earlier on, low, here, by omega⟩
  · exact ⟨m, n, src, ⟨T.reach, T.step, .refl _⟩, T, Nat.le_of_not_lt less, hi, Nat.le_refl _⟩

/-- An object that an event names, but as its creation, has a record before the
step. -/
theorem named_there (T : Turn c env J V den m n src) (low : m.trace.size ≤ j) (hj : n.trace[j]? = some e)
    {g : Bool} (named : e.kind.objectUse = some (o, g)) (old : e.kind ≠ .create o) : m.obj? o ≠ none := by
  have uses : e.kind.usesObject o = true := by
    unfold EvKind.usesObject
    split
    · rename_i eq
      rw [eq] at named
      cases named
    · simp [named]
  obtain ⟨s, x, before, rfl, look, here, _⟩ := origin T.reach T.step low hj uses
  have mem := List.mem_of_find?_eq_some look
  have held (holds : HeldLive.Holds x o) : m.obj? o ≠ none := by
    obtain ⟨ob, found, _⟩ := HeldLive.All.passed T.before.counted ⟨T.reach, .refl _⟩ x mem o holds
    rw [found]
    simp
  have from' := here.src
  generalize e.kind = ks at from' uses named old
  cases from' with
  | idle h =>
    rw [h o] at uses
    cases uses
  | row | made | word | test | release | emptied => cases named
  | share ran counted =>
    cases named
    obtain ⟨ob, found, _⟩ := counted
    rw [found]
    simp
  | begin ran selected =>
    cases named
    have taken : StepTaken c env n m x.id := by
      rw [show x.id = s from StepWalk.found_id look]
      exact ⟨T.reach, n, T.step, .refl _⟩
    have rows := T.faithful.stayLocal.1 m x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row
    obtain ⟨ob, found, _⟩ := there_of_live (live_of_root (rows.2.2.2.1 _ selected).2)
    rw [found]
    simp
  | create =>
    cases named
    exact absurd rfl old
  | effect mode selected =>
    cases named
    exact held (MemberStands.begun_holds mode selected)
  | complete had =>
    cases named
    exact held (.inl had)
  | close _ there | handleEnd _ there =>
    cases named
    exact there.elim id fun had => held (.inl had)
  | life _ found =>
    cases named
    rw [found]
    simp

/-- The handles of an object do not become fewer by events that end none. -/
theorem handles_grow : ∀ (es : List Event), (∀ e ∈ es, e.kind ≠ .handleEnd o) → ∀ ob : Obj,
    ob.handles ≤ (es.foldl (Obj.after o) ob).handles
  | [], _, _ => Nat.le_refl _
  | e :: es, quiet, ob => by
    refine Nat.le_trans ?_ (handles_grow es (fun d hd => quiet d (List.mem_cons_of_mem _ hd)) _)
    have here := quiet e List.mem_cons_self
    unfold Obj.after
    split
    · split
      · exact Nat.le_succ _
      · exact Nat.le_refl _
    · split
      · exact Nat.le_succ _
      · exact Nat.le_refl _
    · rename_i kind
      split
      · rename_i eq
        exact absurd (by rw [kind, eq]) here
      · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
    · exact Nat.le_refl _

/-- Where a strand owes the end of an object's life, a handle of the object has
ended. -/
theorem owed_ended (reach : Reaches c env (Machine.start c) m) :
    ∀ t ∈ m.strands, ∀ o r, Pending.endOfLife o r ∈ t.pending → ∃ e ∈ m.trace.toList, e.kind = .handleEnd o := by
  refine reaches_invariant (fun m : Machine P => ∀ t ∈ m.strands, ∀ o r, Pending.endOfLife o r ∈ t.pending →
    ∃ e ∈ m.trace.toList, e.kind = .handleEnd o) ?_ ?_ reach
  · intro t ht o r mem
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at ht
    subst ht
    cases mem
  · intro a b src before ih step t ht o r mem
    have pre := step_pre before step
    have next := before.tail step
    rcases OtherStep.newEntries before step t ht _ mem with ⟨x, hx, _, owed⟩ | more
    · obtain ⟨e, he, kind⟩ := ih x hx o r owed
      exact ⟨e, pre.subset he, kind⟩
    · refine Classical.byContradiction fun no => ?_
      have quiet : ∀ e ∈ stepEvents a b, e.kind ≠ .handleEnd o := by
        intro e he kind
        obtain ⟨i, _, hi⟩ := HandleOrder.step_index he
        exact no ⟨e, mem_trace hi, kind⟩
      obtain ⟨ob, found, zero⟩ : OtherStep.Zero b o :=
        (OtherStep.Inv.path next (OtherStep.Inv.start c)).owes t ht _ mem
      cases was : a.obj? o with
      | some ob' =>
        have same := ((frameFromEvents C P c env a b src before step).1 o ob' was).1
        cases Option.some.inj (found.symm.trans same)
        have grows := handles_grow _ quiet ob'
        exact more ⟨ob', was, by omega⟩
      | none =>
        obtain ⟨i, e, hi, made⟩ := creation_of next (by rw [found]; simp : b.obj? o ≠ none)
        by_cases old : i < a.trace.size
        · exact create_old before ((getElem?_of_prefix pre old).symm.trans hi) made was
        · obtain ⟨_, ob', _, there, one, _⟩ := create_born before step (Nat.le_of_not_lt old) hi made
          cases Option.some.inj (found.symm.trans there)
          omega

/-- The control that begins a statement makes the event of each object the
statement names. -/
theorem begin_in (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m (.strand s) = some n)
    (look : m.strand? s = some x) {f : Frame P} {callers : List (Frame P)} {store : Store}
    {evs : List RowEvent} {t : ObjId} {h : Atomic} {next : P} (named : o ∈ h.held t)
    (ran : Ran c m x f callers store evs (.atomicBegin t h next)) :
    ∃ b y, m.trace.size ≤ b ∧ n.trace[b]? = some y ∧ y.kind = .atomicBegin o := by
  have recs := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  have pre := step_pre reach step
  obtain ⟨b, es, control, eq⟩ :=
    ReplaySteps.rowNextOfPlain (step : stepBy c env m s = some n) look ran.owes ran.mode ran.frames
      ran.row rfl
  subst eq
  obtain ⟨rows, tr₀, _⟩ := row_lists recs x.id store evs (RowEvent.accesses evs)
  change (ReplaySteps.rowMachine m x.id store evs).trace.toList = _ at tr₀
  have recs₀ : (ReplaySteps.rowMachine m x.id store evs).record = true := by
    unfold ReplaySteps.rowMachine
    rw [Machine.noteClaims_record, Machine.emit_record]
    exact recs
  generalize ReplaySteps.rowMachine m x.id store evs = u at control tr₀ recs₀
  suffices ∃ y ∈ stepEvents m (commit b es), y.kind = .atomicBegin o by
    obtain ⟨y, mem, kind⟩ := this
    obtain ⟨q, low, hq⟩ := HandleOrder.step_index mem
    exact ⟨q, y, low, hq, kind⟩
  simp only [applyControl] at control
  split at control
  · cases control
  split at control
  · rename_i v began
    cases control
    obtain ⟨new, tr, each⟩ := StepKeeps.begins recs₀ began
    obtain ⟨y, mem, kind⟩ := each o named
    have tr₁ : v.trace.toList = m.trace.toList ++ (rows ++ new) := by
      rw [tr, tr₀, List.append_assoc]
    refine ⟨y, ?_, kind⟩
    change _ ∈ stepEvents m v
    rw [StepCounts.stepEvents_append tr₁]
    exact List.mem_append_right _ mem
  · cases control

/-- What a trace says of the statements on an object and of its life. -/
theorem history (T : Turn c env J V den m n src) (o : ObjId) : History m n o where
  begun := by
    rintro t z ht ⟨p, kind⟩
    obtain ⟨m₀, m₁, s', on, T₀, low, here, size⟩ := turn_at T (event_late T.next ht (.inl ⟨p, kind⟩)) ht
    obtain ⟨s, x, t', h, seen, next, rfl, look, mode, named, _⟩ := effect_at on.before on.step low here kind
    obtain ⟨_, m₂, m₃, y, f, callers, store, evs, on', look', ran, _⟩ :=
      beganAt on.before s x t' h seen next look mode
    obtain ⟨b, w, low', hw, began⟩ := begin_in on'.before on'.step look' named ran
    have hb := at_longer (StepOn.pre on') hw
    have less := inside hb
    refine ⟨b, w, by omega, by omega, ?_, began, ?_⟩
    · exact at_longer (prefix_of_reaches on.before (.step _ _ _ _ on.step on.after)) hb
    · exact (own_use on'.step low' hw (by rw [began]; rfl)).1.trans
        (own_use on.step low here (by rw [kind]; rfl)).1.symm
  ended := by
    intro t j z w lt ht hj kind later
    obtain ⟨m₀, m₁, s', on, T₀, low, here, _⟩ := turn_at T (event_late T.next hj (Or.imp_right Or.inr later)) hj
    have pre₀ := prefix_of_reaches on.before (.step _ _ _ _ on.step on.after)
    have pre₁ := StepOn.pre on
    have ht₁ := at_made on ht (Nat.lt_trans lt (inside here))
    suffices less : t < m₀.trace.size ∧ ∀ y ∈ m₀.strands, o ∉ y.holding by
      obtain ⟨old, free⟩ := less
      rcases (statements on.before o).taken t z (at_earlier on ht old) kind with
        ⟨y, hy, held, _⟩ | ⟨d, v, less, hd, rest⟩
      · exact absurd held (free y hy)
      · exact ⟨d, v, less, Nat.lt_of_lt_of_le (inside hd) low, at_longer pre₀ hd, rest⟩
    rcases later with ⟨p, takes⟩ | ⟨r, life⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, W⟩ := effect_at on.before on.step low here takes
      refine ⟨Nat.lt_of_not_le fun new => ?_, W.free⟩
      obtain ⟨_, _, _, _, _, _, _, once⟩ := W.effect
      obtain ⟨p', kind⟩ := kind
      have := once t z p' new ht₁ kind
      have := once j w p low here takes
      omega
    · obtain ⟨s, x, r', rest, ob, rfl, look, owes, found, live⟩ := life_new on.before on.step low here life
      refine ⟨Nat.lt_of_not_le fun new => ?_, fun y hy held => ?_⟩
      · obtain ⟨_, kind⟩ := kind
        obtain ⟨_, x', _, _, _, _, eq, look', mode, _⟩ := effect_at on.before on.step new ht₁ kind
        cases eq
        cases Option.some.inj (look.symm.trans look')
        have := StepKeeps.owesRuns on.before look (by rw [owes]; simp)
        rw [mode] at this
        cases this
      · have none := none_at_life T₀ look owes found live (.statement y.id)
        simp only [Machine.heldAt, strand?_of_nodup (strandIds_nodup on.before) hy, Option.any_some] at none
        simp [held] at none
  closes := by
    intro d y hd kind
    obtain ⟨m₀, m₁, s', on, _, low, here, _⟩ := turn_at T (event_late T.next hd (.inr (.inl kind))) hd
    obtain ⟨w, hw, rest⟩ := ended_next on.before on.step low here kind
    exact ⟨w, at_longer (StepOn.pre on) hw, rest⟩
  first := by
    intro c' i x w g hc made hi named
    refine Nat.le_of_not_lt fun less => ?_
    have not : w.kind ≠ .create o := fun again => by
      have := create_once T.next hi hc again made
      omega
    rcases Nat.lt_or_ge c' (Machine.start c : Machine P).trace.size with brought | later
    · exact start_creates_first less (at_start T.next (Nat.lt_trans less brought) hi) (at_start T.next brought hc)
        named made
    obtain ⟨m₀, m₁, s', on, T₀, low, here, _⟩ := turn_at T later hc
    have fresh := (create_new on.before on.step low here made).1
    by_cases old : i < m₀.trace.size
    · have hi₀ := at_earlier on hi old
      rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with brought | later
      · exact stays (.refl _) on.before (start_names (start_mem on.before brought hi₀) named) fresh
      obtain ⟨m₂, m₃, s₂, on', low', here'⟩ := locate on.before i w later hi₀
      exact stays on'.before (.step _ _ _ _ on'.step on'.after)
        (named_there (T₀.earlier on') low' here' named not) fresh
    · exact named_there T₀ (Nat.le_of_not_lt old) (at_made on hi (Nat.lt_trans less (inside here))) named not fresh
  last := by
    intro k x r hk life
    obtain ⟨m₀, m₁, s', on, _, low, here, size⟩ := turn_at T (life_late T.next hk life) hk
    obtain ⟨s, y, r', rest, _, _, look, owes, _⟩ := life_new on.before on.step low here life
    obtain ⟨e, he, ends⟩ := owed_ended on.before y (List.mem_of_find?_eq_some look) o r'
      (by rw [owes]; exact List.mem_cons_self)
    obtain ⟨h, hh⟩ := List.getElem?_of_mem he
    rw [Array.getElem?_toList] at hh
    have less := inside hh
    exact ⟨h, e, by omega, by omega,
      at_longer (prefix_of_reaches on.before (.step _ _ _ _ on.step on.after)) hh, ends⟩
  once := fun _ _ _ _ _ _ hk hl life life' => life_once T.next hk hl life life'
  dead := by
    rintro t k z x r ht hk ⟨p, kind⟩ life
    refine Nat.lt_of_not_le fun le => ?_
    obtain ⟨m₀, m₁, s', on, T₀, low, here, _⟩ := turn_at T (event_late T.next ht (.inl ⟨p, kind⟩)) ht
    obtain ⟨s, y, t', h, seen, next, rfl, look, mode, named, _⟩ := effect_at on.before on.step low here kind
    by_cases old : k < m₀.trace.size
    · obtain ⟨ob, found, live⟩ := HeldLive.All.passed T₀.before.counted ⟨on.before, .refl _⟩ y
        (List.mem_of_find?_eq_some look) o (MemberStands.begun_holds mode named)
      exact no_end on.before (live_of_there found live) (at_earlier on hk old) life
    · obtain ⟨_, y', _, _, _, eq, look', owes, _⟩ := life_new on.before on.step (Nat.le_of_not_lt old)
        (at_made on hk (Nat.lt_of_le_of_lt le (inside here))) life
      cases eq
      cases Option.some.inj (look.symm.trans look')
      have := StepKeeps.owesRuns on.before look (by rw [owes]; simp)
      rw [mode] at this
      cases this

/-! ## The uses in a statement -/

/-- One statement on `o` takes effect no later than the first access of a step,
and each use of the step from there on is in it, but the end of a handle and
what follows a completion. -/
def AllIn (n m₀ m₁ : Machine P) (o : ObjId) : Prop :=
  ∃ t z, (∀ i e a, m₀.trace.size ≤ i → m₁.trace[i]? = some e → e.kind = .access a → t ≤ i) ∧
    ∀ k d, m₀.trace.size ≤ k → m₁.trace[k]? = some d → d.kind.isUse = true → t ≤ k →
      (∀ l w, m₀.trace.size ≤ l → l < k → m₁.trace[l]? = some w → ∀ o', w.kind ≠ .atomicEnd o') →
      InStatement n o t k z d

/-- A context that contains a strand of `m₀` later on is one of `m₀`. -/
theorem context_back (reach : Reaches c env (Machine.start c) m₀) (path : Reaches c env m₀ n)
    (look : m₀.strand? s = some x) {y : StrandId} (context : IsContext n y) (under : y <+: s) : IsContext m₀ y := by
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have owner := (StrandOrigins.everyone reach s x look).origin inv look
  obtain ⟨w, hw, no⟩ := context
  obtain ⟨v, hv⟩ := (StrandTrace.growth reach path).old y (owner.used.above (under.trans owner.under)) ⟨w, hw⟩
  obtain ⟨w', hw', same⟩ := member_kept reach path y v hv
  cases Option.some.inj (hw.symm.trans hw')
  exact ⟨v, hv, same.symm.trans no⟩

/-- A state already held at entry to the turn covers even a leading
use before the first access, including a turn with no state access. -/
theorem held_uses (on : StepOn c env n m₀ m₁ src) (look : m₀.strand? src.concerns = some x)
    (active : x.completed = false) (holds : o ∈ x.reach.holding) :
    ∃ t z, t < m₀.trace.size ∧
      ∀ k d, m₀.trace.size ≤ k → m₁.trace[k]? = some d → d.kind.isUse = true →
        (∀ l w, m₀.trace.size ≤ l → l < k → m₁.trace[l]? = some w → ∀ o', w.kind ≠ .atomicEnd o') →
        InStatement n o t k z d := by
  have reach := on.before
  have log := StrandTrace.logged reach
  have path := Reaches.step _ _ _ _ on.step on.after
  have pre := prefix_of_reaches reach path
  obtain ⟨h, hh, own, under⟩ := MemberStands.holderUnder reach _ x (Nat.lt_succ_self _)
    (List.mem_of_find?_eq_some look) active o holds
  rw [show x.id = src.concerns from StepWalk.found_id look] at under
  obtain ⟨t, z, ht, kind, strand, open'⟩ := (statements reach o).held h hh own
  refine ⟨t, z, inside ht, fun k d low hk use no => ?_⟩
  have same : d.strand = src.concerns := (own_use on.step low hk use).1
  refine ⟨at_longer pre ht, kind, Nat.le_of_lt (Nat.lt_of_lt_of_le (inside ht) low), at_longer (StepOn.pre on) hk,
    fun l w le less hl ends => ?_, ?_, fun y context above => ?_⟩
  · by_cases old : l < m₀.trace.size
    · exact open' l w le (at_earlier on hl old) ends
    · exact no l w (Nat.le_of_not_lt old) less (at_made on hl (Nat.lt_trans less (inside hk))) o ends
  · rw [strand, same]
    exact under.pre log
  · rw [same] at above
    rw [strand]
    exact under.above log (context_back reach path look context above) above

/-- The uses of a step of a strand that reaches an object's state are in the
statement of the strand that holds the object. -/
theorem reached_in (on : StepOn c env n m₀ m₁ src) (look : m₀.strand? src.concerns = some x)
    (active : x.completed = false) (holds : o ∈ x.reach.holding) : AllIn n m₀ m₁ o := by
  obtain ⟨t, z, early, all⟩ := held_uses on look active holds
  exact ⟨t, z, fun _ _ _ low _ _ => Nat.le_of_lt (Nat.lt_of_lt_of_le early low),
    fun k d low hk use _ => all k d low hk use⟩

/-- The uses of the step at which a statement takes effect are in it from its
effect on the object on. -/
theorem taking_in (on : StepOn c env n m₀ m₁ (.strand s)) (T : Taking m₀ m₁ s o) : AllIn n m₀ m₁ o := by
  obtain ⟨t, z, low₀, hz, kind, strand, first, _⟩ := T.effect
  refine ⟨t, z, first, fun k d low hk use after _ => ?_⟩
  have same : d.strand = z.strand := (own_use on.step low hk use).1.trans strand.symm
  refine ⟨at_longer (StepOn.pre on) hz, kind, after, at_longer (StepOn.pre on) hk, fun l w le less hl ends => ?_,
    by rw [same]; exact List.prefix_refl _, fun y _ above => same ▸ above⟩
  exact T.calm l w (Nat.le_trans low₀ le) (at_made on hl (Nat.lt_trans less (inside hk))) o ends

/-! ## The accesses -/

theorem state_object {kind : ObjKind} (h : kind.root o' = .state o) : o' = o :=
  root_identity (k' := .shared) h

/-- Where an access to an object's state is made: in a step whose uses are in
one statement on the object, right after the object's creation, or after the
strand ended the object's life. -/
theorem accesses (on : StepOn c env n m₀ m₁ src) (low : m₀.trace.size ≤ i) (hi : m₁.trace[i]? = some e)
    (kind : e.kind = .access a) (root : a.place.root = .state o) :
    AllIn n m₀ m₁ o ∨
    (∃ q d, i = q + 1 ∧ m₀.trace.size ≤ q ∧ m₁.trace[q]? = some d ∧ d.kind = .create o ∧ d.strand = e.strand) ∨
    ∃ q d r, q < i ∧ m₁.trace[q]? = some d ∧ d.kind = .endOfLife o r ∧ d.strand = e.strand := by
  have reach := on.before
  have recs := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  have use := use_of_access kind
  have own := (own_use on.step low hi use).1
  have pre := step_pre reach on.step
  obtain ⟨x, look, active⟩ : ∃ x, m₀.strand? src.concerns = some x ∧ x.completed = false := by
    cases src with
    | strand s =>
      obtain ⟨x, _, look, active, _⟩ := HeldLive.ownStep (show stepBy c env m₀ s = some m₁ from on.step)
      exact ⟨x, look, active⟩
    | host s =>
      obtain ⟨x, _, look, active, _⟩ := HeldLive.hostStep on.step
      exact ⟨x, look, active⟩
    | terminate =>
      exfalso
      have step := on.step
      simp only [stepAt] at step
      split at step
      · obtain ⟨_, tr, _⟩ := StepCounts.terminated recs step
        have mem := mem_events low hi
        rw [StepCounts.stepEvents_append tr] at mem
        obtain rfl := List.mem_singleton.mp mem
        cases kind
      · cases step
  have mem := List.mem_of_find?_eq_some look
  have within (holds : o ∈ x.reach.holding) := reached_in on look active holds
  rcases sources reach on.step with ⟨s, y, rfl, look', path⟩ | ⟨hs, holds, es, tr, each⟩
  · obtain rfl : x = y := Option.some.inj (look.symm.trans look')
    obtain ⟨before, here, seen, _, last⟩ := eventAt path low hi
    have from' := here.src
    rw [kind] at from'
    cases from' with
    | idle _ state _ =>
      rcases state a rfl o root with holds | ⟨q, rest, owes⟩
      · exact .inl (within (ChildWrites.writeHolding_sub holds))
      · exact .inl (within (OwedReceivers.receives_reached reach x mem q a.place
          (by rw [owes]; exact List.mem_cons_self) o root))
    | row deferred ran split _ =>
      have adm := ReplayMatch.rowAdmittedFrom x.reach _ ran.row (by simp [RowEvent.accesses]) { a with deferred }
        (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
      exact .inl (within (admitted_state adm root))
    | made kind' _ ends =>
      obtain rfl := state_object root
      obtain ⟨_, eq⟩ := ends
      obtain ⟨q, d, next, low', hd, made⟩ := last _ _ eq
      exact .inr (.inl ⟨q, d, next, low', hd, made, (own_use on.step low' hd (by rw [made]; rfl)).1.trans own.symm⟩)
    | word _ _ _ root' => cases root.symm.trans root'
    | test _ mode _ tested split _ =>
      have adm := MemberObjects.test_admitted _ tested (fun _ h => absurd h List.not_mem_nil) a
        (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
      refine .inl (taking_in on (taking reach on.step look mode (admitted_state adm root) ⟨e, mem_events low hi, fun a' eq w word => ?_⟩))
      cases EvKind.access.inj (kind.symm.trans eq)
      cases root.symm.trans word
    | @release p walk rest owes =>
      rcases releaseEnded reach x mem p walk (by rw [owes]; exact List.mem_cons_self) with
        adm | ⟨kind', o', root', d, hd, strand, r, life⟩
      · exact .inl (within (ChildWrites.writeHolding_sub (admitted_state adm root)))
      · obtain rfl := state_object (root'.symm.trans root)
        obtain ⟨q, hq⟩ := List.getElem?_of_mem hd
        rw [Array.getElem?_toList] at hq
        exact .inr (.inr ⟨q, d, r, Nat.lt_of_lt_of_le (inside hq) low, at_longer pre hq, life,
          (strand.trans (StepWalk.found_id look)).trans own.symm⟩)
    | emptied _ after =>
      obtain rfl := state_object root
      obtain ⟨q, d, low', less, hd, life⟩ := seen _ after
      exact .inr (.inr ⟨q, d, _, less, hd, life, (own_use on.step low' hd (by rw [life]; rfl)).1.trans own.symm⟩)
  · have there := mem_events low hi
    rw [StepCounts.stepEvents_append tr] at there
    obtain ⟨y, look', write⟩ := holds o ((each e there).2.1 a kind o root)
    obtain rfl : x = y := Option.some.inj (look.symm.trans look')
    exact .inl (within (ChildWrites.writeHolding_sub write))

/-- Every access to an object's state is classified. -/
theorem classified (reach : Reaches c env (Machine.start c) n) (hi : n.trace[i]? = some e)
    (kind : e.kind = .access a) (root : a.place.root = .state o) : Classified n o i e := by
  obtain ⟨m₀, m₁, s, on, low, here⟩ :=
    locate reach i e (of_step reach hi fun _ mem eq => Machine.start_event_access mem a (eq.trans kind)) hi
  have pre := StepOn.pre on
  rcases accesses on low here kind root with
    ⟨t, z, first, all⟩ | ⟨q, d, next, _, hd, made, same⟩ | ⟨q, d, r, less, hd, life, same⟩
  · exact .statement (all i e low here (use_of_access kind) (first i e a low here kind)
      (access_first on.before on.step here kind))
  · exact .creation next (at_longer pre hd) made same
  · exact .cleanup less (at_longer pre hd) life same

/-! ## The two statements -/

/-- Two conflicting accesses to the state of an object, one of which is in a
statement on it, execute for no two members of one site. -/
theorem no_members (T : Turn c env J V den m n src) (hi : n.trace[i]? = some e) (hj : n.trace[j]? = some e')
    {a' : Access} (ki : e.kind = .access a) (kj : e'.kind = .access a') (root : a.place.root = .state o)
    (root' : a'.place.root = .state o) (clash : conflict n.trace i j = true) {t' : Nat} {z' : Event}
    (one : InStatement n o t i z e) (two : InStatement n o t' j z' e') : ¬ Apart n e.origin e'.origin := by
  intro apart
  have story := history T o
  have none := permissionSeparates C P Q c env J V den n T.sound T.faithful.positions T.permitted T.next
    T.faithful.covered
    T.faithful.sites T.faithful.names i j e e' hi hj apart (one.no_release story ki root)
    (two.no_release story kj root')
    (fun b kb => by cases EvKind.access.inj (ki.symm.trans kb); rw [root]; rfl)
  rw [clash] at none
  cases none

end StateOrder

open StateOrder HandleOrder in
/-- Where two steps access a shared object's state and conflict, each leading
use of the earlier step happens before the later access. -/
theorem statementUsesOrdered : StatementUsesOrdered := by
  intro C P Q _ c env J V den m n src sound permitted values reach step faithful free order
  have T : Turn c env J V den m n src := ⟨sound, permitted, values, reach, step, faithful, free, order⟩
  have strands := strandsAt T.next
  constructor
  · intro i j e a lt _ hi ki root clash
    obtain ⟨o, root⟩ : ∃ o, a.place.root = .state o := by
      cases r : a.place.root with
      | state o => exact ⟨o, rfl⟩
      | _ => rw [r] at root; exact root.elim
    obtain ⟨e', a', hj, kj, other, over⟩ := conflict_elim clash hi ki
    have root' := (roots_eq over).symm.trans root
    have story := StateOrder.history T o
    have later := classified T.next hj kj root'
    have use' := use_of_access kj
    cases classified T.next hi ki root with
    | creation eq hx made same =>
      subst eq
      rcases HandlePlaces.before_from_creation hx hi made same
        (creation_then strands story T.pre T.order hx made hj lt use' later) with eq | before
      · omega
      · exact before
    | statement one =>
      exact statement_then strands story one (use_of_access ki) hj lt use' later
        fun _ _ two => no_members T hi hj ki kj root root' clash one two
    | cleanup less hk life same =>
      exact (cleanup_last story hk life less lt (same ▸ other) later).elim
  · intro m₀ m₁ s i j k e a on low hi ki root lt _ clash lead
    obtain ⟨o, root⟩ : ∃ o, a.place.root = .state o := by
      cases r : a.place.root with
      | state o => exact ⟨o, rfl⟩
      | _ => rw [r] at root; exact root.elim
    have hi' := at_longer (StepOn.pre on) hi
    obtain ⟨e', a', hj, kj, other, over⟩ := conflict_elim clash hi' ki
    have root' := (roots_eq over).symm.trans root
    have story := StateOrder.history T o
    have later := classified T.next hj kj root'
    have use := use_of_access ki
    have use' := use_of_access kj
    obtain ⟨lowk, d, hk, usek, _, none⟩ := lead
    have hk' := at_longer (StepOn.pre on) hk
    obtain ⟨si, oi⟩ := own_use on.step low hi use
    obtain ⟨sk, ok⟩ := own_use on.step lowk hk usek
    have after : m₁.trace.size ≤ j := Nat.le_of_not_lt fun less =>
      other (si.trans (own_use on.step (by omega) (at_made on hj less) use').1.symm)
    have less : k < j := Nat.lt_of_lt_of_le (StrandTrace.inside hk) after
    rcases accesses on low hi ki root with
      ⟨t, z, first, all⟩ | ⟨q, x, next, lowq, hq, made, same⟩ | ⟨q, x, r, lq, hq, life, same⟩
    · have one := all i e low hi use (first i e a low hi ki) (access_first on.before on.step hi ki)
      have apart : ∀ {y : Event}, y.origin = e.origin → ∀ t' z', InStatement n o t' j z' e' → ¬ Apart n y.origin e'.origin :=
        fun same _ _ two => same ▸ no_members T hi' hj ki kj root root' clash one two
      by_cases before : t ≤ k
      · exact statement_then strands story (all k d lowk hk usek before fun l w low' less' hl o' => (none l w low' less' hl o').2)
          usek hj less use' later (apart (ok.trans oi.symm))
      · -- The statement's effect on another object it names comes before its effect on `o`.
        have earlier : k < t := Nat.lt_of_not_le before
        have usez : z.kind.isUse = true := by obtain ⟨_, taken⟩ := one.takes; rw [taken]; rfl
        have hz := at_made on one.effect (Nat.lt_of_le_of_lt one.after (StrandTrace.inside hi))
        obtain ⟨sz, oz⟩ := own_use on.step (Nat.le_of_lt (Nat.lt_of_le_of_lt lowk earlier)) hz usez
        exact StrandOrder.hb_trans (StrandOrder.same_hb earlier hk' one.effect (sk.trans sz.symm))
          (statement_then strands story one.start usez hj (Nat.lt_of_le_of_lt one.after lt) use' later
            (apart (oz.trans oi.symm)))
    · have le : k ≤ q := Nat.le_of_not_lt fun more => (none q x lowq more hq o).1 made
      have hq' := at_longer (StepOn.pre on) hq
      have before := creation_then strands story T.pre T.order hq' made hj (next ▸ lt) use' later
      rcases Nat.eq_or_lt_of_le le with rfl | more
      · exact before
      · exact StrandOrder.hb_trans (StrandOrder.same_hb more hk' hq' ((sk.trans si.symm).trans same.symm)) before
    · exact (cleanup_last story (at_longer (StepOn.pre on) hq) life lq lt (same ▸ other) later).elim

/-- A step leaves no race on a shared object's state. -/
theorem statesOrdered : StatesOrdered := statesOrdered_of_statementUses statementUsesOrdered

end Kernel
