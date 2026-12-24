import Whitefoot.ConcurrencyProof.Invariants
import Whitefoot.ConcurrencyProof.StepCounts
import Whitefoot.ConcurrencyProof.StrandOrigins
import Whitefoot.RaceByEvents

/-!
# The trace of a strand and of its starter (#1930)

At every machine an execution reaches, the trace holds these facts about each
strand `w` but the root (`Log`):

- the start of `w` comes before each event of `w`;
- where `w` is a member of a taken site, its starter recorded that start, and
  is joining it still or recorded its join after the last event of `w`, `w`
  having completed;
- between the start and the join of such a member, or the end of the trace,
  the starter uses nothing and starts only the member's siblings (`Beside`);
- the strand that recorded an event is the longest that prefixes the event's
  origin, so no context lies between a strand and the origin it was started
  from.

Each speaks of one member and its starter, and a step keeps it (`Log.step`).
`ConcurrencyProof/StrandOrder.lean` orders two strands from them, by climbing
from starter to starter.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel
namespace StrandTrace

open Lineage HeldLive

variable {C P : Type} {m n u : Machine P} {r s t v w : StrandId} {x X z st : Strand P}
  {i j k l : Nat} {d e : Event}

/-! ## The events of a trace by index -/

theorem inside {t : Array Event} (h : t[i]? = some e) : i < t.size :=
  (Array.getElem?_eq_some_iff.mp h).1

theorem at_append {t t' : Array Event} {es : List Event} (h : t'.toList = t.toList ++ es) (i : Nat) :
    t'[t.size + i]? = es[i]? := by
  rw [← Array.getElem?_toList, h, List.getElem?_append_right (by simp)]
  simp

theorem mem_events (new : u.trace.size ≤ i) (h : n.trace[i]? = some e) : e ∈ stepEvents u n := by
  unfold stepEvents
  apply List.mem_of_getElem? (i := i - u.trace.size)
  rw [List.getElem?_drop, Nat.add_sub_cancel' new, Array.getElem?_toList]
  exact h

/-! ## Siblings -/

theorem siblings_symm (h : Siblings m v w) : Siblings m w v := by
  obtain ⟨k, k', hk, hk', tk, tk', origin, site, index⟩ := h
  exact ⟨k', k, hk', hk, tk', tk, origin.symm, site.symm, index.symm⟩

theorem beside_mono (sub : ∀ p ∈ u.members, p ∈ n.members) {q : EvKind} (h : Beside u w q) :
    Beside n w q := by
  refine ⟨h.1, fun v e => (h.2 v e).imp_right ?_⟩
  rintro ⟨k, k', hk, hk', rest⟩
  exact ⟨k, k', sub _ hk, sub _ hk', rest⟩

theorem beside_termination {v : Held} : Beside m w (.hostTermination v) :=
  ⟨rfl, fun _ e => by cases e⟩

theorem beside_join {v : StrandId} : Beside m w (.join v) :=
  ⟨rfl, fun _ e => by cases e⟩

/-! ## What the trace holds of each strand -/

/-- Strand `r` waits to join strand `w`. -/
def Joining (m : Machine P) (r w : StrandId) : Prop :=
  ∃ p, m.strand? r = some p ∧ p.completed = false ∧ p.pending = [] ∧ p.mode.joins w = true

/-- After event `k`, and within the bound, strand `r` records only what is
beside `w`. -/
def Idle (m : Machine P) (r w : StrandId) (k : Nat) (within : Nat → Prop) : Prop :=
  ∀ i d, k < i → within i → m.trace[i]? = some d → d.strand = r → Beside m w d.kind

/-- Strand `r` recorded the join of `w`, after every event of `w`, and between
event `k` and that join only what is beside `w`. -/
def Joined (m : Machine P) (r w : StrandId) (k : Nat) : Prop :=
  ∃ l d, k < l ∧ m.trace[l]? = some d ∧ d.strand = r ∧ d.kind = .join w ∧
    (∀ i e, m.trace[i]? = some e → e.strand = w → i < l) ∧ Idle m r w k (· < l)

/-- Event `k`, which is `e`, starts strand `w`, whose record is `st`. -/
structure Begin (m : Machine P) (w : StrandId) (st : Strand P) (k : Nat) (e : Event) : Prop where
  here : m.trace[k]? = some e
  kind : e.kind = .start w
  child : ∃ j, w = e.origin ++ [j]
  later : ∀ i d, m.trace[i]? = some d → d.strand = w → k < i
  starter : st.member = true → e.strand = st.starter
  span : st.member = true →
    (Joining m st.starter w ∧ Idle m st.starter w k fun _ => True) ∨
      (st.completed = true ∧ Joined m st.starter w k)

/-- What the trace of a machine holds of its strands. The host's termination
names the root context and no origin that runs. -/
structure Log (m : Machine P) : Prop where
  root : IsContext m []
  known : ∀ (i : Nat) (e : Event), m.trace[i]? = some e → Present m e.strand
  homes : ∀ (i : Nat) (e : Event), m.trace[i]? = some e → (∀ v, e.kind ≠ .hostTermination v) →
    Owner m e.strand e.origin
  begun : ∀ w st, m.strand? w = some st → w ≠ [] → ∃ k e, Begin m w st k e

/-- A member's starter owns the origin the member was started from. -/
theorem Log.parent (log : Log m) (look : m.strand? w = some st) (member : st.member = true) :
    ∃ o j, w = o ++ [j] ∧ Owner m st.starter o := by
  have ne : w ≠ [] := by
    rintro rfl
    obtain ⟨y, hy, no⟩ := log.root
    cases Option.some.inj (hy.symm.trans look)
    rw [member] at no
    cases no
  obtain ⟨k, e, b⟩ := log.begun w st look ne
  obtain ⟨j, id⟩ := b.child
  exact ⟨e.origin, j, id, b.starter member ▸ log.homes k e b.here fun v h => by
    rw [b.kind] at h; cases h⟩

/-! ## A step -/

/-- What a step from `u` to `n` leaves of the strands `u` has and of its trace,
where `By` holds of the strand that takes the step. -/
structure Adds (u n : Machine P) (By : StrandId → Prop) : Prop where
  trace : u.trace.toList <+: n.trace.toList
  members : ∀ p ∈ u.members, p ∈ n.members
  own : ∀ i e, u.trace.size ≤ i → n.trace[i]? = some e →
    By e.strand ∨ (e.strand = [] ∧ ∃ v, e.kind = .hostTermination v)
  active : ∀ t z, By t → u.strand? t = some z → z.completed = false
  kept : ∀ t z, ¬ By t → u.strand? t = some z → n.strand? t = some z
  joins : ∀ t p w, By t → u.strand? t = some p → p.pending = [] → p.mode.joins w = true →
    (∀ z, u.strand? w = some z → z.completed = true) ∧
    ∃ l d, u.trace.size ≤ l ∧ n.trace[l]? = some d ∧ d.strand = t ∧ d.kind = .join w ∧
      ∀ i e, u.trace.size ≤ i → i < l → n.trace[i]? = some e → ∃ v, e.kind = .join v

namespace Adds

variable {By : StrandId → Prop}

theorem lift (h : Adds u n By) (hi : u.trace[i]? = some e) : n.trace[i]? = some e :=
  (getElem?_of_prefix h.trace (inside hi)).trans hi

theorem old (h : Adds u n By) (hi : n.trace[i]? = some e) (lt : i < u.trace.size) :
    u.trace[i]? = some e :=
  (getElem?_of_prefix h.trace lt).symm.trans hi

/-- The start of a strand `u` has stays what it was. -/
theorem begins (h : Adds u n By) {st' : Strand P} (look : u.strand? w = some st) (ne : w ≠ [])
    (member : st'.member = st.member)
    (starter : st'.starter = st.starter) (done : st.completed = true → st'.completed = true)
    (b : Begin u w st k e) : Begin n w st' k e := by
  have low := inside b.here
  refine ⟨h.lift b.here, b.kind, b.child, fun i d hi hd => ?_, fun is => ?_, fun is => ?_⟩
  · by_cases lt : i < u.trace.size
    · exact b.later i d (h.old hi lt) hd
    · omega
  · rw [starter]
    exact b.starter (member ▸ is)
  · have is' : st.member = true := member ▸ is
    rw [starter]
    rcases b.span is' with ⟨⟨p, hp, active, pending, joins⟩, idle⟩ | ⟨completed, l, d, lt, hl, ds, dk, last, idle⟩
    · by_cases by' : By st.starter
      · obtain ⟨all, l, d, le, hl, ds, dk, first⟩ := h.joins _ p w by' hp pending joins
        refine .inr ⟨done (all st look), l, d, by omega, hl, ds, dk, fun i e hi he => ?_,
          fun i e ki il hi he => ?_⟩
        · by_cases lt : i < u.trace.size
          · omega
          · rcases h.own i e (Nat.le_of_not_lt lt) hi with own | ⟨root, _⟩
            · rw [he] at own
              have := h.active w st own look
              rw [all st look] at this
              cases this
            · exact absurd (he.symm.trans root) ne
        · by_cases lt : i < u.trace.size
          · exact beside_mono h.members (idle i e ki trivial (h.old hi lt) he)
          · obtain ⟨v, kind⟩ := first i e (Nat.le_of_not_lt lt) il hi
            rw [kind]
            exact beside_join
      · refine .inl ⟨⟨p, h.kept _ p by' hp, active, pending, joins⟩, fun i e ki _ hi he => ?_⟩
        by_cases lt : i < u.trace.size
        · exact beside_mono h.members (idle i e ki trivial (h.old hi lt) he)
        · rcases h.own i e (Nat.le_of_not_lt lt) hi with own | ⟨_, v, kind⟩
          · exact absurd (he ▸ own) by'
          · rw [kind]
            exact beside_termination
    · have high := inside hl
      refine .inr ⟨done completed, l, d, lt, h.lift hl, ds, dk, fun i e hi he => ?_,
        fun i e ki il hi he => beside_mono h.members (idle i e ki il (h.old hi (by omega)) he)⟩
      by_cases lt : i < u.trace.size
      · exact last i e (h.old hi lt) he
      · rcases h.own i e (Nat.le_of_not_lt lt) hi with own | ⟨root, _⟩
        · rw [he] at own
          have := h.active w st own look
          rw [completed] at this
          cases this
        · exact absurd (he.symm.trans root) ne

end Adds

/-- A member's starter is not the member. -/
theorem Log.apart (log : Log m) (look : m.strand? w = some st) (member : st.member = true) :
    st.starter ≠ w ∧ w ≠ [] ∧ st.starter.length < w.length := by
  obtain ⟨o, j, rfl, own⟩ := log.parent look member
  have le := lengthLe own.under
  have lt : st.starter.length < (o ++ [j]).length := by simp; omega
  exact ⟨fun eq => by rw [eq] at lt; exact Nat.lt_irrefl _ lt, by simp, lt⟩

/-- What a step of strand `s`, whose record was `x` and is `X` after it, leaves
of the machine `u`. -/
structure Move (u n : Machine P) (s : StrandId) (x X : Strand P) : Prop where
  adds : Adds u n (· = s)
  before : u.strand? s = some x
  here : n.strand? s = some X
  same : Same x X
  each : ∀ t z, t ≠ s → n.strand? t = some z →
    u.strand? t = some z ∨ (u.strand? t = none ∧ Arrived u n x X z)
  owner : Owner u s x.origin
  growth : Growth u n
  record : u.record = true
  origins : ∀ (i : Nat) (e : Event), u.trace.size ≤ i → n.trace[i]? = some e →
    (∀ v, e.kind ≠ .hostTermination v) → e.strand = s ∧ e.origin = x.origin

/-- The start of a strand `w` the step adds: the step records it from the
origin it runs in, before each event of `w`, and after it no use. -/
theorem Move.arrival (mv : Move u n s x X) (log : Log u) (ne : w ≠ s) (absent : u.strand? w = none)
    (id : z.id = w) (ar : Arrived u n x X z) : ∃ k e, u.trace.size ≤ k ∧ n.trace[k]? = some e ∧
      e.kind = .start w ∧ e.strand = s ∧ e.origin = x.origin ∧
      (∀ i d, n.trace[i]? = some d → d.strand = w → k < i) ∧
      ∀ i d, k < i → n.trace[i]? = some d →
        d.kind.isUse = false ∧ (z.member = true → Beside n w d.kind) := by
  have nil : w ≠ [] := by
    rintro rfl
    obtain ⟨y, hy, _⟩ := log.root
    rw [absent] at hy
    cases hy
  obtain ⟨before, after, e, trace, kind, quiet⟩ := ar.starts mv.record
  have here : n.trace[u.trace.size + before.length]? = some e := by
    rw [at_append trace, List.getElem?_append_right (Nat.le_refl _)]
    simp
  obtain ⟨own, origin⟩ := mv.origins _ _ (Nat.le_add_right _ _) here fun v h => by
    rw [kind] at h
    cases h
  refine ⟨_, e, Nat.le_add_right _ _, here, by rw [kind, id], own, origin, fun i d hi hd => ?_,
    fun i d ki hi => ?_⟩
  · by_cases lt : i < u.trace.size
    · obtain ⟨y, hy⟩ := log.known i d (mv.adds.old hi lt)
      rw [hd, absent] at hy
      cases hy
    · rcases mv.adds.own i d (Nat.le_of_not_lt lt) hi with own | ⟨root, _⟩
      · exact absurd (hd.symm.trans own) ne
      · exact absurd (hd.symm.trans root) nil
  · obtain ⟨q, rfl⟩ : ∃ q, i = u.trace.size + (before.length + (q + 1)) :=
      ⟨i - (u.trace.size + before.length + 1), by omega⟩
    rw [at_append trace, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_cons_succ] at hi
    exact id ▸ quiet d (List.mem_of_getElem? hi)

theorem Move.arrives (mv : Move u n s x X) (log : Log u) (ne : w ≠ s) (absent : u.strand? w = none)
    (id : z.id = w) (ar : Arrived u n x X z) : ∃ k e, Begin n w z k e := by
  obtain ⟨k, e, _, here, kind, own, origin, later, quiet⟩ := mv.arrival log ne absent id ar
  have starter (member : z.member = true) : z.starter = s :=
    (ar.starter member).1.trans (foundId mv.here)
  obtain ⟨j, child⟩ := ar.child
  refine ⟨k, e, here, kind, ⟨j, by rw [origin, ← id]; exact child⟩, later,
    fun member => own.trans (starter member).symm,
    fun member => .inl ⟨⟨X, ?_, ?_⟩, fun i d ki _ hi _ => (quiet i d ki hi).2 member⟩⟩
  · rw [starter member]
    exact mv.here
  · obtain ⟨_, active, pending, joins, _⟩ := ar.starter member
    exact ⟨active, pending, id ▸ joins⟩

theorem Move.log (mv : Move u n s x X) (log : Log u) : Log n := by
  refine ⟨?_, fun i e hi => ?_, fun i e hi live => ?_, fun w y hy ne => ?_⟩
  · obtain ⟨y, hy, no⟩ := log.root
    by_cases eq : [] = s
    · subst eq
      cases Option.some.inj (hy.symm.trans mv.before)
      exact ⟨X, mv.here, mv.same.member.trans no⟩
    · exact ⟨y, mv.adds.kept _ y eq hy, no⟩
  · by_cases lt : i < u.trace.size
    · exact mv.growth.present _ (log.known i e (mv.adds.old hi lt))
    · rcases mv.adds.own i e (Nat.le_of_not_lt lt) hi with own | ⟨root, _⟩
      · exact ⟨X, by rw [own]; exact mv.here⟩
      · rw [root]
        obtain ⟨y, hy, _⟩ := log.root
        exact mv.growth.present _ ⟨y, hy⟩
  · by_cases lt : i < u.trace.size
    · exact mv.growth.owner (log.homes i e (mv.adds.old hi lt) live)
    · obtain ⟨own, origin⟩ := mv.origins i e (Nat.le_of_not_lt lt) hi live
      rw [own, origin]
      exact mv.growth.owner mv.owner
  · by_cases eq : w = s
    · subst eq
      cases Option.some.inj (hy.symm.trans mv.here)
      obtain ⟨k, e, b⟩ := log.begun w x mv.before ne
      refine ⟨k, e, mv.adds.begins mv.before ne mv.same.member mv.same.starter (fun done => ?_) b⟩
      rw [mv.adds.active w x rfl mv.before] at done
      cases done
    · rcases mv.each w y eq hy with old | ⟨absent, ar⟩
      · obtain ⟨k, e, b⟩ := log.begun w y old ne
        exact ⟨k, e, mv.adds.begins old ne rfl rfl (fun done => done) b⟩
      · exact mv.arrives log eq absent (foundId hy) ar

/-! ## The step at a join -/

section
variable [Code C P] {c : C} {env : Env} {src : StepSource}

open StepCounts in
/-- A step of a strand that waits at a join records every join first, each of
a strand that has completed. -/
theorem join_shape (rec : u.record = true) (step : stepBy c env u s = some n)
    (look : u.strand? s = some x) (pending : x.pending = []) (joins : x.mode.joins w = true) :
    ∃ (ids : List StrandId) (rest : List Event), w ∈ ids ∧
      (∀ i ∈ ids, ∀ z, u.strand? i = some z → z.completed = true) ∧
      n.trace.toList = u.trace.toList ++
        (ids.map (fun i => ({ strand := s, kind := .join i, origin := u.originOf s } : Event)) ++ rest) := by
  obtain ⟨b, eff, raw⟩ := stepBy_next step
  rw [ReplaySteps.commitOf step raw]
  obtain ⟨live, ⟨y, look', active⟩, room⟩ := stepStrand_next_shape raw
  cases Option.some.inj (look'.symm.trans look)
  cases mode : x.mode with
  | joining ids cells next =>
    rw [mode] at joins
    simp only [stepStrand, live, look, active, room, pending, mode, Bool.false_eq_true, ↓reduceIte] at raw
    split at raw
    · cases raw
    · rename_i waits
      split at raw
      · rename_i a reduced
        split at raw
        · rename_i a' results
          cases raw
          have base := emit_log rec s (ids.map EvKind.join)
          have tally := (((Tally.refl _).reduceAll reduced).results results).emit
            (ks := (ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd a')) (by
              intro k hk
              obtain ⟨act, _, hk⟩ := List.mem_flatMap.mp hk
              exact plainExit _ act k hk)
          obtain ⟨rest, trace, _⟩ := tally.events
          refine ⟨ids, rest, List.contains_iff_mem.mp joins,
            fun i hi z hz => StrandOrigins.waited waits hi hz, ?_⟩
          refine Eq.trans (by exact trace) ?_
          rw [base.2, List.append_assoc]
          simp [FrameStep.emitted, Function.comp_def]
        · cases raw
      · cases raw
  | _ => rw [mode] at joins; cases joins

/-- Every event of a step is made by the strand the step concerns at its
running origin, or is the host's termination. -/
def EventsOwn : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (a n : Machine P) (src : StepSource),
    stepAt c env a src = some n → ∀ e ∈ stepEvents a n,
      (e.strand = src.concerns ∧ e.origin = a.originOf src.concerns ∧
        ∃ x, a.strand? src.concerns = some x) ∨
      (e.strand = [] ∧ ∃ v, e.kind = .hostTermination v)

theorem joinsFirst (rec : u.record = true) (step : stepAt c env u src = some n) (live : src ≠ .terminate)
    (look : u.strand? src.concerns = some x) (pending : x.pending = []) (joins : x.mode.joins w = true) :
    (∀ z, u.strand? w = some z → z.completed = true) ∧
    ∃ l d, u.trace.size ≤ l ∧ n.trace[l]? = some d ∧ d.strand = src.concerns ∧ d.kind = .join w ∧
      ∀ i e, u.trace.size ≤ i → i < l → n.trace[i]? = some e → ∃ v, e.kind = .join v := by
  cases src with
  | terminate => exact absurd rfl live
  | host s =>
    exfalso
    have look : u.strand? s = some x := look
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    simp only [look] at step
    cases mode : x.mode with
    | joining ids cells next => simp [mode] at step
    | _ => rw [mode] at joins; cases joins
  | strand s =>
    obtain ⟨ids, rest, mem, all, trace⟩ := join_shape rec step look pending joins
    obtain ⟨xs, ys, rfl⟩ := List.append_of_mem mem
    refine ⟨all w mem, u.trace.size + xs.length,
      { strand := s, kind := .join w, origin := u.originOf s }, Nat.le_add_right _ _, ?_, rfl, rfl, ?_⟩
    · rw [at_append trace]
      simp
    · intro i e le lt hi
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le le
      have short : q < xs.length := by omega
      rw [at_append trace, List.getElem?_append_left (by simp; omega), List.getElem?_map,
        List.getElem?_append_left short, List.getElem?_eq_getElem short] at hi
      cases hi
      exact ⟨_, rfl⟩

/-- A step other than the host's termination, as a `Move`. -/
theorem moves (own : EventsOwn) (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some n) (live : src ≠ .terminate) :
    ∃ x X, Move u n src.concerns x X := by
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have rel := FrameStep.stepAt_rel inv step
  have nodup := strandIds_nodup reach
  have records : Records u n src.concerns := by
    cases src with
    | strand s => exact HeldLive.ownStep step
    | host s => exact HeldLive.hostStep step
    | terminate => exact absurd rfl live
  obtain ⟨x, X, look, active, here, follows, all⟩ := records
  obtain ⟨_, _, look', moved⟩ :=
    (StrandOrigins.moved inv (StrandOrigins.everyone reach) step).resolve_left live
  have origin : u.originOf src.concerns = x.origin := by simp [Machine.originOf, look]
  have owner : Owner u src.concerns x.origin := by
    rw [← origin]
    exact (StrandOrigins.everyone reach _ x look).origin inv look
  have kept : ∀ t z, ¬ t = src.concerns → u.strand? t = some z → n.strand? t = some z := by
    intro t z ne hz
    refine Classical.byContradiction fun changed => ?_
    have none := (rel.strands t ne fun same => changed (same.trans hz)).1
    rw [hz] at none
    cases none
  refine ⟨x, X, ⟨rel.trace, rel.members, fun i e new hi => ?_, fun t z eq hz => ?_, kept,
    fun t p w eq hp pending joins => ?_⟩, look, here, follows.same, fun t z ne hz => ?_, ?_,
    moved.growth rel look', inv.record, fun i e new hi live => ?_⟩
  · exact (own C P c env u n src step e (mem_events new hi)).imp_left fun h => h.1
  · subst eq
    cases Option.some.inj (hz.symm.trans look)
    exact active
  · subst eq
    exact joinsFirst inv.record step live hp pending joins
  · cases was : u.strand? t with
    | some y =>
      have same := kept t y ne was
      rw [hz] at same
      exact .inl same.symm
    | none =>
      refine .inr ⟨rfl, ?_⟩
      have id := foundId hz
      rcases all z (List.mem_of_find?_eq_some hz) with old | rfl | ar
      · have found := strand?_of_nodup nodup old
        rw [id, was] at found
        cases found
      · exact absurd (id.symm.trans (foundId here)) ne
      · exact ar
  · exact owner
  · rcases own C P c env u n src step e (mem_events new hi) with ⟨strand, here, _⟩ | ⟨_, v, kind⟩
    · exact ⟨strand, here.trans origin⟩
    · exact absurd kind (live v)

/-- The host's termination changes no strand, and each step only adds. -/
theorem grows (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n) :
    Growth u n := by
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have rel := FrameStep.stepAt_rel inv step
  rcases StrandOrigins.moved inv (StrandOrigins.everyone reach) step with rfl | ⟨_, _, look, moved⟩
  · have look (t : StrandId) : n.strand? t = u.strand? t := by
      unfold Machine.strand?
      rw [terminateStrands step]
    exact ⟨fun y => (rel.grow y).1, fun y => (rel.grow y).2, fun t ⟨y, hy⟩ => ⟨y, (look t).trans hy⟩,
      fun t _ ⟨y, hy⟩ => ⟨y, (look t).symm.trans hy⟩⟩
  · exact moved.growth rel look

theorem growth (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u n) : Growth u n := by
  induction path with
  | refl => exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ h => h, fun _ _ h => h⟩
  | step a b d src first _ ih =>
    have g := grows reach first
    have more := ih (reach.tail first)
    exact ⟨fun y => Nat.le_trans (g.numbers y) (more.numbers y),
      fun y => Nat.le_trans (g.started y) (more.started y), fun t h => more.present t (g.present t h),
      fun t res h => g.old t res (more.old t (g.reserved res) h)⟩

theorem Log.step (own : EventsOwn) (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some n) (log : Log u) : Log n := by
  by_cases live : src = .terminate
  · subst live
    have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
    have rel := FrameStep.stepAt_rel inv step
    have look (t : StrandId) : n.strand? t = u.strand? t := by
      unfold Machine.strand?
      rw [terminateStrands step]
    obtain ⟨status, trace⟩ : ∃ status, n.trace.toList = u.trace.toList ++
        [{ strand := [], kind := .hostTermination status, origin := [], byHost := true }] := by
      simp only [stepAt] at step
      split at step
      · obtain ⟨status, trace, _⟩ := StepCounts.terminated inv.record step
        exact ⟨status, trace⟩
      · cases step
    have last : ∀ i e, u.trace.size ≤ i → n.trace[i]? = some e →
        e = { strand := [], kind := .hostTermination status, origin := [], byHost := true } := by
      intro i e new hi
      have mem := mem_events new hi
      rw [StepCounts.stepEvents_append trace] at mem
      exact List.mem_singleton.mp mem
    have adds : Adds u n (fun _ => False) :=
      { trace := rel.trace
        members := rel.members
        own := fun i e new hi => .inr (by rw [last i e new hi]; exact ⟨rfl, status, rfl⟩)
        active := fun _ _ no => no.elim
        kept := fun t z _ hz => (look t).trans hz
        joins := fun _ _ _ no => no.elim }
    refine ⟨?_, fun i e hi => ?_, fun i e hi live => ?_, fun w y hy ne => ?_⟩
    · obtain ⟨y, hy, no⟩ := log.root
      exact ⟨y, (look _).trans hy, no⟩
    · by_cases lt : i < u.trace.size
      · exact (grows reach step).present _ (log.known i e (adds.old hi lt))
      · obtain ⟨y, hy, _⟩ := log.root
        rw [last i e (Nat.le_of_not_lt lt) hi]
        exact ⟨y, (look _).trans hy⟩
    · by_cases lt : i < u.trace.size
      · exact (grows reach step).owner (log.homes i e (adds.old hi lt) live)
      · exact absurd (by rw [last i e (Nat.le_of_not_lt lt) hi]) (live status)
    · rw [look] at hy
      obtain ⟨k, e, b⟩ := log.begun w y hy ne
      exact ⟨k, e, adds.begins hy ne rfl rfl (fun done => done) b⟩
  · obtain ⟨x, X, mv⟩ := moves own reach step live
    exact mv.log log

theorem Log.start (c : C) : Log (Machine.start c : Machine P) := by
  have none (i : Nat) (e : Event) : (Machine.start c : Machine P).trace[i]? ≠ some e := by
    intro h
    cases h
  have only : ∀ w st, (Machine.start c : Machine P).strand? w = some st → w = [] := by
    intro w st look
    have eq := List.mem_singleton.mp (List.mem_of_find?_eq_some look)
    subst eq
    exact (foundId look).symm
  exact ⟨⟨_, rfl, rfl⟩, fun i e h => absurd h (none i e), fun i e h => absurd h (none i e),
    fun w st look ne => absurd (only w st look) ne⟩

/-- Every machine an execution reaches has its strands' starts and joins in
its trace. -/
theorem logged (own : EventsOwn) (reach : Reaches c env (Machine.start c) m) : Log m :=
  reaches_invariant (c := c) (env := env) (fun m : Machine P => Log m) (Log.start c)
    (fun _ _ _ reach log step => log.step own reach step) reach

end

end StrandTrace
end Kernel
