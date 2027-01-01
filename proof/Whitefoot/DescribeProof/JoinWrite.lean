module

public import Whitefoot.DescribeProof.JoinWait
public import Whitefoot.DescribeProof.History
public import Whitefoot.DescribeProof.Forms.Leaving

/-!
# Taking the result of one started call (part L8, #2187)

The join emits its write between the events of the wait and the scope
ends of the child. On the caller's readable roots this is the only change
to the store. For a reference into those roots the write is also the only
event that can end its validity.
-/

@[expose] public section


namespace Kernel.DescribeProof.Arrivals

open StrandLocal OtherSteps FormsProof StepShares

/-- The events around a single write at the join. -/
def JoinWrite (Z : Root → Prop) (t t' : History) (p : Place) : Prop :=
  ∃ (before after : List Event) (e : Event), t' = (t ++ before.toArray).push e ++ after.toArray ∧
    e.kind = .access { kind := .write, place := p } ∧
    (∀ x ∈ before, EvApart Z x) ∧ ∀ x ∈ after, EvApart Z x

private theorem emit_write {P : Type} (m : Machine P) (s : StrandId) (p : Place) (v : Owned)
    (record : m.record = true) :
    (m.emit s (EvKind.ofWrite { kind := .write, place := p } p (.owned v))).trace =
      m.trace.push ⟨s, .access { kind := .write, place := p }, m.originOf s, false⟩ := by
  have one : EvKind.ofWrite { kind := .write, place := p } p (.owned v) =
      [.access { kind := .write, place := p }] := by
    cases p with
    | mk root path => cases path <;> rfl
  rw [one]
  unfold Machine.emit
  simp only [record, ↓reduceIte]
  apply Array.ext'
  simp

/-- A lifecycle write of an owned result adds exactly one access after
the events that were disjoint from the caller. -/
theorem lifecycle_join_write {P : Type} {m n : Machine P} {s : StrandId}
    {holding : List ObjId} {p : Place} {h : Held} {t : History} {Z : Root → Prop}
    (record : m.record = true)
    (waited : ∃ new : List Event, m.trace = t ++ new.toArray ∧ ∀ x ∈ new, EvApart Z x)
    (put : lifecycleWrite m s holding p h = .ok n) :
    ∀ v, h = .owned v → JoinWrite Z t n.trace p := by
  rintro v rfl
  obtain ⟨new, trace, apart⟩ := waited
  unfold lifecycleWrite at put
  dsimp only at put
  split at put <;> cases put
  rw [emit_write]
  · refine ⟨new, [], ⟨s, .access { kind := .write, place := p }, m.originOf s, false⟩,
      ?_, rfl, apart, by simp⟩
    change m.trace.push ⟨s, .access { kind := .write, place := p }, m.originOf s, false⟩ = _
    simp [trace]
  · exact record

/-- From the row that began the wait to the machine that resumes the
caller, including the child's retirement. -/
theorem join_writes {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    {z m : Machine P} {s t : StrandId} {st y : Strand P} {next : P} {act : ActId} {name : String}
    {v : Owned} {store : Store} {trace : History} {holding : List ObjId}
    (hfrom : R.run.StepFrom z s st m) (pend : st.pending = []) (mode : st.mode = .joining [t] [] next)
    (frames : st.frames ≠ []) (holds : st.holding = holding)
    (child : z.strand? t = some y) (dest : y.resultTo = some (Place.binding act name))
    (value : y.result = some (.owned v)) (same : SameOn (Readable ActOrder.machine.home s holding) store z.store)
    (waited : ∃ new : List Event, z.trace = trace ++ new.toArray ∧ ∀ x ∈ new, EvApart (Readable ActOrder.machine.home s holding) x) :
    SameOn (Readable ActOrder.machine.home s holding) (store.setRoot (.binding act name) (some (.owned v))) m.store ∧
    JoinWrite (Readable ActOrder.machine.home s holding) trace m.trace (Place.binding act name) := by
  subst holding
  have reach := hfrom.1
  have found := hfrom.2.2.1
  obtain ⟨n, eff, raw, rfl⟩ := ConsumeKeeps.stepBy_commit hfrom.2.2.2.1
  obtain ⟨live, ⟨st0, found0, running⟩, unspent⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (found.symm.trans found0)
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st (List.mem_of_find?_eq_some found)
  have done := Hold.joining_done live found running unspent pend mode raw
  have other := joined_frameless reach done found frames
  obtain ⟨w, results, stored, emitted⟩ := joining_writes live found running unspent pend mode raw
  have there : (z.emit s ([t].map EvKind.join)).strand? t = some y := by
    unfold Machine.strand?
    rw [Machine.emit_strands]
    exact child
  obtain ⟨put, written⟩ := joinResults_one results there dest value (Strand.reached_nil shape.redirect _)
  obtain ⟨drops, ends, ending, apart⟩ := retire_joined other st.holding w
  constructor
  · show SameOn _ _ n.store
    rw [stored]
    rw [Machine.emit_store, Place.binding, Store.put_root] at put
    rw [← Option.some.inj put] at drops ⊢
    exact (sameOn_setRoot same _ _).trans drops
  · obtain ⟨wait, previous, quiet⟩ := waited
    obtain ⟨joins, joined, kinds⟩ := emit_appends z s ([t].map EvKind.join)
    have recs : (z.emit s ([t].map EvKind.join)).record = true := by
      rw [Machine.emit_record]
      exact ExitHistory.recording reach
    rw [emit_write _ _ _ _ recs, joined, previous, ConsumeKeeps.append_toArray_append] at written
    refine ⟨wait ++ joins, ends, ⟨s, .access { kind := .write, place := Place.binding act name },
      (z.emit s ([t].map EvKind.join)).originOf s, false⟩, ?_, rfl, ?_, apart⟩
    · show n.trace = _
      rw [emitted, ending, written]
    · intro x hx
      rcases List.mem_append.mp hx with old | joined'
      · exact quiet x old
      · apply apart_of_inert
        obtain ⟨i, _, eq⟩ := List.mem_map.mp (kinds x joined')
        rw [← eq]
        exact True.intro

variable {Z : Root → Prop} {t t' : History} {p : Place} {r : Root} {h : Held}

private theorem valid_back {xs : List Event} (away : ∀ e ∈ xs, EvApart Z e) (reads : Z r)
    (valid : refValid (t ++ xs.toArray) r = true) : refValid t r = true :=
  (valid_since xs t (fun e he q ts b kind eq => (away e he).1 q ts b kind (by rw [eq]; exact reads)) valid).1

/-- The result write can invalidate a reference, but cannot change
which binding event is last for a readable root. -/
theorem JoinWrite.last (write : JoinWrite Z t t' p) (reads : Z r) :
    lastBind t' r = lastBind t r := by
  have unchanged (xs : List Event) (u : History) (apart : ∀ e ∈ xs, EvApart Z e) :
      lastBind (u ++ xs.toArray) r = lastBind u r := by
    induction xs generalizing u with
    | nil => simp
    | cons e es ih =>
      rw [ConsumeKeeps.append_cons_toArray, ih _ (fun x hx => apart x (List.mem_cons_of_mem _ hx)),
        Creation.last_push]
      split
      · rename_i q ts b kind
        have ne : q ≠ r := fun eq => (apart e List.mem_cons_self).1 q ts b kind (eq.symm ▸ reads)
        simp [ne]
      · rfl
  obtain ⟨before, after, e, rfl, kind, prior, later⟩ := write
  have quiet : Unbinding e := fun _ _ _ eq => by rw [kind] at eq; cases eq
  rw [unchanged after _ later, last_unbinding quiet, unchanged before _ prior]

theorem JoinWrite.before (write : JoinWrite Z t t' p) (reads : Z r)
    (valid : refValid t' r = true) : refValid t r = true := by
  obtain ⟨before, after, e, rfl, kind, prior, later⟩ := write
  have quiet : Unbinding e := fun _ _ _ eq => by rw [kind] at eq; cases eq
  exact valid_back prior reads (valid_before (last_unbinding quiet) (valid_back later reads valid))

theorem JoinWrite.valid (write : JoinWrite Z t t' p) (reads : Z r)
    (last : refValid t r = true → ∃ i, lastBind t r = some (i, h.targets.getD [], h.support))
    (within : refValid t r = true → ∀ q ∈ h.places, Z q.root) :
    refValid t' r = (refValid t r && !h.endedBy (.write p)) := by
  obtain ⟨before, after, e, rfl, kind, prior, later⟩ := write
  have quiet : Unbinding e := fun _ _ _ eq => by rw [kind] at eq; cases eq
  have event : ∀ binding, invEvOf (fun _ => none) e binding = some (.write p) := fun _ => by simp [invEvOf, kind]
  by_cases old : refValid t r = true
  · obtain ⟨i, bound⟩ := last old
    have targets := fun q (hq : q ∈ h.targets.getD []) => within old q (List.mem_append.mpr (.inl hq))
    have support := fun q (hq : q ∈ h.support.places) => within old q (List.mem_append.mpr (.inr hq))
    obtain ⟨bound', valid⟩ := valid_extend targets support reads before bound old prior
    have change := valid_after_change (t := t ++ before.toArray) (r := r) (held := h)
      (fun _ => ⟨i, bound'⟩) (event _) quiet rfl
    rw [← (valid.trans old.symm), ← change, Bool.eq_iff_iff]
    exact ⟨valid_back later reads, fun ok =>
      (valid_extend targets support reads after ((last_unbinding quiet).trans bound') ok later).2⟩
  · rw [Bool.eq_iff_iff, Bool.and_eq_true]
    exact ⟨fun ok => (old (valid_back prior reads
      (valid_before (last_unbinding quiet) (valid_back later reads ok)))).elim, fun ok => (old ok.1).elim⟩

/-- The validity test of the declaration that takes the result. Its own
value is owned, so it binds no reference. -/
theorem JoinWrite.history_at {σ : StateSetting} {hist : Array Event → σ.History} (reads : ReadsTrace σ hist)
    {st : State σ} {act : ActId} {a b : ArrivalAt σ} (before : a.history = hist t) (after : b.history = hist t')
    (write : JoinWrite Z t t' p) (refs : RefsLast st act t a)
    (own : ∀ x, Z (.binding act x))
    (within : ∀ r ∈ st.roots, ∀ held, a.store.get? (Place.binding act r.1) = some held →
      (refValid t (.binding act r.1) = true →
        ∃ i, lastBind t (.binding act r.1) = some (i, held.targets.getD [], held.support)) →
      refValid t (.binding act r.1) = true → ∀ q ∈ held.places, Z q.root)
    (v : Owned) : historyAfter st a b p (some (.owned v)) (.write p) = true := by
  rw [historyAfter, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨?_, .inr rfl⟩
  simp only [validAfter, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  intro x mem q at_
  right
  intro held there
  cases refers : held.targets.isNone with
  | true => exact .inl rfl
  | false =>
    obtain ⟨rfl, last⟩ := refs x mem q at_ held there refers
    right
    rw [before, after, (reads t _).1, (reads t' _).1]
    exact write.valid (own x.1) last (within x mem held there last)

theorem JoinWrite.history {σ : StateSetting} {hist : Array Event → σ.History} (reads : ReadsTrace σ hist)
    {st : State σ} {act : ActId} {a b : ArrivalAt σ} (before : a.history = hist t) (after : b.history = hist t')
    (write : JoinWrite Z t t' p) (refs : RefsLast st act t a)
    (own : ∀ x, Z (.binding act x))
    (within : ∀ r ∈ st.roots, ∀ held, a.store.get? (Place.binding act r.1) = some held →
      refValid t (.binding act r.1) = true → ∀ q ∈ held.places, Z q.root)
    (v : Owned) : historyAfter st a b p (some (.owned v)) (.write p) = true := by
  exact write.history_at reads before after refs own (fun r mem held there _ => within r mem held there) v

end Kernel.DescribeProof.Arrivals
