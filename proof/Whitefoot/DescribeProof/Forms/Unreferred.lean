import Whitefoot.DescribeProof.Forms.Taken
import Whitefoot.DescribeProof.History

/-!
# A root that no reference selects a place of (part L8, #2025)

An assignment's row keeps the value it displaces in a temporary that no act of
its edge names, and the strand releases it after the row [WIN-4]. The records of
that temporary end no reference, since none the trace holds selects a place of it
(`Unreferred`): an access at a root nothing refers to leaves every reference
as valid as it was (`valid_access_apart`), and so do a row's records there
(`valid_records_apart`). A temporary that a row consumes whole may have had
references into it, and then none of them is valid (`Unselected`), which is all
that a leaving asks.
-/

namespace Kernel

namespace FormsProof

open OtherSteps

/-- No reference the trace puts into a root selects a place of the root `x`, or
has its range base or a selecting key set there. -/
def Unreferred (t : History) (x : Root) : Prop :=
  ∀ (i : Nat) (e : Event), t[i]? = some e → ∀ r ts b, e.kind = .refBind r ts b → ∀ q, q ∈ ts ∨ q ∈ b.places → q.root ≠ x

section Trace

variable {t : History} {r x : Root} {e : Event}

/-- The last reference of a root is one an event of the trace put there. -/
theorem last_event {i : Nat} {ts : List Place} {b : RefSupport} (last : lastBind t r = some (i, ts, b)) :
    ∃ e, t[i]? = some e ∧ e.kind = .refBind r ts b := by
  have all : ∀ z, lastBind t r = some z → ∃ e, t[z.1]? = some e ∧ e.kind = .refBind r z.2.1 z.2.2 := by
    unfold lastBind
    refine Joins.fold_inv
      (I := fun acc : Option (Nat × List Place × RefSupport) =>
        ∀ z, acc = some z → ∃ e, t[z.1]? = some e ∧ e.kind = .refBind r z.2.1 z.2.2)
      (fun _ h => by cases h) ?_
    intro acc old k _ z hz
    try dsimp only at hz
    split at hz
    · rename_i e at_
      split at hz
      · rename_i r' us c kind
        split at hz
        · rename_i same
          cases hz
          exact ⟨e, at_, by rw [kind, beq_iff_eq.1 same]⟩
        · exact old z hz
      · exact old z hz
    · exact old z hz
  exact all _ last

/-- No reference that is valid at the end of the trace selects a place of the
root `x`, or has its range base or a selecting key set there. -/
def Unselected (t : History) (x : Root) : Prop :=
  ∀ (b : Root) (i : Nat) (ts : List Place) (base : RefSupport), lastBind t b = some (i, ts, base) →
    refValid t b = true → ∀ q, q ∈ ts ∨ q ∈ base.places → q.root ≠ x

<<<<<<< HEAD
=======
/-- No valid reference in a binding of the activation selects a place of the
root `x`, or has its range base or a selecting key set there. -/
def OwnUnselected (t : History) (act : ActId) (x : Root) : Prop :=
  ∀ (y : String) (i : Nat) (ts : List Place) (base : RefSupport), lastBind t (.binding act y) = some (i, ts, base) →
    refValid t (.binding act y) = true → ∀ q, q ∈ ts ∨ q ∈ base.places → q.root ≠ x

theorem Unselected.own (un : Unselected t x) {act : ActId} : OwnUnselected t act x := fun y => un (.binding act y)

>>>>>>> 08d1598a8b464e1c070fa53a6af6ef2caadd2610
/-- What no reference refers to, no valid one does. -/
theorem Unreferred.unselected (un : Unreferred t x) : Unselected t x := by
  intro b i ts base last _ q mem
  obtain ⟨old, at_, is⟩ := last_event last
  exact un i old at_ b ts base is q mem

theorem write_apart {p q : Place} (ne : p.root ≠ q.root) :
    invalidates machineRel (.write p) q = false ∧ rangePathEnds (.write p) q = false := by
  have off : (p.root == q.root) = false := beq_eq_false_iff_ne.2 ne
  have off' : (q.root == p.root) = false := beq_eq_false_iff_ne.2 (Ne.symm ne)
  constructor
  · simp only [invalidates, machineRel, off, Bool.false_and]
  · simp only [rangePathEnds, invalidates, rangePathRel, Place.covers, off', Bool.false_and]

theorem consume_apart {p q : Place} (ne : p.root ≠ q.root) :
    invalidates machineRel (.consume p) q = false ∧ rangePathEnds (.consume p) q = false := by
  have off' : (q.root == p.root) = false := beq_eq_false_iff_ne.2 (Ne.symm ne)
  constructor
  · simp only [invalidates, machineRel, Place.covers, off', Bool.false_and]
  · simp only [rangePathEnds, invalidates, rangePathRel, Place.covers, off', Bool.false_and]

/-- An access leaves every reference as valid as it was, where it is a read or
at a root no reference selects a place of. -/
theorem valid_access_apart {a : Access} (kind : e.kind = .access a)
    (off : a.kind ≠ .read → Unreferred t a.place.root) : refValid (t.push e) r = refValid t r := by
  have quiet : Unbinding e := fun _ _ _ h => by
    rw [kind] at h
    cases h
  have same : lastBind (t.push e) r = lastBind t r := last_unbinding quiet
  rw [Bool.eq_iff_iff]
  constructor
  · exact DescribeProof.valid_before same
  · intro valid
    obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
    obtain ⟨old, at_, is⟩ := last_event last
    refine Creation.valid_push last valid e same (fun ev h => ?_)
      (Creation.completes_none fun o ends => by
        rw [kind] at ends
        cases ends)
    have shape : a.kind ≠ .read ∧ (ev = .write a.place ∨ ev = .consume a.place) := by
      unfold invEvOf at h
      rw [kind] at h
      dsimp only at h
      split at h
      · rename_i written
        exact ⟨fun c => (by rw [written] at c; cases c), .inl (Option.some.inj h).symm⟩
      · rename_i taken
        refine ⟨fun c => (by rw [taken] at c; cases c), ?_⟩
        have h := Option.some.inj h
        rw [← h]
        split
        · exact .inl rfl
        · exact .inr rfl
      · cases h
    have far : ∀ q, q ∈ ts ∨ q ∈ base.places → a.place.root ≠ q.root := fun q mem =>
      (off shape.1 i old at_ r ts base is q mem).symm
    rcases shape.2 with rfl | rfl
    · refine ⟨List.any_eq_false.2 fun q mem => ?_, ?_, rfl⟩
      · rw [(write_apart (far q (.inl mem))).1]
        exact Bool.false_ne_true
      · show base.places.any (rangePathEnds (.write a.place)) = false
        refine List.any_eq_false.2 fun q mem => ?_
        rw [(write_apart (far q (.inr mem))).2]
        exact Bool.false_ne_true
    · refine ⟨List.any_eq_false.2 fun q mem => ?_, ?_, rfl⟩
      · rw [(consume_apart (far q (.inl mem))).1]
        exact Bool.false_ne_true
      · show base.places.any (rangePathEnds (.consume a.place)) = false
        refine List.any_eq_false.2 fun q mem => ?_
        rw [(consume_apart (far q (.inr mem))).2]
        exact Bool.false_ne_true

end Trace

section Records

variable {P : Type} {m : Machine P} {s : StrandId} {r x : Root}

/-- One record more is one event more, where the machine records its trace. -/
theorem trace_snoc (m : Machine P) (s : StrandId) (acc : List RowEvent) (ev : RowEvent) :
    ((m.emit s ((acc ++ [ev]).map RowEvent.toEvKind)).trace = (m.emit s (acc.map RowEvent.toEvKind)).trace) ∨
      ∃ e : Event, e.kind = ev.toEvKind ∧ (m.emit s ((acc ++ [ev]).map RowEvent.toEvKind)).trace =
        (m.emit s (acc.map RowEvent.toEvKind)).trace.push e := by
  cases records : m.record with
  | false =>
    left
    simp [Machine.emit, records]
  | true =>
    right
    refine ⟨{ strand := s, kind := ev.toEvKind, origin := m.originOf s }, rfl, ?_⟩
    apply Array.ext'
    simp [Machine.emit, records]

/-- No reference these records put into a root selects a place of the root `x`,
or has its range base or a selecting key set there. -/
def RefsApart (x : Root) (acc : List RowEvent) : Prop :=
  ∀ q ts b, RowEvent.refBind q ts b ∈ acc → ∀ p, p ∈ ts ∨ p ∈ b.places → p.root ≠ x

theorem unreferred_snoc {acc : List RowEvent} {ev : RowEvent}
    (un : Unreferred (m.emit s (acc.map RowEvent.toEvKind)).trace x) (binds : RefsApart x [ev]) :
    Unreferred (m.emit s ((acc ++ [ev]).map RowEvent.toEvKind)).trace x := by
  rcases trace_snoc m s acc ev with same | ⟨e, kind, eq⟩
  · rw [same]
    exact un
  · rw [eq]
    intro i old at_ q ts b is p mem
    rw [Array.getElem?_push] at at_
    split at at_
    · have same : e = old := Option.some.inj at_
      rw [← same, kind] at is
      cases ev with
      | access a v => cases is
      | refBind _ _ _ =>
        cases is
        exact binds q ts b (List.mem_singleton.2 rfl) p mem
    · exact un i old at_ q ts b is p mem

theorem unreferred_append {acc : List RowEvent} (more : List RowEvent)
    (un : Unreferred (m.emit s (acc.map RowEvent.toEvKind)).trace x) (binds : RefsApart x more) :
    Unreferred (m.emit s ((acc ++ more).map RowEvent.toEvKind)).trace x := by
  induction more generalizing acc with
  | nil =>
    rw [List.append_nil]
    exact un
  | cons ev more ih =>
    have rest := ih (acc := acc ++ [ev])
      (unreferred_snoc un fun q ts b mem => binds q ts b (by
        rw [List.mem_singleton.1 mem]
        exact List.mem_cons_self))
      fun q ts b mem => binds q ts b (List.mem_cons_of_mem _ mem)
    rw [List.append_assoc] at rest
    exact rest

/-- Where neither the trace before a row nor the row's records have a reference
to a place of `x`, the trace with the records has none. -/
theorem unreferred_emit (un : Unreferred m.trace x) {acc : List RowEvent} (binds : RefsApart x acc) :
    Unreferred (m.emit s (acc.map RowEvent.toEvKind)).trace x := by
  have start : (m.emit s (([] : List RowEvent).map RowEvent.toEvKind)).trace = m.trace := by
    unfold Machine.emit
    split
    · simp
    · rfl
  exact unreferred_append (acc := []) acc (by rw [start]; exact un) binds

/-- A record that is a read or an access at the root `x`, or that puts a
reference into another root than `r`. -/
def RecordApart (x r : Root) : RowEvent → Prop
  | .access a _ => a.kind = .read ∨ a.place.root = x
  | .refBind q _ _ => q ≠ r

/-- Records at a root that no reference selects a place of leave every reference
of another root as valid as it was. -/
theorem valid_records_apart {acc : List RowEvent} (more : List RowEvent) (off : ∀ ev ∈ more, RecordApart x r ev)
    (un : Unreferred (m.emit s (acc.map RowEvent.toEvKind)).trace x) (binds : RefsApart x more) :
    Kernel.refValid (m.emit s ((acc ++ more).map RowEvent.toEvKind)).trace r =
      Kernel.refValid (m.emit s (acc.map RowEvent.toEvKind)).trace r := by
  induction more generalizing acc with
  | nil => rw [List.append_nil]
  | cons ev more ih =>
    have one : Kernel.refValid (m.emit s ((acc ++ [ev]).map RowEvent.toEvKind)).trace r =
        Kernel.refValid (m.emit s (acc.map RowEvent.toEvKind)).trace r := by
      rcases trace_snoc m s acc ev with same | ⟨e, kind, eq⟩
      · rw [same]
      · rw [eq]
        have here := off ev List.mem_cons_self
        cases ev with
        | access a v =>
          refine valid_access_apart kind fun written => ?_
          rcases here with read | root
          · exact absurd read written
          · rw [root]
            exact un
        | refBind q ts b => exact DescribeProof.valid_after_bind kind here
    have rest := ih (acc := acc ++ [ev]) (fun ev' mem => off ev' (List.mem_cons_of_mem _ mem))
      (unreferred_snoc un fun q ts b mem => binds q ts b (by
        rw [List.mem_singleton.1 mem]
        exact List.mem_cons_self))
      fun q ts b mem => binds q ts b (List.mem_cons_of_mem _ mem)
    rw [List.append_assoc] at rest
    exact rest.trans one

/-- The records of a write: the access, and where a reference is written to a
whole root, its binding there. -/
theorem ofWrite_mem {a : Access} {p : Place} {v : Held} {ev : RowEvent} (mem : ev ∈ RowEvent.ofWrite a p v) :
    ev = .access a none ∨ ∃ ts, ev = .refBind p.root ts v.support := by
  unfold RowEvent.ofWrite at mem
  split at mem
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact .inl rfl
    · exact .inr ⟨_, List.mem_singleton.1 mem⟩
  · exact .inl (List.mem_singleton.1 mem)

end Records

end FormsProof

end Kernel
