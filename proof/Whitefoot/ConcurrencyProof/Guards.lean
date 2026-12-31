module

public import Whitefoot.ConcurrencyProof.FrameReach
public import Whitefoot.ConcurrencyProof.JoinChildWalk
public import Whitefoot.RelProofs

/-!
# Block G1 of part L12's proofs (#828)

Proves `GuardHoldsAtEffect` and `GuardChangesOnlyByWrites`.

One walk over a strand's step (`strandLog`) gives what both need: the only
step that adds the event of an atomic statement's effect is the statement's
point, where the guard was true; a step changes a one-word cell's count of
claims only by a claim it records; and the record of a strand in an atomic
statement keeps the frame it began in, and holds a value for each word it has
read (`Fine`). The same walk counts handles, for the proofs that exchange
steps (`stepLog`): an object has the handles a step's events add and end, and
only a row's share or the beginning of a statement adds one. The second
statement also takes `FrameReach.kept`: no step of another source ends an
activation whose binding the guard's test reads.
-/

@[expose] public section


namespace Kernel
namespace Guards

open FrameStep (Bound)

variable {C P : Type}

/-! ## What a step records, claims and leaves -/

/-- Whether an event adds a handle to object `w`. -/
def gains (w : ObjId) : EvKind → Bool
  | .share o => decide (o = w)
  | .atomicBegin o => decide (o = w)
  | _ => false

/-- Whether an event ends a handle of object `w`. -/
def ends (w : ObjId) : EvKind → Bool
  | .handleEnd o => decide (o = w)
  | _ => false

/-- Whether an event is an atomic statement's effect or adds a handle. -/
def loud : EvKind → Bool
  | .atomicEffect _ _ | .share _ | .atomicBegin _ => true
  | _ => false

/-- Whether an event is none of those and neither ends a handle nor is of a
close or a completion, which end one. -/
def dull : EvKind → Bool
  | .atomicEffect _ _ | .share _ | .atomicBegin _ | .handleEnd _ | .close _ | .atomicEnd _ => false
  | _ => true

theorem dull_loud {k : EvKind} (h : dull k = true) : loud k = false := by
  cases k <;> first | rfl | cases h

theorem dull_counts {k : EvKind} (h : dull k = true) (w : ObjId) : ends w k = false ∧ gains w k = false := by
  cases k <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- Each close and each completion among the events comes with the end of a
handle of its object. -/
def Paired (ks : List EvKind) : Prop :=
  ∀ o, EvKind.close o ∈ ks ∨ EvKind.atomicEnd o ∈ ks → EvKind.handleEnd o ∈ ks

/-- The kinds of the events recorded. -/
def kinds (m : Machine P) : List EvKind := m.trace.toList.map (·.kind)

/-- A record that holds no object twice and, in an atomic statement, has a
frame and one value for each word of the guard it has read, each a one-word
cell's. -/
structure Fine (x : Strand P) : Prop where
  held : x.holding.Nodup
  waits : ∀ o h seen next, x.mode = .atomic o h seen next →
    x.frames ≠ [] ∧ seen.length ≤ h.words.length ∧
      ∀ i p, i < seen.length → h.words[i]? = some p → ∃ w, p.root = .word w

theorem Fine.of {x : Strand P} (held : x.holding.Nodup)
    (h : ∀ o a seen next, x.mode ≠ .atomic o a seen next) : Fine x :=
  ⟨held, fun o a seen next e => absurd e (h o a seen next)⟩

/-- Each object keeps its count of claims, unless an event of `ks` claims it,
and counts the handles that `ks` adds and those it ends, each of which the
object had. -/
def Counted (ks : List EvKind) (m n : Machine P) : Prop :=
  ∀ w ob, m.obj? w = some ob → ∃ ob', n.obj? w = some ob' ∧
    (ob'.claims = ob.claims ∨ ∃ a : Access, EvKind.access a ∈ ks ∧ a.writes = true ∧ a.place.root = .word w) ∧
      ob'.handles + ks.countP (ends w) = ob.handles + ks.countP (gains w)

/-- What the operations of a step do from `m` to `n`: they add the events
`ks`, count claims and handles by them, and keep each record `Fine`. -/
structure Does (ks : List EvKind) (m n : Machine P) : Prop where
  record : n.record = m.record
  fine : (∀ y ∈ m.strands, Fine y) → ∀ y ∈ n.strands, Fine y
  log : m.record = true → kinds n = kinds m ++ ks
  count : Counted ks m n

/-- `Does` of some events, of which each that is an atomic statement's effect
or adds a handle is one `q` admits. -/
def Log (q : EvKind → Prop) (m n : Machine P) : Prop :=
  ∃ ks, Does ks m n ∧ (∀ k ∈ ks, loud k = true → q k) ∧ Paired ks

theorem Log.emit_record (m : Machine P) (y : StrandId) (ks : List EvKind) : (m.emit y ks).record = m.record := by
  unfold Machine.emit
  split <;> rfl

theorem emit_kinds (m : Machine P) (y : StrandId) (ks : List EvKind) (hr : m.record = true) :
    kinds (m.emit y ks) = kinds m ++ ks := by
  rw [FrameStep.emit_eq m y ks hr]
  unfold kinds
  show ((m.trace ++ (FrameStep.emitted m y ks).toArray).toList).map (·.kind) = _
  rw [FrameStep.trace_toList_append, List.map_append]
  congr 1
  unfold FrameStep.emitted
  rw [List.map_map]
  exact List.map_id ks

theorem none_counted {p : EvKind → Bool} {ks : List EvKind} (h : ∀ k ∈ ks, p k = false) : ks.countP p = 0 :=
  List.countP_eq_zero.mpr fun k hk => by rw [h k hk]; simp

/-- How often one event is counted. -/
theorem one_counted {p : EvKind → Bool} {k : EvKind} (h : p k = true) : [k].countP p = 1 :=
  List.countP_eq_length.mpr fun x hx => by rw [List.mem_singleton.mp hx]; exact h

theorem one_missed {p : EvKind → Bool} {k : EvKind} (h : p k = false) : [k].countP p = 0 :=
  none_counted fun x hx => by rw [List.mem_singleton.mp hx]; exact h

theorem self {o : ObjId} : decide (o = o) = true := decide_eq_true rfl

namespace Does

variable {ks ks' : List EvKind} {m n u : Machine P} {y : StrandId}

theorem trans (h : Does ks m u) (k : Does ks' u n) : Does (ks ++ ks') m n := by
  refine ⟨k.record.trans h.record, fun f => k.fine (h.fine f), fun hr => ?_, fun w ob look => ?_⟩
  · rw [k.log (h.record.trans hr), h.log hr, List.append_assoc]
  · obtain ⟨ob₁, look₁, same, bal⟩ := h.count w ob look
    obtain ⟨ob₂, look₂, same', bal'⟩ := k.count w ob₁ look₁
    refine ⟨ob₂, look₂, ?_, by rw [List.countP_append, List.countP_append]; omega⟩
    rcases same with e₁ | ⟨a, ha, wr, root⟩
    · rcases same' with e₂ | ⟨a, ha, wr, root⟩
      · exact .inl (e₂.trans e₁)
      · exact .inr ⟨a, List.mem_append_right _ ha, wr, root⟩
    · exact .inr ⟨a, List.mem_append_left _ ha, wr, root⟩

/-- An operation that touches none of what is counted or recorded. -/
theorem same (trace : n.trace = m.trace) (record : n.record = m.record) (objects : n.objects = m.objects)
    (strands : n.strands = m.strands) : Does [] m n := by
  refine ⟨record, fun f => by rw [strands]; exact f, fun _ => ?_, fun w ob look => ⟨ob, ?_, .inl rfl, rfl⟩⟩
  · unfold kinds
    rw [trace, List.append_nil]
  · unfold Machine.obj? at look ⊢
    rw [objects]
    exact look

theorem emit (y : StrandId) (ks : List EvKind) (no : ∀ k ∈ ks, ∀ w, ends w k = false ∧ gains w k = false) :
    Does ks m (m.emit y ks) := by
  refine ⟨Log.emit_record m y ks, fun f => by rw [Machine.emit_strands]; exact f, emit_kinds m y ks,
    fun w ob look => ⟨ob, (HeldLive.obj?_emit m y ks w).trans look, .inl rfl, ?_⟩⟩
  rw [none_counted fun k hk => (no k hk w).1, none_counted fun k hk => (no k hk w).2]

/-- Events over another store. -/
theorem stores (t : Store) (y : StrandId) (ks : List EvKind)
    (no : ∀ k ∈ ks, ∀ w, ends w k = false ∧ gains w k = false) :
    Does ks m (({ m with store := t } : Machine P).emit y ks) :=
  (same (m := m) (n := { m with store := t }) rfl rfl rfl rfl).trans (emit y ks no)

/-- A change of an object that keeps its count of claims, with the events that
tell it. -/
theorem tell {o : ObjId} {ob v : Obj} (y : StrandId) (look : m.obj? o = some ob) (keep : v.claims = ob.claims)
    (balance : v.handles + ks.countP (ends o) = ob.handles + ks.countP (gains o))
    (others : ∀ w, w ≠ o → ks.countP (ends w) = 0 ∧ ks.countP (gains w) = 0) :
    Does ks m ((m.setObj o v).emit y ks) := by
  refine ⟨Log.emit_record _ y ks, fun f => by rw [Machine.emit_strands]; exact f, emit_kinds (m.setObj o v) y ks,
    fun w ob' look' => ?_⟩
  rw [HeldLive.obj?_emit]
  by_cases e : w = o
  · subst e
    cases look.symm.trans look'
    exact ⟨v, by rw [HeldLive.obj?_setObj_self, look]; rfl, .inl keep, balance⟩
  · refine ⟨ob', by rw [FrameStep.obj?_setObj_other m v e]; exact look', .inl rfl, ?_⟩
    rw [(others w e).1, (others w e).2]

theorem endOne {o : ObjId} {r : Option Place} {ps : List Pending} (ok : endHandle m y o r = .ok (n, ps)) :
    Does [.handleEnd o] m n := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · rename_i ob look
    split at ok
    · cases ok
    · rename_i some'
      have pos : ob.handles ≠ 0 := by simpa using some'
      have told : Does [.handleEnd o] m
          ((m.setObj o { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit y [.handleEnd o]) := by
        refine .tell y look rfl ?_ fun w ne => ⟨one_missed (decide_eq_false (Ne.symm ne)), one_missed rfl⟩
        have one := one_counted (p := ends o) (k := .handleEnd o) self
        have none' := one_missed (p := gains o) (k := .handleEnd o) rfl
        show ob.handles - 1 + _ = ob.handles + _
        omega
      split at ok <;>
      · cases ok
        exact told

end Does

namespace Log

variable {q q' : EvKind → Prop} {m n u : Machine P} {y : StrandId} {hs : List ObjId}

theorem mono (h : Log q m n) (sub : ∀ k, q k → q' k) : Log q' m n := by
  obtain ⟨ks, d, no, pairs⟩ := h
  exact ⟨ks, d, fun k hk l => sub k (no k hk l), pairs⟩

theorem trans (h : Log q m u) (k : Log q u n) : Log q m n := by
  obtain ⟨ks, d, no, pairs⟩ := h
  obtain ⟨ks', d', no', pairs'⟩ := k
  refine ⟨ks ++ ks', d.trans d', fun k hk => ?_, fun o h => ?_⟩
  · rcases List.mem_append.mp hk with old | new
    · exact no k old
    · exact no' k new
  · rcases h with h | h <;> rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (pairs o (.inl h))
    · exact List.mem_append_right _ (pairs' o (.inl h))
    · exact List.mem_append_left _ (pairs o (.inr h))
    · exact List.mem_append_right _ (pairs' o (.inr h))

/-- Events each of which is dull. -/
theorem plain {ks : List EvKind} (d : Does ks m n) (no : ∀ k ∈ ks, dull k = true) : Log q m n := by
  refine ⟨ks, d, fun k hk l => ?_, fun o h => ?_⟩
  · rw [dull_loud (no k hk)] at l
    cases l
  · rcases h with h | h <;> cases no _ h

/-- An operation that touches none of what a log reads. -/
theorem same (trace : n.trace = m.trace) (record : n.record = m.record) (objects : n.objects = m.objects)
    (strands : n.strands = m.strands) : Log q m n :=
  plain (.same trace record objects strands) fun _ h => by cases h

theorem refl : Log q m m := same rfl rfl rfl rfl

theorem emit (y : StrandId) (ks : List EvKind) (no : ∀ k ∈ ks, dull k = true) : Log q m (m.emit y ks) :=
  plain (.emit y ks fun k hk => dull_counts (no k hk)) no

/-- One dull event. -/
theorem one (y : StrandId) (k : EvKind) (no : dull k = true) : Log q m (m.emit y [k]) :=
  emit y [k] fun k' hk => by rw [List.mem_singleton.mp hk]; exact no

theorem set {X : Strand P} (fx : Fine X) : Log q m (m.setStrand X) := by
  refine plain (ks := []) ⟨rfl, fun f y hy => ?_, fun _ => (List.append_nil _).symm,
    fun w ob look => ⟨ob, look, .inl rfl, rfl⟩⟩ fun _ h => by cases h
  rcases FrameStep.setStrand_mem hy with rfl | old
  · exact fx
  · exact f y old

/-- The same after other operations, so that the record set is known first. -/
theorem put {X : Strand P} (h : Log q m u) (fx : Fine X) : Log q m (u.setStrand X) := h.trans (set fx)

theorem born {z : Strand P} (trace : n.trace = m.trace) (record : n.record = m.record)
    (objects : n.objects = m.objects) (strands : n.strands = m.strands ++ [z]) (fz : Fine z) : Log q m n := by
  have rest : Does [] m { n with strands := m.strands } := .same trace record objects rfl
  refine plain (ks := []) ⟨record, fun f y hy => ?_, rest.log, rest.count⟩ fun _ h => by cases h
  rw [strands] at hy
  rcases List.mem_append.mp hy with old | new
  · exact f y old
  · rw [List.mem_singleton.mp new]
    exact fz

/-- Dull events over another store. -/
theorem stores (t : Store) (y : StrandId) (ks : List EvKind) (no : ∀ k ∈ ks, dull k = true) :
    Log q m (({ m with store := t } : Machine P).emit y ks) :=
  plain (.stores t y ks fun k hk => dull_counts (no k hk)) no

/-- Events of a close or a completion, and then the end of the handle. -/
theorem ending {ks : List EvKind} {o : ObjId} {r : Option Place} {ps : List Pending} (d : Does ks m u)
    (ok : endHandle u y o r = .ok (n, ps)) (quiet : ∀ k ∈ ks, loud k = false)
    (only : ∀ o', EvKind.close o' ∈ ks ∨ EvKind.atomicEnd o' ∈ ks → o' = o) : Log q m n := by
  refine ⟨ks ++ [.handleEnd o], d.trans (.endOne ok), fun k hk l => ?_, fun o' h => ?_⟩
  · rcases List.mem_append.mp hk with h | h
    · rw [quiet k h] at l
      cases l
    · rw [List.mem_singleton.mp h] at l
      cases l
  · have : EvKind.close o' ∈ ks ∨ EvKind.atomicEnd o' ∈ ks := by simpa using h
    rw [only o' this]
    simp

theorem write {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok n) : Log q m n := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t _ _
    cases ok
    refine stores t y _ fun k hk => ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
    cases e <;> rfl
  · cases ok

theorem pairs : ∀ {ps : List (Place × Held)} {m : Machine P}, writePairs m y hs ps = .ok n → Log q m n
  | [], m, ok => by
    cases ok
    exact refl
  | (p, v) :: ps, m, ok => by
    rw [writePairs] at ok
    split at ok
    · rename_i b hw
      exact (write hw).trans (pairs ok)
    · cases ok

theorem create {o : ObjId} {k : ObjKind} {w : Owned → List ObjId} {v : Owned} {p : Place}
    (ok : Kernel.create m y hs o k w v p = .ok n) : Log q m n := by
  simp only [Kernel.create] at ok
  refine Log.trans (Log.trans ?_ (emit y _ fun k' hk => ?_)) (write ok)
  · refine plain (ks := []) ⟨rfl, fun f => f, fun _ => (List.append_nil _).symm,
      fun i ob look => ⟨ob, ?_, .inl rfl, rfl⟩⟩ fun _ h => by cases h
    unfold Machine.obj? at look ⊢
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp look
    show ((m.objects ++ [_]).find? _).map _ = _
    rw [FrameStep.find?_append_some he]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rfl

theorem share {o : ObjId} {p : Place} (ok : Kernel.share m y hs o p = .ok n) : Log (· = .share o) m n := by
  unfold Kernel.share at ok
  split at ok
  · rename_i ob look
    split at ok
    · refine Log.trans ⟨[.share o], .tell (v := { ob with handles := ob.handles + 1 }) y look rfl ?_ fun w ne =>
        ⟨one_missed rfl, one_missed (decide_eq_false (Ne.symm ne))⟩, fun k hk _ => List.mem_singleton.mp hk,
        fun o' h => by simp at h⟩ (write ok)
      have none' := one_missed (p := ends o) (k := .share o) rfl
      have one := one_counted (p := gains o) (k := .share o) self
      show ob.handles + 1 + _ = ob.handles + _
      omega
    · cases ok
  · cases ok

theorem begin {o : ObjId} (ok : beginStatement m y o = .ok n) : Log (· = .atomicBegin o) m n := by
  unfold beginStatement at ok
  split at ok
  · rename_i ob look
    split at ok
    · cases ok
      refine ⟨[.atomicBegin o], .tell y look rfl ?_ fun w ne =>
        ⟨one_missed rfl, one_missed (decide_eq_false (Ne.symm ne))⟩, fun k hk _ => List.mem_singleton.mp hk,
        fun o' h => by simp at h⟩
      have none' := one_missed (p := ends o) (k := .atomicBegin o) rfl
      have one := one_counted (p := gains o) (k := .atomicBegin o) self
      show ob.handles + 1 + _ = ob.handles + _
      omega
    · cases ok
  · cases ok

/-- The beginning of a statement on each object it names. -/
theorem begins : ∀ {os : List ObjId} {m : Machine P}, beginStatements m y os = .ok n →
    Log (fun k => ∃ o ∈ os, k = .atomicBegin o) m n
  | [], m, ok => by
    cases ok
    exact refl
  | o :: os, m, ok => by
    simp only [beginStatements] at ok
    split at ok
    · cases ok
    · rename_i first
      exact ((begin first).mono fun _ e => ⟨o, List.mem_cons_self, e⟩).trans
        ((begins ok).mono fun _ ⟨i, mem, e⟩ => ⟨i, List.mem_cons_of_mem _ mem, e⟩)

/-- An atomic statement's effect on each object it names and the reads of its
test. -/
theorem effect (y : StrandId) (h : Atomic) (o : ObjId) (reads : List Access) :
    Log (fun k => ∃ i ∈ h.held o, ∃ point, k = .atomicEffect i point) m
      (m.emit y (h.effects o ++ reads.map .access)) := by
  have read : ∀ {k : EvKind}, k ∈ reads.map EvKind.access → ∃ a, k = .access a := fun h => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    exact ⟨a, rfl⟩
  refine ⟨_, .emit y _ fun k hk w => ?_, fun k hk l => ?_, fun o' h => ?_⟩
  · rcases List.mem_append.mp hk with h | h
    · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of h
      exact ⟨rfl, rfl⟩
    · obtain ⟨a, rfl⟩ := read h
      exact ⟨rfl, rfl⟩
  · rcases List.mem_append.mp hk with h | h
    · exact Atomic.effects_of h
    · obtain ⟨a, rfl⟩ := read h
      cases l
  · rcases h with h | h <;> rcases List.mem_append.mp h with h | h
    · obtain ⟨_, _, _, e⟩ := Atomic.effects_of h
      cases e
    · obtain ⟨a, e⟩ := read h
      cases e
    · obtain ⟨_, _, _, e⟩ := Atomic.effects_of h
      cases e
    · obtain ⟨a, e⟩ := read h
      cases e

theorem endOne {o : ObjId} {r : Option Place} {ps : List Pending} (ok : endHandle m y o r = .ok (n, ps)) :
    Log q m n :=
  ending (ks := []) (.same rfl rfl rfl rfl) ok (fun _ h => by cases h) fun _ h => by simp at h

theorem endMany : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    endHandles m y os = .ok (n, ps) → Log q m n
  | [], m, _, ok => by
    cases ok
    exact refl
  | o :: os, m, _, ok => by
    rw [endHandles] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        exact (endOne first).trans (endMany rest)

theorem complete : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    completeStatement m y os = .ok (n, ps) → Log q m n
  | [], m, _, ok => by
    cases ok
    exact refl
  | o :: os, m, _, ok => by
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        refine Log.trans (ending (.emit y [.atomicEnd o] fun k hk w => ?_) first (fun k hk => ?_) fun o' h => ?_)
          (complete rest)
        · rw [List.mem_singleton.mp hk]
          exact ⟨rfl, rfl⟩
        · rw [List.mem_singleton.mp hk]
          rfl
        · simpa using h

theorem close {h d : Place} {ps : List Pending} (ok : Kernel.close m y hs h d = .ok (n, ps)) : Log q m n := by
  simp only [Kernel.close] at ok
  split at ok
  · refine ending (.stores _ y _ fun k hk w => ?_) ok (fun k hk => ?_) fun o' h => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> rfl
    · simpa using h
  · cases ok
  · cases ok

theorem release {walk : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : Kernel.release walk m y p = .ok (n, ps)) : Log q m n := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i x t get put
    have base : Log q m (({ m with store := t } : Machine P).emit y [.access { kind := .consume, place := p }]) :=
      stores t y _ fun k hk => by rw [List.mem_singleton.mp hk]; rfl
    cases x with
    | owned v =>
      simp only at ok
      split at ok
      · exact base.trans (endMany ok)
      · exact (base.trans (one y _ rfl)).trans (endMany ok)
    | _ => cases ok; exact base
  · cases ok

theorem life {o : ObjId} {r : Option Place} {ps : List Pending} (ok : endOfLife m y o r = .ok (n, ps)) :
    Log q m n := by
  simp only [endOfLife] at ok
  split at ok
  · cases ok
  · rename_i ob look
    have base : Log q m ((m.setObj o { ob with live := false }).emit y [.endOfLife o r.isSome]) :=
      plain (.tell y look rfl rfl fun _ _ => ⟨rfl, rfl⟩) fun k hk => by rw [List.mem_singleton.mp hk]; rfl
    split at ok
    · cases ok
    · split at ok
      · split at ok
        · cases ok
          exact base
        · cases ok
      · split at ok
        · cases ok
        · split at ok
          · cases ok
          · split at ok
            · cases ok
            · cases ok
              refine base.trans (stores _ y _ fun k hk => ?_)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl <;> rfl

theorem reads {acts : List ActId} {cl : CellPart} : ∀ k ∈ acts.map fun a =>
    EvKind.access { kind := .read, place := cl.copy a }, dull k = true := by
  intro k hk
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
  rfl

theorem reduceOne {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell m y r acts cl = .ok n) : Log q m n := by
  simp only [reduceCell] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · refine (emit y _ fun k hk => ?_).trans (write ok)
        rcases List.mem_cons.mp hk with rfl | later
        · rfl
        · exact reads k later
    · cases ok
  · split at ok
    · exact (emit y _ reads).trans (write ok)
    · cases ok
      exact emit y _ reads

theorem reduceAll {r : StrandReach} {acts : List ActId} {cells : List Cell} {m : Machine P} {i : Nat}
    (ok : reduceCells m y r acts i cells = .ok n) : Log q m n :=
  reduceCells_keeps (R := Log q m) ok
    (fun ks reads => emit y _ fun k hk => by
      obtain ⟨_, _, _, rfl⟩ := reads k hk
      rfl)
    (fun _ _ _ _ g first => g.trans (reduceOne first))

theorem results {r : StrandReach} : ∀ {ids : List StrandId} {m : Machine P},
    joinResults m y r ids = .ok n → Log q m n
  | [], m, ok => by
    cases ok
    exact refl
  | i :: is, m, ok => by
    rw [joinResults] at ok
    split at ok
    · split at ok
      · split at ok
        · rename_i _ hw
          exact (write hw).trans (results ok)
        · cases ok
      · cases ok
      · exact results ok
    · exact results ok

theorem args (act : ActId) (args : List (String × Held)) : ∀ k ∈ bindEvents act args, dull k = true := by
  intro k hk
  obtain ⟨⟨x, v⟩, _, he⟩ := List.mem_filterMap.mp hk
  obtain ⟨ts, _, rfl⟩ := Option.map_eq_some_iff.mp he
  rfl

theorem exit (m : Machine P) (act : ActId) : ∀ k ∈ activationEnd m act, dull k = true := by
  intro k hk
  obtain ⟨_, rfl⟩ := activationEnd_scope hk
  rfl

theorem launch (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      Log q m (startMembers m s o site cells r i entries).1
  | [], _, _ => refl
  | (entry, given) :: rest, m, i => by
    rw [startMembers_cons]
    refine Log.trans ?_ (launch s o site cells r rest _ (i + 1))
    unfold startNext
    refine Log.trans (u := startBase m s o site cells r i entry given) ?_ (emit s _ fun k hk => ?_)
    · exact born rfl rfl rfl rfl (.of List.nodup_nil fun _ _ _ _ e => by cases e)
    · rcases List.mem_cons.mp hk with rfl | later
      · rfl
      · exact args _ _ k later

theorem inOrder (o : StrandId) (site : Nat) : ∀ (entries : List (P × List (String × Held))) (m : Machine P)
    (i : Nat), Log q m (inOrderMembers m o site i entries).1
  | [], _, _ => refl
  | (entry, given) :: rest, m, i => by
    rw [inOrderMembers_cons]
    exact Log.trans (u := inOrderNext m o site i given) (same rfl rfl rfl rfl) (inOrder o site rest _ (i + 1))

end Log

/-! ## A row's claims -/

/-- A claim of a row is a write. -/
theorem claim_writes {r : StrandReach} {row : Row P} {s t : Store} {acc evs : List RowEvent}
    {ctl : Control P} (run : execRow r row s acc = .ok t evs ctl)
    (h : ∀ a ∈ RowEvent.accesses acc, a.claim = true → a.writes = true) :
    ∀ a ∈ RowEvent.accesses evs, a.claim = true → a.writes = true := by
  have more : ∀ {acc new : List RowEvent}, (∀ a ∈ RowEvent.accesses acc, a.claim = true → a.writes = true) →
      (∀ a ∈ RowEvent.accesses new, a.claim = true → a.writes = true) →
      ∀ a ∈ RowEvent.accesses (acc ++ new), a.claim = true → a.writes = true := by
    intro acc new h1 h2 a ha
    unfold RowEvent.accesses at h1 h2 ha
    rw [List.filterMap_append] at ha
    rcases List.mem_append.mp ha with old | late
    · exact h1 a old
    · exact h2 a late
  have single : ∀ {x : Access} {v : Option Held}, (x.claim = true → x.writes = true) →
      ∀ a ∈ RowEvent.accesses [.access x v], a.claim = true → a.writes = true := by
    intro x v hx a ha
    cases List.mem_singleton.mp ha
    exact hx
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at run
    split at run
    · exact ih _ run (more h (single fun c => by cases c))
    · cases run
  | consume p k mark ih =>
    simp only [execRow] at run
    split at run
    · exact ih _ run (more h (single fun _ => rfl))
    · cases run
  | write p v next ih =>
    simp only [execRow] at run
    split at run
    · refine ih run (more h ?_)
      intro a ha
      unfold RowEvent.ofWrite at ha
      split at ha <;>
      · cases List.mem_singleton.mp ha
        exact fun _ => rfl
    · cases run
  | claim p update k ih =>
    simp only [execRow] at run
    split at run
    · split at run
      · exact ih _ run (more h (single fun _ => rfl))
      · split at run
        · exact ih _ run (more h (single fun _ => rfl))
        · cases run
    · cases run
  | outside => cases run
  | finish =>
    simp only [execRow, RowResult.ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact h

/-- The claims a list of accesses counts. -/
theorem noted : ∀ (accs : List Access) (m : Machine P), (m.noteClaims accs).trace = m.trace ∧
    (m.noteClaims accs).record = m.record ∧ (m.noteClaims accs).strands = m.strands ∧
    ∀ w ob, m.obj? w = some ob → ∃ ob', (m.noteClaims accs).obj? w = some ob' ∧
      (ob'.claims = ob.claims ∨ ∃ a ∈ accs, a.claim = true ∧ a.place.root = .word w)
  | [], m => ⟨rfl, rfl, rfl, fun _ ob look => ⟨ob, look, .inl rfl⟩⟩
  | x :: xs, m => by
    rw [FrameStep.noteClaims_cons]
    obtain ⟨_, hst, ht, _, _, hr, _, hobj⟩ := FrameStep.noteOne m x
    obtain ⟨t, r, st, count⟩ := noted xs (m.noteClaims [x])
    refine ⟨t.trans ht, r.trans hr, st.trans hst, fun w ob look => ?_⟩
    have first : ∃ ob₁, (m.noteClaims [x]).obj? w = some ob₁ ∧
        (ob₁.claims = ob.claims ∨ (x.claim = true ∧ x.place.root = .word w)) := by
      by_cases same : (m.noteClaims [x]).obj? w = m.obj? w
      · exact ⟨ob, same.trans look, .inl rfl⟩
      · have root := hobj w same
        cases hc : x.claim with
        | false => exact absurd (by simp [Machine.noteClaims, hc]) same
        | true =>
          have e : m.noteClaims [x] = m.setObj w { ob with claims := ob.claims + 1 } := by
            simp [Machine.noteClaims, hc, root, look]
          exact ⟨_, by rw [e, HeldLive.obj?_setObj_self, look]; rfl, .inr ⟨rfl, root⟩⟩
    obtain ⟨ob₁, look₁, one⟩ := first
    obtain ⟨ob₂, look₂, rest⟩ := count w ob₁ look₁
    refine ⟨ob₂, look₂, ?_⟩
    rcases one with e₁ | ⟨cl, root⟩
    · rcases rest with e₂ | ⟨a, ha, cl, root⟩
      · exact .inl (e₂.trans e₁)
      · exact .inr ⟨a, List.mem_cons_of_mem _ ha, cl, root⟩
    · exact .inr ⟨x, List.mem_cons_self, cl, root⟩

/-- The accesses of a row and the claims it counts. -/
theorem rowLog {q : EvKind → Prop} {m : Machine P} {r : StrandReach} {row : Row P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} (y : StrandId) (stamp : WindowStamp)
    (run : execRow r row m.store [] = .ok t evs ctl) :
    Log q m ((({ m with store := t } : Machine P).emit y (stamp.kinds evs)).noteClaims
      (RowEvent.accesses evs)) := by
  obtain ⟨ht, hr, hst, count⟩ := noted (RowEvent.accesses evs)
    (({ m with store := t } : Machine P).emit y (stamp.kinds evs))
  have dulls : ∀ k ∈ stamp.kinds evs, dull k = true := fun k hk => by
    rcases List.mem_append.mp hk with row | boundary
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp row
      cases e <;> rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp boundary
      rfl
  have base : Does (stamp.kinds evs) m
      (({ m with store := t } : Machine P).emit y (stamp.kinds evs)) :=
    .stores t y _ fun k hk => dull_counts (dulls k hk)
  refine Log.plain ⟨hr.trans base.record, fun f => by rw [hst]; exact base.fine f, fun rec => ?_,
    fun w ob look => ?_⟩ dulls
  · rw [← base.log rec]
    unfold kinds
    rw [ht]
  · obtain ⟨ob₁, look₁, _, bal⟩ := base.count w ob look
    have look' : (({ m with store := t } : Machine P).emit y (stamp.kinds evs)).obj? w = some ob :=
      (HeldLive.obj?_emit _ y _ w).trans look
    rw [Option.some.inj (look₁.symm.trans look')] at bal
    obtain ⟨ob', found, claimed⟩ := count w ob look'
    have kept := HeldLive.handles_noteClaims (RowEvent.accesses evs)
      (({ m with store := t } : Machine P).emit y (stamp.kinds evs)) w
    rw [found, look'] at kept
    refine ⟨ob', found, ?_, by rw [show ob'.handles = ob.handles from Option.some.inj kept]; exact bal⟩
    rcases claimed with same | ⟨a, ha, cl, root⟩
    · exact .inl same
    · exact .inr ⟨stamp.access a, stamp.mem.mpr ⟨a, ha, rfl⟩,
        claim_writes run (fun _ h => by cases h) a ha cl, root⟩

/-! ## A strand's step -/

theorem run_fine {x : Strand P} (h : x.mode = .run) (held : x.holding.Nodup) : Fine x :=
  .of held fun _ _ _ _ e => by rw [h] at e; cases e

theorem goto_fine {x : Strand P} (p : P) (h : x.mode = .run) (held : x.holding.Nodup) : Fine (x.goto p) :=
  run_fine ((FrameReach.goto_fields x p).2.2.2.trans h) (by
    unfold Strand.goto
    split <;> exact held)

section
variable {env : Env} {m n : Machine P} {st : Strand P} {e : List Effect}

/-- The event by which a control adds a handle. -/
def AddsBy (ctl : Control P) (k : EvKind) : Prop :=
  (∃ o dest next, ctl = .share o dest next ∧ k = .share o) ∨
    ∃ t h next, ctl = .atomicBegin t h next ∧ ∃ o ∈ h.held t, k = .atomicBegin o

/-- A control's step adds no effect of an atomic statement, and a handle only
where the control says so. -/
theorem controlLog {f : Frame P} {fs : List (Frame P)} {ctl : Control P} {accs : List Access}
    {eff : List Effect} (run : st.mode = .run) (short : st.holding.Nodup)
    (frames : st.frames = f :: fs)
    (h : applyControl env m st f fs ctl accs eff = .next n e) : Log (AddsBy ctl) m n := by
  cases ctl <;> simp only [applyControl] at h
  case goto next =>
    cases h
    exact .set (run_fine run short)
  case call entry args dests resume =>
    cases h
    refine Log.put ?_ (by exact run_fine run short)
    exact (Log.stores _ _ _ (Log.args _ _)).trans (.same rfl rfl rfl rfl)
  case ret results =>
    split at h
    · cases h
    split at h
    · cases h
      exact (Log.same (m := m) (n := { m with ended := some _ }) rfl rfl rfl rfl).trans (.one _ _ (by rfl))
    cases fs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · split at h
        · cases h
        · split at h
          · split at h
            · split at h
              · rename_i hw
                cases h
                exact (Log.write hw).trans (.set (run_fine run short))
              · cases h
            · cases h
          · cases h
      · cases h
        refine Log.trans (u := m.lastReturn st.id f.act) ?_ (.set (run_fine run short))
        rcases Machine.lastReturn_cases m st.id f.act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
        · exact .refl
        · exact (Log.emit _ _ (Log.exit _ _)).trans (.same rfl rfl rfl rfl)
    | cons g rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · rename_i hw
        cases h
        refine Log.put (Log.trans ?_ (.pairs hw)) (by exact run_fine run short)
        exact (Log.emit _ _ (Log.exit _ _)).trans (.same rfl rfl rfl rfl)
      · cases h
  case tail entry args rel =>
    split at h
    · cases h
    split at h
    · cases h
    cases h
    refine Log.put ?_ (by exact run_fine run short)
    exact (Log.stores _ _ _ (Log.args _ _)).trans (.same rfl rfl rfl rfl)
  case start entry args dest next walk =>
    cases h
    refine Log.put (Log.trans ?_ (.emit _ _ fun k hk => ?_)) (by exact run_fine run short)
    · exact .born rfl rfl rfl rfl (run_fine rfl List.nodup_nil)
    · rcases List.mem_cons.mp hk with rfl | later
      · rfl
      · exact Log.args _ _ k later
  case join next =>
    cases h
    exact .set (.of short fun _ _ _ _ e => by cases e)
  case joinOne dest next =>
    split at h
    · cases h
      exact .set (.of short fun _ _ _ _ e => by cases e)
    · cases h
  case overlap members cells next =>
    split at h
    · cases h
      exact Log.trans (Log.trans (Log.trans (.same (n := m.setCounts _ _) rfl rfl rfl rfl)
        (.launch _ _ _ _ _ _ _ _)) (.same (n := Machine.noteLaunch _ _ _ _) rfl rfl rfl rfl))
        (.set (.of short fun _ _ _ _ e => by cases e))
    · cases h
      refine Log.trans (Log.trans (Log.trans (Log.trans (.same (n := m.setCounts _ _) rfl rfl rfl rfl)
        (.inOrder _ _ _ _ _)) (.emit _ _ fun k hk => ?_))
        (.same (n := Machine.noteLaunch _ _ _ _) rfl rfl rfl rfl)) (.set (run_fine run short))
      obtain ⟨⟨g, _, given⟩, _, mem⟩ := List.mem_flatMap.mp hk
      exact Log.args _ _ k mem
  case create kind walk value dest next =>
    split at h
    · rename_i hc
      cases h
      refine Log.put ?_ (by exact run_fine run short)
      exact (Log.create hc).trans (.same rfl rfl rfl rfl)
    · cases h
  case share o dest next =>
    split at h
    · rename_i hc
      cases h
      exact ((Log.share hc).mono fun _ e => .inl ⟨_, _, _, rfl, e⟩).trans (.set (run_fine run short))
    · cases h
  case close handle dest next =>
    split at h
    · rename_i hc
      cases h
      exact (Log.close hc).trans (.set (run_fine run short))
    · cases h
  case scopeExit ends rel next =>
    split at h
    · cases h
      refine Log.trans ?_ (.set (run_fine run short))
      split
      · exact .refl
      · exact .one _ _ rfl
    · cases h
  case atomicBegin target header next =>
    split at h
    · cases h
    · split at h
      · rename_i hb
        cases h
        refine ((Log.begins hb).mono fun _ e => .inr ⟨_, _, _, rfl, e⟩).trans (.set ?_)
        refine ⟨short, fun o a seen next' eq => ?_⟩
        cases eq
        exact ⟨by rw [frames]; simp, Nat.zero_le _, fun i _ lt => absurd lt (Nat.not_lt_zero i)⟩
      · cases h
  case atomicEnd next =>
    split at h
    · rename_i hc
      cases h
      exact (Log.complete hc).trans (.set (run_fine run List.nodup_nil))
    · cases h
  case host fn args waits dest writes next =>
    split at h
    · split at h
      · cases h
      · cases h
        exact Log.trans (Log.trans (.same (n := m.setCounts _ _) rfl rfl rfl rfl) (.one _ _ rfl))
          (.set (.of short fun _ _ _ _ e => by cases e))
    · split at h
      · cases h
      · rename_i hp
        split at h
        · rename_i hw
          cases h
          refine Log.put (Log.trans (Log.trans ?_ (.pairs hp)) (.write hw)) (by exact run_fine run short)
          exact (Log.same (m := m) (n := m.setCounts _ _) rfl rfl rfl rfl).trans (.one _ _ (by rfl))
        · cases h
  case input dest next =>
    split at h
    · rename_i hw
      cases h
      refine Log.put ?_ (by exact run_fine run short)
      exact (Log.write hw).trans (.same rfl rfl rfl rfl)
    · cases h
  case endExecution fn args status dest =>
    split at h
    · cases h
    · cases h
      refine Log.trans (Log.trans (.same (n := { m with ended := some [status] }) rfl rfl rfl rfl)
        (.emit _ _ fun k hk => ?_)) (.same rfl rfl rfl rfl)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> rfl

theorem pendingLog {q : EvKind → Prop} {p : Pending} (fs : Fine st) (h : pendingStep m st p = .next n e) :
    Log q m n := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · rename_i hr
      cases h
      exact (Log.release hr).trans (.set ⟨fs.held, fs.waits⟩)
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · rename_i hr
      cases h
      exact (Log.life hr).trans (.set ⟨fs.held, fs.waits⟩)
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      refine Log.put ?_ ⟨fs.held, fs.waits⟩
      exact (Log.emit _ _ (Log.exit _ _)).trans (.same rfl rfl rfl rfl)

/-- The event by which the step of strand `s` at `m` adds a handle: the control
of the row it runs says so. -/
def RowAdds [Code C P] (c : C) (m : Machine P) (s : StrandId) (k : EvKind) : Prop :=
  ∃ x f fs t evs ctl, m.strand? s = some x ∧ x.pending = [] ∧ x.mode = .run ∧ x.frames = f :: fs ∧
    execRow x.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl ∧ AddsBy ctl k

/-- A strand's step adds no effect of an atomic statement, or is the point of
one: its guard was true on the store and on the values read, every word of it
read. -/
theorem strandLog [Code C P] {c : C} {s : StrandId} (fine : ∀ y ∈ m.strands, Fine y)
    (h : stepStrand c env m s = .next n e) :
    Log (RowAdds c m s) m n ∨ (∃ x o a seen next reads, m.strand? s = some x ∧
      x.mode = .atomic o a seen next ∧ seen.length = a.words.length ∧
      evalTest (a.held o) (a.test (seen.map (·.1))) m.store [] = .ok (true, reads) ∧
      Log (fun k => ∃ i ∈ a.held o, ∃ point, k = .atomicEffect i point) m n ∧
      (m.record = true → kinds n = kinds m ++ (a.effects o ++ reads.map .access))) := by
  obtain ⟨hend, ⟨x, look, live⟩, room⟩ := stepStrand_next_shape h
  have fx : Fine x := fine x (List.mem_of_find?_eq_some look)
  simp only [stepStrand, hend, look, live, room, Bool.false_eq_true, ↓reduceIte] at h
  cases hp : x.pending with
  | cons p ps =>
    rw [hp] at h
    dsimp only at h
    refine .inl (pendingLog ?_ h)
    exact ⟨fx.held, fx.waits⟩
  | nil =>
    rw [hp] at h
    cases hm : x.mode with
    | run =>
      rw [hm] at h
      dsimp only at h
      unfold rowStep at h
      split at h
      · cases h
      · rename_i f fs frames
        split at h
        · cases h
        · rename_i t evs ctl run
          let stamp := rowStamp c m t x f fs ctl
          refine .inl ((rowLog x.id stamp run).trans ((controlLog (by first | exact hm | rfl)
            (by exact fx.held) (by exact frames) h).mono
            fun k adds => ⟨x, f, fs, t, evs, ctl, look, hp, hm, frames, run, adds⟩))
    | joining ids cells next =>
      rw [hm] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · rename_i hr
          split at h
          · rename_i hj
            cases h
            refine .inl (Log.put ?_ (by exact goto_fine next rfl fx.held))
            refine Log.trans (((Log.emit _ _ fun k hk => ?_).trans (.reduceAll hr)).trans (.results hj)) ?_
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
              rfl
            · refine (Log.emit _ _ fun k hk => ?_).trans (.same rfl rfl rfl rfl)
              obtain ⟨_, _, mem⟩ := List.mem_flatMap.mp hk
              exact Log.exit _ _ k mem
          · cases h
        · cases h
    | host k dest writes next produced =>
      rw [hm] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · rename_i hw
          cases h
          exact .inl (((Log.one _ _ rfl).trans (.write hw)).trans
            (.set (goto_fine next (by rfl) (by exact fx.held))))
        · cases h
    | atomic o a seen next =>
      rw [hm] at h
      dsimp only at h
      obtain ⟨some', le, words⟩ := fx.waits o a seen next hm
      simp only [atomicStep] at h
      split at h
      · rename_i p hw
        split at h
        · rename_i w v root _ _
          cases h
          refine .inl ((Log.one _ _ rfl).trans (.set ?_))
          refine ⟨by exact fx.held, fun o' a' seen' next' eq => ?_⟩
          cases eq
          refine ⟨some', ?_, fun i p' lt hi => ?_⟩
          · rw [List.length_append]
            exact (List.getElem?_eq_some_iff.mp hw).1
          · rw [List.length_append] at lt
            by_cases old : i < seen.length
            · exact words i p' old hi
            · have e : i = seen.length := by
                simp only [List.length_cons, List.length_nil] at lt
                omega
              subst e
              cases hw.symm.trans hi
              exact ⟨w, root⟩
        · cases h
      · rename_i none'
        have all : seen.length = a.words.length :=
          Nat.le_antisymm le (List.getElem?_eq_none_iff.mp none')
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i reads ok
            cases h
            refine .inr ⟨x, o, a, seen, next, reads, look, hm, all, ok,
              (Log.effect _ _ _ _).trans (.set (goto_fine next (by rfl) (a.held_nodup o))), fun rec => ?_⟩
            exact emit_kinds m x.id _ rec
          · split at h
            · cases h
              refine .inl (.set ?_)
              refine ⟨by exact fx.held, fun o' a' seen' next' eq => ?_⟩
              cases eq
              exact ⟨some', Nat.zero_le _, fun i _ lt => absurd lt (Nat.not_lt_zero i)⟩
            · cases h

end

section
variable [Code C P] {c : C} {env : Env} {m n : Machine P}

theorem Log.commits {q : EvKind → Prop} (es : List Effect) : Log q n (commit n es) := .same rfl rfl rfl rfl

/-- The event by which a step from `m` takes the effect of an atomic
statement, one its strand waits at, or adds a handle. -/
def Loud (c : C) (m : Machine P) (src : StepSource) (k : EvKind) : Prop :=
  ∃ s, src = .strand s ∧ (RowAdds c m s k ∨
    ∃ x o a seen next, m.strand? s = some x ∧ x.mode = .atomic o a seen next ∧
      ∃ i ∈ a.held o, ∃ point, k = .atomicEffect i point)

/-- A step of any source counts claims and handles by what it records, and
keeps each record `Fine`. -/
theorem sourceLog (fine : ∀ y ∈ m.strands, Fine y) {src : StepSource} (step : stepAt c env m src = some n) :
    Log (Loud c m src) m n := by
  cases src with
  | strand s =>
    simp only [stepAt] at step
    obtain ⟨n', e, raw⟩ := stepBy_next step
    rw [ReplaySteps.commitOf step raw]
    refine Log.trans ?_ (.commits e)
    rcases strandLog fine raw with all | ⟨x, o, a, seen, next, _, look, mode, _, _, all, _⟩
    · exact all.mono fun k adds => ⟨s, rfl, .inl adds⟩
    · exact all.mono fun k point => ⟨s, rfl, .inr ⟨x, o, a, seen, next, look, mode, point⟩⟩
  | host s =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i st look
    split at step <;> try contradiction
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    rename_i b made
    cases step
    unfold produce at made
    generalize hpairs : writePairs _ _ _ _ = result at made
    cases result with
    | error => contradiction
    | ok u =>
      change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
      cases made
      have base : Log (Loud c m (.host s)) m u := (Log.one _ _ rfl).trans (.pairs hpairs)
      refine Log.trans (Log.trans ?_ (.set (.of ?_ fun _ _ _ _ e => by cases e))) (.commits _)
      rotate_left
      · exact (fine st (List.mem_of_find?_eq_some look)).held
      obtain ⟨ks, d, no, pairs⟩ := base
      refine ⟨ks, ⟨d.record, d.fine, fun rec => ?_, d.count⟩, no, pairs⟩
      rw [← d.log rec]
      unfold kinds Machine.markHost
      simp only [Array.toList_append, Array.toList_map, List.map_append, List.map_map]
      show List.map (fun e : Event => e.kind) _ ++ List.map (fun e : Event => e.kind) _ = _
      rw [← List.map_append, ← Array.toList_append, Array.extract_append_extract]
      simp
      exact List.take_of_length_le (by
        rw [List.length_map, Array.length_toList]
        exact Nat.le_max_right _ _)
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    rename_i status _ _
    refine Log.trans (n := commit _ _) ?_ (.commits _)
    refine Log.plain (ks := [.hostTermination status]) ⟨rfl, fun f => f, fun rec => ?_,
      fun w ob look => ⟨ob, look, .inl rfl, rfl⟩⟩ fun k hk => by rw [List.mem_singleton.mp hk]; rfl
    unfold kinds
    simp [rec]

theorem fine_start : ∀ y ∈ (Machine.start c : Machine P).strands, Fine y := by
  intro y hy
  rw [List.mem_singleton.mp hy]
  exact run_fine rfl List.nodup_nil

theorem fine_reaches (reach : Reaches c env (Machine.start c) m) : ∀ y ∈ m.strands, Fine y := by
  suffices ∀ {a b : Machine P}, Reaches c env a b → (∀ y ∈ a.strands, Fine y) → ∀ y ∈ b.strands, Fine y from
    this reach fine_start
  intro a b path
  induction path with
  | refl => exact fun h => h
  | step _ _ _ _ step _ ih => exact fun h => ih (by
      obtain ⟨_, d, _⟩ := sourceLog h step
      exact d.fine h)

theorem step_kinds {ks : List EvKind} (e : kinds n = kinds m ++ ks) :
    (stepEvents m n).map (·.kind) = ks := by
  unfold stepEvents
  rw [List.map_drop]
  show (kinds n).drop _ = _
  rw [e, List.drop_append_of_le_length (by unfold kinds; simp)]
  have : (kinds m).drop m.trace.size = [] := List.drop_eq_nil_of_le (by unfold kinds; simp)
  rw [this, List.nil_append]

/-- What a step's events say of the handles: each that takes an atomic
statement's effect or adds a handle is `Loud`; a close and a completion each
end a handle; and each object counts the handles added and ended. -/
theorem stepLog (reach : Reaches c env (Machine.start c) m) {src : StepSource}
    (step : stepAt c env m src = some n) :
    (∀ e ∈ stepEvents m n, loud e.kind = true → Loud c m src e.kind) ∧
      Paired ((stepEvents m n).map (·.kind)) ∧ Counted ((stepEvents m n).map (·.kind)) m n := by
  obtain ⟨ks, d, no, pairs⟩ := sourceLog (fine_reaches reach) step
  have eq := step_kinds (d.log (FrameReach.struct_reaches reach).inv.record)
  rw [eq]
  exact ⟨fun e he => no _ (by rw [← eq]; exact List.mem_map.mpr ⟨e, he, rfl⟩), pairs, d.count⟩

/-! ## A test on another store -/

/-- A test whose reads give the values they gave gives what it gave. -/
theorem evalTest_same {hs : List ObjId} {s t : Store}
    (roots : ∀ r, (t.root? r).isSome = true → t.rootExists r = true) {b : Bool} {reads : List Access} :
    ∀ {T : Test} {acc : List Access}, evalTest hs T s acc = .ok (b, reads) →
      (∀ r ∈ reads, ∀ h, s.get? r.place = some h → t.get? r.place = some h) →
      (∀ a ∈ acc, a ∈ reads) ∧ evalTest hs T t acc = .ok (b, reads) := by
  intro T
  induction T with
  | read p k ih =>
    intro acc run same
    simp only [evalTest] at run ⊢
    split at run
    · cases run
    · rename_i h dfd get noWord
      obtain ⟨mem, more⟩ := ih h run same
      have here : t.get? p = some h :=
        same { kind := .read, place := p } (mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))) h get
      have exist : t.placeExists p = true := by
        cases h with
        | owned v => exact (rel_placeExists_of_get roots here).1
        | _ =>
          obtain ⟨r, path⟩ := p
          cases path with
          | nil =>
            have e : t.root? r = some _ := here
            have whole := roots r (by rw [e]; rfl)
            simp [Store.placeExists, whole]
          | cons i path =>
            unfold Store.get? at here
            dsimp only at here
            split at here
            · rename_i e
              cases e
            · obtain ⟨_, _, no⟩ := Option.map_eq_some_iff.mp here
              cases no
            · cases here
      have dfd' : ({ kind := .read, place := p } : Access).defined t hs = true := by
        unfold Access.defined at dfd ⊢
        simp only [Bool.and_eq_true] at dfd ⊢
        refine ⟨⟨exist, ?_⟩, dfd.2⟩
        simp [Store.holds, here]
      refine ⟨fun a ha => mem a (List.mem_append_left _ ha), ?_⟩
      rw [dfd', here]
      cases root : p.root with
      | word w => exact absurd root (noWord w)
      | _ => exact more
    · cases run
  | result v =>
    intro acc run _
    simp only [evalTest, Except.ok.injEq, Prod.mk.injEq] at run ⊢
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨fun _ h => h, rfl, rfl⟩
  | outside why =>
    intro acc run
    cases run

end

end Guards

open Guards in
/-- [SHARE-3]: a statement takes effect at a step at which its guard is true. -/
theorem guardHoldsAtEffect : GuardHoldsAtEffect := by
  intro C P _ c env m m' s o point reach step mem
  have recorded : m.record = true := (FrameReach.struct_reaches reach).inv.record
  obtain ⟨n, e, raw⟩ := stepBy_next step
  have kind : EvKind.atomicEffect o point ∈ (stepEvents m n).map (·.kind) := by
    rw [ReplaySteps.commitOf step raw] at mem
    exact List.mem_map.mpr ⟨_, mem, rfl⟩
  rcases strandLog (fine_reaches reach) raw with
    ⟨ks, d, no, _⟩ | ⟨x, o', a, seen, next, reads, look, mode, len, ok, _, added⟩
  · rw [step_kinds (d.log recorded)] at kind
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩⟩ := no _ kind rfl <;> cases e
  · rw [step_kinds (added recorded)] at kind
    rcases List.mem_append.mp kind with taken | read
    · obtain ⟨i, named, _, same⟩ := Atomic.effects_of taken
      cases same
      exact ⟨x, o', a, seen, next, reads, look, mode, named, len, ok⟩
    · obtain ⟨_, _, no⟩ := List.mem_map.mp read
      cases no

open Guards in
/-- [SHARE-3]: a waiting strand keeps waiting across a step of another source
that writes no place its guard's test reads and no part of a one-word cell its
guard read. -/
theorem guardChangesOnlyByWrites : GuardChangesOnlyByWrites := by
  intro C P _ c env m m' s t o st h seen next reads noEx reach stay ne look mode len fresh test waits step open' quiet
  have w := FrameReach.struct_reaches reach
  have w' := FrameReach.struct_reaches (reach.tail step)
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some look
  obtain ⟨some', _, words⟩ := (fine_reaches reach st mem).waits o h seen next mode
  -- The strand's own state.
  have apart : s ≠ t.concerns := by
    cases t with
    | strand u => exact fun e => ne (by rw [e]; rfl)
    | host u =>
      intro e
      change s = u at e
      subst e
      simp only [stepAt] at step
      split at step
      · simp [produceStep, look, mode] at step
      · cases step
    | terminate =>
      simp only [stepAt] at step
      split at step
      · unfold terminateStep at step
        split at step <;> try contradiction
        split at step <;> try contradiction
        cases step
        cases open'
      · cases step
  have look' : m'.strand? s = some st := by
    by_cases same : m'.strand? s = m.strand? s
    · exact same.trans look
    · have gone := ((frameRecords C P c env m m' t reach step).1 s apart same).1
      rw [look] at gone
      cases gone
  have room : ∀ u : Machine P, u.exhausted env = false := by
    intro u
    unfold Machine.exhausted
    rw [List.any_eq_false]
    intro x _
    simp [noEx x.id x.steps]
  have hend : m.ended = none := by
    cases e : m.ended with
    | none => rfl
    | some v => simp [stepStrand, e] at waits
  have live : st.completed = false := by
    cases e : st.completed with
    | false => rfl
    | true => simp [stepStrand, hend, look, e] at waits
  have idle : st.pending = [] := by
    cases e : st.pending with
    | nil => rfl
    | cons p ps =>
      simp only [stepStrand, hend, look, live, room m, e, Bool.false_eq_true, ↓reduceIte] at waits
      cases p <;> simp only [pendingStep] at waits <;> split at waits <;> cases waits
  have at' : ∀ u : Machine P, u.ended = none → u.strand? s = some st →
      stepStrand c env u s = atomicStep u { st with steps := st.steps + 1 } o h seen next := by
    intro u hu lu
    simp only [stepStrand, hu, lu, live, room u, idle, mode, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨f, fs, frames⟩ := List.exists_cons_of_ne_nil some'
  -- The test reads what it read.
  have local' : ∀ r ∈ reads, LocalTo [m.store] f.act st.redirect r.place := by
    intro r hr
    have := (stay.2.2.2 m st f fs o h seen next false reads ⟨reach, .refl _⟩ mem mode frames len test).2 r hr
    rwa [FrameReach.Ready.redirected] at this
  have same : ∀ r ∈ reads, ∀ v, m.store.get? r.place = some v → m'.store.get? r.place = some v := by
    intro r hr v got
    by_cases e : m'.store.get? r.place = m.store.get? r.place
    · exact e.trans got
    · exfalso
      rcases frameWrites C P c env m m' t r.place reach step e with ⟨ev, hev, a, kind, wr, over⟩ | ⟨act, name, root, diff⟩
      · rw [(quiet ev hev a kind wr).1 r hr] at over
        cases over
      · have held : (m.store.root? (.binding act name)).isSome = true := by
          rw [← root]
          cases hr : m.store.root? r.place.root with
          | some _ => rfl
          | none =>
            rw [FrameStep.get?_of_root?_none hr] at got
            cases got
        have alive := w.inv.bound act name held
        exact diff ⟨fun _ => FrameReach.kept stay reach step look look' frames idle (local' r hr) root alive,
          fun _ => alive⟩
  have roots : ∀ r, (m'.store.root? r).isSome = true → m'.store.rootExists r = true := by
    intro r hr
    cases r with
    | binding act name => exact List.contains_iff_mem.mpr (w'.inv.bound act name hr)
    | _ => rfl
  have test' : evalTest (h.held o) (h.test (seen.map (·.1))) m'.store [] = .ok (false, reads) :=
    (evalTest_same roots test same).2
  -- No word it read has been claimed.
  have counted : ∀ p v k, (p, (v, k)) ∈ h.words.zip seen →
      ∃ i ob, p.root = .word i ∧ m'.obj? i = some ob ∧ ob.claims = k := by
    intro p v k hz
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hz
    obtain ⟨hp, hs⟩ := List.getElem?_zip_eq_some.mp hi
    have lt : i < seen.length := (List.getElem?_eq_some_iff.mp hs).1
    obtain ⟨x, root⟩ := words i p lt hp
    obtain ⟨ob, found, claims⟩ := fresh i p x v k hp root hs
    obtain ⟨_, _, count⟩ := stepLog reach step
    obtain ⟨ob', found', eq' | ⟨a, ha, wr, hit⟩, _⟩ := count x ob found
    · exact ⟨x, ob', root, found', eq'.trans claims⟩
    · obtain ⟨ev, hev, kind⟩ := List.mem_map.mp ha
      exact absurd (hit.trans root.symm) ((quiet ev hev a kind wr).2 p (List.mem_of_getElem? hp))
  rw [at' m' open' look']
  simp only [atomicStep]
  rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_eq len.symm)]
  dsimp only
  split
  · rfl
  · rw [test']
    dsimp only
    rw [ite_eq_right]
    intro claimed
    obtain ⟨⟨p, v, k⟩, hz, bad⟩ := List.any_eq_true.mp claimed
    obtain ⟨i, ob, root, found, eq⟩ := counted p v k hz
    simp [root, found, eq] at bad

end Kernel
