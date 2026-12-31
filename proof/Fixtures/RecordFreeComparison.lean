import Whitefoot.ConcurrencyProof.CleanupOrder
import Whitefoot.ConcurrencyProof.RecountSide

/-!
# Two orders of execution compared where nothing records a window operation

`EventsAlike` and the relations built on it leave out what an application of a
window operation records. The definitions here compare everything, records
included. The theorems prove the two equal on events and machines that hold no
record, so leaving the records out weakens no statement about such an
execution. A machine holds no record where `unrecorded` leaves it as it is.
-/

namespace Kernel.RecordFreeComparison

open RecountSide (keeps strip AlikeOwing)

variable {P : Type}

/-! ## Events -/

/-- The same events in the same order, the roots a scope's end names in any
order. -/
def EventsWhole (l l' : List Event) : Prop :=
  l.map Event.key = l'.map Event.key ∧
    ∀ (i : Nat) (r : Root), (((l.map Event.scopeRoots)[i]?).getD []).count r =
      (((l'.map Event.scopeRoots)[i]?).getD []).count r

theorem events {l l' : List Event} (h : unrecorded l = l) (h' : unrecorded l' = l') :
    EventsAlike l l' ↔ EventsWhole l l' := by
  unfold EventsAlike EventsWhole
  rw [h, h']

/-- What is left once the records are left out holds none. -/
theorem plain_of_bare {l : List Event} (h : unrecorded l = l) : ∀ e ∈ l, e.kind.plain = true := by
  intro e he
  rw [← h] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  have some_ := (List.mem_filter.mp hx).2
  obtain ⟨_, k, _, _⟩ := x
  cases k <;> first | rfl | cases some_

theorem labels {x y : StepLabel} (h : unrecorded x.events = x.events) (h' : unrecorded y.events = y.events) :
    x.Alike y ↔ x.source = y.source ∧ EventsWhole x.events y.events ∧ x.guard = y.guard ∧
      ∀ act, act ∈ x.acts ↔ act ∈ y.acts := by
  unfold StepLabel.Alike
  rw [events h h']

/-! ## Strands -/

theorem strandEvents_bare {m : Machine P} (h : m.unrecorded = m) (s : StrandId) :
    unrecorded (strandEvents m.trace s) = strandEvents m.trace s := by
  unfold strandEvents
  rw [unrecorded_filter _ fun e => by rw [Event.source_clear]]
  exact congrArg (List.filter _) (congrArg (fun n : Machine P => n.trace.toList) h)

theorem strand_bare {m : Machine P} (h : m.unrecorded = m) (s : StrandId) :
    m.strand? s = (m.strand? s).map Strand.unrecorded :=
  (congrArg (fun n : Machine P => n.strand? s) h).symm.trans (m.unrecorded_strand? s)

/-- What the frame of reads and the exchange of steps compare of a strand. -/
theorem strands {m n : Machine P} (h : m.unrecorded = m) (h' : n.unrecorded = n) (s t : StrandId) :
    SameStrand (m.strand? s) (n.strand? t) ↔ m.strand? s = n.strand? t :=
  ⟨fun same => (strand_bare h s).trans
    (Eq.trans (b := (n.strand? t).map Strand.unrecorded) same (strand_bare h' t).symm), fun same => congrArg _ same⟩

/-- A strand's record without the ends of life it owes of the objects `O`
admits. -/
def stripWhole (O : ObjId → Bool) (st : Strand P) : Strand P := { st with pending := st.pending.filter (keeps O) }

/-- A strand's record without its count of steps. -/
def untimedWhole (st : Strand P) : Strand P := { st with steps := 0 }

theorem owing {m n : Machine P} (h : m.unrecorded = m) (h' : n.unrecorded = n) (O : ObjId → Bool) (s t : StrandId) :
    AlikeOwing O (m.strand? s) (n.strand? t) ↔
      (m.strand? s).map (stripWhole O) = (n.strand? t).map (stripWhole O) := by
  have same : ∀ {k : Machine P}, k.unrecorded = k → ∀ s, (k.strand? s).map (strip O) =
      (k.strand? s).map (stripWhole O) := by
    intro k hk s
    rw [strand_bare hk s, Option.map_map, Option.map_map]
    rfl
  unfold AlikeOwing
  rw [same h, same h']

theorem untimed {m n : Machine P} (h : m.unrecorded = m) (h' : n.unrecorded = n) (s t : StrandId) :
    (m.strand? s).map Strand.untimed = (n.strand? t).map Strand.untimed ↔
      (m.strand? s).map untimedWhole = (n.strand? t).map untimedWhole := by
  have same : ∀ {k : Machine P}, k.unrecorded = k → ∀ s, (k.strand? s).map Strand.untimed =
      (k.strand? s).map untimedWhole := by
    intro k hk s
    rw [strand_bare hk s, Option.map_map, Option.map_map]
    rfl
  rw [same h, same h']

/-! ## Machines -/

/-- Everything `Machine.Alike` compares but the strands and their events. -/
structure Rest (m n : Machine P) : Prop where
  store : SameStore m.store n.store
  acts : ∀ a, a ∈ m.store.acts ↔ a ∈ n.store.acts
  bindingEnds : ∀ r, r ∈ m.endedBindings ↔ r ∈ n.endedBindings
  objects : ∀ o, m.obj? o = n.obj? o
  walks : ∀ o, m.walk? o = n.walk? o
  counts : ∀ o, m.counts o = n.counts o
  members : ∀ x, x ∈ m.members ↔ x ∈ n.members
  record : m.record = n.record
  ended : m.ended = n.ended
  shared : m.shared = n.shared
  hostDone : m.hostDone = n.hostDone
  ends : m.ends = n.ends

theorem machines {m n : Machine P} (h : m.unrecorded = m) (h' : n.unrecorded = n) :
    m.Alike n ↔ Rest m n ∧ (∀ s, m.strand? s = n.strand? s) ∧
      ∀ s, EventsWhole (strandEvents m.trace s) (strandEvents n.trace s) := by
  constructor
  · intro a
    exact ⟨⟨a.store, a.acts, a.bindingEnds, a.objects, a.walks, a.counts, a.members, a.record, a.ended, a.shared,
      a.hostDone, a.ends⟩, fun s => (strands h h' s s).mp (a.strands s),
      fun s => (events (strandEvents_bare h s) (strandEvents_bare h' s)).mp (a.events s)⟩
  · rintro ⟨a, same, whole⟩
    exact ⟨a.store, a.acts, a.bindingEnds, a.objects, a.walks, fun s => (strands h h' s s).mpr (same s), a.counts,
      a.members, a.record, a.ended, a.shared, a.hostDone, a.ends,
      fun s => (events (strandEvents_bare h s) (strandEvents_bare h' s)).mpr (whole s)⟩

/-- `Machine.Same` adds the external history, which it compares as it is. -/
theorem same {m n : Machine P} (h : m.unrecorded = m) (h' : n.unrecorded = n) :
    m.Same n ↔ (Rest m n ∧ (∀ s, m.strand? s = n.strand? s) ∧
      ∀ s, EventsWhole (strandEvents m.trace s) (strandEvents n.trace s)) ∧ history m.trace = history n.trace :=
  ⟨fun a => ⟨(machines h h').mp a.toAlike, a.external⟩, fun a => ⟨(machines h h').mpr a.1, a.2⟩⟩

/-! ## Without regard to who cleaned up -/

theorem split_mem (m : Machine P) : ∀ (l : List Event) (owed : Option (ObjId × Bool)),
    ∀ e ∈ (m.splitCleanup owed l).1, e ∈ l
  | [], _, _, h => h
  | x :: l, owed, e, h => by
    rw [CleanupOrder.split_cons] at h
    cases next : CleanupOrder.nextOf m owed x.kind with
    | some owed' =>
      rw [next] at h
      exact List.mem_cons_of_mem _ (split_mem m l owed' e h)
    | none =>
      rw [next] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (split_mem m l none e h)

/-- The events of strand `s` but those of the cleanup of frozen and one-word
objects. -/
def ownWhole (m : Machine P) (s : StrandId) : List Event := (m.splitCleanup none (strandEvents m.trace s)).1

/-- The kinds of the events of that cleanup, of every strand. -/
def cleanupWhole (m : Machine P) : List EvKind :=
  ((m.trace.toList.map (·.strand)).eraseDups).flatMap fun s => (m.splitCleanup none (strandEvents m.trace s)).2

theorem own_bare {m : Machine P} (h : m.unrecorded = m) (s : StrandId) :
    m.ownEvents s = ownWhole m s ∧ unrecorded (ownWhole m s) = ownWhole m s := by
  have bare := strandEvents_bare h s
  refine ⟨by unfold Machine.ownEvents ownWhole; rw [bare], unrecorded_of_plain fun e he => ?_⟩
  exact plain_of_bare bare e (split_mem m _ _ e he)

theorem cleanup_bare {m : Machine P} (h : m.unrecorded = m) : m.cleanupEvents = cleanupWhole m := by
  unfold Machine.cleanupEvents cleanupWhole
  exact congrArg (fun f => List.flatMap f _) (funext fun s => by rw [strandEvents_bare h s])

theorem cleaned {m n : Machine P} (h : m.unrecorded = m) (h' : n.unrecorded = n) :
    m.AlikeButCleanup n ↔ Rest m n ∧
      (∀ s, (m.strand? s).map untimedWhole = (n.strand? s).map untimedWhole) ∧
      (∀ s, EventsWhole (ownWhole m s) (ownWhole n s)) ∧
      ∀ k, (cleanupWhole m).count k = (cleanupWhole n).count k := by
  have own : ∀ s, EventsAlike (m.ownEvents s) (n.ownEvents s) ↔ EventsWhole (ownWhole m s) (ownWhole n s) := by
    intro s
    rw [(own_bare h s).1, (own_bare h' s).1]
    exact events (own_bare h s).2 (own_bare h' s).2
  rw [← cleanup_bare h, ← cleanup_bare h']
  constructor
  · intro a
    exact ⟨⟨a.store, a.acts, a.bindingEnds, a.objects, a.walks, a.counts, a.members, a.record, a.ended, a.shared,
      a.hostDone, a.ends⟩, fun s => (untimed h h' s s).mp (a.strands s), fun s => (own s).mp (a.events s),
      a.cleanups⟩
  · rintro ⟨a, same, whole, cleanups⟩
    exact ⟨a.store, a.acts, a.bindingEnds, a.objects, a.walks, fun s => (untimed h h' s s).mpr (same s), a.counts,
      a.members, a.record, a.ended, a.shared, a.hostDone, a.ends, fun s => (own s).mpr (whole s), cleanups⟩

/-! ## What holds no record -/

/-- Code that supplies no window operation reaches only such machines. -/
theorem reached {C : Type} [Code C P] [RecordFree C P] {c : C} {env : Env} {m : Machine P}
    (h : Reaches c env (Machine.start c) m) : m.unrecorded = m := reached_bare h

end Kernel.RecordFreeComparison
