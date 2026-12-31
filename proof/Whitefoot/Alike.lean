module

public import Whitefoot.Interpreter

/-!
# When two machines hold the same state

Two executions that take the same steps in another order reach machines that
differ in the order of their lists and in how their traces interleave the
strands. `Machine.Alike` relates two such machines: every lookup a step makes
gives the same in both, and each strand's events are alike. Two things are
set aside. The roots a scope's end names are the one thing an event holds that
follows the order of a list, the store's, so two events are compared with
those roots in any order (`Event.shape`). And the window records, which the
interpreter keeps beside the steps to say what a return tells its callers'
references, are left out (`unrecorded`): what they read may be written between
two independent steps. Machines that hold no such record are compared as if
the records did not exist (`eventsAlike_of_plain`, `Strand.unrecorded`).

Part L1's determinism argument (`Machine.Same`, in `Determinism.lean`) and
part L12's exchange of steps both compare machines by this one relation.
-/

@[expose] public section


namespace Kernel

variable {P : Type}

/-- Two stores hold the same value at every root. -/
def SameStore (s s' : Store) : Prop :=
  ∀ r, s.root? r = s'.root? r

/-- The events of one strand's own steps, in order: every event with its
identity but those a step of the host made for it, the production of a
call's outcome and the writes the production makes through the call's
arguments, which are the host's [HOST-2, HOST-3] (`Event.source`). -/
def strandEvents (t : Array Event) (s : StrandId) : List Event :=
  t.toList.filter (·.source == .strand s)

/-- An event with the roots a scope's end names left out. -/
def Event.key (e : Event) : Event :=
  match e.kind with
  | .scopeEnd _ => { e with kind := .scopeEnd [] }
  | _ => e

/-- The roots a scope's end names; none for another event. -/
def Event.scopeRoots (e : Event) : List Root :=
  match e.kind with
  | .scopeEnd rs => rs
  | _ => []

/-- Whether an event is a window record alone (`EvKind.window`), which makes
no access and no order. -/
def EvKind.records : EvKind → Bool
  | .window _ => true
  | _ => false

/-- An event's kind without the holders a window's slot consumption defers
the loss of the slot for (`Access.deferred`), which a row's record gives. -/
def EvKind.clear : EvKind → EvKind
  | .access a => .access { a with deferred := [] }
  | k => k

/-- Whether an event's kind holds nothing a window record gives. -/
def EvKind.plain : EvKind → Bool
  | .window _ => false
  | .access a => a.deferred.isEmpty
  | _ => true

def Event.clear (e : Event) : Event := { e with kind := e.kind.clear }

/-- A list of events with the window records left out. A window's record reads
the descriptor after a row, and one execution may write that descriptor
between two rows that another takes the other way round, so executions of
independent steps in either order need not make equal records
(`Fixtures/WindowOrder.lean`). No step reads one back but to make another. -/
def unrecorded (l : List Event) : List Event :=
  (l.filter fun e => !e.kind.records).map Event.clear

/-- A strand's record without the window changes it carries to a return. -/
def Strand.unrecorded (st : Strand P) : Strand P := { st with windows := [] }

/-- The machine with every window record left out: those of its events, of its
strands and of the changes members made. -/
def Machine.unrecorded (m : Machine P) : Machine P :=
  { m with
    trace := (Kernel.unrecorded m.trace.toList).toArray
    strands := m.strands.map Strand.unrecorded
    memberWindows := [] }

theorem EvKind.records_clear (k : EvKind) : k.clear.records = k.records := by cases k <;> rfl

theorem EvKind.clear_clear (k : EvKind) : k.clear.clear = k.clear := by cases k <;> rfl

theorem EvKind.clear_of_plain {k : EvKind} (h : k.plain = true) : k.clear = k := by
  cases k with
  | access a =>
    obtain ⟨_, _, _, _, d⟩ := a
    cases d with
    | nil => rfl
    | cons => cases h
  | _ => rfl

theorem EvKind.records_of_plain {k : EvKind} (h : k.plain = true) : k.records = false := by
  cases k <;> first | rfl | cases h

theorem unrecorded_nil : unrecorded [] = [] := rfl

theorem unrecorded_window {e : Event} (h : e.kind.records = true) (l : List Event) :
    unrecorded (e :: l) = unrecorded l := by
  simp [unrecorded, h]

theorem unrecorded_cons {e : Event} (h : e.kind.records = false) (l : List Event) :
    unrecorded (e :: l) = e.clear :: unrecorded l := by
  simp [unrecorded, h]

theorem unrecorded_append (l l' : List Event) : unrecorded (l ++ l') = unrecorded l ++ unrecorded l' := by
  unfold unrecorded
  rw [List.filter_append, List.map_append]

theorem unrecorded_filter (p : Event → Bool) (hp : ∀ e : Event, p e.clear = p e) (l : List Event) :
    unrecorded (l.filter p) = (unrecorded l).filter p := by
  unfold unrecorded
  rw [List.filter_map, List.filter_filter, List.filter_filter]
  refine congrArg (List.map Event.clear) (List.filter_congr fun e _ => ?_)
  show (!e.kind.records && p e) = (p e.clear && !e.kind.records)
  rw [hp, Bool.and_comm]

theorem unrecorded_unrecorded (l : List Event) : unrecorded (unrecorded l) = unrecorded l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases hr : e.kind.records with
    | true => rw [unrecorded_window hr, ih]
    | false =>
      have clear : e.clear.clear = e.clear := by
        obtain ⟨s, k, o, b⟩ := e
        exact congrArg (fun k => Event.mk s k o b) k.clear_clear
      rw [unrecorded_cons hr, unrecorded_cons (e.kind.records_clear.trans hr), ih, clear]

theorem clear_mem {l : List Event} {e : Event} (he : e ∈ l) (h : e.kind.records = false) : e.clear ∈ unrecorded l :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨he, by rw [h]; rfl⟩)

theorem mem_unrecorded {l : List Event} {x : Event} (h : x ∈ unrecorded l) : ∃ e ∈ l, e.clear = x := by
  obtain ⟨e, he, eq⟩ := List.mem_map.mp h
  exact ⟨e, (List.mem_filter.mp he).1, eq⟩

/-- Events that hold no window record are unchanged. -/
theorem unrecorded_of_plain {l : List Event} (h : ∀ e ∈ l, e.kind.plain = true) : unrecorded l = l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have he := h e List.mem_cons_self
    have clear : e.clear = e := by
      obtain ⟨s, k, o, b⟩ := e
      exact congrArg (fun k => Event.mk s k o b) (EvKind.clear_of_plain he)
    rw [unrecorded_cons (EvKind.records_of_plain he), ih fun x hx => h x (List.mem_cons_of_mem _ hx), clear]

theorem Event.source_clear (e : Event) : e.clear.source = e.source := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> rfl

theorem Event.host_clear (e : Event) : e.clear.host = e.host := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> rfl

theorem Event.ending_clear (e : Event) : e.clear.ending = e.ending := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> rfl

theorem Event.shared_clear (e : Event) : e.clear.shared = e.shared := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> rfl

theorem Machine.unrecorded_strand? (m : Machine P) (s : StrandId) :
    m.unrecorded.strand? s = (m.strand? s).map Strand.unrecorded := by
  unfold Machine.strand? Machine.unrecorded
  rw [List.find?_map] <;> rfl

theorem Machine.unrecorded_originOf (m : Machine P) (s : StrandId) :
    m.unrecorded.originOf s = m.originOf s := by
  unfold Machine.originOf
  rw [m.unrecorded_strand?]
  cases m.strand? s <;> rfl

theorem Machine.unrecorded_unrecorded (m : Machine P) : m.unrecorded.unrecorded = m.unrecorded := by
  have same : (Strand.unrecorded (P := P)) ∘ Strand.unrecorded = Strand.unrecorded := rfl
  simp only [Machine.unrecorded, List.map_map, same, List.toList_toArray, Kernel.unrecorded_unrecorded]

/-- What a strand's record is, where it is another's with the window records
left out: that record with some changes carried. -/
theorem Strand.of_unrecorded {x y : Strand P} (h : x.unrecorded = y.unrecorded) :
    x = { y with windows := x.windows } := by
  have same := congrArg (fun z : Strand P => ({ z with windows := x.windows } : Strand P)) h
  exact same

/-- What two machines have for one strand is the same but for the window
changes it carries to a return: neither has it, or both have one record. -/
def SameStrand (x y : Option (Strand P)) : Prop := x.map Strand.unrecorded = y.map Strand.unrecorded

theorem SameStrand.refl (x : Option (Strand P)) : SameStrand x x := rfl

theorem SameStrand.of_eq {x y : Option (Strand P)} (h : x = y) : SameStrand x y := congrArg _ h

theorem SameStrand.symm {x y : Option (Strand P)} (h : SameStrand x y) : SameStrand y x := Eq.symm h

theorem SameStrand.trans {x y z : Option (Strand P)} (h : SameStrand x y) (h' : SameStrand y z) : SameStrand x z :=
  Eq.trans h h'

theorem SameStrand.out {x y : Option (Strand P)} (h : SameStrand x y) :
    (x = none ∧ y = none) ∨
      ∃ (st : Strand P) (ws : List (ActId × List WindowExtent)), x = some { st with windows := ws } ∧ y = some st := by
  cases x with
  | none =>
    cases y with
    | none => exact .inl ⟨rfl, rfl⟩
    | some _ => cases h
  | some a =>
    cases y with
    | none => cases h
    | some b => exact .inr ⟨b, a.windows, congrArg some (Strand.of_unrecorded (Option.some.inj h)), rfl⟩

theorem SameStrand.origin {m n : Machine P} {s : StrandId} (h : SameStrand (n.strand? s) (m.strand? s)) :
    n.originOf s = m.originOf s := by
  unfold Machine.originOf
  rcases h.out with ⟨hn, hm⟩ | ⟨_, _, hn, hm⟩ <;> rw [hn, hm] <;> rfl

/-- What a reading of a strand's record gives, where it leaves its window
changes out. -/
theorem SameStrand.map {α : Type} {x y : Option (Strand P)} (h : SameStrand x y) (f : Strand P → α)
    (keep : ∀ st, f st.unrecorded = f st) : x.map f = y.map f := by
  have through : ∀ z : Option (Strand P), z.map f = (z.map Strand.unrecorded).map f := fun z => by
    rw [Option.map_map]
    exact congrArg (fun g => z.map g) (funext fun st => (keep st).symm)
  rw [through x, through y, h]

/-- Two lists of events are alike: once their window records are left out
(`unrecorded`), the same events in the same order, the roots a scope's end
names in any order. The order a store lists an activation's roots in follows
the order the roots were written, which two executions of independent steps in
either order do not share; nothing reads it but the roots a scope's end
lists. -/
def EventsAlike (l l' : List Event) : Prop :=
  (unrecorded l).map Event.key = (unrecorded l').map Event.key ∧
    ∀ (i : Nat) (r : Root), ((((unrecorded l).map Event.scopeRoots)[i]?).getD []).count r =
      ((((unrecorded l').map Event.scopeRoots)[i]?).getD []).count r

theorem EventsAlike.refl (l : List Event) : EventsAlike l l := ⟨rfl, fun _ _ => rfl⟩

theorem EventsAlike.symm {l l' : List Event} (h : EventsAlike l l') : EventsAlike l' l :=
  ⟨h.1.symm, fun i r => (h.2 i r).symm⟩

theorem EventsAlike.trans {l l' l'' : List Event} (h₁ : EventsAlike l l') (h₂ : EventsAlike l' l'') :
    EventsAlike l l'' :=
  ⟨h₁.1.trans h₂.1, fun i r => (h₁.2 i r).trans (h₂.2 i r)⟩

/-- An event up to the order of the roots a scope's end names: the event
without them, and how often each root is among them. -/
def Event.shape (e : Event) : Event × (Root → Nat) :=
  (e.key, fun r => e.scopeRoots.count r)

/-- The shapes of a list's events, its window records left out. -/
def shapes (l : List Event) : List (Event × (Root → Nat)) := (unrecorded l).map Event.shape

private theorem shape_iff (l l' : List Event) :
    (l.map Event.key = l'.map Event.key ∧
      ∀ (i : Nat) (r : Root), (((l.map Event.scopeRoots)[i]?).getD []).count r =
        (((l'.map Event.scopeRoots)[i]?).getD []).count r) ↔ l.map Event.shape = l'.map Event.shape := by
  constructor
  · intro h
    apply List.ext_getElem?
    intro i
    have hk := congrArg (fun x : List Event => x[i]?) h.1
    have hr := h.2 i
    simp only [List.getElem?_map] at hk hr ⊢
    cases ha : l[i]? with
    | none =>
      cases hb : l'[i]? with
      | none => rfl
      | some b => simp [ha, hb] at hk
    | some a =>
      cases hb : l'[i]? with
      | none => simp [ha, hb] at hk
      | some b =>
        simp only [ha, hb, Option.map_some, Option.some.injEq, Option.getD_some] at hk hr ⊢
        exact Prod.ext hk (funext hr)
  · intro h
    refine ⟨?_, ?_⟩
    · have hk := congrArg (List.map Prod.fst) h
      simp only [List.map_map] at hk
      exact hk
    · intro i r
      have hi := congrArg (fun x : List (Event × (Root → Nat)) => x[i]?) h
      simp only [List.getElem?_map] at hi ⊢
      cases ha : l[i]? with
      | none =>
        cases hb : l'[i]? with
        | none => rfl
        | some b => simp [ha, hb] at hi
      | some a =>
        cases hb : l'[i]? with
        | none => simp [ha, hb] at hi
        | some b =>
          simp only [ha, hb, Option.map_some, Option.some.injEq, Option.getD_some] at hi ⊢
          exact congrFun (congrArg Prod.snd hi) r

/-- Two lists of events are alike when, their window records left out, they
are equal event by event up to the order of the roots a scope's end names. -/
theorem eventsAlike_iff {l l' : List Event} : EventsAlike l l' ↔ shapes l = shapes l' :=
  shape_iff _ _

/-- On events that hold no window record two lists are alike when they are
equal event by event up to the order of the roots a scope's end names. -/
theorem eventsAlike_of_plain {l l' : List Event} (h : ∀ e ∈ l, e.kind.plain = true)
    (h' : ∀ e ∈ l', e.kind.plain = true) : EventsAlike l l' ↔ l.map Event.shape = l'.map Event.shape := by
  rw [eventsAlike_iff, shapes, shapes, unrecorded_of_plain h, unrecorded_of_plain h']

theorem shapes_nil : shapes [] = [] := rfl

theorem shapes_window {e : Event} (h : e.kind.records = true) (l : List Event) : shapes (e :: l) = shapes l :=
  congrArg (List.map Event.shape) (unrecorded_window h l)

theorem shapes_cons {e : Event} (h : e.kind.records = false) (l : List Event) :
    shapes (e :: l) = e.clear.shape :: shapes l :=
  congrArg (List.map Event.shape) (unrecorded_cons h l)

theorem shapes_append (l l' : List Event) : shapes (l ++ l') = shapes l ++ shapes l' := by
  unfold shapes
  rw [unrecorded_append, List.map_append]

/-- What holds of alike lists: of two empty ones; of two with a window record
more in either; and of two with events of one shape more at their heads. -/
private theorem alike_induct {motive : List Event → List Event → Prop} (empty : motive [] [])
    (left : ∀ {e : Event} {l l' : List Event}, e.kind.records = true → motive l l' → motive (e :: l) l')
    (right : ∀ {e' : Event} {l l' : List Event}, e'.kind.records = true → motive l l' → motive l (e' :: l'))
    (both : ∀ {e e' : Event} {l l' : List Event}, e.kind.records = false → e'.kind.records = false →
      e.clear.shape = e'.clear.shape → EventsAlike l l' → motive l l' → motive (e :: l) (e' :: l')) :
    ∀ {l l' : List Event}, EventsAlike l l' → motive l l' := by
  intro l
  induction l with
  | nil =>
    intro l'
    induction l' with
    | nil => exact fun _ => empty
    | cons e' l' ih =>
      intro h
      have h := eventsAlike_iff.mp h
      cases hr : e'.kind.records with
      | true => exact right hr (ih (eventsAlike_iff.mpr (h.trans (shapes_window hr l'))))
      | false =>
        have h : ([] : List (Event × (Root → Nat))) = _ :: _ := h.trans (shapes_cons hr l')
        cases h
  | cons e l ihl =>
    intro l'
    cases hr : e.kind.records with
    | true =>
      intro h
      exact left hr (ihl (eventsAlike_iff.mpr ((shapes_window hr l).symm.trans (eventsAlike_iff.mp h))))
    | false =>
      induction l' with
      | nil =>
        intro h
        have h : _ :: _ = ([] : List (Event × (Root → Nat))) := (shapes_cons hr l).symm.trans (eventsAlike_iff.mp h)
        cases h
      | cons e' l' ihr =>
        intro h
        have h := eventsAlike_iff.mp h
        cases hr' : e'.kind.records with
        | true => exact right hr' (ihr (eventsAlike_iff.mpr (h.trans (shapes_window hr' l'))))
        | false =>
          rw [shapes_cons hr, shapes_cons hr'] at h
          have parts := List.cons.inj h
          have rest := eventsAlike_iff.mpr parts.2
          exact both hr hr' parts.1 rest (ihl rest)

/-- The same as an induction over the proof that two lists are alike. -/
theorem EventsAlike.induct {motive : ∀ l l' : List Event, EventsAlike l l' → Prop}
    (empty : ∀ {h : EventsAlike [] []}, motive [] [] h)
    (left : ∀ {e : Event} {l l' : List Event} {h : EventsAlike l l'} {h' : EventsAlike (e :: l) l'},
      e.kind.records = true → motive l l' h → motive (e :: l) l' h')
    (right : ∀ {e' : Event} {l l' : List Event} {h : EventsAlike l l'} {h' : EventsAlike l (e' :: l')},
      e'.kind.records = true → motive l l' h → motive l (e' :: l') h')
    (both : ∀ {e e' : Event} {l l' : List Event} {h' : EventsAlike (e :: l) (e' :: l')}, e.kind.records = false →
      e'.kind.records = false → e.clear.shape = e'.clear.shape → (h : EventsAlike l l') → motive l l' h →
      motive (e :: l) (e' :: l') h') {l l' : List Event} (h : EventsAlike l l') : motive l l' h :=
  alike_induct (motive := fun l l' => ∀ h : EventsAlike l l', motive l l' h) (fun _ => empty)
    (fun {e l l'} some_ ih h =>
      have rest : EventsAlike l l' := eventsAlike_iff.mpr ((shapes_window some_ l).symm.trans (eventsAlike_iff.mp h))
      left some_ (ih rest))
    (fun {e' l l'} some_ ih h =>
      have rest : EventsAlike l l' := eventsAlike_iff.mpr ((eventsAlike_iff.mp h).trans (shapes_window some_ l'))
      right some_ (ih rest))
    (fun none_ none_' shape rest ih _ => both none_ none_' shape rest (ih rest)) h h

theorem Event.source_key (e : Event) : e.key.source = e.source := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> rfl

theorem Event.host_key (e : Event) : e.key.host = e.host := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> rfl

/-- A host execution event ends no scope. -/
theorem Event.key_of_host {e : Event} (h : e.host = true) : e.key = e := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> first | rfl | cases h

/-- A host execution event holds no window record. -/
theorem Event.plain_of_host {e : Event} (h : e.host = true) : e.kind.plain = true := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> first | rfl | cases h

/-- The shapes of the events that pass a test which ignores window records
and the roots of a scope's end are the shapes that pass it. -/
theorem shapes_filter (p : Event → Bool) (hc : ∀ e : Event, p e.clear = p e) (hp : ∀ e : Event, p e.key = p e)
    (l : List Event) : shapes (l.filter p) = (shapes l).filter (fun x => p x.1) := by
  unfold shapes
  rw [unrecorded_filter p hc, List.filter_map]
  congr 1
  apply List.filter_congr
  intro e _
  exact (hp e).symm

/-- The events of one source, of alike lists. -/
theorem EventsAlike.source {l l' : List Event} (h : EventsAlike l l') (s : StepSource) :
    EventsAlike (l.filter (·.source == s)) (l'.filter (·.source == s)) := by
  have hc : ∀ e : Event, (e.clear.source == s) = (e.source == s) := fun e => by rw [Event.source_clear]
  have hk : ∀ e : Event, (e.key.source == s) = (e.source == s) := fun e => by rw [Event.source_key]
  rw [eventsAlike_iff, shapes_filter (fun e => e.source == s) hc hk, shapes_filter (fun e => e.source == s) hc hk,
    eventsAlike_iff.mp h]

/-- Host events of alike lists are the same. -/
theorem host_of_shapes {l l' : List Event} (h : shapes l = shapes l') :
    l.filter Event.host = l'.filter Event.host := by
  have keep : ∀ l : List Event, (shapes (l.filter Event.host)).map Prod.fst = l.filter Event.host := by
    intro l
    unfold shapes
    rw [unrecorded_of_plain fun e he => Event.plain_of_host (List.mem_filter.mp he).2, List.map_map]
    calc (l.filter Event.host).map (Prod.fst ∘ Event.shape)
        = (l.filter Event.host).map id :=
          List.map_congr_left fun e he => Event.key_of_host (List.mem_filter.mp he).2
      _ = l.filter Event.host := List.map_id _
  rw [← keep l, ← keep l', shapes_filter _ Event.host_clear Event.host_key,
    shapes_filter _ Event.host_clear Event.host_key, h]

/-- Leaving the window records out changes no list of events for
`EventsAlike`. -/
theorem alike_unrecorded (l : List Event) : EventsAlike (unrecorded l) l := by
  rw [eventsAlike_iff, shapes, shapes, unrecorded_unrecorded]

/-- Two machines hold the same state apart from how their lists are ordered
and how their histories interleave the strands: the same value at each root,
the same activations, binding ends, objects, walks, strands, counts and members, the same
end and counts of ordered effects, and each strand's events alike
(`EventsAlike`). The window records are left out, of the strands
(`Strand.unrecorded`), of the members (`Machine.memberWindows`) and of the
events. The record of launches (`Machine.launches`) is left out too: its
order is the order of the launches, which this relation sets aside. -/
structure Machine.Alike {P : Type} (m n : Machine P) : Prop where
  store : SameStore m.store n.store
  acts : ∀ a, a ∈ m.store.acts ↔ a ∈ n.store.acts
  bindingEnds : ∀ r, r ∈ m.endedBindings ↔ r ∈ n.endedBindings
  objects : ∀ o, m.obj? o = n.obj? o
  walks : ∀ o, m.walk? o = n.walk? o
  strands : ∀ s, SameStrand (m.strand? s) (n.strand? s)
  counts : ∀ o, m.counts o = n.counts o
  members : ∀ x, x ∈ m.members ↔ x ∈ n.members
  record : m.record = n.record
  ended : m.ended = n.ended
  shared : m.shared = n.shared
  hostDone : m.hostDone = n.hostDone
  ends : m.ends = n.ends
  events : ∀ s, EventsAlike (strandEvents m.trace s) (strandEvents n.trace s)

theorem Machine.Alike.refl (m : Machine P) : Machine.Alike m m :=
  ⟨fun _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl, fun _ => EventsAlike.refl _⟩

theorem Machine.Alike.symm {m n : Machine P} (h : Machine.Alike m n) : Machine.Alike n m :=
  ⟨fun r => (h.store r).symm, fun a => (h.acts a).symm, fun r => (h.bindingEnds r).symm,
    fun o => (h.objects o).symm, fun o => (h.walks o).symm, fun s => (h.strands s).symm,
    fun o => (h.counts o).symm, fun x => (h.members x).symm, h.record.symm, h.ended.symm,
    h.shared.symm, h.hostDone.symm, h.ends.symm, fun s => (h.events s).symm⟩

theorem Machine.Alike.trans {m n k : Machine P} (h₁ : Machine.Alike m n) (h₂ : Machine.Alike n k) :
    Machine.Alike m k :=
  ⟨fun r => (h₁.store r).trans (h₂.store r), fun a => (h₁.acts a).trans (h₂.acts a),
    fun r => (h₁.bindingEnds r).trans (h₂.bindingEnds r),
    fun o => (h₁.objects o).trans (h₂.objects o), fun o => (h₁.walks o).trans (h₂.walks o),
    fun s => (h₁.strands s).trans (h₂.strands s), fun o => (h₁.counts o).trans (h₂.counts o),
    fun x => (h₁.members x).trans (h₂.members x), h₁.record.trans h₂.record, h₁.ended.trans h₂.ended,
    h₁.shared.trans h₂.shared, h₁.hostDone.trans h₂.hostDone, h₁.ends.trans h₂.ends,
    fun s => (h₁.events s).trans (h₂.events s)⟩

/-- The record a strand has in one of two alike machines is the one it has in
the other but for the window changes it carries. -/
theorem Machine.Alike.strand {m n : Machine P} (h : Machine.Alike m n) {s : StrandId} {st : Strand P}
    (found : m.strand? s = some st) :
    ∃ x, n.strand? s = some x ∧ x.unrecorded = st.unrecorded := by
  have same := h.strands s
  rw [found] at same
  cases there : n.strand? s with
  | none => rw [there] at same; cases same
  | some x =>
    rw [there] at same
    exact ⟨x, rfl, (Option.some.inj same).symm⟩

end Kernel
