module

public import Whitefoot.Interpreter

/-!
# When two machines hold the same state

Two executions that take the same steps in another order reach machines that
differ in the order of their lists and in how their traces interleave the
strands. `Machine.Alike` relates two such machines: every lookup a step makes
gives the same in both, and each strand's events are alike. The roots a
scope's end names are the one thing an event holds that follows the order of
a list, the store's, so two events are compared with those roots in any
order (`EventsAlike`, and `Event.shape` for one event).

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

/-- Two lists of events are alike: the same events in the same order, the
roots a scope's end names in any order. The order a store lists an
activation's roots in follows the order the roots were written, which two
executions of independent steps in either order do not share; nothing reads
it but the roots a scope's end lists. -/
def EventsAlike (l l' : List Event) : Prop :=
  l.map Event.key = l'.map Event.key ∧
    ∀ (i : Nat) (r : Root), (((l.map Event.scopeRoots)[i]?).getD []).count r =
      (((l'.map Event.scopeRoots)[i]?).getD []).count r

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

/-- Two lists of events are alike when they are equal event by event up to
the order of the roots a scope's end names. -/
theorem eventsAlike_iff {l l' : List Event} :
    EventsAlike l l' ↔ l.map Event.shape = l'.map Event.shape := by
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

/-- The shapes of the events that pass a test which ignores the roots of a
scope's end are the shapes that pass it. -/
theorem shapes_filter (p : Event → Bool) (hp : ∀ e : Event, p e.key = p e) (l : List Event) :
    (l.filter p).map Event.shape = (l.map Event.shape).filter (fun x => p x.1) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro e _
  exact (hp e).symm

/-- Host events of alike lists are the same. -/
theorem host_of_shapes {l l' : List Event} (h : l.map Event.shape = l'.map Event.shape) :
    l.filter Event.host = l'.filter Event.host := by
  have keep : ∀ l : List Event, ((l.filter Event.host).map Event.shape).map Prod.fst = l.filter Event.host := by
    intro l
    rw [List.map_map]
    calc (l.filter Event.host).map (Prod.fst ∘ Event.shape)
        = (l.filter Event.host).map id :=
          List.map_congr_left fun e he => Event.key_of_host (List.mem_filter.mp he).2
      _ = l.filter Event.host := List.map_id _
  rw [← keep l, ← keep l', shapes_filter _ Event.host_key, shapes_filter _ Event.host_key, h]

/-- Two machines hold the same state apart from how their lists are ordered
and how their histories interleave the strands: the same value at each root,
the same activations, binding ends, objects, walks, strands, counts and members, the same
end and counts of ordered effects, and each strand's events alike
(`EventsAlike`). The record of launches (`Machine.launches`) is left out: its
order is the order of the launches, which this relation sets aside. -/
structure Machine.Alike {P : Type} (m n : Machine P) : Prop where
  store : SameStore m.store n.store
  acts : ∀ a, a ∈ m.store.acts ↔ a ∈ n.store.acts
  bindingEnds : ∀ r, r ∈ m.endedBindings ↔ r ∈ n.endedBindings
  memberWindows : m.memberWindows = n.memberWindows
  objects : ∀ o, m.obj? o = n.obj? o
  walks : ∀ o, m.walk? o = n.walk? o
  strands : ∀ s, m.strand? s = n.strand? s
  counts : ∀ o, m.counts o = n.counts o
  members : ∀ x, x ∈ m.members ↔ x ∈ n.members
  record : m.record = n.record
  ended : m.ended = n.ended
  shared : m.shared = n.shared
  hostDone : m.hostDone = n.hostDone
  ends : m.ends = n.ends
  events : ∀ s, EventsAlike (strandEvents m.trace s) (strandEvents n.trace s)

theorem Machine.Alike.refl (m : Machine P) : Machine.Alike m m :=
  ⟨fun _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl, fun _ => EventsAlike.refl _⟩

theorem Machine.Alike.symm {m n : Machine P} (h : Machine.Alike m n) : Machine.Alike n m :=
  ⟨fun r => (h.store r).symm, fun a => (h.acts a).symm, fun r => (h.bindingEnds r).symm, h.memberWindows.symm,
    fun o => (h.objects o).symm, fun o => (h.walks o).symm, fun s => (h.strands s).symm,
    fun o => (h.counts o).symm, fun x => (h.members x).symm, h.record.symm, h.ended.symm,
    h.shared.symm, h.hostDone.symm, h.ends.symm, fun s => (h.events s).symm⟩

theorem Machine.Alike.trans {m n k : Machine P} (h₁ : Machine.Alike m n) (h₂ : Machine.Alike n k) :
    Machine.Alike m k :=
  ⟨fun r => (h₁.store r).trans (h₂.store r), fun a => (h₁.acts a).trans (h₂.acts a),
    fun r => (h₁.bindingEnds r).trans (h₂.bindingEnds r), h₁.memberWindows.trans h₂.memberWindows,
    fun o => (h₁.objects o).trans (h₂.objects o), fun o => (h₁.walks o).trans (h₂.walks o),
    fun s => (h₁.strands s).trans (h₂.strands s), fun o => (h₁.counts o).trans (h₂.counts o),
    fun x => (h₁.members x).trans (h₂.members x), h₁.record.trans h₂.record, h₁.ended.trans h₂.ended,
    h₁.shared.trans h₂.shared, h₁.hostDone.trans h₂.hostDone, h₁.ends.trans h₂.ends,
    fun s => (h₁.events s).trans (h₂.events s)⟩

end Kernel
