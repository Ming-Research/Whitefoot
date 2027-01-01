module

public import Whitefoot.OwnProofs.MemberMachines

/-!
# The references a finished iteration leaves

An iteration's activation ends with the iteration, and its references go with
it. The source's statements declare them in the activation that reached the
loop, which goes on, so a run of the statements still holds them. The machine
of the in-order reading is the one in the statements' names with these
references added to its store (`Kept.add`).

Nothing but the in-order reading knows them: every premise speaks of the
machine in the statements' names, and `Kept.Stands.relation` says how the two
stand to each other. The names in scope hold the same in both, and the second
has the kept references and nothing else besides.
-/

@[expose] public section


namespace Kernel.InOrder

variable {P : Type}

/-- The references finished iterations left, each under the name the source's
statements have for it. -/
structure Kept where
  roots : List (Root × Held) := []

namespace Kept

def names (k : Kept) : List Root := k.roots.map (·.1)

def root? (k : Kept) (r : Root) : Option Held := (k.roots.find? (·.1 == r)).map (·.2)

/-- The store with the kept references. -/
def store (k : Kept) (s : Store) : Store := { s with roots := s.roots ++ k.roots }

/-- The machine with the kept references. Their scopes have ended. -/
def add (k : Kept) (m : Machine P) : Machine P :=
  { m with store := k.store m.store, endedBindings := m.endedBindings ++ k.names }

/-- What is kept after a step: a name that is bound again is no longer kept,
and none outlives its activation. -/
def after (k : Kept) (now : Store) : Kept :=
  ⟨k.roots.filter fun x => (now.root? x.1).isNone && now.rootExists x.1⟩

/-- The references of the activation `base` that a step takes away. -/
def left (base : ActId) (was now : Store) : List (Root × Held) :=
  was.roots.filter fun x =>
    (match x.1 with
      | .binding a _ => a == base
      | _ => false) && x.2.targets.isSome && (now.root? x.1).isNone

/-- What is kept after the last step of an iteration reached from `base`. -/
def finish (k : Kept) (base : ActId) (was now : Store) : Kept :=
  ⟨left base was now ++ (k.after now).roots⟩

/-- When references may be kept beside a store in the statements' names, where
`scope` holds of the names in scope there: the iteration that made each has
finished, so that its name holds nothing; its activation goes on; it is a
reference, for which a release has nothing to do; its name is not in scope; and
no reference in scope points to it. -/
structure Stands (k : Kept) (s : Store) (scope : Root → Prop) : Prop where
  finished : ∀ x ∈ k.roots, s.root? x.1 = none
  exist : ∀ x ∈ k.roots, s.rootExists x.1 = true
  reference : ∀ x ∈ k.roots, x.2.targets.isSome = true
  unscoped : ∀ x ∈ k.roots, ¬ scope x.1
  unpointed : ∀ x ∈ k.roots, ∀ r h, scope r → s.root? r = some h → ∀ q ∈ h.targets.getD [], q.root ≠ x.1

theorem empty_stands (s : Store) (scope : Root → Prop) : Stands {} s scope where
  finished _ h := nomatch h
  exist _ h := nomatch h
  reference _ h := nomatch h
  unscoped _ h := nomatch h
  unpointed _ h := nomatch h

theorem add_empty (m : Machine P) : ({} : Kept).add m = m := by
  simp only [add, store, names, List.map_nil, List.append_nil]

theorem root?_store (k : Kept) (s : Store) (r : Root) : (k.store s).root? r = (s.root? r).or (k.root? r) := by
  change ((s.roots ++ k.roots).find? (·.1 == r)).map (·.2) =
    ((s.roots.find? (·.1 == r)).map (·.2)).or ((k.roots.find? (·.1 == r)).map (·.2))
  rw [List.find?_append]
  cases s.roots.find? (·.1 == r) <;> rfl

theorem mem_of_root? {k : Kept} {r : Root} {h : Held} (found : k.root? r = some h) : (r, h) ∈ k.roots := by
  obtain ⟨x, at_, same⟩ := Option.map_eq_some_iff.mp found
  have name : x.1 = r := by simpa using List.find?_some at_
  have mem := List.mem_of_find?_eq_some at_
  subst name
  subst same
  exact mem

theorem root?_ne_none {s : Store} {r : Root} {h : Held} (mem : (r, h) ∈ s.roots) : s.root? r ≠ none := by
  intro none_
  have missing : s.roots.find? (·.1 == r) = none := Option.map_eq_none_iff.mp none_
  have no := List.find?_eq_none.mp missing _ mem
  simp at no

theorem activationRoots_store (k : Kept) (s : Store) (act : ActId) :
    (k.store s).activationRoots act =
      s.activationRoots act ++ ({ roots := k.roots, acts := s.acts } : Store).activationRoots act := by
  simp only [Store.activationRoots, store, List.filterMap_append]

theorem held_of_activationRoots {s : Store} {act : ActId} {r : Root} (mem : r ∈ s.activationRoots act) :
    ∃ h, (r, h) ∈ s.roots := by
  obtain ⟨⟨q, h⟩, at_, same⟩ := List.mem_filterMap.mp mem
  cases q with
  | binding a n =>
    change (if a == act then some (Root.binding a n) else none) = some r at same
    split at same
    · cases same
      exact ⟨h, at_⟩
    · cases same
  | _ => simp at same

/-- How the machine with the kept references stands to the one in the
statements' names. -/
structure Relation (k : Kept) (m : Machine P) (scope : Root → Prop) : Prop where
  /-- The names in scope hold the same. -/
  scoped : ∀ r, scope r → (k.add m).store.root? r = m.store.root? r
  /-- What either holds, and what the kept references add. -/
  holds : ∀ r h, (k.add m).store.root? r = some h ↔ m.store.root? r = some h ∨ k.root? r = some h
  /-- A kept reference takes no name that holds something. -/
  apart : ∀ r, k.root? r ≠ none → m.store.root? r = none ∧ ¬ scope r
  /-- No reference in scope points to a kept one. -/
  unpointed : ∀ r h, scope r → (k.add m).store.root? r = some h → ∀ q ∈ h.targets.getD [], k.root? q.root = none
  /-- The same activations go on. -/
  acts : (k.add m).store.acts = m.store.acts
  /-- An activation ends the same scopes. -/
  ends : ∀ act, activationEnd (k.add m) act = activationEnd m act

theorem Stands.unnamed {k : Kept} {s : Store} {scope : Root → Prop} (h : k.Stands s scope) {r : Root}
    (value : s.root? r ≠ none) : r ∉ k.names := by
  intro mem
  obtain ⟨x, at_, rfl⟩ := List.mem_map.mp mem
  exact value (h.finished x at_)

theorem Stands.ends {k : Kept} {m : Machine P} {scope : Root → Prop} (h : k.Stands m.store scope) (act : ActId) :
    activationEnd (k.add m) act = activationEnd m act := by
  have same : ((k.add m).store.activationRoots act).filter (fun r => !(k.add m).endedBindings.contains r) =
      (m.store.activationRoots act).filter (fun r => !m.endedBindings.contains r) := by
    change ((k.store m.store).activationRoots act).filter (fun r => !(m.endedBindings ++ k.names).contains r) = _
    rw [activationRoots_store, List.filter_append]
    have none_ : (({ roots := k.roots, acts := m.store.acts } : Store).activationRoots act).filter
        (fun r => !(m.endedBindings ++ k.names).contains r) = [] := by
      refine List.filter_eq_nil_iff.mpr fun r mem => ?_
      obtain ⟨v, at_⟩ := held_of_activationRoots mem
      have named : r ∈ k.names := List.mem_map.mpr ⟨_, at_, rfl⟩
      simp [named]
    rw [none_, List.append_nil]
    refine List.filter_congr fun r mem => ?_
    obtain ⟨v, at_⟩ := held_of_activationRoots mem
    have out := h.unnamed (root?_ne_none at_)
    simp [out]
  unfold activationEnd
  rw [same]

/-- The names in scope agree, and only the kept references are added. -/
theorem Stands.relation {k : Kept} {m : Machine P} {scope : Root → Prop} (h : k.Stands m.store scope) :
    k.Relation m scope := by
  have apart : ∀ r, k.root? r ≠ none → m.store.root? r = none ∧ ¬ scope r := by
    intro r some_
    obtain ⟨v, found⟩ := Option.ne_none_iff_exists'.mp some_
    have mem := mem_of_root? found
    exact ⟨h.finished _ mem, h.unscoped _ mem⟩
  have scoped : ∀ r, scope r → (k.add m).store.root? r = m.store.root? r := by
    intro r in_
    have none_ : k.root? r = none := Classical.byContradiction fun some_ => (apart r some_).2 in_
    change (k.store m.store).root? r = _
    rw [root?_store, none_, Option.or_none]
  refine ⟨scoped, ?_, apart, ?_, rfl, h.ends⟩
  · intro r v
    change (k.store m.store).root? r = some v ↔ _
    rw [root?_store]
    cases value : m.store.root? r with
    | none => simp
    | some w =>
      have none_ : k.root? r = none :=
        Classical.byContradiction fun some_ => nomatch value.symm.trans (apart r some_).1
      simp [none_]
  · intro r v in_ value q at_
    rw [scoped r in_] at value
    refine Classical.byContradiction fun some_ => ?_
    obtain ⟨w, found⟩ := Option.ne_none_iff_exists'.mp some_
    exact h.unpointed _ (mem_of_root? found) r v in_ value q at_ rfl

/-- What a step has to do with the names for the kept references to stand after
it: a name comes into scope with a value, and a reference in scope points to
what holds a value or to what one in scope pointed to before. -/
structure Turn (s t : Store) (scope next : Root → Prop) : Prop where
  entered : ∀ r, next r → scope r ∨ t.root? r ≠ none
  pointed : ∀ r h, next r → t.root? r = some h → ∀ q ∈ h.targets.getD [],
    t.root? q.root ≠ none ∨
      ∃ r' h', scope r' ∧ s.root? r' = some h' ∧ ∃ q' ∈ h'.targets.getD [], q'.root = q.root

theorem mem_after {k : Kept} {t : Store} {x : Root × Held} :
    x ∈ (k.after t).roots ↔ x ∈ k.roots ∧ t.root? x.1 = none ∧ t.rootExists x.1 = true := by
  simp [after, List.mem_filter]

/-- The conditions go from step to step. -/
theorem Stands.after {k : Kept} {s t : Store} {scope next : Root → Prop} (h : k.Stands s scope)
    (turn : Turn s t scope next) : (k.after t).Stands t next where
  finished x mem := (mem_after.mp mem).2.1
  exist x mem := (mem_after.mp mem).2.2
  reference x mem := h.reference x (mem_after.mp mem).1
  unscoped x mem in_ := by
    obtain ⟨old, none_, _⟩ := mem_after.mp mem
    rcases turn.entered _ in_ with was | value
    · exact h.unscoped x old was
    · exact value none_
  unpointed x mem r v in_ value q at_ same := by
    obtain ⟨old, none_, _⟩ := mem_after.mp mem
    rcases turn.pointed r v in_ value q at_ with holds | ⟨r', v', was, value', q', at', same'⟩
    · exact holds (same ▸ none_)
    · exact h.unpointed x old r' v' was value' q' at' (same'.trans same)

/-- The last step of an iteration adds its references: none may be in scope
after it, and none may be pointed to from there. -/
theorem Stands.finish {k : Kept} {s t : Store} {scope next : Root → Prop} {base : ActId}
    (h : k.Stands s scope) (turn : Turn s t scope next) (on : t.acts.contains base = true)
    (out : ∀ x ∈ left base s t, ¬ next x.1)
    (free : ∀ x ∈ left base s t, ∀ r v, next r → t.root? r = some v → ∀ q ∈ v.targets.getD [], q.root ≠ x.1) :
    (k.finish base s t).Stands t next := by
  have old := h.after turn
  have parts : ∀ x ∈ left base s t,
      t.root? x.1 = none ∧ t.rootExists x.1 = true ∧ x.2.targets.isSome = true := by
    rintro ⟨r, v⟩ mem
    obtain ⟨_, conds⟩ := List.mem_filter.mp mem
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at conds
    obtain ⟨⟨of_, held⟩, none_⟩ := conds
    refine ⟨none_, ?_, held⟩
    cases r with
    | binding a n =>
      have same : a = base := by simpa using of_
      subst same
      exact on
    | _ => rfl
  constructor
  · intro x mem
    rcases List.mem_append.mp mem with new | was
    · exact (parts x new).1
    · exact old.finished x was
  · intro x mem
    rcases List.mem_append.mp mem with new | was
    · exact (parts x new).2.1
    · exact old.exist x was
  · intro x mem
    rcases List.mem_append.mp mem with new | was
    · exact (parts x new).2.2
    · exact old.reference x was
  · intro x mem
    rcases List.mem_append.mp mem with new | was
    · exact out x new
    · exact old.unscoped x was
  · intro x mem
    rcases List.mem_append.mp mem with new | was
    · exact free x new
    · exact old.unpointed x was

end Kept

end Kernel.InOrder
