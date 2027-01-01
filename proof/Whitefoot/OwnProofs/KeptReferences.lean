module

public import Whitefoot.ConcurrencyProof.AlikeProof
public import Whitefoot.OwnProofs.MemberMachines

/-!
# The references a finished iteration leaves

An iteration's activation ends with the iteration, and its references go with
it. The source's statements declare them in the activation that reached the
loop, which goes on, so a run of the statements still holds them. The machine
of the in-order reading goes by its own steps and has its own lists. It holds
what the machine in the statements' names holds and these references
(`Kept.add`), and lists them in another order (`Kept.Carries`): a step binds at
the front of the store's list, so a reference stays before the bindings older
than it.

A binding whose scope ended stays among the ended names as well, until it is
bound again or its activation ends, whether it still holds a value or not.
`Machine.asStatements` leaves the ended names as the machine has them, and
`endsNamed` reads them in the statements' names.

Nothing but the in-order reading knows them: every premise speaks of the
machine in the statements' names, and `Kept.Stands.relation` says how the two
stand to each other. The names in scope hold the same in both, and the second
has the kept references and nothing else besides.
-/

@[expose] public section


namespace Kernel.InOrder

open FrameReads (KindsAlike)

variable {P : Type}

/-- A machine with its ended bindings in other names. -/
def endsNamed (names : Root → Root) (m : Machine P) : Machine P :=
  { m with endedBindings := m.endedBindings.map names }

/-- What finished iterations left: the references, each under the name the
source's statements have for it, and the names of all bindings of theirs whose
scope ended. -/
structure Kept where
  roots : List (Root × Held) := []
  ended : List Root := []

namespace Kept

def names (k : Kept) : List Root := k.roots.map (·.1)

def root? (k : Kept) (r : Root) : Option Held := (k.roots.find? (·.1 == r)).map (·.2)

/-- The store with the kept references. -/
def store (k : Kept) (s : Store) : Store := { s with roots := s.roots ++ k.roots }

/-- The machine with what is kept. -/
def add (k : Kept) (m : Machine P) : Machine P :=
  { m with store := k.store m.store, endedBindings := m.endedBindings ++ k.ended }

/-- Machine `q` holds what `m` holds and what is kept, its lists in any order. -/
def Carries (k : Kept) (m q : Machine P) : Prop := Machine.Alike (k.add m) q

/-- A name stays among the kept: it is not bound again and its activation goes
on. -/
def stays (now : Store) (r : Root) : Bool := (now.root? r).isNone && now.rootExists r

/-- What is kept after a step. -/
def after (k : Kept) (now : Store) : Kept := ⟨k.roots.filter fun x => stays now x.1, k.ended.filter (stays now)⟩

/-- Whether a name is one of the activation `base`. -/
def ofAct (base : ActId) : Root → Bool
  | .binding a _ => a == base
  | _ => false

/-- The references of the activation `base` that a step takes away. -/
def left (base : ActId) (was now : Store) : List (Root × Held) :=
  was.roots.filter fun x => ofAct base x.1 && x.2.targets.isSome && (now.root? x.1).isNone

/-- What is kept after the last step of an iteration reached from `base`, where
the scopes of `ended` had ended before it. -/
def finish (k : Kept) (base : ActId) (ended : List Root) (was now : Store) : Kept :=
  ⟨left base was now ++ (k.after now).roots,
    ended.filter (fun r => ofAct base r && (now.root? r).isNone) ++ (k.after now).ended⟩

/-- When references may be kept beside a store in the statements' names, where
`scope` holds of the names in scope there: the iteration that made each has
finished, so that its name holds nothing; its activation goes on; its scope has
ended; it is a reference, for which a release has nothing to do; its name is not
in scope; and no reference in scope points to it. -/
structure Stands (k : Kept) (s : Store) (scope : Root → Prop) : Prop where
  distinct : k.names.Nodup
  over : ∀ x ∈ k.roots, x.1 ∈ k.ended
  unheld : ∀ r ∈ k.ended, s.root? r = none
  finished : ∀ x ∈ k.roots, s.root? x.1 = none
  exist : ∀ x ∈ k.roots, s.rootExists x.1 = true
  reference : ∀ x ∈ k.roots, x.2.targets.isSome = true
  unscoped : ∀ x ∈ k.roots, ¬ scope x.1
  unpointed : ∀ x ∈ k.roots, ∀ r h, scope r → s.root? r = some h → ∀ q ∈ h.targets.getD [], q.root ≠ x.1

theorem empty_stands (s : Store) (scope : Root → Prop) : Stands {} s scope where
  distinct := List.nodup_nil
  over _ h := nomatch h
  unheld _ h := nomatch h
  finished _ h := nomatch h
  exist _ h := nomatch h
  reference _ h := nomatch h
  unscoped _ h := nomatch h
  unpointed _ h := nomatch h

theorem add_empty (m : Machine P) : ({} : Kept).add m = m := by
  simp only [add, store, List.append_nil]

theorem carries_empty (m : Machine P) : ({} : Kept).Carries m m := by
  unfold Carries
  rw [add_empty]
  exact .refl m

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

/-- How a machine `q` with the kept references stands to the one in the
statements' names, `m`. -/
structure Relation (k : Kept) (m q : Machine P) (scope : Root → Prop) : Prop where
  /-- The names in scope hold the same. -/
  agree : ∀ r, scope r → q.store.root? r = m.store.root? r
  /-- What either holds, and what the kept references add. -/
  holds : ∀ r h, q.store.root? r = some h ↔ m.store.root? r = some h ∨ k.root? r = some h
  /-- A kept reference takes no name that holds something. -/
  apart : ∀ r, k.root? r ≠ none → m.store.root? r = none ∧ ¬ scope r
  /-- No reference in scope points to a kept one. -/
  unpointed : ∀ r h, scope r → q.store.root? r = some h → ∀ p ∈ h.targets.getD [], k.root? p.root = none
  /-- The same activations go on. -/
  acts : ∀ act, act ∈ q.store.acts ↔ act ∈ m.store.acts
  /-- An activation ends the same scopes. -/
  ends : ∀ act, KindsAlike (activationEnd q act) (activationEnd m act)

theorem Stands.unended {k : Kept} {s : Store} {scope : Root → Prop} (h : k.Stands s scope) {r : Root}
    (value : s.root? r ≠ none) : r ∉ k.ended := fun mem => value (h.unheld r mem)

theorem Stands.ends {k : Kept} {m : Machine P} {scope : Root → Prop} (h : k.Stands m.store scope) (act : ActId) :
    activationEnd (k.add m) act = activationEnd m act := by
  have same : ((k.add m).store.activationRoots act).filter (fun r => !(k.add m).endedBindings.contains r) =
      (m.store.activationRoots act).filter (fun r => !m.endedBindings.contains r) := by
    change ((k.store m.store).activationRoots act).filter (fun r => !(m.endedBindings ++ k.ended).contains r) = _
    rw [activationRoots_store, List.filter_append]
    have none_ : (({ roots := k.roots, acts := m.store.acts } : Store).activationRoots act).filter
        (fun r => !(m.endedBindings ++ k.ended).contains r) = [] := by
      refine List.filter_eq_nil_iff.mpr fun r mem => ?_
      obtain ⟨v, at_⟩ := held_of_activationRoots mem
      have named : r ∈ k.ended := h.over _ at_
      simp [named]
    rw [none_, List.append_nil]
    refine List.filter_congr fun r mem => ?_
    obtain ⟨v, at_⟩ := held_of_activationRoots mem
    have out := h.unended (root?_ne_none at_)
    simp [out]
  unfold activationEnd
  rw [same]

/-- No list of the machine with what is kept has a name twice. -/
theorem Stands.add_distinct {k : Kept} {m : Machine P} {scope : Root → Prop} (h : k.Stands m.store scope)
    (once : m.Distinct) : (k.add m).Distinct where
  roots := by
    change ((m.store.roots ++ k.roots).map (·.1)).Nodup
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨once.roots, h.distinct, ?_⟩
    rintro a old b new rfl
    obtain ⟨⟨r, v⟩, at_, rfl⟩ := List.mem_map.mp old
    obtain ⟨y, mem, same⟩ := List.mem_map.mp new
    have none_ := h.finished y mem
    rw [same] at none_
    exact root?_ne_none at_ none_
  acts := once.acts
  objects := once.objects
  strands := once.strands

/-- The names in scope agree, and only the kept references are added. -/
theorem Stands.relation {k : Kept} {m q : Machine P} {scope : Root → Prop} (h : k.Stands m.store scope)
    (carries : k.Carries m q) (once : m.Distinct) (once' : q.Distinct) : k.Relation m q scope := by
  have look : ∀ r, q.store.root? r = (m.store.root? r).or (k.root? r) := fun r =>
    (carries.store r).symm.trans (root?_store k m.store r)
  have apart : ∀ r, k.root? r ≠ none → m.store.root? r = none ∧ ¬ scope r := by
    intro r some_
    obtain ⟨v, found⟩ := Option.ne_none_iff_exists'.mp some_
    have mem := mem_of_root? found
    exact ⟨h.finished _ mem, h.unscoped _ mem⟩
  have agree : ∀ r, scope r → q.store.root? r = m.store.root? r := by
    intro r in_
    have none_ : k.root? r = none := Classical.byContradiction fun some_ => (apart r some_).2 in_
    rw [look, none_, Option.or_none]
  refine ⟨agree, ?_, apart, ?_, fun act => (carries.acts act).symm, fun act => ?_⟩
  · intro r v
    rw [look]
    cases value : m.store.root? r with
    | none => simp
    | some w =>
      have none_ : k.root? r = none :=
        Classical.byContradiction fun some_ => nomatch value.symm.trans (apart r some_).1
      simp [none_]
  · intro r v in_ value p at_
    rw [agree r in_] at value
    refine Classical.byContradiction fun some_ => ?_
    obtain ⟨w, found⟩ := Option.ne_none_iff_exists'.mp some_
    exact h.unpointed _ (mem_of_root? found) r v in_ value p at_ rfl
  · have alike := (carries.symm.like once' (h.add_distinct once)).leaves act
    rw [h.ends act] at alike
    exact alike

/-- The order of the lists changes no step: where one from `m` with what is kept
leads to a machine with what is kept after it, the same step from `q` leads to
one that holds the same, with alike events. -/
theorem Carries.step {C : Type} [Code C P] {c : C} {env : Env} {k l : Kept} {m m' n q : Machine P}
    (carries : k.Carries m q) (once : (k.add m).Distinct) (once' : q.Distinct) {src : StepSource}
    (step : stepAt c env (k.add m) src = some n) (next : Machine.Alike (l.add m') n) :
    ∃ q', stepAt c env q src = some q' ∧ l.Carries m' q' ∧
      EventsAlike (stepEvents (k.add m) n) (stepEvents q q') := by
  obtain ⟨q', taken, alike, events, _⟩ := AlikeProof.stepsOf once once' carries step
  exact ⟨q', taken, next.trans alike, events⟩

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
  simp [after, stays, List.mem_filter]

theorem ended_after {k : Kept} {t : Store} {r : Root} :
    r ∈ (k.after t).ended ↔ r ∈ k.ended ∧ t.root? r = none ∧ t.rootExists r = true := by
  simp [after, stays, List.mem_filter]

/-- The conditions go from step to step. -/
theorem Stands.after {k : Kept} {s t : Store} {scope next : Root → Prop} (h : k.Stands s scope)
    (turn : Turn s t scope next) : (k.after t).Stands t next where
  distinct := List.Pairwise.sublist (List.filter_sublist.map _) h.distinct
  over x mem := by
    obtain ⟨old, none_, there⟩ := mem_after.mp mem
    exact ended_after.mpr ⟨h.over x old, none_, there⟩
  unheld r mem := (ended_after.mp mem).2.1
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

/-- The last step of an iteration adds its references: the scope of each has
ended, none may be in scope after it, and none may be pointed to from there. -/
theorem Stands.finish {k : Kept} {s t : Store} {scope next : Root → Prop} {base : ActId}
    {ended : List Root} (h : k.Stands s scope) (once : (s.roots.map (·.1)).Nodup) (turn : Turn s t scope next)
    (on : t.acts.contains base = true) (over : ∀ x ∈ left base s t, x.1 ∈ ended)
    (out : ∀ x ∈ left base s t, ¬ next x.1)
    (free : ∀ x ∈ left base s t, ∀ r v, next r → t.root? r = some v → ∀ q ∈ v.targets.getD [], q.root ≠ x.1) :
    (k.finish base ended s t).Stands t next := by
  have old := h.after turn
  have parts : ∀ x ∈ left base s t,
      ofAct base x.1 = true ∧ t.root? x.1 = none ∧ t.rootExists x.1 = true ∧ x.2.targets.isSome = true := by
    rintro ⟨r, v⟩ mem
    obtain ⟨_, conds⟩ := List.mem_filter.mp mem
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at conds
    obtain ⟨⟨of_, held⟩, none_⟩ := conds
    refine ⟨of_, none_, ?_, held⟩
    cases r with
    | binding a n =>
      have same : a = base := by simpa [ofAct] using of_
      subst same
      exact on
    | _ => rfl
  constructor
  · change ((left base s t ++ (k.after t).roots).map (·.1)).Nodup
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨List.Pairwise.sublist (List.filter_sublist.map _) once, old.distinct, ?_⟩
    rintro a new b was rfl
    obtain ⟨⟨r, v⟩, at_, rfl⟩ := List.mem_map.mp new
    obtain ⟨y, mem, same⟩ := List.mem_map.mp was
    have none_ := h.finished y (mem_after.mp mem).1
    rw [same] at none_
    exact root?_ne_none (List.mem_filter.mp at_).1 none_
  · intro x mem
    rcases List.mem_append.mp mem with new | was
    · refine List.mem_append_left _ (List.mem_filter.mpr ⟨over x new, ?_⟩)
      obtain ⟨of_, none_, _⟩ := parts x new
      simp [of_, none_]
    · exact List.mem_append_right _ (old.over x was)
  · intro r mem
    rcases List.mem_append.mp mem with new | was
    · have conds := (List.mem_filter.mp new).2
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at conds
      exact conds.2
    · exact old.unheld r was
  · intro x mem
    rcases List.mem_append.mp mem with new | was
    · exact (parts x new).2.1
    · exact old.finished x was
  · intro x mem
    rcases List.mem_append.mp mem with new | was
    · exact (parts x new).2.2.1
    · exact old.exist x was
  · intro x mem
    rcases List.mem_append.mp mem with new | was
    · exact (parts x new).2.2.2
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
