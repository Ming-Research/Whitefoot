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

/-- Whether a name is one of the activation `base`. -/
def ofAct (base : ActId) : Root → Bool
  | .binding a _ => a == base
  | _ => false

/-- The references of the activation `base` that a step takes away. -/
def left (base : ActId) (was now : Store) : List (Root × Held) :=
  was.roots.filter fun x => ofAct base x.1 && x.2.targets.isSome && (now.root? x.1).isNone

/-- What is kept after the last step of an iteration reached from `base`, where
`k` is left of what was kept before and the scopes of `ended` had ended before
the step. -/
def finish (k : Kept) (base : ActId) (ended : List Root) (was now : Store) : Kept :=
  ⟨left base was now ++ k.roots, ended.filter (fun r => ofAct base r && (now.root? r).isNone) ++ k.ended⟩

/-- When references may be kept beside a store in the statements' names: the
iteration that made each has finished, so that its name holds nothing; its
activation goes on; its scope has ended; it is a reference, for which a release
has nothing to do; and its name is not that of a member's copy. This is all a
step asks (`KeptSteps.lean`). -/
structure Stands (k : Kept) (s : Store) : Prop where
  distinct : k.names.Nodup
  over : ∀ x ∈ k.roots, x.1 ∈ k.ended
  unheld : ∀ r ∈ k.ended, s.root? r = none
  exist : ∀ r ∈ k.ended, s.rootExists r = true
  reference : ∀ x ∈ k.roots, x.2.targets.isSome = true
  uncopied : ∀ x ∈ k.roots, ∀ act i, x.1 ≠ (copyPlace act i).root

/-- That the program does not reach a kept reference, where `scope` holds of the
names in scope: none of them is its name, and no reference in scope points to
it. -/
structure Unreached (k : Kept) (s : Store) (scope : Root → Prop) : Prop where
  unscoped : ∀ x ∈ k.roots, ¬ scope x.1
  unpointed : ∀ x ∈ k.roots, ∀ r h, scope r → s.root? r = some h → ∀ q ∈ h.targets.getD [], q.root ≠ x.1

theorem Stands.finished {k : Kept} {s : Store} (h : k.Stands s) : ∀ x ∈ k.roots, s.root? x.1 = none :=
  fun x mem => h.unheld x.1 (h.over x mem)

theorem empty_stands (s : Store) : Stands {} s where
  distinct := List.nodup_nil
  over _ h := nomatch h
  unheld _ h := nomatch h
  exist _ h := nomatch h
  reference _ h := nomatch h
  uncopied _ h := nomatch h

theorem empty_unreached (s : Store) (scope : Root → Prop) : Unreached {} s scope :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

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

theorem Stands.unended {k : Kept} {s : Store} (h : k.Stands s) {r : Root}
    (value : s.root? r ≠ none) : r ∉ k.ended := fun mem => value (h.unheld r mem)

theorem Stands.ends {k : Kept} {m : Machine P} (h : k.Stands m.store) (act : ActId) :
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
theorem Stands.add_distinct {k : Kept} {m : Machine P} (h : k.Stands m.store)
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

/-- Kept references contribute no handles. Distinctness on both sides
turns equality of lookups into a permutation, preserving multiplicities. -/
theorem Stands.handles {k : Kept} {m q : Machine P} (h : k.Stands m.store)
    (carries : k.Carries m q) (once : m.Distinct) (once' : q.Distinct) (o : ObjId) :
    (storeHandles q.store).count o = (storeHandles m.store).count o := by
  have empty : (k.roots.flatMap fun x => x.2.handleList) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    rintro ⟨r, v⟩ mem
    have ref := h.reference _ mem
    cases v with
    | owned => cases ref
    | _ => rfl
  have perm := (carries.symm.like once' (h.add_distinct once)).store.roots
  have eq := (perm.flatMap_right (fun x => x.2.handleList)).count_eq o
  change _ = ((m.store.roots ++ k.roots).flatMap fun x => x.2.handleList).count o at eq
  rw [List.flatMap_append, empty, List.append_nil] at eq
  exact eq

#print axioms Stands.handles

/-- At a live boundary the returned list is empty. Window records and
the order of strands do not affect the multiplicity of a handle. -/
theorem Stands.counted {k : Kept} {m q : Machine P} (h : k.Stands m.store)
    (carry : k.Carries m q) (once : m.Distinct) (once' : q.Distinct)
    (live : m.ended = none) (counted : HandlesCountedIn q) : HandlesCountedIn m := by
  have perm : (q.strands.map Strand.untimed).Perm (m.strands.map Strand.untimed) :=
    (carry.symm.like once' (h.add_distinct once)).order
  have joins : q.joinsLater = m.joinsLater := by
    funext s
    have same := StepCongr.any_of_perm perm
      (fun x => x.mode.joins s || x.frames.any fun f => f.children.contains s)
    rw [List.any_map, List.any_map] at same
    exact same
  intro o ob found alive
  have there : q.obj? o = some ob := (carry.objects o).symm.trans found
  have unended : q.ended = none := carry.ended.symm.trans live
  have results := ((perm.filter (fun st => m.joinsLater st.id)).flatMap_right
    (fun st => st.result.toList.flatMap Held.handleList)).count_eq o
  rw [List.filter_map, List.filter_map, List.flatMap_map, List.flatMap_map] at results
  have held := (perm.filter (fun st => st.holding.contains o || st.mode.begun o)).length_eq
  rw [List.filter_map, List.filter_map, List.length_map, List.length_map] at held
  have stores := h.handles carry once once' o
  refine (counted o ob there alive).trans ?_
  unfold handlesHeld
  rw [joins, live, unended]
  simp only [returnedHandles_none, List.count_nil, ite_self]
  unfold storeHandles at stores
  rw [stores]
  congr 1
  · exact congrArg (fun n => (m.store.roots.flatMap fun x => x.2.handleList).count o + n + 0) results
  · exact held

#print axioms Stands.counted

/-- The names in scope agree, and only the kept references are added. -/
theorem Stands.relation {k : Kept} {m q : Machine P} {scope : Root → Prop} (h : k.Stands m.store)
    (apart : k.Unreached m.store scope) (carries : k.Carries m q) (once : m.Distinct) (once' : q.Distinct) :
    k.Relation m q scope := by
  have look : ∀ r, q.store.root? r = (m.store.root? r).or (k.root? r) := fun r =>
    (carries.store r).symm.trans (root?_store k m.store r)
  have away : ∀ r, k.root? r ≠ none → m.store.root? r = none ∧ ¬ scope r := by
    intro r some_
    obtain ⟨v, found⟩ := Option.ne_none_iff_exists'.mp some_
    have mem := mem_of_root? found
    exact ⟨h.finished _ mem, apart.unscoped _ mem⟩
  have agree : ∀ r, scope r → q.store.root? r = m.store.root? r := by
    intro r in_
    have none_ : k.root? r = none := Classical.byContradiction fun some_ => (away r some_).2 in_
    rw [look, none_, Option.or_none]
  refine ⟨agree, ?_, away, ?_, fun act => (carries.acts act).symm, fun act => ?_⟩
  · intro r v
    rw [look]
    cases value : m.store.root? r with
    | none => simp
    | some w =>
      have none_ : k.root? r = none :=
        Classical.byContradiction fun some_ => nomatch value.symm.trans (away r some_).1
      simp [none_]
  · intro r v in_ value p at_
    rw [agree r in_] at value
    refine Classical.byContradiction fun some_ => ?_
    obtain ⟨w, found⟩ := Option.ne_none_iff_exists'.mp some_
    exact apart.unpointed _ (mem_of_root? found) r v in_ value p at_ rfl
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

/-- What is left of the kept after a step stands after it: a part, of names
that hold nothing then and exist. -/
theorem Stands.part {k l : Kept} {s t : Store} (h : k.Stands s) (part : l.roots.Sublist k.roots)
    (over : ∀ x ∈ l.roots, x.1 ∈ l.ended) (unheld : ∀ r ∈ l.ended, t.root? r = none)
    (exist : ∀ r ∈ l.ended, t.rootExists r = true) : l.Stands t where
  distinct := List.Pairwise.sublist (part.map _) h.distinct
  over := over
  unheld := unheld
  exist := exist
  reference x mem := h.reference x (part.subset mem)
  uncopied x mem := h.uncopied x (part.subset mem)

/-- What a step from `s` to `t` does to the names in scope, for what is left,
`l`, to stay out of reach: a name that comes into scope is not left, and a
reference in scope to a name that is left was there before. -/
structure Turn (l : Kept) (s t : Store) (scope next : Root → Prop) : Prop where
  entered : ∀ x ∈ l.roots, next x.1 → scope x.1
  pointed : ∀ x ∈ l.roots, ∀ r h, next r → t.root? r = some h → ∀ q ∈ h.targets.getD [], q.root = x.1 →
    ∃ r' h', scope r' ∧ s.root? r' = some h' ∧ ∃ q' ∈ h'.targets.getD [], q'.root = x.1

theorem Unreached.next {k l : Kept} {s t : Store} {scope next : Root → Prop} (h : k.Unreached s scope)
    (part : l.roots.Sublist k.roots) (turn : Turn l s t scope next) : l.Unreached t next where
  unscoped x mem in_ := h.unscoped x (part.subset mem) (turn.entered x mem in_)
  unpointed x mem r v in_ value q at_ same := by
    obtain ⟨r', v', was, value', q', at', same'⟩ := turn.pointed x mem r v in_ value q at_ same
    exact h.unpointed x (part.subset mem) r' v' was value' q' at' same'

/-- The last step of an iteration adds its references to those left of `k`: the
scope of each has ended, and none has the name of a copy. The names kept before
held nothing before the step. -/
theorem Stands.finish {k : Kept} {s t : Store} {base : ActId} {ended : List Root} (old : k.Stands t)
    (once : (s.roots.map (·.1)).Nodup) (before : ∀ x ∈ k.roots, s.root? x.1 = none)
    (on : t.acts.contains base = true) (over : ∀ x ∈ left base s t, x.1 ∈ ended)
    (uncopied : ∀ x ∈ left base s t, ∀ act i, x.1 ≠ (copyPlace act i).root) : (k.finish base ended s t).Stands t := by
  have there : ∀ r, ofAct base r = true → t.rootExists r = true := by
    intro r of_
    cases r with
    | binding a n =>
      have same : a = base := by simpa [ofAct] using of_
      subst same
      exact on
    | _ => rfl
  have parts : ∀ x ∈ left base s t, ofAct base x.1 = true ∧ t.root? x.1 = none ∧ x.2.targets.isSome = true := by
    rintro ⟨r, v⟩ mem
    obtain ⟨_, conds⟩ := List.mem_filter.mp mem
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at conds
    exact ⟨conds.1.1, conds.2, conds.1.2⟩
  constructor
  · change ((left base s t ++ k.roots).map (·.1)).Nodup
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨List.Pairwise.sublist (List.filter_sublist.map _) once, old.distinct, ?_⟩
    rintro a new b was rfl
    obtain ⟨⟨r, v⟩, at_, rfl⟩ := List.mem_map.mp new
    obtain ⟨y, mem, same⟩ := List.mem_map.mp was
    have none_ := before y mem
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
  · intro r mem
    rcases List.mem_append.mp mem with new | was
    · have conds := (List.mem_filter.mp new).2
      rw [Bool.and_eq_true] at conds
      exact there r conds.1
    · exact old.exist r was
  · intro x mem
    rcases List.mem_append.mp mem with new | was
    · exact (parts x new).2.2
    · exact old.reference x was
  · intro x mem
    rcases List.mem_append.mp mem with new | was
    · exact uncopied x new
    · exact old.uncopied x was

/-- After that step none of the iteration's references may be in scope, nor be
pointed to from there. -/
theorem Unreached.finish {k : Kept} {s t : Store} {scope : Root → Prop} {base : ActId} {ended : List Root}
    (old : k.Unreached t scope) (out : ∀ x ∈ left base s t, ¬ scope x.1)
    (free : ∀ x ∈ left base s t, ∀ r v, scope r → t.root? r = some v → ∀ q ∈ v.targets.getD [], q.root ≠ x.1) :
    (k.finish base ended s t).Unreached t scope where
  unscoped x mem := (List.mem_append.mp mem).elim (out x) (old.unscoped x)
  unpointed x mem := (List.mem_append.mp mem).elim (free x) (old.unpointed x)

end Kept

end Kernel.InOrder
