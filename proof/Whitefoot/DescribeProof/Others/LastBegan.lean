module

public import Whitefoot.ConcurrencyProof.StepUses
public import Whitefoot.DescribeProof.CallerRecords

/-!
# The last atomic begin of an activation (#2021, #2011)

The same position can run more than once. `LastBeganWith` identifies the
resulting store and the objects held together, so a binding lookup and
membership refer to the same execution of the row. `LastBegan` hides the
store for proofs concerned only with the holding list.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

@[expose] public section


namespace Kernel

namespace DescribeProof.Began

variable {C : Type} [Code C SourcePt] {c : C}

/-- The activation executes the first row of the statement at the position next. -/
def AtBegin (n : Machine SourcePt) (a : ActId) (b : SPos) : Prop :=
  ∃ k, Ready n a.1 k ∧ k.act = a ∧ k.point.pos = b ∧ k.point.phase = 0

/-- The activation executes the first row of the atomic statement at the position
next, recording its store and distinct objects. -/
def BeginsWith (c : C) (n : Machine SourcePt) (a : ActId) (b : SPos) (o : List ObjId) (store : Store) : Prop :=
  ∃ k x evs target hd next, Ready n a.1 k ∧ k.act = a ∧ k.point.pos = b ∧ k.point.phase = 0 ∧
    n.strand? a.1 = some x ∧
    execRow x.reach (Code.rowAt c k.point k.act) n.store [] = .ok store evs (.atomicBegin target hd next) ∧ o = hd.held target

/-- The activation last began the statement at the position with these results in the
machines `ms`, the newest first. -/
def LastBeganWith (c : C) (ms : List (Machine SourcePt)) (a : ActId) (b : SPos) (o : List ObjId) (store : Store) : Prop :=
  ∃ n rest, (n :: rest) <:+ ms ∧ BeginsWith c n a b o store ∧
    ∀ n' rest', (n' :: rest') <:+ ms → rest.length < rest'.length → ¬ AtBegin n' a b

variable {ms : List (Machine SourcePt)} {m : Machine SourcePt} {a : ActId} {b : SPos} {o o' : List ObjId}
  {u u' : Store}

theorem BeginsWith.at_ (h : BeginsWith c m a b o u) : AtBegin m a b := by
  obtain ⟨k, _, _, _, _, _, ready, act, pos, phase, _⟩ := h
  exact ⟨k, ready, act, pos, phase⟩

theorem LastBeganWith.now (h : BeginsWith c m a b o u) : LastBeganWith c (m :: ms) a b o u := by
  refine ⟨m, ms, List.suffix_refl _, h, fun n' rest' sub longer => ?_⟩
  have := sub.length_le
  simp only [List.length_cons] at this
  omega

/-- It stays over later machines none of which is at the statement's row. -/
theorem LastBeganWith.over {later : List (Machine SourcePt)} (h : LastBeganWith c ms a b o u) (sub : ms <:+ later)
    (away : ∀ n' rest', (n' :: rest') <:+ later → ms.length ≤ rest'.length → ¬ AtBegin n' a b) :
    LastBeganWith c later a b o u := by
  obtain ⟨n, rest, mem, begins, none_⟩ := h
  refine ⟨n, rest, mem.trans sub, begins, fun n' rest' sub' longer => ?_⟩
  by_cases within : (n' :: rest').length ≤ ms.length
  · exact none_ n' rest' (List.suffix_of_suffix_length_le sub' sub within) longer
  · refine away n' rest' sub' ?_
    simp only [List.length_cons] at within
    omega

theorem LastBeganWith.more (h : LastBeganWith c ms a b o u) (away : ¬ AtBegin m a b) : LastBeganWith c (m :: ms) a b o u := by
  refine h.over (List.suffix_cons _ _) fun n' rest' sub longer => ?_
  rcases List.suffix_cons_iff.1 sub with eq | shorter
  · cases eq
    exact away
  · have := shorter.length_le
    simp only [List.length_cons] at this
    omega

theorem LastBeganWith.one (h : LastBeganWith c ms a b o u) (h' : LastBeganWith c ms a b o' u') : u = u' ∧ o = o' := by
  obtain ⟨n, rest, mem, begins, none_⟩ := h
  obtain ⟨n', rest', mem', begins', none_'⟩ := h'
  have same : rest.length = rest'.length := by
    rcases Nat.lt_trichotomy rest.length rest'.length with lt | eq | gt
    · exact absurd begins'.at_ (none_ n' rest' mem' lt)
    · exact eq
    · exact absurd begins.at_ (none_' n rest mem gt)
  have eq : n :: rest = n' :: rest' :=
    (List.suffix_of_suffix_length_le mem mem' (by simp [same])).eq_of_length (by simp [same])
  cases eq
  obtain ⟨k, x, _, _, _, _, ready, _, _, _, found, row, rfl⟩ := begins
  obtain ⟨k', x', _, _, _, _, ready', _, _, _, found', row', rfl⟩ := begins'
  obtain rfl := ready_frame ready ready'
  obtain rfl := Option.some.inj (found.symm.trans found')
  rw [row] at row'
  cases row'
  exact ⟨rfl, rfl⟩

/-- The held-list views of the row and its latest occurrence. -/
def Begins (c : C) (m : Machine SourcePt) (a : ActId) (b : SPos) (o : List ObjId) : Prop :=
  ∃ store, BeginsWith c m a b o store

def LastBegan (c : C) (ms : List (Machine SourcePt)) (a : ActId) (b : SPos) (o : List ObjId) : Prop :=
  ∃ store, LastBeganWith c ms a b o store

theorem Begins.at_ (h : Begins c m a b o) : AtBegin m a b := by
  obtain ⟨_, row⟩ := h
  exact row.at_

theorem LastBegan.now (h : Begins c m a b o) : LastBegan c (m :: ms) a b o := by
  obtain ⟨store, row⟩ := h
  exact ⟨store, LastBeganWith.now row⟩

theorem LastBegan.over {later : List (Machine SourcePt)} (h : LastBegan c ms a b o) (sub : ms <:+ later)
    (away : ∀ n' rest', (n' :: rest') <:+ later → ms.length ≤ rest'.length → ¬ AtBegin n' a b) :
    LastBegan c later a b o := by
  obtain ⟨store, last⟩ := h
  exact ⟨store, last.over sub away⟩

theorem LastBegan.more (h : LastBegan c ms a b o) (away : ¬ AtBegin m a b) : LastBegan c (m :: ms) a b o := by
  obtain ⟨store, last⟩ := h
  exact ⟨store, last.more away⟩

theorem LastBegan.one (h : LastBegan c ms a b o) (h' : LastBegan c ms a b o') : o = o' := by
  obtain ⟨_, last⟩ := h
  obtain ⟨_, other⟩ := h'
  exact (last.one other).2

/-- A binding can name any member of the last begin's held list. -/
def Named (c : C) (ms : List (Machine SourcePt)) (a : ActId) (b : SPos) (i : ObjId) : Prop :=
  ∃ os, LastBegan c ms a b os ∧ i ∈ os

theorem Named.more {i : ObjId} (h : Named c ms a b i) (away : ¬ AtBegin m a b) :
    Named c (m :: ms) a b i := by
  obtain ⟨os, began, mem⟩ := h
  exact ⟨os, began.more away, mem⟩

theorem Named.over {i : ObjId} {later : List (Machine SourcePt)} (h : Named c ms a b i) (sub : ms <:+ later)
    (away : ∀ n' rest', (n' :: rest') <:+ later → ms.length ≤ rest'.length → ¬ AtBegin n' a b) :
    Named c later a b i := by
  obtain ⟨os, began, mem⟩ := h
  exact ⟨os, began.over sub away, mem⟩

theorem LastBegan.contains {i : ObjId} (h : LastBegan c ms a b o) (named : Named c ms a b i) : i ∈ o := by
  obtain ⟨os, began, mem⟩ := named
  rw [h.one began]
  exact mem

end DescribeProof.Began

end Kernel
