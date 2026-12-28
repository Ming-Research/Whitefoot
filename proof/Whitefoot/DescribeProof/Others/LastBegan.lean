import Whitefoot.ConcurrencyProof.StepUses
import Whitefoot.DescribeProof.CallerRecords

/-!
# The object an activation last began a statement on (part L8, #2021)

An activation can begin the atomic statement at a position several times, on
another object each time. `LastBegan` names the object of the last time in a list
of machines. It is one (`LastBegan.one`), and it stays while the activation is not
at that statement's row again (`LastBegan.more`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

namespace Kernel

namespace DescribeProof.Began

variable {C : Type} [Code C SourcePt] {c : C}

/-- The activation executes the first row of the statement at the position next. -/
def AtBegin (n : Machine SourcePt) (a : ActId) (b : SPos) : Prop :=
  ∃ k, Ready n a.1 k ∧ k.act = a ∧ k.point.pos = b ∧ k.point.phase = 0

/-- The activation executes the first row of the atomic statement at the position
next, and the row begins it on the object. -/
def Begins (c : C) (n : Machine SourcePt) (a : ActId) (b : SPos) (o : List ObjId) : Prop :=
  ∃ k x store evs target hd next, Ready n a.1 k ∧ k.act = a ∧ k.point.pos = b ∧ k.point.phase = 0 ∧
    n.strand? a.1 = some x ∧
    execRow x.reach (Code.rowAt c k.point k.act) n.store [] = .ok store evs (.atomicBegin target hd next) ∧ o = hd.held target

/-- The activation last began the statement at the position on the object, in the
machines `ms`, the newest first. -/
def LastBegan (c : C) (ms : List (Machine SourcePt)) (a : ActId) (b : SPos) (o : List ObjId) : Prop :=
  ∃ n rest, (n :: rest) <:+ ms ∧ Begins c n a b o ∧
    ∀ n' rest', (n' :: rest') <:+ ms → rest.length < rest'.length → ¬ AtBegin n' a b

variable {ms : List (Machine SourcePt)} {m : Machine SourcePt} {a : ActId} {b : SPos} {o o' : List ObjId}

theorem Begins.at_ (h : Begins c m a b o) : AtBegin m a b := by
  obtain ⟨k, _, _, _, _, _, _, ready, act, pos, phase, _⟩ := h
  exact ⟨k, ready, act, pos, phase⟩

theorem LastBegan.now (h : Begins c m a b o) : LastBegan c (m :: ms) a b o := by
  refine ⟨m, ms, List.suffix_refl _, h, fun n' rest' sub longer => ?_⟩
  have := sub.length_le
  simp only [List.length_cons] at this
  omega

/-- It stays over later machines none of which is at the statement's row. -/
theorem LastBegan.over {later : List (Machine SourcePt)} (h : LastBegan c ms a b o) (sub : ms <:+ later)
    (away : ∀ n' rest', (n' :: rest') <:+ later → ms.length ≤ rest'.length → ¬ AtBegin n' a b) :
    LastBegan c later a b o := by
  obtain ⟨n, rest, mem, begins, none_⟩ := h
  refine ⟨n, rest, mem.trans sub, begins, fun n' rest' sub' longer => ?_⟩
  by_cases within : (n' :: rest').length ≤ ms.length
  · exact none_ n' rest' (List.suffix_of_suffix_length_le sub' sub within) longer
  · refine away n' rest' sub' ?_
    simp only [List.length_cons] at within
    omega

theorem LastBegan.more (h : LastBegan c ms a b o) (away : ¬ AtBegin m a b) : LastBegan c (m :: ms) a b o := by
  refine h.over (List.suffix_cons _ _) fun n' rest' sub longer => ?_
  rcases List.suffix_cons_iff.1 sub with eq | shorter
  · cases eq
    exact away
  · have := shorter.length_le
    simp only [List.length_cons] at this
    omega

theorem LastBegan.one (h : LastBegan c ms a b o) (h' : LastBegan c ms a b o') : o = o' := by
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
  obtain ⟨k, x, _, _, _, _, _, ready, _, _, _, found, row, rfl⟩ := begins
  obtain ⟨k', x', _, _, _, _, _, ready', _, _, _, found', row', rfl⟩ := begins'
  obtain rfl := ready_frame ready ready'
  obtain rfl := Option.some.inj (found.symm.trans found')
  rw [row] at row'
  cases row'
  rfl

section Stores
/-- The activation executes the first row of the atomic statement at the position
next, and the row begins it with the resulting store. -/
def Stored (c : C) (n : Machine SourcePt) (a : ActId) (b : SPos) (o : Store) : Prop :=
  ∃ k x evs target hd next, Ready n a.1 k ∧ k.act = a ∧ k.point.pos = b ∧ k.point.phase = 0 ∧
    n.strand? a.1 = some x ∧
    execRow x.reach (Code.rowAt c k.point k.act) n.store [] = .ok o evs (.atomicBegin target hd next)

/-- The activation last began the statement at the position with this store, in the
machines `ms`, the newest first. -/
def LastStored (c : C) (ms : List (Machine SourcePt)) (a : ActId) (b : SPos) (o : Store) : Prop :=
  ∃ n rest, (n :: rest) <:+ ms ∧ Stored c n a b o ∧
    ∀ n' rest', (n' :: rest') <:+ ms → rest.length < rest'.length → ¬ AtBegin n' a b

variable {u u' : Store}

theorem Stored.at_ (h : Stored c m a b u) : AtBegin m a b := by
  obtain ⟨k, _, _, _, _, _, ready, act, pos, phase, _⟩ := h
  exact ⟨k, ready, act, pos, phase⟩

theorem LastStored.now (h : Stored c m a b u) : LastStored c (m :: ms) a b u := by
  refine ⟨m, ms, List.suffix_refl _, h, fun n' rest' sub longer => ?_⟩
  have := sub.length_le
  simp only [List.length_cons] at this
  omega

/-- It stays over later machines none of which is at the statement's row. -/
theorem LastStored.over {later : List (Machine SourcePt)} (h : LastStored c ms a b u) (sub : ms <:+ later)
    (away : ∀ n' rest', (n' :: rest') <:+ later → ms.length ≤ rest'.length → ¬ AtBegin n' a b) :
    LastStored c later a b u := by
  obtain ⟨n, rest, mem, begins, none_⟩ := h
  refine ⟨n, rest, mem.trans sub, begins, fun n' rest' sub' longer => ?_⟩
  by_cases within : (n' :: rest').length ≤ ms.length
  · exact none_ n' rest' (List.suffix_of_suffix_length_le sub' sub within) longer
  · refine away n' rest' sub' ?_
    simp only [List.length_cons] at within
    omega

theorem LastStored.more (h : LastStored c ms a b u) (away : ¬ AtBegin m a b) : LastStored c (m :: ms) a b u := by
  refine h.over (List.suffix_cons _ _) fun n' rest' sub longer => ?_
  rcases List.suffix_cons_iff.1 sub with eq | shorter
  · cases eq
    exact away
  · have := shorter.length_le
    simp only [List.length_cons] at this
    omega

theorem LastStored.one (h : LastStored c ms a b u) (h' : LastStored c ms a b u') : u = u' := by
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
  obtain ⟨k, x, _, _, _, _, ready, _, _, _, found, row⟩ := begins
  obtain ⟨k', x', _, _, _, _, ready', _, _, _, found', row'⟩ := begins'
  obtain rfl := ready_frame ready ready'
  obtain rfl := Option.some.inj (found.symm.trans found')
  rw [row] at row'
  cases row'
  rfl

end Stores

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
