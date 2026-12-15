import Whitefoot.Walk
import Whitefoot.Concurrency

/-!
# Tests of machines a walk evaluates, and what they prove

A walk of every interleaving (`Walk.lean`) evaluates a test at each machine
and at each machine where no strand has a step. The tests here hold of any
code, each with the fact it proves:

- `sameStoreTest`: two stores hold the same value at every root
  (`SameStore`, `sameStore_of_test`);
- `membersCompleteTest`: every member of a taken site has completed
  (`MembersComplete`, `membersComplete_of_test`);
- `endsAlike`: a machine has the store, the end and the external history,
  as an execution that overlaps nothing shows it (`Event.proj`), of a
  reference machine (`endsAlike_sound`), so two machines alike one
  reference are alike each other (`endsAlike_alike`);
- `anyWithin`: some machine within a number of steps passes a test, so some
  execution reaches one (`anyWithin_reaches`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for part L14's cases.
-/

namespace Kernel

variable {C P : Type} [Code C P]

/-- Whether two stores hold the same value at every root (`SameStore`). -/
def sameStoreTest (s t : Store) : Bool :=
  (s.roots.all fun x => decide (t.root? x.1 = some x.2)) &&
    (t.roots.all fun x => decide (s.root? x.1 = some x.2))

/-- What a root of a store holds is an entry of its list of roots. -/
theorem mem_roots_of_root? {s : Store} {r : Root} {v : Held} (h : s.root? r = some v) :
    (r, v) ∈ s.roots := by
  unfold Store.root? at h
  cases hf : s.roots.find? (·.1 == r) with
  | none =>
    rw [hf] at h
    cases h
  | some p =>
    rw [hf] at h
    have e : p.1 = r := by simpa using List.find?_some hf
    have ev : p.2 = v := by simpa using h
    rw [← e, ← ev]
    exact List.mem_of_find?_eq_some hf

theorem sameStore_of_test {s t : Store} (h : sameStoreTest s t = true) : SameStore s t := by
  simp only [sameStoreTest, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hst, hts⟩ := h
  intro r
  cases hs : s.root? r with
  | some v =>
    have ht : t.root? r = some v := hst (r, v) (mem_roots_of_root? hs)
    exact ht.symm
  | none =>
    cases ht : t.root? r with
    | none => rfl
    | some v =>
      have hs' : s.root? r = some v := hts (r, v) (mem_roots_of_root? ht)
      rw [hs] at hs'
      cases hs'

/-- Whether every member of a taken site has completed (`MembersComplete`). -/
def membersCompleteTest (m : Machine P) : Bool :=
  m.members.all fun x => !x.2.taken || (m.strand? x.1).any (·.completed)

theorem membersComplete_of_test {m : Machine P} (h : membersCompleteTest m = true) :
    MembersComplete m := by
  intro y k hmem hk
  have hx := List.all_eq_true.mp h (y, k) hmem
  simp only [hk, Bool.not_true, Bool.false_or] at hx
  cases hs : m.strand? y with
  | none =>
    rw [hs] at hx
    simp at hx
  | some st =>
    rw [hs] at hx
    exact ⟨st, rfl, by simpa using hx⟩

/-- Whether a machine has the store, the end and the external history, as an
execution that overlaps nothing shows it, of the reference machine `ref`;
false where there is none. -/
def endsAlike (ref : Option (Machine P)) (m : Machine P) : Bool :=
  match ref with
  | some r =>
    sameStoreTest m.store r.store && decide (m.ended = r.ended) &&
      decide ((history m.trace).map Event.proj = (history r.trace).map Event.proj)
  | none => false

theorem endsAlike_sound {ref : Option (Machine P)} {m : Machine P} (h : endsAlike ref m = true) :
    ∃ r, ref = some r ∧ SameStore m.store r.store ∧ m.ended = r.ended ∧
      (history m.trace).map Event.proj = (history r.trace).map Event.proj := by
  cases ref with
  | none => simp [endsAlike] at h
  | some r =>
    simp only [endsAlike, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨r, rfl, sameStore_of_test h.1.1, h.1.2, h.2⟩

/-- Two machines alike one reference have the same store, end and external
history. -/
theorem endsAlike_alike {ref : Option (Machine P)} {m m' : Machine P}
    (h : endsAlike ref m = true) (h' : endsAlike ref m' = true) :
    SameStore m.store m'.store ∧ m.ended = m'.ended ∧
      (history m.trace).map Event.proj = (history m'.trace).map Event.proj := by
  obtain ⟨r, hr, hs, he, hh⟩ := endsAlike_sound h
  obtain ⟨r', hr', hs', he', hh'⟩ := endsAlike_sound h'
  obtain rfl : r = r' := Option.some.inj (hr.symm.trans hr')
  exact ⟨fun x => (hs x).trans (hs' x).symm, he.trans he'.symm, hh.trans hh'.symm⟩

/-- Whether some machine within `n` steps of `m` passes `p`. -/
def anyWithin (c : C) (env : Env) (p : Machine P → Bool) : Nat → Machine P → Bool
  | 0, m => p m
  | n + 1, m => p m || (nextMachines c env m).any (anyWithin c env p n)

/-- Where some machine within `n` steps of `m` passes `p`, an execution from
`m` reaches one. -/
theorem anyWithin_reaches {c : C} {env : Env} {p : Machine P → Bool} {n : Nat} {m : Machine P}
    (h : anyWithin c env p n m = true) : ∃ m', Reaches c env m m' ∧ p m' = true := by
  induction n generalizing m with
  | zero => exact ⟨m, Reaches.refl m, by simpa [anyWithin] using h⟩
  | succ k ih =>
    simp only [anyWithin, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨x, hx, hxa⟩
    · exact ⟨m, Reaches.refl m, h⟩
    · have hx' : x ∈ m.strands.filterMap fun st => stepBy c env m st.id := hx
      obtain ⟨st, _, hs⟩ := List.mem_filterMap.mp hx'
      obtain ⟨m', hr, hp⟩ := ih hxa
      exact ⟨m', Reaches.step m x m' st.id hs hr, hp⟩

end Kernel
