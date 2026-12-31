module

public import Whitefoot.OwnProofs.RowSteps
public import Whitefoot.OwnProofs.Store

/-!
# What a write leaves of the other roots (#1584)

A write of a place changes what its own root holds and what no other root
holds; ending an activation changes the bindings of that activation only; and
beginning one binds only its own bindings. So a root that a step writes at no
place, whose activation it neither ends nor begins, holds what it held
(`Same`).
-/

@[expose] public section


namespace Kernel
namespace RootKept

variable {P : Type}

/-- A second store holds at a root what a first holds there. -/
def Same (r : Root) (s t : Store) : Prop := t.root? r = s.root? r

theorem Same.refl (r : Root) (s : Store) : Same r s s := rfl

theorem Same.trans {r : Root} {s t u : Store} (h₁ : Same r s t) (h₂ : Same r t u) : Same r s u :=
  Eq.trans (h₂ : u.root? r = t.root? r) (h₁ : t.root? r = s.root? r)

theorem Same.of_eq {r : Root} {s t : Store} (h : t = s) : Same r s t := by
  subst h
  exact Same.refl _ _

/-- Setting another root keeps this one. -/
theorem setRoot_same (s : Store) {r r' : Root} (w : Option Held) (hne : r' ≠ r) :
    Same r' s (s.setRoot r w) :=
  Store.root?_setRoot_other s w hne

/-- A write of a place under another root keeps this root. -/
theorem put_same {s t : Store} {p : Place} {w : Option Held} {r : Root} (h : s.put p w = some t)
    (hne : p.root ≠ r) : Same r s t := by
  have ne : r ≠ p.root := fun e => hne e.symm
  simp only [Store.put] at h
  split at h
  · cases h
    exact setRoot_same _ _ ne
  · split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact setRoot_same _ _ ne
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact setRoot_same _ _ ne
    · cases h

/-- Ending an activation keeps the roots that are none of its bindings. -/
theorem dropActivation_same (s : Store) (act : ActId) {r : Root} (hr : ∀ y, r ≠ Root.binding act y) :
    Same r s (s.dropActivation act) := by
  simp only [Same, Store.dropActivation, Store.root?]
  rw [own_find?_filter_of_keeps]
  intro q hq
  obtain ⟨r', h⟩ := q
  have e : r' = r := by simpa using hq
  cases r' with
  | binding a n =>
    have hne : a ≠ act := by
      intro ea
      exact hr n (by rw [← e, ea])
    first | exact bne_iff_ne.mpr hne | simpa using hne
  | _ => rfl

/-- Ending an activation keeps the range references well formed. -/
theorem dropActivation_ranges {s : Store} (act : ActId) (wf : rangesWellFormed s = true) :
    rangesWellFormed (s.dropActivation act) = true :=
  List.all_eq_true.mpr fun z hz => List.all_eq_true.mp wf z (List.mem_filter.mp hz).1

/-- Each step of a fold that keeps the root keeps it. -/
theorem foldl_same {β : Type} {r : Root} (f : Store → β → Store) (hf : ∀ s b, Same r s (f s b)) :
    ∀ (l : List β) (s : Store), Same r s (l.foldl f s)
  | [], s => Same.refl _ s
  | b :: l, s => (hf s b).trans (foldl_same f hf l (f s b))

/-- Binding a call's arguments keeps the roots that are no binding of the
activation it begins. -/
theorem bindArgs_same (store : Store) (act : ActId) (args : List (String × Held)) {r : Root}
    (hr : ∀ y, r ≠ Root.binding act y) : Same r store (bindArgs store act args) := by
  unfold bindArgs
  have hb : Same r store (store.beginActivation act) := rfl
  refine hb.trans (foldl_same _ ?_ args _)
  intro s b
  obtain ⟨x, v⟩ := b
  exact setRoot_same _ _ (hr x)

/-- A row's execution keeps a root that none of its writes or consumptions is
at. -/
theorem execRow_same (r : StrandReach) (row : Row P) {s s' : Store} {evs : List RowEvent}
    {ctl : Control P} (h : execRow r row s [] = .ok s' evs ctl) (r0 : Root)
    (hacc : ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → a.place.root ≠ r0) : Same r0 s s' := by
  refine execRow_induction r row s s' evs ctl h (fun t _ => Same r0 s t) (Same.refl _ _) ?_
  intro row' t acc a added next u _ move run ih
  obtain ⟨more, he⟩ := own_execRow_extends r next u (acc ++ added) s' evs ctl run
  have one : RowEvent.accesses added = [a] := move.one_access
  have mem : a ∈ RowEvent.accesses evs := by
    rw [he]
    unfold RowEvent.accesses at one ⊢
    rw [List.filterMap_append, List.filterMap_append, one]
    simp
  rcases move.storeEffect with ⟨rfl, _⟩ | ⟨v, hput, nr, _⟩
  · exact ih
  · exact ih.trans (put_same hput (hacc a mem nr))

end RootKept
end Kernel
