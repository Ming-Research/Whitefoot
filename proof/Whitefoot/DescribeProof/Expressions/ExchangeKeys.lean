import Whitefoot.DescribeProof.Expressions.UpdateKept
import Whitefoot.OwnProofs.ExchangeEvents

/-!
# Incoming key sets at the first write of an exchange [EFF-5, OP-11]

The enclosing call compared the keys its arguments depend on. This says
nothing about a key set selected locally from the same map.
-/

namespace Kernel.EventCut

open PlaceReads FirstAccess

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty}
  {pre post : List (Ev Ty)} {p q : RPlace Ty}

/-- At the cut after the operand reads, the next access is the first
write of this event. No survival of the second holder is needed. -/
theorem exchange_entry_missed (I : Inside d pre post (.swap p q))
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length +
      ((lead d pre p q).length + 2))
    {a : Access} {value : Option Held} (starts : d.row.attempt d.st.reach = .access a value)
    {key : Place} (entry : EntryKey d.m.store d.b d.f.act key) :
    a.place.covers key = false := by
  let left := lead d pre p q ++ [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q]
  have shape : accs d pre (.swap p q) = left ++
      [itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q] := by
    unfold left
    rw [List.append_assoc]
    rfl
  have size : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length := by
    unfold left
    rw [List.length_append]
    exact count
  have reads : ∀ s ∈ left, s.kind = .read := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact lead_reads s hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> rfl
  obtain ⟨_, _, index, matched, _⟩ := d.next starts
  have here : (accs d pre (.swap p q))[left.length]? = some (itsAccess (d.after pre) .write p) := by
    rw [shape, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  rw [size, node_at I.split (List.getElem?_eq_some_iff.mp here).1, here] at index
  obtain rfl := Option.some.inj index
  have mem : itsAccess (d.after pre) .write p ∈ accs d pre (.swap p q) := by rw [shape]; simp
  refine entry_missed I (reads_roots I shape size reads) mem (by simp) rfl
    (fun _ hm => I.good.resolve_root (fun n eq => ?_) hm) matched entry
  have named := I.typed.2 p (show p ∈ (Ev.swap p q).places from List.mem_cons_self)
  rcases named.root with ⟨_, hx⟩ | ⟨_, hx⟩ <;> rw [hx] at eq <;> cases eq

/-- Read the holder at the boundary of this swap. The same frame map
identifies every local dependency, including a selector inherited by a
copy. Only the entry alternative uses the call's comparison. -/
theorem exchange_selector_origin (I : Inside d pre post (.swap p q))
    {g : Holder Ty} (mem : g ∈ (d.after pre).holders) (valid : g.invalid = none)
    {held : Held} (stored : I.s₁.root? (.binding d.f.act g.name) = some held) :
    selectorRootsLive I.s₁ held = true ∧ entryKeysApart d.m.store d.b d.f.act ∧
    ∃ G, ∀ key ∈ held.selectors, EntryKey d.m.store d.b d.f.act key ∨
      ∃ dep ∈ g.dependencies, RowKeySets.Selects I.S.row.toInput G I.s₁ key dep.selector := by
  have listed : g ∈ (I.S.row.captures pre).input.holders := by
    rw [I.S.state]
    exact mem
  obtain ⟨w, selected, keys, _⟩ := I.S.sound.selected g listed valid
  have root : I.s₁.root? (.binding d.f.act g.name) = some w.held := selected.root
  obtain rfl : held = w.held := Option.some.inj (stored.symm.trans root)
  obtain ⟨G, shared⟩ := I.S.row.shared
  have quiet : ∀ e ∈ I.S.row.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard := by
    rintro e he n p guard rfl
    have goes := I.S.goes _ he
    simp [Ev.endsStep] at goes
  exact ⟨keys.1, shared.2.2, G, RowKeySets.boundaries_keyed I.S.row.toInput shared quiet pre
    I.s₁ I.acc₁ I.S.row.finalBoundary g listed valid w.held root⟩

end Kernel.EventCut
