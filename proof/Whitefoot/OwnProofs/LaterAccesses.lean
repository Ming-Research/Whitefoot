module

public import Whitefoot.OwnProofs.PopEvents
public import Whitefoot.OwnProofs.UpdateEvents

/-!
# The later accesses of an event (part L4)

Each access of an ordinary event past its first is defined
(`laterAccessesDefined`), whether or not the row completes. The row is cut at
the boundary before the event, where `BoundariesHold` says what the store
holds, and each kind of event has its own proof that what its earlier accesses
emptied or wrote leaves the later ones what they use: an exchange
(`ExchangeEvents`), an end take (`PopEvents`), an in-place update
(`UpdateEvents`), an assignment (`PlaceWrites`), and the events that write
whole bindings only (`EventPlaces`).
-/

@[expose] public section


namespace Kernel

open EventCut

/-- A row that has made the accesses of the events before `e` was cut at the
boundary before it. -/
theorem EventCut.inside_at {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowPart C P Ty)
    {pre post : List (Ev Ty)} {e : Ev Ty} (headers : d.R.HeadersMatchTheirStatements)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    (hold : d.BoundariesHold) (split : d.node.evs = pre ++ e :: post)
    (le : (nodeAccesses d.widths d.context d.input pre).length ≤ d.made) : Nonempty (Inside d pre post e) := by
  obtain ⟨row₁, s₁, acc₁, path₁, count₁⟩ : ∃ row₁ s₁ acc₁,
      ∃ _ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₁ s₁ acc₁,
        (RowEvent.accesses acc₁).length = (nodeAccesses d.widths d.context d.input pre).length := by
    rcases Nat.lt_or_eq_of_le le with lt | same
    · obtain ⟨row₁, s₁, acc₁, _, _, _, _, _, path₁, _, count₁, _⟩ := CutRow.cut_at d.path lt
      exact ⟨row₁, s₁, acc₁, path₁, count₁⟩
    · exact ⟨_, _, _, d.path, same.symm⟩
  have at_ : (d.cut path₁).At pre := ⟨⟨_, split.symm⟩, count₁⟩
  obtain ⟨S⟩ := CutRow.standing_at (d := d.cut path₁) split at_
  exact ⟨{ headers, named, states, split, row₁, s₁, acc₁, path₁, at_, S
           B := hold pre e post split _ _ _ path₁ at_ }⟩

theorem laterAccessesDefined : LaterAccessesDefined := by
  intro C P Ty _ _ d pre post e headers named states hold split low high
  obtain ⟨I⟩ := inside_at d headers named states hold split (Nat.le_of_lt low)
  cases starts : d.row.attempt d.st.reach with
  | finish => simp only [Row.StartsDefined, starts]
  | outside why => simpa only [Row.StartsDefined, starts] using d.outside starts
  | access acc value =>
    obtain ⟨sa, marked, index, matched, held, stores, _⟩ := d.next starts
    have T : Tries d acc value sa := ⟨starts, marked, matched, held, stores⟩
    obtain ⟨n, count⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt low)
    have small : n < (accs d pre e).length := by
      have within : d.made < (nodeAccesses d.widths d.context d.input pre).length + (accs d pre e).length := by
        have h := high
        unfold nodeAccesses at h
        rw [nodeAccessesFrom_append, List.length_append, Nat.zero_add] at h
        simp only [nodeAccessesFrom, List.append_nil] at h
        exact h
      omega
    rw [count, node_at split small] at index
    obtain ⟨_, got⟩ := List.getElem?_eq_some_iff.mp index
    have eq : accs d pre e = (accs d pre e).take n ++ sa :: (accs d pre e).drop (n + 1) := by
      rw [← got, ← List.drop_eq_getElem_cons small, List.take_append_drop]
    have count : d.made = (nodeAccesses d.widths d.context d.input pre).length + ((accs d pre e).take n).length := by
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt small)]
      exact count
    have goes : GoesOn d acc := by
      cases e with
      | prepareRef _ =>
        change n < 1 at small
        rw [List.length_take] at count
        omega
      | assign p s => exact assign_goes I eq count T
      | swap p q => exact swap_goes I eq count T
      | pop b x => exact pop_goes I eq count T
      | update p f args ws => exact update_goes I eq count T
      | _ =>
        exact binding_event I.judged rfl (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ _ h => by cases h) eq (T.handles I eq count)
    simpa only [Row.StartsDefined, starts] using goes

end Kernel
