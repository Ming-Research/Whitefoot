import Whitefoot.OwnProofs.PopEvents
import Whitefoot.OwnProofs.UpdateEvents

/-!
# The later accesses of an event (part L4)

Each access of an ordinary event past its first is defined
(`laterAccessesDefined`), whether or not the row completes. The row is cut at
the boundary before the event, where `BoundariesHold` says what the store
holds, and each kind of event has its own proof that what its earlier accesses
emptied or wrote leaves the later ones what they use: an exchange
(`ExchangeEvents`), an end take (`PopEvents`), an in-place update
(`UpdateEvents`), an assignment (`PlaceWrites`), and the events that write
whole bindings only (`BindingEvents`).
-/

namespace Kernel

open EventCut

theorem laterAccessesDefined : LaterAccessesDefined := by
  intro C P Ty _ _ d pre post e headers transfers named states ordinary hold split low high
  obtain ⟨row₁, s₁, acc₁, _, _, _, _, _, path₁, _, count₁, _⟩ := CutRow.cut_at d.path low
  have at_ : (d.cut path₁).At pre := ⟨⟨_, split.symm⟩, count₁⟩
  obtain ⟨S⟩ := CutRow.standing_at (d := d.cut path₁) split at_
  have I : Inside d pre post e :=
    { headers, transfers, named, states, ordinary, split, row₁, s₁, acc₁, path₁, at_, S
      B := hold pre e post split _ _ _ path₁ at_ }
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
      | assign p s => exact assign_goes I eq count T
      | swap p q => exact swap_goes I eq count T
      | pop b x => exact pop_goes I eq count T
      | update p f args ws => exact update_goes I eq count T
      | _ =>
        exact binding_event_goes I (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ _ h => by cases h) eq count T
    simpa only [Row.StartsDefined, starts] using goes

end Kernel
