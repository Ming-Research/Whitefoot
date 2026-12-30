import Fixtures.SafetyControls
import Whitefoot.StartTyped
import Whitefoot.OwnStatements

namespace Probe.HostEntry
open Kernel

private def base : Place := ⟨.constant "bytes", []⟩
private def slot := base.below (Layout.slotPath 0)
private def bad : Held := .range base.run [base.below [0]] []
private def entry : EntryStart := { args := [("$inbytes", bad)] }

/-- Admission of constant roots and the selection check alone do not
establish physical slot layout. This is a probe of those two premises. -/
theorem constantShape {T : Type} [DecidableEq T] (tc : TypeCells T)
    (caller : String → T) (object : Nat → T) (body : Body T) (ty : T) :
    entry.Formed ∧ startSelects tc entry caller object body "bytes" ty bad = true ∧
    rangesWellFormed { roots := entry.roots } = false := by
  refine ⟨⟨by simp [entry], List.nodup_nil, ?_, fun _ h => by cases h,
    fun _ _ h => by simp [entry] at h⟩, rfl, rfl⟩
  intro a mem p hp
  obtain rfl := List.mem_singleton.mp mem
  change p ∈ [base.below [0]] ∨ p ∈ [base] at hp
  rcases hp with h | h <;> obtain rfl := List.mem_singleton.mp h <;> trivial

/-- A singleton selection of the length word of an array of u64 has
the element type and is covered by its base. The physical slot test
still rejects it. This does not assert acceptance of an entry program. -/
private def constantStore : Store :=
  { roots := [(base.root, .owned (.fullArray [u64V 7]))] }

private def captured (h : Held) : Bool :=
  captureTyped SafetyControls.rangeSetting (MT.owned (.run false (.int 64 false)))
    (some .contiguous) constantStore base h

#guard captured (.range base.run [slot] [])
#guard captured bad
#guard !rangeHeldOk (base.root, bad)
#guard !captured (.range base.run [slot, slot] [])

private def other (es : List Place) : Store :=
  { roots := [(.binding ([1], 0) "range", .range base.run es [])] }

#guard heldWellFormed (other []) ([], 0)
#guard heldWellFormed (other [slot]) ([], 0)
#guard passedRefsOutside (other [slot, slot]) ([], 0)
#guard !heldWellFormed (other [slot, slot]) ([], 0)
#guard !heldWellFormed (other [base.below [0]]) ([], 0)

private def localPlace := Place.binding ([], 0) "local"
private def argument (h : Held) : Store := { roots := [(.binding ([], 0) "$inbytes", h)] }

#guard !passedRefsOutside (argument (.range localPlace.run [] [])) ([], 0)
#guard !passedRefsOutside (argument (.range base.run [] [localPlace])) ([], 0)
#guard !passedRefsOutside (argument (.ref localPlace [])) ([], 0)

end Probe.HostEntry
