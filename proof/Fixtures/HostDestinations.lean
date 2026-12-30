import Fixtures.SafetyControls
import Whitefoot.SafetyProof.HostDestinations

namespace Probe.HostDestinations
open Kernel Kernel.MemberEntry Kernel.SafetyControls

private def bytes := Place.binding ([], 0) "bytes"
private def a := bytes.below [0]
private def b := bytes.below [1]
private def child : Strand SourcePt := { id := [], frames := [], member := true }
private def store : Store :=
  { acts := [([], 0)]
    roots := [(bytes.root, .owned (.agg false 0 (Parts.ofList [none, none])))] }
private def byteTy := MT.owned (.int 8 false)

/-- Repeated writes to one slot do not consume its address. The result
can land in the other slot even if the host returns early. -/
theorem repeated :
    HostSlots rangeSetting child b byteTy [(a, byteTy), (a, byteTy)] store := by
  apply HostSlots.ofOrdered
  · exact fun _ _ => ⟨rfl, rfl, rfl⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
    subst x
    exact fun _ _ => ⟨rfl, rfl, rfl⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
    subst x
    exact fun _ => Nat.le_refl _
  · simp [List.pairwise_cons]

/-- A write over the aggregate destroys the result slot even though the
slot existed before the write. This tests the machine condition alone. -/
theorem losesResult : ¬ HostSlots rangeSetting child b byteTy [(bytes, byteTy)] store := by
  intro slots
  have typed : typedHeld rangeSetting (.owned (.int 8 false 1)) byteTy = true := by decide +kernel
  have more := (slots.2 _ typed).2 (store.setRoot bytes.root (some (.owned (.int 8 false 1)))) rfl
  have lost : false = true := (more _ typed).1
  cases lost

/-- The same passed range can name a slot in an absent activation.
This distinguishes the declaration proof from the launch obligation. -/
theorem absentRoot :
    ∃ targets, HostPassed rangeSetting fillSignature [] (filled 2) (fillParams 2) targets ∧
      ¬ HostSlots rangeSetting child b byteTy targets {} := by
  obtain ⟨ts, passed, _⟩ := fill_targets 2
  refine ⟨ts, passed, ?_⟩
  intro slots
  have typed : typedHeld rangeSetting (.owned (.int 8 false 1)) byteTy = true := by decide +kernel
  have ready : Writable {} child.writes b (.owned (.int 8 false 1)) := by
    cases ts with
    | nil => exact slots _ typed
    | cons x _ => cases x; exact slots.1 _ typed
  have lost : false = true := ready.1
  cases lost

private theorem ordered {ps : List Place} {ts : List (Place × rangeSetting.Ty)}
    (h : HostPassed rangeSetting fillSignature [] ps (fillParams 2) ts) : ps = [a,b] := by
  obtain ⟨targets, good, _⟩ := fill_targets 2
  cases Option.some.inj (h.2.2.2.1.symm.trans good.2.2.2.1)
  exact h.2.2.2.2.symm.trans good.2.2.2.2

theorem wrongOrder (ts : List (Place × rangeSetting.Ty)) :
    ¬ HostPassed rangeSetting fillSignature [] [b,a] (fillParams 2) ts :=
  fun h => absurd (ordered h) (by decide +kernel)

theorem wrongTarget (ts : List (Place × rangeSetting.Ty)) :
    ¬ HostPassed rangeSetting fillSignature [] [a,a] (fillParams 2) ts :=
  fun h => absurd (ordered h) (by decide +kernel)

end Probe.HostDestinations
