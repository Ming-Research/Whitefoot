import Fixtures.ArgumentRuns
import Whitefoot.SecondCaseState
import Whitefoot.StateProof.Entry
import Whitefoot.StateProof.ValuesFor

/-!
# The content behind a length observation

Keep the descriptor fixed when changing an element's type. For a window,
check occupancy after each of the two possible first writes and after both.
-/

namespace MeasureContents

open Kernel Kernel.StateProof

private def words := MT.owned (arrayTy (.int 64 false) 2)

private def pair (bits : Nat) :=
  OwnFixture.storage 2 2 0 [some (.int bits false 7), some (u64V 9)]

private def observedLength (w : Owned) :=
  observePath secondCaseStateSetting (fun _ => none) [.measure "len"] [] words (some w) false

#guard secondCaseStateSetting.measure words "len" (pair 64) == some 2
#guard secondCaseStateSetting.measure words "len" (pair 8) == some 2
#guard decide (observedLength (pair 64) = observedLength (pair 8))
#guard secondCaseTyped (pair 64) words
#guard !secondCaseTyped (pair 8) words

open ArgumentRuns (window)

private def shaped (w : Owned) := windowShaped OwnFixture.cells "Slots<u64>" w
private def returned := window 1 2
private def lengthFirst := takeShared returned (window 0 2) [Layout.len]
private def slotFirst := takeShared returned (window 0 2) (Layout.slotPath 0)

#guard shaped (window 0 2)
#guard shaped returned
#guard !shaped lengthFirst
#guard !shaped slotFirst
#guard (Held.owned (takeShared returned lengthFirst (Layout.slotPath 0))).same (.owned returned)
#guard (Held.owned (takeShared returned slotFirst [Layout.len])).same (.owned returned)

-- The new room starts vacant, even when the input supplying its size
-- has a second element. The old first element survives.
private def moreRoom := roomFrom (window 2 3) (window 1 1) [Layout.slots]
#guard (Held.owned (takeFrom (window 2 3) moreRoom [Layout.cap])).same (.owned (window 1 3))

-- The first element of the suffix starts at ordinal one in the parent.
private def parent : Place := ⟨.constant "a", []⟩
private def element (i : Nat) := parent.below (Layout.slotPath i)
private def source : RangeSource := { root := "a", ref := "suffix", projection := some "capture" }
#guard source.versionPath none (some (.range parent.run [element 3, element 4]))
  ((element 4).below [2]) == some [1, 2]

example {σ : StateSetting} (laws : StateLaws σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (entry : EntryArrival σ sig a) :
    CoversUnder σ (entryRoots σ sig) a (entryValuation σ sig a) :=
  entryRoots_covered_at laws entry

example {σ : StateSetting} {s : State σ} {v : SValuation} {S : Bool → Store}
    {m : ReadMap} {u : ReadUse} {b : Bool} {y : String} {h : Held} {target : σ.Ty}
    {P : Bool → Owned → Prop} {W : Owned} (sel : u.selection = some b)
    (mapped : u.mapped m = some y) (legs : Mapped s v S m u.root h target P)
    (single : m.length u.root = none) (capture : captureContents (S b) h = some W)
    (physical : (∀ p es ks, h ≠ .range p es ks) → typedHeld σ (.owned W) target = true)
    (version : (∀ p es ks, h ≠ .range p es ks) → ∀ x, P b x → typedHeld σ (.owned x) target = true) :
    ∃ x, Holds1 s v y x target ∧ typedHeld σ (.owned x) target = true :=
  PointValues.mapped_typed_of_version sel mapped legs single capture physical version

end MeasureContents
