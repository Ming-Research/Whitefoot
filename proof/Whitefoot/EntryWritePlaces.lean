module

public import Whitefoot.EntryBindings
public import Whitefoot.EntryCapture

/-! # Comparing writes with saved selector dependencies -/

@[expose] public section


namespace Kernel.EntryBindings

variable {C P T : Type} [Code C P] {c : C} {b : Body T}

/-- Isolate the remaining comparison after ownership of the selector
root has been established. All writes count, including the same argument's. -/
theorem keys_iff :
    entryKeysApart (Machine.start c : Machine P).store b (Code.entryStart c).act ↔
    ∀ q, EntryKey (Machine.start c : Machine P).store b (Code.entryStart c).act q →
      ∀ p ∈ writeEntryPlaces (Machine.start c : Machine P).store b (Code.entryStart c).act,
        p.covers q = false := by
  constructor
  · intro apart q key p mem
    obtain ⟨e, he, part⟩ := List.mem_flatMap.mp mem
    split at part
    · rename_i write
      exact (apart q key).2 e he (beq_iff_eq.mp write) p part
    · cases part
  · intro miss q key
    refine ⟨key.outside_start, fun e he write p part => miss q key p ?_⟩
    exact List.mem_flatMap.mpr ⟨e, he, by simpa [write] using part⟩

end Kernel.EntryBindings

namespace Kernel.EntryBindings

local instance : DecidableEq Ty := Ty.decEq

/-- Assemble the entry fields for one signature, body and arrival. The
comparison premises refer to the writes at this same machine. -/
theorem arguments {C P : Type} [Code C P] {c : C} {b : Body Ty} {I : ChapterInput}
    {sig : EntrySig I.chapterSetting} {a : ArrivalAt I.chapterSetting}
    {ct : String → Ty} {ot : Nat → Ty} {rt : Root → Option Ty}
    {constants : List (String × Ty × Owned)}
    (typed : StartTyped I.cells (some b) constants (Code.entryStart (P := P) c) ct ot)
    (modes : sameModes sig.params b.params)
    (received : Receives sig.params (Code.entryStart c).args)
    (meets : EntryMeets I.chapterSetting sig a)
    (now : a.store = (Machine.start c : Machine P).store)
    (first : a.entry = a.store)
    (params : ∀ x t, (x, t, BindMode.ref) ∈ b.params →
      a.place x = some (Place.binding (Code.entryStart c).act x) ∧
        ∃ u, (x, u, true) ∈ sig.params ∧ I.chapterSetting.referent u = some (.owned t))
    (selections : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∀ h, (x, h) ∈ (Code.entryStart c).args →
      ∃ z, h.sel? = some z ∧ argPlaced I.cells (Machine.start c : Machine P).store rt b x t z = true)
    (live : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∀ h, (x, h) ∈ (Code.entryStart c).args →
      selectorRootsLive (Machine.start c : Machine P).store h = true)
    (apart : rowsApartHeld (Machine.start c : Machine P).store b (Code.entryStart c).act = true)
    (miss : ∀ q, EntryKey (Machine.start c : Machine P).store b (Code.entryStart c).act q →
      ∀ p ∈ writeEntryPlaces (Machine.start c : Machine P).store b (Code.entryStart c).act,
        p.covers q = false)
    (constants : ∀ q ∈ writeEntryPlaces (Machine.start c : Machine P).store b (Code.entryStart c).act,
      ∀ x, q.root ≠ .constant x) :
    EntryArguments I.cells (Machine.start c : Machine P).store rt b (Code.entryStart c).act
      (Code.entryStart c).args := by
  obtain ⟨names, copies, _⟩ := of_received modes received typed
  exact ⟨names, copies, selections, values typed meets now first params selections live,
    apart, keys_iff.mpr miss, constants⟩

end Kernel.EntryBindings
