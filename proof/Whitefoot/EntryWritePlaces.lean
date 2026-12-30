import Whitefoot.EntryBindings
import Whitefoot.OwnProofs.CallEntry
import Whitefoot.DescribeProof.SiteWays

/-! # Writes through the arguments and their saved copies -/

namespace Kernel.EntryBindings

variable {C P T : Type} [Code C P] {c : C} {b : Body T}

/-- FrozenKept uses the original parameters. The frame checks use the
saved bindings. Each row path selects the same places in both lists. -/
theorem writes_eq
    (names : (Code.entryStart (P := P) c).args.map Prod.fst = b.boundNames)
    (copies : entriesPaired b (Code.entryStart c).args = true)
    (rows : ∀ e ∈ b.row, b.isRefParam e.path.param = true) :
    startWrites b (Code.entryStart c) =
      writeEntryPlaces (Machine.start c : Machine P).store b (Code.entryStart c).act := by
  unfold startWrites writeEntryPlaces
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun e mem => ?_)
  obtain ⟨⟨x, t, m⟩, hp, same⟩ := List.any_eq_true.mp (rows e mem)
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨h, arg, copy, _⟩ := entry_pair names copies hp
  have unique := (Code.entryStart_formed (P := P) c).args
  have lookup := DescribeProof.Formed.lookup_unique arg (fun _ other =>
    Option.some.inj ((EntryStart.lookup_of_mem unique other).symm.trans
      (EntryStart.lookup_of_mem unique arg)))
  rw [lookup, Machine.start_arg (record := true) copy]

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
