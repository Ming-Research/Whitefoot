import Whitefoot.TypeProof.InputTables
import Whitefoot.TypeProof.EntryCongruence
import Whitefoot.TypeProof.ReportModules
import Whitefoot.TypeProof.InputInventory

/-! # A module's own records in each restricted input (#1560)

Only the target module's lookup agreement is a premise. A supplier's own
records, read in its own restricted input, are its original records, so
its TYPE-6 inventory check is a check of the original inventory. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView RecordView)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}

/-- The restricted program keeps the original graph data. -/
theorem sameRead (p : Modules.Program) (n : ModId) :
    EntryChange.SameGraphData (read p n).program p := by
  have h := EntryChange.sameData p []
  exact ⟨h.host, h.std, h.main, h.atDir, h.fuel⟩

/-- A lookup in a list each of whose entries holds the value `g` gives
its key, where the key has an entry or `g` gives nothing. -/
theorem lookup_of_entries {g : FileId → Option RecordView} {f : FileId}
    (R : List (FileId × RecordView)) (all : ∀ e ∈ R, some e.2 = g e.1)
    (h : g f = none ∨ ∃ r, (f, r) ∈ R) : R.lookup f = g f := by
  induction R with
  | nil =>
    rcases h with h | ⟨r, hr⟩
    · exact h.symm
    · cases hr
  | cons e R ih =>
    obtain ⟨k, r⟩ := e
    have rest : ∀ e ∈ R, some e.2 = g e.1 := fun e he => all e (List.mem_cons_of_mem _ he)
    cases hk : f == k
    · have ne : f ≠ k := fun e => by simp [e] at hk
      simp only [List.lookup, hk]
      refine ih rest ?_
      rcases h with h | ⟨r', hr'⟩
      · exact Or.inl h
      · rcases List.mem_cons.mp hr' with e | t
        · exact (ne (Prod.mk.inj e).1).elim
        · exact Or.inr ⟨r', t⟩
    · have e : f = k := by simpa using hk
      subst e
      simp only [List.lookup, hk]
      exact all _ List.mem_cons_self

/-- Every record the restricted input holds is the original's erased record
of its file. -/
theorem readEntries (p : Modules.Program) (n : ModId) :
    ∀ e ∈ (read p n).program.records, some e.2 = hit p e.1 := by
  intro e he
  rcases List.mem_append.mp he with own | foreign
  · obtain ⟨x, hx, get⟩ := List.mem_filterMap.mp own
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    dsimp only at get
    rw [EntryChange.recordsEq] at get
    cases hl : p.records.lookup f with
    | none => simp [hl] at get
    | some r =>
      simp [hl] at get
      subst get
      simp [hit, hl]
  · obtain ⟨x, hx, get⟩ := List.mem_filterMap.mp foreign
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    dsimp only at get
    cases hl : hit p k.interfaceFile with
    | none => simp [hl] at get
    | some r =>
      simp [hl] at get
      subst get
      exact hl.symm

/-- A file of the target module reads the original's erased record. -/
theorem ownRecord (p : Modules.Program) (n : ModId) {f : FileId} (hf : f ∈ p.recordsOf n) :
    (read p n).program.records.lookup f = hit p f := by
  apply lookup_of_entries _ (readEntries p n)
  cases hl : hit p f with
  | none => exact Or.inl rfl
  | some r =>
    refine Or.inr ⟨r, List.mem_append_left _ (List.mem_filterMap.mpr ⟨(f, some r), ?_, rfl⟩)⟩
    refine List.mem_map.mpr ⟨(f, (Modules.withEntries p []).records.lookup f), ?_, ?_⟩
    · refine List.mem_map.mpr ⟨f, ?_, rfl⟩
      rw [(EntryChange.sameData p []).recordsOfEq n]
      exact hf
    · show (f, ((Modules.withEntries p []).records.lookup f).map RecordView.untyped) = (f, some r)
      rw [EntryChange.recordsEq]
      exact congrArg (Prod.mk f) hl

theorem hit_source (src : SourceFormat p) (f : FileId) : hit p f = p.records.lookup f := by
  unfold hit
  rw [← ReportModules.lookupRecord]
  exact congrArg (fun rs => rs.lookup f) src.unfilled

theorem ownViewEq (src : SourceFormat p) (n : ModId) {f : FileId} (hf : f ∈ p.recordsOf n) :
    (read p n).program.view f = p.view f := by
  simp only [Modules.Program.view, ownRecord p n hf, hit_source src]

theorem ownDecls (src : SourceFormat p) (n : ModId) :
    moduleDecls (read p n).program n = moduleDecls p n := by
  unfold moduleDecls
  rw [(sameRead p n).recordsOfEq n]
  exact InputInventory.flatMap_congr' fun f hf => by rw [ownViewEq src n hf]

theorem ownInventory (src : SourceFormat p) (n : ModId) :
    Modules.inventory (read p n).program n = Modules.inventory p n := by
  simp only [Modules.inventory, ownDecls src n, (sameRead p n).bundleModuleEq n]

theorem ownType6 (src : SourceFormat p) (n : ModId) :
    type6Inventory pr l3 (read p n).program n = type6Inventory pr l3 p n := by
  simp only [type6Inventory, ownInventory src n, ownDecls src n]

/-- Each checked module's original inventory passes TYPE-6. -/
theorem type6Clean {u : Modules.BoundUnit} (C : Checked pr l3 p u) {n : ModId}
    (hn : n ∈ p.unitModules) : type6Inventory pr l3 p n = [] := by
  rw [← ownType6 C.source n]
  exact (C.modules n hn).2.inventory

/-- In a checked module's original inventory, one spelling of one domain
class has one declaration. -/
theorem inventoryUnique {u : Modules.BoundUnit} (C : Checked pr l3 p u) {n : ModId}
    (hn : n ∈ p.unitModules) {x y : FileId × DeclView} (hx : x ∈ Modules.inventory p n)
    (hy : y ∈ Modules.inventory p n) (same : Names.key x.2 = Names.key y.2) : x = y :=
  Names.unique (Names.keys (type6Clean C hn)) hx hy same

end Kernel.L3.ModuleInput
