import Whitefoot.ModuleInputs
import Whitefoot.TypeProof.EntryChecks

/-! # Chapter 6 on a module's own records and reachable interfaces

The comparison of arbitrary inputs, entry replacement and recovery of
the source program's reports have different hypotheses. Only recovery
requires a successful unit check. -/

namespace Kernel

open Modules (ModId FileId ScopeView closureScope withEntries)
open L3 (ModuleInput)

/-- #1556. This includes failed formation, missing records and repeated
keys. The full comparison view need never be built by the checker. -/
def ModuleInputDetermined : Prop :=
  ∀ (p q : Modules.Program) (m : ModId),
    ScopeView.of closureScope p m = ScopeView.of closureScope q m →
    ModuleInput.read p m = ModuleInput.read q m

namespace L3.ModuleInput

/-- The full specialization enumerates all the same declarations in the
same order, even when formation fails or a file occurs more than once. -/
theorem fullInventory (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) :
    Inventory.ofProgram pr l3 p =
      Inventory.ofNominals pr l3 p (p.unitModules.flatMap fun m =>
        (p.recordsOf m).flatMap fun f =>
          ((p.view f).decls.filter fun d => d.kind == .struct || d.kind == .enum).map
            fun d => (m, f, d)) := rfl

theorem fullStages (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) :
    moduleStaged pr l3 p m =
      let c := moduleChecks pr l3 p m (Inventory.ofProgram pr l3 p) p.unitModules
      c.perDecl ++ bindingCycleFaults pr l3 p m ++ c.layout ++ c.constants ++ c.recursion := rfl

theorem sameReports (pr : Modules.Params) (l3 : L3Params)
    (j : Modules.ModuleJudgment) (hj : j ∈ judgments pr l3)
    (p q : Modules.Program) (m : ModId) (same : read p m = read q m) :
    j.judge p m = j.judge q m := by
  simp only [judgments, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> simp only [judgment, same]

theorem readsOnly_of (determined : ModuleInputDetermined) (pr : Modules.Params) (l3 : L3Params) :
    ∀ j ∈ judgments pr l3, Modules.ReadsOnly closureScope j := by
  intro j hj p q m h
  rw [sameReports pr l3 j hj p q m (determined p q m h)]
  exact List.Perm.refl _

/-- A proof equation only. Moving erasure past each first lookup makes
the existing erasure and entry lemmas applicable without changing what
the executable reader fetches. -/
private theorem normalized (p : Modules.Program) (m : ModId) :
    read p m =
      let q := withEntries p.untyped []
      ofView (readView { q with records := [] } m (fun f => q.records.lookup f)) := by
  have base : metadata p = { (withEntries p.untyped []) with records := [] } := by
    cases hm : p.main <;> simp [metadata, withEntries, Modules.Program.untyped, hm]
  have hits : hit p = fun f => (withEntries p.untyped []).records.lookup f := by
    funext f
    rw [EntryChange.recordsEq]
    exact (ReportModules.lookupRecord p.records f).symm
  unfold read
  rw [base, hits]

theorem typedRead (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) :
    read (p.typed pr l3) m = read p m := by
  rw [normalized, normalized p, untypedTyped]

theorem entries (p : Modules.Program) (es : List Modules.EntryDecl) (m : ModId) :
    read (withEntries p es) m = read p m := by
  rw [normalized, normalized p, EntryChange.untypedEntries, EntryChange.twice]

end L3.ModuleInput

/-- Exact equality for the two typed inputs of MOD-9, before selection
of a diagnostic. Normalization works even without graph formation. -/
def ModuleInputEntries : Prop :=
  ∀ pr l3 (p : Modules.Program) es,
    let q := withEntries p es
    L3.GraphForms p → L3.GraphForms q →
    ∀ j ∈ ModuleInput.judgments pr l3, ∀ m, j.judge (q.typed pr l3) m = j.judge (p.typed pr l3) m

theorem moduleInputEntries : ModuleInputEntries := by
  intro pr l3 p es q _ _ j hj m
  apply ModuleInput.sameReports pr l3 j hj
  rw [ModuleInput.typedRead, ModuleInput.typedRead]
  exact ModuleInput.entries p es m

end Kernel
