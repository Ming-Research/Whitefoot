module

public import Whitefoot.TypeProof.EntryCongruence
public import Whitefoot.TypeProof.Sources

/-!
# Typing commutes with replacement of the program's entries

The own graph must form on both sides. That suffices to compare entry
checks even when a second walk for the standard library visits the same
directory. No module verdict or instance check is assumed.
-/

@[expose] public section


namespace Kernel
namespace EntryChange

open Modules (Program EntryDecl withEntries DirId Walk walkLoop walk graphFormation
  registeredIn entriesFailure stdFormation boundUnit FileId RecordView)

private theorem bindOk {α β : Type} {x : Modules.Formed α} {k : α → Modules.Formed β} {b : β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | input | reject => cases h

private theorem keepsRoot (p : Program) (d : DirId) (fuel : Nat) (fs : List Modules.Frame)
    (w : Walk) {out : Walk} (hd : d ∈ w.order) (hw : walkLoop p fuel fs w = .ok out) :
    d ∈ out.order := by
  induction fuel generalizing fs w with
  | zero =>
    cases fs <;> cases hw
    exact hd
  | succ n ih =>
    cases fs with
    | nil => cases hw; exact hd
    | cons f fs =>
      rw [walkLoop] at hw
      split at hw
      · exact ih _ _ (by exact hd) hw
      split at hw <;> try contradiction
      split at hw <;> try contradiction
      split at hw <;> try contradiction
      split at hw
      · exact ih _ _ (by exact hd) hw
      split at hw <;> try contradiction
      exact ih _ _ (by exact List.mem_append_left _ hd) hw

def entryFailure (p : Program) (d : DirId) :=
  entriesFailure (registeredIn (p.graphAt d)) (p.graphAt d).entries []

private theorem rootClear (p : Program) {r : DirId} (hm : p.main = .graph r)
    (hp : L3.GraphForms p) : entryFailure p r = none := by
  simp only [L3.GraphForms, hm] at hp
  obtain ⟨_, ok⟩ := hp
  unfold graphFormation at ok
  obtain ⟨w, walked, checked⟩ := bindOk ok
  have mem : r ∈ w.order := by
    unfold walk at walked
    obtain ⟨_, _, loop⟩ := bindOk walked
    exact keepsRoot p r _ _ _ List.mem_cons_self loop
  dsimp only at checked
  split at checked
  · contradiction
  · rename_i clear
    have atRoot := List.findSome?_eq_none_iff.mp clear r mem
    split at atRoot
    · contradiction
    · exact atRoot

private theorem graphEq {p q : Program} (h : SameGraphData q p)
    (he : ∀ d, entryFailure q d = entryFailure p d) (d : DirId) :
    graphFormation q d = graphFormation p d := by
  unfold entryFailure at he
  simp only [graphFormation, h.walkEq, h.rows, h.rowsEq, he]

/-- In a module program, selection takes standard library paths from
graph rows. Reading a selected module's file list depends only on the
host and the main form. -/
private theorem graphUnitEq {p q : Program} {r : DirId} (hm : p.main = .graph r)
    (h : SameGraphData q p) (he : ∀ d, entryFailure q d = entryFailure p d) :
    boundUnit q = boundUnit p := by
  simp only [boundUnit, h.main, hm, graphEq h he, registeredIn, h.rows, h.std,
    h.closeEq, stdFormation, h.moduleRecordsEq, ↓boolBranch]

/-- In a module program, a program with the same graph data and graph
records forms the same bound unit. -/
theorem graphsUnit {p q : Program} {r : DirId} (hm : p.main = .graph r)
    (h : SameGraphData q p) (hg : q.graphs = p.graphs) : boundUnit q = boundUnit p :=
  graphUnitEq hm h fun d => by simp only [entryFailure, Modules.Program.graphAt, hg]

variable (p : Program) (es : List EntryDecl)

/-- Clearing the root entries cannot introduce a graph error. In a
bundle there is no entry list to clear. -/
theorem clearedUnit {u : Modules.BoundUnit} (ok : boundUnit p = .ok u) :
    boundUnit (withEntries p []) = boundUnit p := by
  cases hm : p.main with
  | bundle rs => rw [bundle p [] hm]
  | graph r =>
    have hp : L3.GraphForms p := by
      simp only [L3.GraphForms, hm]
      simp only [boundUnit, hm] at ok
      obtain ⟨w, hw, _⟩ := bindOk ok
      exact ⟨w, hw⟩
    apply graphUnitEq hm (sameData p [])
    intro d
    by_cases hd : d = r
    · subst d
      rw [rootClear p hm hp]
      unfold entryFailure
      rw [clearedRoot p hm]
      rfl
    · simp only [entryFailure, otherGraph p [] hm hd]

private theorem unitEq {r : DirId} (hm : p.main = .graph r)
    (hp : L3.GraphForms p) (hq : L3.GraphForms (withEntries p es)) :
    boundUnit (withEntries p es) = boundUnit p := by
  apply graphUnitEq hm (sameData p es)
  intro d
  by_cases hd : d = r
  · subst d
    rw [rootClear _ ((mainEq p es).trans hm) hq, rootClear p hm hp]
  · simp only [entryFailure, otherGraph p es hm hd]

private theorem typedUnitEq (pr : Modules.Params) (l3 : L3Params) {r : DirId}
    (hm : p.main = .graph r) : boundUnit (p.typed pr l3) = boundUnit p := by
  exact graphUnitEq hm ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩ (fun _ => rfl)

theorem programInventoryEq (pr : Modules.Params) (l3 : L3Params)
    (hu : (withEntries p es).unitModules = p.unitModules) :
    Inventory.ofProgram pr l3 (withEntries p es) = Inventory.ofProgram pr l3 p := by
  simp only [Inventory.ofProgram, Inventory.ofNominals, Program.nominals, nominalsFrom,
    moduleDecls, hu, (sameData p es).recordsOfEq, viewEq, ofEq, elaborateEq, stdEq]

private theorem updateRecords (rs : List (FileId × RecordView)) :
    { (withEntries p es) with records := rs } = withEntries { p with records := rs } es := by
  cases hm : p.main <;> simp [withEntries, hm]

private theorem typedEq (pr : Modules.Params) (l3 : L3Params)
    (hu : (withEntries p es).unitModules = p.unitModules)
    (hi : Inventory.ofProgram pr l3 (withEntries p es) = Inventory.ofProgram pr l3 p) :
    (withEntries p es).typed pr l3 = withEntries (p.typed pr l3) es := by
  have records : ((withEntries p es).typed pr l3).records = (p.typed pr l3).records := by
    have fill (f : FileId) (ms : List Modules.ModId) :
        fillDecl pr l3 (Inventory.ofProgram pr l3 p) (withEntries p es) f ms =
          fillDecl pr l3 (Inventory.ofProgram pr l3 p) p f ms := by
      funext d
      simp only [fillDecl, typedDeclEq]
    simp only [Program.typed, typedRecord, Program.readers, recordsEq, hu, hi,
      (sameData p es).recordsOfEq, fill]
    rfl
  change { (withEntries p es) with records := ((withEntries p es).typed pr l3).records } = _
  rw [records]
  exact updateRecords p es _

end EntryChange

open EntryChange in
theorem typedViewsEntryFree : TypedViewsEntryFree := by
  intro pr l3 p es
  dsimp only
  intro hp hq
  cases hm : p.main with
  | bundle rs =>
    have ht : (p.typed pr l3).main = .bundle rs := hm
    rw [bundle p es hm, bundle _ es ht]
    exact ⟨rfl, rfl, rfl⟩
  | graph r =>
    have hu := unitEq p es hm hp hq
    have modules : (Modules.withEntries p es).unitModules = p.unitModules := by
      simp only [Modules.Program.unitModules, hu]
    have hi := programInventoryEq p es pr l3 modules
    refine ⟨hi.symm, typedEq p es pr l3 modules hi, ?_⟩
    rw [typedUnitEq p pr l3 hm, typedUnitEq _ pr l3 ((mainEq p es).trans hm), hu]

end Kernel
