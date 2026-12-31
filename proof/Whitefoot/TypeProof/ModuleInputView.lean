module

public import Whitefoot.Modules.Selection
public import Whitefoot.TypeProof.Interfaces
public import Whitefoot.TypeProof.ReadCongruence

/-!
# A module's restricted input is a function of its comparison view (#1556)

The own records come from the view's records, erased. Selection reads the
view's graph data with the own graph's entries cleared, and every request
lies in the closure scope, whose interface records the view holds. No
premise on the records is needed: missing records, repeated keys and
unformed graphs are covered.
-/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (Program ModId FileId RecordView ScopeView closureScope withEntries)
open EntryChange (SameGraphData)

/-! ## Graph data -/

/-- The graphs of a program whose own graph's entries are cleared. -/
def clearedGraphs (main : Modules.Main) (gs : List (Modules.DirId × Modules.GraphRecord)) :
    List (Modules.DirId × Modules.GraphRecord) :=
  match main with
  | .bundle _ => gs
  | .graph r => gs.map fun x => if x.1 == r then (x.1, { x.2 with entries := [] }) else x

theorem withEntriesGraphs (p : Program) :
    (withEntries p []).graphs = clearedGraphs p.main p.graphs := by
  cases h : p.main <;> simp [withEntries, clearedGraphs, h]

/-- The row counts that bound the walk of `closureScope`. -/
def rowCounts (p : Program) : List Nat := p.graphs.map fun g => g.2.rows.length

theorem rowCountsWith (p : Program) (es : List Modules.EntryDecl) :
    rowCounts (withEntries p es) = rowCounts p := by
  unfold rowCounts withEntries
  split
  · rfl
  · simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro x _
    split <;> rfl

theorem sameGraphOf {x y : Program} (hh : x.host = y.host) (hs : x.stdRoot = y.stdRoot)
    (hm : x.main = y.main) (hg : x.graphs = y.graphs) : SameGraphData x y :=
  ⟨hh, hs, hm, fun d => by rw [hg], by simp only [Modules.walkFuel, hg]⟩

theorem sameGraphTrans {x y z : Program} (a : SameGraphData x y) (b : SameGraphData y z) :
    SameGraphData x z :=
  ⟨a.host.trans b.host, a.std.trans b.std, a.main.trans b.main,
    fun d => (a.atDir d).trans (b.atDir d), a.fuel.trans b.fuel⟩

theorem reachLoopEq {p q : Program} (h : SameGraphData q p) (k : Nat) :
    ∀ xs seen, Modules.reachLoop q k xs seen = Modules.reachLoop p k xs seen := by
  induction k with
  | zero => intro xs seen; cases xs <;> rfl
  | succ k ih =>
    intro xs seen
    cases xs with
    | nil => rfl
    | cons x xs => simp only [Modules.reachLoop, h.depsEq, ih]

theorem closureScopeEq {p q : Program} (h : SameGraphData q p) (hc : rowCounts q = rowCounts p)
    (m : ModId) : closureScope q m = closureScope p m := by
  unfold Modules.closureScope
  have rows : (q.graphs.map fun g => g.2.rows.length) = (p.graphs.map fun g => g.2.rows.length) := hc
  rw [rows, reachLoopEq h]

/-! ## The own view -/

/-- The own view of a module, read from its comparison view alone. -/
def ownOf (v : ScopeView) : ScopeView :=
  { main := v.main, stdRoot := v.stdRoot, host := v.host, graphs := clearedGraphs v.main v.graphs,
    records := v.records.map fun (f, r) => (f, r.map RecordView.untyped), interfaces := [] }

theorem ownView_of (p : Program) (m : ModId) :
    ownView (withEntries p []) m = ownOf (ScopeView.of closureScope p m) := by
  have g := EntryChange.sameData p []
  have hm : (withEntries p []).main = p.main := EntryChange.mainEq p []
  have hs : (withEntries p []).stdRoot = p.stdRoot := EntryChange.stdEq p []
  have hr : (withEntries p []).records = p.records := EntryChange.recordsEq p []
  simp only [ownView, ownOf, ScopeView.of, hm, hs, g.host, g.recordsOfEq, hr, withEntriesGraphs,
    List.map_nil]

/-- The program selection reads shares the graph data of the program. -/
theorem ownProgramData (p : Program) (m : ModId) :
    SameGraphData (ofView m (ownView (withEntries p []) m)).program p :=
  sameGraphTrans (y := withEntries p []) (sameGraphOf rfl rfl rfl rfl) (EntryChange.sameData p [])

theorem ownClosure (p : Program) (m : ModId) :
    closureScope (ofView m (ownView (withEntries p []) m)).program m = closureScope p m := by
  have c : rowCounts (ofView m (ownView (withEntries p []) m)).program = rowCounts p :=
    (show rowCounts (ofView m (ownView (withEntries p []) m)).program =
      rowCounts (withEntries p []) from rfl).trans (rowCountsWith p [])
  exact closureScopeEq (ownProgramData p m) c m

/-! ## Requests -/

theorem requests_reach (i : ModuleInput) {n : ModId} (hn : n ∈ i.requests) :
    n ∈ closureScope i.program i.target := by
  simp only [requests] at hn
  split at hn
  · obtain ⟨_, hf⟩ := List.mem_filter.mp hn
    simp only [Bool.and_eq_true] at hf
    exact List.contains_iff_mem.mp hf.2
  · exact (List.mem_filter.mp hn).1

theorem readView_congr (m : ModId) (v : ScopeView) {a b : FileId → Option RecordView}
    (h : ∀ n ∈ (ofView m v).requests, a n.interfaceFile = b n.interfaceFile) :
    readView m v a = readView m v b := by
  have hl : (ofView m v).requests.map (fun n => (n, a n.interfaceFile)) =
      (ofView m v).requests.map (fun n => (n, b n.interfaceFile)) :=
    List.map_congr_left fun n hn => by rw [h n hn]
  simp only [readView, hl]

theorem mapPairs {α β : Type} {xs ys : List α} {a b : α → β}
    (h : xs.map (fun x => (x, a x)) = ys.map (fun x => (x, b x))) : ∀ x ∈ xs, a x = b x := by
  induction xs generalizing ys with
  | nil => intro x hx; cases hx
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, hab⟩, rest⟩ := h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hab
      · exact ih rest z hz

theorem determined (p q : Program) (m : ModId)
    (hv : ScopeView.of closureScope p m = ScopeView.of closureScope q m) : read p m = read q m := by
  have own : ownView (withEntries p []) m = ownView (withEntries q []) m := by
    rw [ownView_of, ownView_of, hv]
  have hi : (closureScope p m).map (fun n => (n, (p.records.lookup n.interfaceFile).map (·.forModule n))) =
      (closureScope q m).map (fun n => (n, (q.records.lookup n.interfaceFile).map (·.forModule n))) :=
    congrArg ScopeView.interfaces hv
  unfold read
  rw [own]
  congr 1
  apply readView_congr
  intro n hn
  have r : n ∈ closureScope (ofView m (ownView (withEntries q []) m)).program m :=
    requests_reach _ hn
  rw [ownClosure] at r
  have same := congrArg (Option.map RecordView.untyped) (mapPairs hi.symm n r)
  rw [erased_projection, erased_projection] at same
  exact same.symm

end Kernel.L3.ModuleInput

namespace Kernel

theorem moduleInputDetermined : ModuleInputDetermined :=
  fun p q m hv => L3.ModuleInput.determined p q m hv

/-- Chapter 6's judgments read only the comparison scope. -/
theorem moduleInputReadsOnly (pr : Modules.Params) (l3 : L3Params) :
    ∀ j ∈ chapter6Judgments pr l3, Modules.ReadsOnly Modules.closureScope j :=
  L3.ModuleInput.readsOnly_of moduleInputDetermined pr l3

end Kernel
