import Whitefoot.DescribeProof.InPlaceSteps
import Whitefoot.DescribeProof.Forms.Routes

/-!
# The exit of a row that calls an operation (#2192)

A call on an exit edge has two transfers. The first stops at the
operation result. The second takes the remaining acts to the exit,
including the construction of a propagated failure when present.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof
open _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st : State (R.setting src)} {inputs : SValuation → Prop}

theorem operation_exit (h : Here R src m prior s f strand fn s0 st inputs)
    (accepts : R.Accepts src) (reads : R.Reads src)
    {e : SymEdge (R.setting src)} {x : SymExit} {c : SymCall (R.setting src)}
    (mem : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (leaves : e.exit = some x) (called : e.call = some c) :
    SymCode.into (R.symbolic src) e.callPoint = .continuation (SPt.of f.point) e.acts c.info [] ∧
    ∃ y ∈ (R.symbolic src).exits, { y.point with tag := "" } = SPt.of f.point ∧ y.value = x.value ∧
      SymCode.into (R.symbolic src) y.point = .step e.callPoint c.after := by
  obtain ⟨hf, source, listed, live⟩ := edge_reached accepts reads h.caller h.state h.fn_ mem
  have ending : e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) fn := by
    refine List.mem_filter.2 ⟨?_, live⟩
    rw [fnEdges_eq]
    exact List.mem_filter.2 ⟨listed, by rw [leaves]; rfl⟩
  let y : ExitPoint (R.setting src) :=
    { point := { SPt.of e.src with tag := s!"exit {e.k}" }, value := x.value, info := x.info,
      arrive := e.arrive none }
  let steps : List (SPt × Into (R.setting src) SPt) :=
    [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info []), (y.point, .step e.callPoint c.after)]
  have made : e.exitPoints = some (steps, y) := by
    unfold SymEdge.exitPoints
    rw [leaves, called]
    rfl
  have into : ∀ p i, (p, i) ∈ steps → SymCode.into (R.symbolic src) p = i := by
    intro p i step
    refine into_entry (table_nodup R src reads) ?_
    rw [symbolic_table]
    refine List.mem_flatMap.2 ⟨fn, hf, ?_⟩
    show _ ∈ (partOf R src fn).table
    obtain ⟨settled, sig, entry, table, _⟩ := part_built R src reads fn hf
    rw [table, buildFn_table _ _ _ fn settled entry]
    exact List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, List.mem_filterMap.2 ⟨e, ending, made⟩, step⟩)
  rw [← source]
  refine ⟨into _ _ List.mem_cons_self, y, ?_, ?_, rfl, into _ _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · rw [symbolic_exits]
    refine List.mem_flatMap.2 ⟨fn, hf, ?_⟩
    show _ ∈ (partOf R src fn).exits
    obtain ⟨settled, exits⟩ := part_exits R src fn
    obtain ⟨sig, entry, _⟩ := reads.entry fn hf
    rw [exits]
    unfold buildFn
    rw [entry]
    exact List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨e, ending, made⟩, rfl⟩
  · have plain : e.src.caller = none := by rw [source]; exact h.caller
    dsimp only [y]
    rw [SPt.of_plain plain]
    rfl

end Kernel.DescribeProof.InPlaceCalls
