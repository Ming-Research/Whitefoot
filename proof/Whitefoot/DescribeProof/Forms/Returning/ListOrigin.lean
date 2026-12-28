import Whitefoot.DescribeProof.Forms.Returning.Resuming
import Whitefoot.DescribeProof.EntryCalls

/-!
# Incoming edges of a staged return (#2124)

Phase 17 comes only from the final element. At a return statement the
higher phases also come only from the list, even though other statements
use those numbers for tests.
-/

namespace Kernel.FormsProof

open DescribeProof
open DescribeProof.Formed (prodAt edge_at live_edge)

theorem list_origin {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {fn : SourceFn} {pt : SourcePt} {e : SymEdge σ}
    (he : e ∈ symEdgesOf prm sp src fn pt) (live : e.exit = none)
    (later : e.dst.phase = 17 ∨ 20 ≤ e.dst.phase ∧ prodAt fn.body e.dst.pos = some "return_stmt") :
    ∃ s0 es i second, stmtAt fn.body pt.pos = some s0 ∧
      listStage? prm src fn.name s0.stmt pt.phase = some (es, i, second) ∧
      ListTarget pt es.length i e.dst.pos e.dst.phase ∧
      e ∈ listEdges prm sp src fn pt (actReads prm sp src fn pt) (s0.stmt.tokens.length * 4 + 8) es i second := by
  have excluded : ∀ {q}, RootTypes.Lands fn.body q e.dst.pos e.dst.phase → False := by
    intro q lands
    exact later.elim lands.2.1 fun h => lands.2.2.1 h.1 h.2
  unfold symEdgesOf at he
  split at he
  · cases he
  · next s0 hs =>
    dsimp only at he
    have prod : prodAt fn.body pt.pos = some s0.stmt.prod := by simp [prodAt, hs]
    split at he
    · next es i second stage =>
      exact ⟨s0, es, i, second, hs, stage, list_target hs e he live, he⟩
    · split at he
      · exact (excluded (RootTypes.stmtEdges_land (pt := pt) prm sp src s0.stmt _ _ prod e he live)).elim
      · next m moves =>
        have prod' : prodAt fn.body pt.pos = some m.stmt.prod :=
          prod.trans (congrArg some (Formed.partMove_prod moves).symm)
        split at he
        · split at he
          · cases List.mem_singleton.1 he
            have bad : (11 : Nat) = 17 ∨ 20 ≤ 11 := later.imp_right And.left
            omega
          · cases he
        · split at he
          · obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
            have alive : e0.exit = none := by split at live <;> exact live
            have lands := RootTypes.stmtEdges_land (pt := { pt with phase := 0 }) prm sp src m.stmt _ _ prod'
              e0 mem alive
            apply False.elim
            apply excluded (q := { pt with phase := 0 })
            split <;> exact lands
          · exact (excluded (RootTypes.stmtEdges_land (pt := pt) prm sp src m.stmt _ _ prod' e he live)).elim

theorem Here.packing_return {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
    (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (phase : f.point.phase = 17) :
    s0.stmt.prod = "return_stmt" ∧ 2 ≤ (s0.stmt.kids.filter (·.prod == "expr")).length := by
  obtain ⟨e, he, dst⟩ := h.incoming_edge accepts reads laws (by omega)
  obtain ⟨mem, live⟩ := live_edge he
  obtain ⟨t, es, i, second, hs, stage, target, _⟩ :=
    list_origin (edge_at _ _ _ fn mem).1 live (.inl (by rw [dst]; exact phase))
  rw [← target.1, dst, h.stands] at hs
  cases Option.some.inj hs
  obtain ⟨kind, rfl, many, _⟩ := EntryCalls.stage_facts stage
  exact ⟨kind, many⟩

end Kernel.FormsProof
