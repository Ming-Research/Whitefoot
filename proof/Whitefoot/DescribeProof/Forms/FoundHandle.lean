import Whitefoot.DescribeProof.Forms.AtomicPhases
import Whitefoot.DescribeProof.Forms.Plain
import Whitefoot.DescribeProof.Forms.Walks

/-!
# The handle read by a successful begin (part L8, #2123)

The realized header has one target. Recover its walk and read before
the row writes the binding, and the block entry it will go on to after
the wait. The single target is a hypothesis about this execution.
-/

namespace Kernel.FormsProof

open DescribeProof

theorem found_handle {prm : RowParams} {src : Source} {fn : SourceFn} {pt : SourcePt}
    {act : ActId} {s0 p : Tree} {x : String} {r : StrandReach} {s t : Store}
    {evs : List RowEvent} {o : ObjId} {hd : Atomic} {next : SourcePt}
    (plain : r.redirect = []) (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (first : pt.phase = 0) (kind : s0.stmt.prod = "atomic_stmt")
    (single : atomicTargets s0.stmt = [(x, p)])
    (ran : execRow r (sourceRowOf prm src posInfo pt act) s [] = .ok t evs (.atomicBegin o hd next)) :
    ∃ entry : Arrival, enterWith fn.body pt.pos 0 = some entry ∧
      next = { fn := pt.fn, pos := entry.1.1, phase := entry.1.2 } ∧
      ∃ u events place, Passes (P := SourcePt) r s
          (withPlace prm src act (scopeAt fn pt.pos) (s0.stmt.tokens.length * 4 + 8) p) (.gives u events place) ∧
        ({ kind := .read, place } : Access).defined u r.holding = true ∧
        u.get? place = some (.owned (.handle o)) ∧
        let d := Place.binding act (binderName x (pt.pos ++ [0]))
        u.put d (some (.ref ⟨.state o, []⟩)) = some t ∧
        evs = events ++ [.access { kind := .read, place } none] ++
          RowEvent.ofWrite { kind := .write, place := d } d (.ref ⟨.state o, []⟩) := by
  obtain ⟨pi, info, stmt, scope, fuels, _⟩ := position_info stands
  have stage : listStage? prm src pt.fn s0.stmt pt.phase = none := by simp [listStage?, kind]
  simp only [sourceRowOf, sourceRowWith, caller, fn_, info, stmt, scope, stage, Opening.whole_atomic kind] at ran
  simp only [stmtRow, first, Formed.early0, stmt, kind, scope, fuels, ↓reduceIte, single,
    List.length_singleton, atomicChoice] at ran
  cases ro : prm.readOnlyTarget src pt 0 with
  | none => rw [ro] at ran; cases ran
  | some b =>
    rw [ro] at ran
    cases entered : enterWith fn.body pt.pos 0 with
    | none => rw [entered] at ran; cases ran
    | some entry =>
      rw [entered] at ran
      simp only [List.map_cons, List.map_nil, withHandles] at ran
      obtain ⟨fin, walk, passes⟩ := ends_place (P := SourcePt) (r := r) prm src act (scopeAt fn pt.pos)
        (s0.stmt.tokens.length * 4 + 8) p s
      cases fin with
      | stops why =>
        simp only [Walks] at walk
        rw [walk] at ran
        cases ran
      | gives u events place =>
        simp only [Walks] at walk
        rw [walk, List.nil_append] at ran
        have same : ∀ q : Place, q.redirectBy r.redirect = q := by intro q; rw [plain]; rfl
        rw [execRow] at ran
        simp only [same] at ran
        split at ran
        · rename_i held defined got
          split at ran
          · simp only [withHandles, List.getElem?_cons_zero, List.zip_cons_cons, List.zip_nil_left,
              List.map_cons, List.map_nil, writeAll, execRow, same] at ran
            split at ran
            · rename_i stored _ put
              cases ran
              exact ⟨entry, rfl, rfl, u, events, place, passes, defined, got, put, rfl⟩
            · cases ran
          · cases ran
        · cases ran

end Kernel.FormsProof
