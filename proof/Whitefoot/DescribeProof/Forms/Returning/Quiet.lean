import Whitefoot.DescribeProof.Forms.Returning.Points
import Whitefoot.DescribeProof.Forms.Simple

/-!
# The rows of a return that evaluate nothing (part L8, #2124)

A return or a propagated failure out of an atomic block goes on past the
block's completion by rows of its own [SHARE-2]: phase 13 ends the statement's
binding, phase 14 joins the calls the activation started and phase 9 releases
what is in scope. `later_edges` gives the edge of each, whose only acts are the
releases, and `past_takes` the row of phase 13.
-/

namespace Kernel

namespace FormsProof

open DescribeProof.Formed

theorem early9 : (leavePhase 0 ≤ 9) = False := eq_false (by decide)

theorem early14 : (leavePhase 0 ≤ 14) = False := eq_false (by decide)

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {name : String} {pos : SPos} {caller : Option ActId} {s : Tree} {rd : ActReads σ} {fuel : Nat}

theorem past_edges (kind : (testKind? s).getD s.prod = "return_stmt" ∨ (testKind? s).getD s.prod = "let_stmt") :
    stmtEdges prm sp src fn ⟨name, pos, 13, caller⟩ s rd fuel =
      mkEdge fn ⟨name, pos, 13, caller⟩ [] 0 (some ((pos, if startsWhole fn.body then 14 else 9), [])) [] none [] := by
  have quiet : ((if startsWhole fn.body then 14 else 9) == 4) = false := by split <;> rfl
  rcases kind with kind | kind <;>
    simp only [stmtEdges, early13, kind, leavesVia, Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, quiet, Bool.false_eq_true, ↓reduceIte]

theorem joining_edges : stmtEdges prm sp src fn ⟨name, pos, 14, caller⟩ s rd fuel =
    mkEdge fn ⟨name, pos, 14, caller⟩ [] 0 (some ((pos, 9), [])) [] none [] := by
  have quiet : (9 == 4) = false := rfl
  simp only [stmtEdges, early14, leavesVia, Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, quiet, Bool.false_eq_true, ↓reduceIte]

/-- The acts of a return's releases at the point `pt`:
each value it releases is consumed [STOR-3]. -/
def releasingActs (prm : RowParams) (fn : SourceFn) (pt : SourcePt) (s : Tree) : List (Act σ) :=
  (releasedRoots prm pt (returnScope posInfo fn s pt.pos pt.phase [])).map fun r =>
    .write r [] .consumed s!"{pt.pos}.{pt.phase} {s!"{r} released"}"

theorem releasing_edges
    (owes : (prm.release ⟨name, pos, 9, caller⟩ ([], 0)
      (returnScope posInfo fn s pos 9 (takenAt prm src fn.name fn.body s pos 9))).isEmpty = false) :
    stmtEdges prm sp src fn ⟨name, pos, 9, caller⟩ s rd fuel =
      mkEdge fn ⟨name, pos, 9, caller⟩ [] 0 (some ((pos, 4), []))
        (releasingActs prm fn ⟨name, pos, 9, caller⟩ s) none [] := by
  have four : (4 == 4) = true := rfl
  simp only [stmtEdges, early9, leavesVia, owes, Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, four, Bool.false_eq_true, ↓reduceIte]
  rfl

end Edges

section Rows

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {name : String} {pos : SPos} {caller : Option ActId}
  {acc : List RowEvent}

/-- Past the completion of the block it leaves, a return or a propagated
failure goes on to join or to release. -/
theorem past_takes (row : AtPoint R src m s f st0 strand fn ⟨name, pos, 13, caller⟩ pi rd fuel)
    (kind : pi.stmt.prod = "return_stmt" ∨ pi.stmt.prod = "let_stmt")
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 13, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 13, caller⟩ pi rd fuel a.store acc := by
  cases test : testKind? pi.stmt with
  | some t =>
    refine absurd ?_ row.some_
    rcases testKind_cases test with rfl | rfl <;> simp only [stmtEdges, early13, test, Option.getD_some, ↓reduceIte]
  | none =>
    refine jump_takes row (hidden := []) (target := some ((pos, if startsWhole fn.body then 14 else 9), []))
      (fun _ h => by cases h) (past_edges (by rw [test]; exact kind)) ?_ begun
    rcases kind with kind | kind <;> simp only [stmtRow, early13, kind, ↓reduceIte]

end Rows

end FormsProof

end Kernel
