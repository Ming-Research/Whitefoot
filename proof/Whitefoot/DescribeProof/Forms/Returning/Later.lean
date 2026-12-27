import Whitefoot.DescribeProof.Forms.Landing
import Whitefoot.DescribeProof.Forms.Returning.Back
import Whitefoot.DescribeProof.Forms.Returning.Filled

/-!
# Reading saved results on the way out (#2124)

At the next point of a return, the first access can read a saved return
value but cannot take the result of a call. The exit names at that point
are the same as before the jump or join, even for a list of results.
-/

namespace Kernel.FormsProof

open DescribeProof DescribeProof.FirstReads

variable {R : Reader} {src : SourceProgram} {fn : SourceFn} {s0 : Tree} {pt : SourcePt}

private theorem take_saved (prm : RowParams) (fn : SourceFn) (act : ActId) (pos : SPos)
    (present : fn.results ≠ []) (k : List Held → Row SourcePt) :
    Begins (fun r => r ≠ .binding act (hiddenName "result" pos))
      (takeHeld ((((List.range fn.results.length).map (returnedSlot act pos)).zip
        (List.range fn.results.length)).map fun (p, i) => (p, prm.copyResult fn i)) k) := by
  obtain ⟨n, count⟩ : ∃ n, fn.results.length = n + 1 := by
    cases eq : fn.results with
    | nil => exact absurd eq present
    | cons => exact ⟨_, rfl⟩
  have apart : (returnedSlot act pos 0).root ≠ .binding act (hiddenName "result" pos) := by
    intro eq
    have no : "#" ++ "ret0" = "#" ++ "result" := RootTypes.binder_name (Root.binding.inj eq).2
    exact absurd no (by decide +kernel)
  rw [count, List.range_succ_eq_map, List.map_cons, List.zip_cons_cons, List.map_cons, takeHeld]
  dsimp only
  cases prm.copyResult fn 0 with
  | none => trivial
  | some b => cases b <;> exact apart

/-- The only successors that carry saved return values within this group. -/
def ReturnTarget (phase : Nat) : Prop := phase = 4 ∨ phase = 9 ∨ phase = 12 ∨ phase = 14

theorem ReturnTarget.late (h : ReturnTarget pt.phase) :
    [4, 9, 12, 13, 14].contains pt.phase = true := by
  rcases h with eq | eq | eq | eq <;> rw [eq] <;> decide

theorem return_begins (reads : R.Reads src) (plain : pt.caller = none)
    (found : (R.source src).fn? pt.fn = some fn) (mem : fn ∈ (R.source src).fns)
    (stands : stmtAt fn.body pt.pos = some s0) (to_ : ReturnTarget pt.phase) (act : ActId) :
    Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) (Code.rowAt (R.code src) pt act) := by
  refine row_begins reads plain (by rcases to_ with eq | eq | eq | eq <;> rw [eq] <;> decide) ?_
  have listed : listStage? (R.params src) (R.source src) pt.fn s0.stmt pt.phase = none := by
    rcases to_ with eq | eq | eq | eq <;> simp [listStage?, eq]
  obtain ⟨pi, rd, fuel, written, read⟩ : ∃ pi rd fuel written,
      ReadAt (R.params src) (R.stateParams src) (R.source src) fn pt s0 pi rd fuel written := by
    cases move : partMove? (scopeAt fn pt.pos) s0.stmt with
    | none =>
      obtain ⟨pi, read⟩ := statement_row (sp := R.stateParams src) plain found stands listed move
      exact ⟨pi, _, _, _, read⟩
    | some pm =>
      exact moved_row plain found stands listed move
        (by rcases to_ with eq | eq | eq | eq <;> rw [eq] <;> decide)
        (by rcases to_ with eq | eq | eq | eq <;> rw [eq] <;> decide)
  rw [read.row]
  have saved := take_saved (R.params src) fn act pt.pos (results_present reads mem)
  rcases to_ with four | nine | twelve | fourteen
  · simp only [stmtRow, four, early4, ↓reduceIte]
    exact saved _
  · simp only [stmtRow, nine, early9, ↓reduceIte]
    split
    · exact saved _
    · trivial
  · simp only [stmtRow, twelve, show (leavePhase 0 ≤ 12) = False by decide, ↓reduceIte]
    trivial
  · simp only [stmtRow, fourteen, early14, ↓reduceIte]
    split <;> trivial

variable {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt} {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- A jump or join changes neither the stored results nor their names. -/
theorem Here.saved_next (h : Here R src m prior s f strand fn s0 st0 inputs)
    (reads : R.Reads src) (late : [4, 9, 12, 13, 14].contains f.point.phase = true)
    (plain : pt.caller = none) (name : pt.fn = f.point.fn) (pos : pt.pos = f.point.pos)
    (to_ : ReturnTarget pt.phase) (v : SValuation) (hold : inputs v)
    (covers : CoversUnder (R.setting src) st0 (R.reading src m prior s f) v) :
    slotsAgree (R.setting src) st0 v (R.reading src m prior s f) f.readAct
      (hiddenSlots (R.params src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) pt f.act) pt
        f.readAct) = true := by
  have found : (R.source src).fn? pt.fn = some fn := by rw [name]; exact h.fn_
  have begins := return_begins reads plain found h.mem (s0 := s0) (by rw [pos]; exact h.stands) to_ f.act
  apply returned_agree found (ReturnTarget.late to_)
  · rw [h.own]
    exact begins
  intro y there named at_ i lt value got
  rw [pos] at got
  exact h.slot_content (slot_listed h.fn_ late there (named.trans name) (at_.trans pos) lt) got v hold covers

end Kernel.FormsProof
