module

public import Whitefoot.DescribeProof.Forms.Landing
public import Whitefoot.DescribeProof.Forms.Params
public import Whitefoot.ReadRecords.Derived
public import Whitefoot.DescribeProof.RootTypes.Roots

/-!
# Reading saved results on the way out (#2124)

At the next point of a return, the first access can read a saved return
value but cannot take the result of a call. The exit names at that point
are the same as before the jump or join, even for a list of results.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.FirstReads

-- Shared with the return rows of #2124 (Values and Direct).
abbrev returnedSlot (act : ActId) (pos : SPos) (i : Nat) : Place := Place.binding act (hiddenName s!"ret{i}" pos)

/-- Even a function that declares a list of results has a first result.
Its identifier is the first child, so `readFn` keeps it. -/
theorem results_present {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading source prm sp bound) {fn : SourceFn} (mem : fn ∈ source.fns) :
    fn.results ≠ [] := by
  obtain ⟨ks, rfl, decl⟩ := fn_derived reads mem
  obtain ⟨pr, prod, shape⟩ := ReadTrees.shapes_kids (n := "fn_decl") decl.shapes
  have required : ReadRecords.onRhs "fn_decl" (ReadRecords.needs (fun _ => false)
      (· == "result_binding")) = true := by decide +kernel
  rcases ReadRecords.needs_kid shape (ReadRecords.onRhs_of required prod) with
    ⟨_, _, _, no, _⟩ | ⟨q, fields, inside, eq⟩
  · cases no
  obtain rfl : q = "result_binding" := beq_iff_eq.1 eq
  have binding := ReadTrees.shapes_kid (n := "fn_decl") decl.shapes inside
  obtain ⟨p, found, form⟩ := ReadTrees.shapes_kids binding
  have rhs : p.rhs = .seq [.term .ident, .term (.fixed ":"), .ref "rtype"] :=
    DeliveryProof.rhs_of (n := "result_binding") (by decide +kernel) found
  rw [rhs] at form
  obtain ⟨tok, rest, kids, _⟩ := ReadRecords.seq_term form
  apply List.ne_nil_of_mem (a := tok.text)
  apply List.mem_filterMap.2
  refine ⟨.node "result_binding" fields, List.mem_filter.2 ⟨inside, rfl⟩, ?_⟩
  rw [kids]
  rfl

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
    have no : "#" ++ s!"ret{0}" = "#" ++ "result" := RootTypes.binder_name (Root.binding.inj eq).2
    have left : ("#" ++ s!"ret{0}").toList = '#' :: 'r' :: 'e' :: 't' :: (toString 0).toList := by
      show ("#" ++ ("ret" ++ toString 0)).toList = _
      rw [String.toList_append, String.toList_append, show "#".toList = ['#'] by decide,
        show "ret".toList = ['r', 'e', 't'] by decide] <;> rfl
    have chars := congrArg String.toList no
    rw [left, show ("#" ++ "result").toList = ['#', 'r', 'e', 's', 'u', 'l', 't'] by decide +kernel] at chars
    exact absurd (congrArg (fun l => l[3]?) chars) (by simp)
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
  refine row_begins reads plain (by rcases to_ with eq | eq | eq | eq <;> rw [eq] <;> decide)
    (by rcases to_ with eq | eq | eq | eq <;> rw [eq] <;> decide)
    (by rcases to_ with eq | eq | eq | eq <;> rw [eq] <;> decide) ?_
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
  · simp only [stmtRow, four, show (leavePhase 0 ≤ 4) = False by decide, ↓reduceIte]
    exact saved _
  · simp only [stmtRow, nine, show (leavePhase 0 ≤ 9) = False by decide, ↓reduceIte]
    split
    · exact saved _
    · trivial
  · simp only [stmtRow, twelve, show (leavePhase 0 ≤ 12) = False by decide, ↓reduceIte]
    trivial
  · simp only [stmtRow, fourteen, show (leavePhase 0 ≤ 14) = False by decide, ↓reduceIte]
    split <;> trivial

end Kernel.FormsProof
