module

public import Whitefoot.DescribeProof.Forms.Landing
public import Whitefoot.DescribeProof.Forms.Params
public import Whitefoot.ReadRecords.Derived
public import Whitefoot.DescribeProof.Forms.Returning.Filled

/-!
# Reading saved results on the way out (#2124)

At the next point of a return, the first access can read a saved return
value but cannot take the result of a call. The exit names at that point
are the same as before the jump or join, even for a list of results.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.FirstReads

/-- Even a function that declares a list of results has a first result.
Its identifier is the first child, so `readFn` keeps it. -/
theorem results_present {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading source prm sp bound) {fn : SourceFn} (mem : fn ∈ source.fns) :
    fn.results ≠ [] := by
  obtain ⟨ks, rfl, readable⟩ := fn_derived reads mem
  have shapes : Shapes (.ref "fn_decl") [.node "fn_decl" ks] := readable.shapes
  obtain ⟨p, kids, eq, found, inner⟩ := DeliveryProof.inv_ref shapes
  obtain rfl : ks = kids := (Tree.node.inj (List.cons.inj eq).1).2
  obtain ⟨_, _, _, no, _⟩ | ⟨q, cs, inside, same⟩ := ReadRecords.needs_kid inner
    (ReadRecords.onRhs_of (q := "fn_decl") (test := ReadRecords.needs (fun _ => false) (· == "result_binding"))
      (by decide +kernel) found)
  · exact absurd no Bool.false_ne_true
  obtain rfl : q = "result_binding" := eq_of_beq same
  obtain ⟨_, _, leaf, _⟩ | ⟨q, us, node, _, binding⟩ := ReadRecords.kid_of inner _ inside
  · cases leaf
  obtain ⟨rfl, rfl⟩ := Tree.node.inj node
  obtain ⟨p, kids, eq, found, inner⟩ := DeliveryProof.inv_ref binding
  obtain rfl : cs = kids := (Tree.node.inj (List.cons.inj eq).1).2
  rw [DeliveryProof.rhs_of (n := "result_binding") (e := .seq [.term .ident, .term (.fixed ":"), .ref "rtype"])
    (by decide +kernel) found] at inner
  obtain ⟨tok, rest, rfl, _⟩ := ReadRecords.seq_term inner
  have written : tok.text ∈ writtenResultNames (.node "fn_decl" ks) :=
    List.mem_filterMap.2 ⟨_, List.mem_filter.2 ⟨inside, beq_iff_eq.2 rfl⟩, rfl⟩
  intro none_
  have empty := (slotNames_length (writtenResultNames (.node "fn_decl" ks))).symm.trans (congrArg List.length none_)
  exact List.ne_nil_of_mem written (List.eq_nil_of_length_eq_zero empty)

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
    have same : "#" ++ ("ret" ++ toString (0 : Nat)) = "#" ++ "result" :=
      RootTypes.binder_name (Root.binding.inj eq).2
    have chars : ("#" ++ ("ret" ++ toString (0 : Nat))).toList[3]? = ("#" ++ "result").toList[3]? := by rw [same]
    rw [String.toList_append, String.toList_append, String.toList_append, show "#".toList = ['#'] by decide,
      show "ret".toList = ['r', 'e', 't'] by decide,
      show "result".toList = ['r', 'e', 's', 'u', 'l', 't'] by decide] at chars
    change some 't' = some 's' at chars
    exact absurd chars (by decide)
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

end Kernel.FormsProof
