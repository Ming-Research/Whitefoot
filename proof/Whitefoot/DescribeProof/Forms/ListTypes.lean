import Whitefoot.DescribeProof.Forms.ListArrival
import Whitefoot.DescribeProof.Forms.SecondStatement
import Whitefoot.DescribeProof.Forms.HeldOffsets

/-!
# The source of an object argument in a returned list (#2122)

Treat one expression as the single expression of a return for the
operand rewrite. Its type and that of its argument still come from
the original return at the same position.
-/

namespace Kernel.FormsProof.ListStage

open DescribeProof DescribeProof.RootTypes StateProof

variable {σ : StateSetting} {prm : RowParams} {src : Source} {sp : SourceStateParams σ}
  {fn : SourceFn} {pt : SourcePt} {s0 e value stmt : Tree} {es : List Tree} {i : Nat}
  {second : Bool} {rd : ActReads σ} {written : Tree → Tree} {gone : List String} {op : ObjectOp}

/-- The singleton return used by the operand rewrite. -/
private theorem singleton_row (W : Written e) :
    RowKids e (.node "return_stmt" [e]) := .returns _ (by simp [W.prod])

theorem ValueRow.source_call
    (form : ValueRow (actReads prm sp src fn pt) pt.pos s0.stmt e second stmt rd written value gone)
    (W : Written e) {ck' : List Tree} (call : value.kids = [.node "call" ck']) :
    ∃ ck t, Restated prm src written (.node "return_stmt" [e]) t e value ck ck' ∧
      rd.exprTy value = sp.exprTy fn pt.pos e ∧
      ∀ y ∈ gone, ∃ x, y = binderName x pt.pos ∧ rd.names.lookup x = some y ∧
        (∃ a ∈ argumentsOf ck, (movedPart? a).isSome = true) ∧
        (moveOf x ∈ argumentsOf ck' ∨
          (∃ b ∈ argumentsOf ck', Borrowing b) ∧ ∃ a ∈ argumentsOf ck, Borrowing a) := by
  have kids := singleton_row W
  cases form with
  | direct =>
    exact ⟨ck', _, restated_own prm src kids W (by rw [kids.rows]; exact List.mem_cons_self) call,
      rfl, fun _ mem => absurd mem List.not_mem_nil⟩
  | held move moves later =>
    have mem : (rowExprs move.stmt).headD e ∈ rowExprs move.stmt := by
      obtain ⟨ops, shape, _⟩ := moved_written moves kids.rows W
      have moved : RowKids (withOperands e ops) move.stmt := by
        rw [shape]
        refine kids.moved W.prod fun c eq => ?_
        rw [eq]
        exact withOperands_one c ops
      rw [moved.rows]
      exact List.mem_cons_self
    obtain ⟨ck, same, part, held⟩ := restated_moved prm src moves kids W mem call
    refine ⟨ck, _, same, ?_, fun y there => ?_⟩
    · change sp.exprTy fn pt.pos (move.written _) = _
      rw [same.back]
    · rw [PartMove.names, List.map_map] at there
      obtain ⟨z, inside, rfl⟩ := List.mem_map.1 there
      exact ⟨z.1, rfl, held_lookup pt.pos inside, part, held z inside⟩

private theorem object_call {as : List Tree} (object : objectOf prm src e = some (op, as)) :
    ∃ ck, e.kids = [.node "call" ck] ∧ as = argumentsOf ck := by
  unfold objectOf at object
  split at object
  · next ck kids =>
    split at object
    · cases object
    · split at object
      · cases object
        exact ⟨ck, kids, rfl⟩
      · cases object
  · cases object

/-- The source's call makes the object that the statement read makes. -/
private theorem original_object {s t e' : Tree} {ck ck' : List Tree} (same : Restated prm src written s t e e' ck ck')
    (object : objectOf prm src e' = some (op, argumentsOf ck')) : objectOf prm src e = some (op, argumentsOf ck) := by
  rw [same.call] at object
  rw [same.source]
  unfold objectOf at object ⊢
  simp only [Tree.kids, same.leaf, same.resolved] at object ⊢
  split at object
  · cases object
  · next plain =>
    rw [ite_eq_right plain]
    split at object
    · cases object
      rfl
    · cases object
/-- A type each handle is of ranges over no integers and has no variants. -/
private theorem handle_typed {σ : StateSetting} (laws : StateLaws σ) {ty : σ.Ty} (typed : ∀ o, σ.typed (.handle o) ty = true)
    (o : ObjId) : typedHeld σ (.owned (.handle o)) ty = true := by
  have plain : inTypeRange σ (.owned (.handle o)) ty = true := by
    unfold inTypeRange
    split
    · next lo hi range =>
      obtain ⟨_, _, _, is, _⟩ := laws.ranges _ _ _ _ (typed o) range
      cases is
    · next variants =>
      obtain ⟨_, _, _, is, _⟩ := laws.variants _ _ _ (typed o) variants
      cases is
    · rfl
  unfold typedHeld
  rw [plain, Bool.true_and]
  exact typed o

variable {R : Reader} {program : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {st0 : State (R.setting program)} {inputs : SValuation → Prop}

/-- A one-argument object operation that holds a part cannot also have
a borrowing argument. Every held binding is consumed by that argument. -/
theorem object_types (h : Here R program m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts program) (reads : R.Reads program) (laws : StateLaws (R.setting program))
    (at_ : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e) {rd : ActReads (R.setting program)}
    (form : ValueRow (actReads (R.params program) (R.stateParams program) (R.source program) fn f.point)
      f.point.pos s0.stmt e second stmt rd written value gone) {a : Tree}
    (object : objectOf (R.params program) (R.source program) value = some (op, [a])) :
    (∃ ak, a = .node "atom" ak) ∧ (f.point.pos, written (atomExpr a)) ∈ typedExprs fn ∧
    (∀ ty, rd.exprTy value = some ty → ∀ o, typedHeld (R.setting program) (.owned (.handle o)) ty = true) ∧
    (listedValues (R.params program) (R.source program) f.point.pos (scopeAt fn f.point.pos) es)[i]? =
      some (stageName f.point "object") ∧
    ∀ y ∈ gone, ∃ x, y = binderName x f.point.pos ∧ rd.names.lookup x = some y ∧ a = moveOf x := by
  obtain ⟨ret, exprs, _⟩ := stage (pt := f.point) (s0 := s0) at_
  have inside : e ∈ rowExprs s0.stmt := by
    simp only [rowExprs, ret, exprs]
    exact List.mem_of_getElem? item
  obtain ⟨named, other⟩ := row_named inside
  have W := row_written (root_of (stmt_derived reads h.mem h.stands)) inside
  obtain ⟨ck', call, one⟩ := object_call object
  have obj := object
  rw [one] at obj
  obtain ⟨ck, t, same, types, left⟩ := form.source_call W call
  have made := original_object same obj
  obtain ⟨typed, operands⟩ := FormsProof.object_argument reads h.mem (h.listed accepts reads).2.2 h.stands
    named other inside made
  have args := same.args
  rw [← one, List.map_singleton] at args
  refine ⟨node_of (same.atoms a (by rw [← one]; exact List.mem_cons_self)) (by decide), ?_, ?_, ?_, ?_⟩
  · rw [same.exprs]
    exact (operands _ (by rw [← args]; exact List.mem_cons_self)).2
  · intro ty is
    rw [types] at is
    rw [← args] at made
    exact handle_typed laws (reads.types.objects fn h.mem _ typed op _ ty made is).1
  · have name := value_name h accepts reads laws at_ item form
    rw [made] at name
    exact name
  · intro y gone_
    obtain ⟨x, eq, found, ⟨p, part, moved⟩, what⟩ := left y gone_
    refine ⟨x, eq, found, ?_⟩
    rcases what with moves | ⟨_, b, borrows, borrow⟩
    · rw [← one] at moves
      exact (List.mem_singleton.1 moves).symm
    · rw [← args] at part borrows
      rw [List.mem_singleton.1 part] at moved
      rw [List.mem_singleton.1 borrows] at borrow
      obtain ⟨amp, q, kids⟩ := borrow
      simp [movedPart?, kids] at moved

end Kernel.FormsProof.ListStage
