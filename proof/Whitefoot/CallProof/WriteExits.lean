module

public import Whitefoot.CallProof.WriteCompletion
public import Whitefoot.DescribeProof.Formed.Entered

/-! # The row after a call that ends a block [FN-11, GIVE-1, STOR-3]

A call whose statement's edge ends scopes resumes at phase 1 of that
statement (`stmtContinuation`). For a `let` and for a delivery that row
is the edge alone. In a member whose region the edge leaves it is an
`ExitPoint`, so the return into it is where the binding is completed. -/

@[expose] public section


namespace Kernel.CallProof

open DescribeProof.Formed

/-- The statement after one with the position `pos` is not inside it. It
is the statement itself only where a loop's body holds nothing else. -/
theorem following_outside {body : List Tree} {pos : SPos} {a : Arrival} (at_ : pos ≠ [])
    (next : followingWith body pos = some a) (other : a.1.1 ≠ pos) : pos.isPrefixOf a.1.1 = false := by
  cases eq : pos.isPrefixOf a.1.1 with
  | false => rfl
  | true =>
    have up := resume_in _ _ _ _ _ next ⟨List.isPrefixOf_iff_prefix.mp eq, fun same => absurd same other⟩
    have less := up.length_le
    have some_ := List.length_pos_iff.mpr at_
    rw [List.length_dropLast] at less
    omega

variable {c : Started SiteCode} {w : MemberAt} {own : ActId} {f : SourceFn} {pos : SPos}
  {pi : PosInfo} {a : Arrival}

/-- An edge out of the region is one control of the member, whatever
scopes it ends. -/
theorem edge_leaves {prm : RowParams} {act : ActId} {phase : Nat}
    (aim : throughCompletion f.body pos phase a = a) (outside : w.region.isPrefixOf a.1.1 = false) :
    ∃ ctl, w.row own (edge (fun q _ => q) prm posInfo f act pos phase [] (some a)) = .finish ctl ∧
      Leaving w ctl := by
  obtain ⟨⟨q, ph⟩, passed⟩ := a
  have goes : w.next { fn := f.name, pos := q, phase := ph } = memberEndPoint w := next_outside outside
  unfold edge
  simp only [Option.map_some, aim]
  split
  · exact ⟨_, rfl, .inl (congrArg Control.goto goes)⟩
  · exact ⟨_, rfl, .inr ⟨_, _, congrArg (Control.scopeExit _ _) goes⟩⟩

/-- A member at phase 1 of a statement of its region runs the source's row
for that phase. -/
theorem phase_one_row (has : c.code.hasMember w = true) :
    Code.rowAt c { fn := w.fn, pos, phase := 1, caller := some (.member w) } own =
      w.row own (sourceRowOf c.code.marking.base.params c.code.marking.base.source posInfo
        { fn := w.fn, pos, phase := 1 } own) := by
  have absent : c.code.siteAt { fn := w.fn, pos, phase := 1, caller := some (.member w) } = none := by
    apply List.find?_eq_none.mpr
    intro other _
    cases other.form <;> simp
  change c.code.rowAt { fn := w.fn, pos, phase := 1, caller := some (.member w) } own = _
  rw [SiteCode.rowAt, absent]
  simp only [has, show ((1 : Nat) == memberReturnPhase) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  congr 1
  unfold SiteCode.plainRow
  split
  · rfl
  · simp only [show ((1 : Nat) == 2) = false from rfl, show ((1 : Nat) == loopLaunchPhase) = false from rfl,
      show ((1 : Nat) == runLeavePhase) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem before_leave : (leavePhase 0 ≤ 1) = False := eq_false (by decide)

/-- Phase 1 of a `let` of an expression's value only takes its edge. -/
theorem let_exit (has : c.code.hasMember w = true) (fn : c.code.marking.base.source.fn? w.fn = some f)
    (info : posInfo f pos = some pi) (lets : pi.stmt.prod = "let_stmt") (form : formOf pi.stmt = none)
    (simple : valueForm? pi.stmt = none) {rhs : Tree}
    (right : pi.stmt.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
    (whole : partMove? pi.scope pi.stmt = none) (next : pi.next = some a)
    (aim : throughCompletion f.body pos 1 a = a) (outside : w.region.isPrefixOf a.1.1 = false) :
    ExitPoint c w { fn := w.fn, pos, phase := 1, caller := some (.member w) } own := by
  obtain ⟨ctl, row, leaves⟩ := edge_leaves (own := own) (prm := c.code.marking.base.params) (act := own)
    aim outside
  refine ⟨ctl, ?_, leaves⟩
  have listed : ∀ prm src name, listStage? prm src name pi.stmt 1 = none := by simp [listStage?]
  rw [phase_one_row has, ← row]
  congr 1
  simp only [sourceRowOf, sourceRowWith, fn, info, listed, statementMove_none whole, stmtRow, before_leave, lets, form, simple, right,
    next, BEq.rfl, ↓reduceIte]

/-- Phase 1 of a delivery only takes the edge of the initializer's
binding, which the delivery has written. -/
theorem give_exit (has : c.code.hasMember w = true) (fn : c.code.marking.base.source.fn? w.fn = some f)
    (info : posInfo f pos = some pi) (gives : pi.stmt.prod = "give_stmt") {q : SPos} {x : String}
    (init : enclosingInit f.body pos = some (q, x)) {e : Tree}
    (expr : pi.stmt.kids.find? (·.prod == "expr") = some e)
    (whole : partMove? pi.scope pi.stmt = none) (next : followingWith f.body q = some a)
    (aim : throughCompletion f.body pos 1 a = a) (outside : w.region.isPrefixOf a.1.1 = false) :
    ExitPoint c w { fn := w.fn, pos, phase := 1, caller := some (.member w) } own := by
  obtain ⟨ctl, row, leaves⟩ := edge_leaves (own := own) (prm := c.code.marking.base.params) (act := own)
    aim outside
  refine ⟨ctl, ?_, leaves⟩
  have listed : ∀ prm src name, listStage? prm src name pi.stmt 1 = none := by simp [listStage?]
  rw [phase_one_row has, ← row]
  congr 1
  simp only [sourceRowOf, sourceRowWith, fn, info, listed, statementMove_none whole, stmtRow, before_leave, gives, init, expr, next,
    BEq.rfl, Bool.true_or, ↓reduceIte]

#print axioms following_outside
#print axioms let_exit
#print axioms give_exit

end Kernel.CallProof
