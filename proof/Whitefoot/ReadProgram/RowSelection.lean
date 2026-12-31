module

public import Whitefoot.OpFit
public import Whitefoot.OpProof.JudgedDomain

/-! # Type and value selection in the scalar table -/

@[expose] public section


namespace Kernel.ReadProgram.Laws

private theorem oneRow (o : Op) (c : o ≠ .cvt) (i : o ≠ .reinterpret) : o.rows.length = 1 := by
  cases o <;> first | contradiction | rfl

private theorem conversion {r : ScalarRow} {args : List Ty} {ws : List Owned} {w : Owned}
    (mem : r ∈ Op.cvt.rows) (ev : r.eval .cvt args ws = some w) :
    ∃ s d : NumTy, args = [s.ty, d.ty] ∧
      ((r = rowCvtSame ∧ convClass s d = .same) ∨ (r = rowCvtIntInt ∧ convClass s d = .intInt) ∨
      (r = rowCvtIntFloat ∧ convClass s d = .intFloat) ∨ (r = rowCvtFloatInt ∧ convClass s d = .floatInt) ∨
      (r = rowCvtF32F64 ∧ convClass s d = .f32f64) ∨ (r = rowCvtF64F32 ∧ convClass s d = .f64f32)) := by
  obtain ⟨x, dec, _⟩ := ScalarRow.eval_some ev
  rw [rows_cvt] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [rowCvtSame, rowCvtIntInt, rowCvtIntFloat, rowCvtFloatInt, rowCvtF32F64, rowCvtF64F32,
      cvtRow] at dec
    split at dec <;> try contradiction
    rename_i triple found
    rcases triple with ⟨s,d,v⟩
    split at dec <;> try contradiction
    refine ⟨s, d, (decodeConv_operand found).1, ?_⟩
    repeat' first | exact ⟨rfl, eq_of_beq (by assumption)⟩ | (left; exact ⟨rfl, eq_of_beq (by assumption)⟩) | right

private theorem separate {args : List Ty} {s d : IntTy} {a b : NumTy}
    (ints : intPair? args = some (s,d)) (nums : numPair? args = some (a,b))
    (fp : reinterpretFloatPair a b = true) : False := by
  obtain ⟨x,y,rfl,hx,hy⟩ := Values.intPair?_some ints
  simp [numPair?,hx,hy] at nums
  obtain ⟨rfl,rfl⟩ := nums
  cases fp

private theorem reinterpreted {inv : Inventory} {ctx : List Bound} {args ts : List Ty} {ws : List Owned}
    {w : Owned} {r q : ScalarRow} {t : Ty}
    (mem : r ∈ Op.reinterpret.rows) (ev : r.eval .reinterpret args ws = some w)
    (sel : q ∈ Op.reinterpret.rows) (adm : q.admits inv ctx .reinterpret args ts = some t) :
    r = q := by
  have rows : Op.reinterpret.rows = [rowReinterpretInt,rowReinterpretFloat] := rfl
  rw [rows] at mem sel
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem sel
  obtain ⟨x, dec, _⟩ := ScalarRow.eval_some ev
  rcases mem with rfl | rfl <;> rcases sel with rfl | rfl <;> try rfl
  all_goals
    simp only [rowReinterpretInt, rowReinterpretFloat] at dec adm
    split at dec <;> try contradiction
    split at adm <;> try contradiction
    split at dec <;> try contradiction
    split at adm <;> try contradiction
    simp only [Bool.and_eq_true] at *
    exfalso
    apply separate (by assumption) (by assumption)
    first | assumption | exact And.left (by assumption)

/-- Each successfully evaluated operation uses the statically selected
row. For conversion the pair determines its class. Reinterpretation has
disjoint integer and floating endpoint pairs. -/
theorem selectedEval {inv : Inventory} {ctx : List Bound} {op : Op} {args ts : List Ty}
    {ws : List Owned} {w : Owned} {row : ScalarRow} {t : Ty}
    (sel : op.select? inv ctx args ts = some (row,t)) (ev : op.apply args ws = some w) :
    row.eval op args ws = some w := by
  by_cases c : op = .cvt ∨ op = .reinterpret
  · unfold Op.apply at ev
    split at ev <;> try contradiction
    rename_i r found
    have mem := List.mem_of_find?_eq_some found
    suffices r = row by subst r; exact ev
    rcases c with rfl | rfl
    · obtain ⟨s,d,argsEq,h⟩ := conversion mem ev
      have selected := select_cvt argsEq sel
      rcases selected with ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ <;>
        simpa [eq] using h
    · obtain ⟨q,m,a⟩ := List.exists_of_findSome?_eq_some sel
      obtain ⟨_,adm,e⟩ := Option.map_eq_some_iff.mp a
      cases e
      exact reinterpreted mem ev m adm
  · obtain ⟨r,hr⟩ := List.length_eq_one_iff.mp (oneRow op (not_or.mp c).1 (not_or.mp c).2)
    rw [select_single hr sel, ← Op.apply_single hr]
    exact ev

end Kernel.ReadProgram.Laws
