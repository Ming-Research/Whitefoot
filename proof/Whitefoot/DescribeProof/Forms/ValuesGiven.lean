import Whitefoot.DescribeProof.Forms.PlainTrees
import Whitefoot.DescribeProof.RootTypes.Operands

/-!
# The value a statement writes has a type (part L8, #2122)

A write takes a value of its type (`WriteStands`), and an expression's value is
one of the type the reading gives the expression, where it gives one. The
reading types a binding's initializer and a delivery's value, since it types
the binding they go to (`TypesRead`), and an assigned value where it types the
target, which it does of each place the acts read (`acts_selected`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.RootTypes

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {bound : List (String × Owned)} {pos : SPos} {s0 : Tree}

section Read

variable (reads : StateReading src prm sp bound) (mem : fn ∈ src.fns) (here : pos ∈ fnPositions fn)
  (stands : stmtAt fn.body pos = some s0)
include reads mem here stands

/-- What a statement gives a binding it introduces is of a type. -/
theorem introduced_given {b : String} {ty : Option σ.Ty} (gives : (b, ty) ∈ introduced prm sp src fn pos s0) :
    ty.isSome = true := by
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads mem
  obtain ⟨t, is, _⟩ := map.toMapGiven.given (ty, rootTy b) (by
    unfold typeEquations
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨(pos, s0), ?_, ?_⟩))
    · exact List.mem_filterMap.2 ⟨pos, here, by rw [stands]; rfl⟩
    · exact List.mem_map.2 ⟨(b, ty), gives, rfl⟩)
  have is : ty = some t := is
  rw [is]
  rfl

/-- The initializer of a binding has a type. -/
theorem let_given (kind : s0.stmt.prod = "let_stmt") (form : formOf s0.stmt = none)
    (passed : propagated? s0.stmt = none) {k : Tree} {x : Tok} {rest : List Tree}
    (kids : s0.stmt.kids = k :: .leaf x :: rest) {rhs e : Tree}
    (right : s0.stmt.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) : (sp.exprTy fn pos e).isSome = true := by
  have binds : bindsAfter s0 = [x.text] := by simp [bindsAfter, kind, form, kids]
  refine introduced_given reads mem here stands (b := binderName x.text pos) ?_
  unfold introduced
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
  simp [kind, passed, right, expr, binds]

/-- The value a delivery gives has a type. -/
theorem give_given (kind : s0.stmt.prod = "give_stmt") {q : SPos} {x : String} {e : Tree}
    (init : enclosingInit fn.body pos = some (q, x)) (expr : s0.stmt.kids.find? (·.prod == "expr") = some e) :
    (sp.exprTy fn pos e).isSome = true := by
  refine introduced_given reads mem here stands (b := binderName x q) ?_
  unfold introduced
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
  simp [kind, init, expr]

/-- The value of an assignment has a type, where the acts find its target. -/
theorem set_given (kind : s0.stmt.prod = "set_stmt") (whole : beforeGuard s0 = s0.stmt) {p e : Tree}
    (target : s0.stmt.kids.find? (·.prod == "place") = some p) (expr : s0.stmt.kids.find? (·.prod == "expr") = some e)
    {rd : ActReads σ} (names : rd.names = scopeAt fn pos) {tag v : String} {fuel : Nat} {ws : List (Act σ)}
    (writes : targetActs rd fuel tag v p = some ws) : (sp.exprTy fn pos e).isSome = true := by
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads mem
  have place : p.prod = "place" := by simpa using List.find?_some target
  have among := List.mem_of_find?_eq_some target
  unfold targetActs at writes
  obtain ⟨_, found, _⟩ := Option.bind_eq_some_iff.1 writes
  obtain ⟨ty, reached⟩ := acts_selected (sp := sp) (rootTy := rootTy) (pageTy := pageTy) (f := fn) (pos := pos)
    (fun y => by rw [names]) (((words reads mem).stmt stands).kid among) found
  have typed := kid_place here stands whole among (by rw [kind]; decide) place
  have fixed : ∃ ty, fixedType prm sp src rootTy pageTy fn pos (placeExpr p) = some ty := by
    cases p with
    | leaf t => exact absurd place (by simp [Tree.prod])
    | node pr ks =>
      rw [fixed_place]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, reached⟩
  obtain ⟨_, fixed⟩ := fixed
  obtain ⟨t, _, is⟩ := map.toMapGiven.expr typed fixed
  rw [target_passed here stands reads.types mem kind target expr t is]
  rfl

end Read

end FormsProof

end Kernel
