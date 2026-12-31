module

public import Whitefoot.DescribeProof.Forms.PlaceMatched
public import Whitefoot.DescribeProof.Expressions.EdgeTypes
public import Whitefoot.DescribeProof.RootTypes.Slots

/-!
# The type of the place a statement reads whole (part L8, #2122)

A match on a place, and a destructuring, read the place whole under a name of
their own. The type of that name comes from the types of the roots along the edge
and from the equation of the tree that has the place: the scrutinee's own atom
(`scrutinee_named`), or the place as an expression (`place_named`). The first
holds at a second row too, whose scrutinee moves a value the first row held: the
slot has its type from the state (`HeldAt`), though no tree of the source names
it.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes StateProof StateProof.Extend

variable {R : Reader} {src : SourceProgram} {f : Frame SourcePt} {st0 : State (R.setting src)} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {fuel : Nat} {tag : String}

/-- At the start of an edge the state is well formed, what the edge does is formed
in it, and its roots have the types the source wants. -/
theorem edge_rooted (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (found : (R.source src).fn? f.point.fn = some fn) {acts : List (Act (R.setting src))}
    (edge : OnEdge R src f st0 acts) :
    WF st0 ∧ st0.actsFormed acts = true ∧
      Typed (Want (R.params src) (R.stateParams src) (R.source src) fn f.point.pos (SPt.of f.point).phase) st0 := by
  obtain ⟨after, listed⟩ := edge
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  have named : (SPt.of f.point).fn = fn.name := (eq_of_beq (by have is := List.find?_some found; exact is)).symm
  have all := transfers_formed R src accepts reads _ st0 _ listed
  rw [actsFormed_append, Bool.and_eq_true] at all
  obtain ⟨wf, wanted⟩ := (coded R src accepts reads laws hf).along _ st0 _ [] (acts ++ after) listed named rfl
  exact ⟨wf, all.1, wanted⟩

/-- The read of a match's scrutinee names a value of the scrutinee's type, at
either row of the statement. -/
theorem scrutinee_named (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (found : (R.source src).fn? f.point.fn = some fn) {tree : Tree} {fuel' : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel', q, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    {c p : Tree} {moved : Bool} (is : ScrutineeOf c moved p) (measure : rd.measure p = none)
    (inside : (q, written c) ∈ typedExprs fn) {ty : (R.setting src).Ty} (type : rd.exprTy c = some ty) :
    PlaceNamed R src f st0 rd fuel p tag ty := by
  intro near acts place value _ gives whole edge
  obtain ⟨wf, formed, wanted⟩ := edge_rooted accepts reads laws found edge
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads hf
  obtain ⟨m, B, rfl, walk, rooted⟩ := row_walks reads hf listed (fun _ mem => held_at reads hf map wf wanted mem)
    (roots_typed reads hf map.toMapGiven wf wanted)
  obtain ⟨u, value, same⟩ := place_value laws gives whole wf formed rooted
    (scrutinee_place (expr_typed reads laws hf map walk inside)
      (is.elim (fun is => .inl is.2) fun is => .inr ⟨is.2, measure⟩))
  rw [type] at same
  cases same
  exact value

/-- The read of a place the source types names a value of that type, at the
statement's own row. -/
theorem place_named (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (found : (R.source src).fn? f.point.fn = some fn) {p : Tree} (is : p.prod = "place")
    (here : f.point.pos ∈ fnPositions fn) (inside : (f.point.pos, placeExpr p) ∈ typedExprs fn)
    {ty : (R.setting src).Ty} (type : (R.stateParams src).exprTy fn f.point.pos (placeExpr p) = some ty) :
    PlaceNamed R src f st0 (scopeReads (R.params src) (R.stateParams src) (R.source src) fn f.point.pos) fuel p tag
      ty := by
  intro near acts place value _ gives whole edge
  obtain ⟨wf, formed, wanted⟩ := edge_rooted accepts reads laws found edge
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads hf
  have walks : WalkReads (R.params src) (R.stateParams src) (R.source src) fn f.point.pos noMove
    (scopeReads (R.params src) (R.stateParams src) (R.source src) fn f.point.pos) := scope_walks
  obtain ⟨u, value, same⟩ := place_value laws gives whole wf formed (scope_rooted reads hf map here wf wanted)
    (written_place reads laws hf map walks.types (written_none rfl) rfl is inside)
  rw [type] at same
  cases same
  exact value

end Kernel.FormsProof
