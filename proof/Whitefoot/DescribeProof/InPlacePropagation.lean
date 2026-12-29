import Whitefoot.DescribeProof.InPlaceReturn

/-!
# Propagating a call made in place (#2192)

The two edges evaluate the same operation. The success binds its
payload. The failure constructs the enclosing function's error before
returning or going to the row that completes the return.
-/

-- Share the continuation, payload acts and exit name with #2124.
namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof StateProof.Growing

/-! ## The acts of the two edges -/

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {name : String} {pos : SPos} {caller : Option SiteCaller} {s e : Tree} {rd : ActReads σ} {fuel : Nat}

/-- The binding only the acts have. -/
abbrev outcomeName (pos : SPos) : String := binderName "%outcome" pos

/-- What the edge of a success does with the outcome `v`: its payload, read
while the binding `%outcome` holds the outcome, is bound to `x`. -/
def succeeding (pos : SPos) (phase : Nat) (x v : String) : List (Act σ) :=
  [.arm v [.variant "Ok", .variant "Err"] 0 s!"{pos}.{phase} {"success"}",
    .declare (outcomeName pos) (outcomeName pos) v s!"{pos}.{phase} {"outcome"}",
    .read s!"{pos}.{phase} {"payload"}" (outcomeName pos) [.payload "Ok" "value"],
    .declare x (binderName x pos) s!"{pos}.{phase} {"payload"}" s!"{pos}.{phase} {"version"}",
    .leave (outcomeName pos)]

/-- The type a function returns and its failure's tag, where it has one. -/
def failureOf (sp : SourceStateParams σ) (fn : SourceFn) : Option (σ.Ty × Nat) := do
  let ty ← (sp.declared fn.name).map (·.resultTy)
  let k ← indexIn "Err" (← σ.variants ty)
  return (ty, k)

/-- What the edge of a failure does with the outcome `v`: its payload makes the
value the function returns. -/
def failing (pos : SPos) (phase : Nat) (failure : Option (σ.Ty × Nat)) (v : String) : List (Act σ) :=
  .arm v [.variant "Ok", .variant "Err"] 1 s!"{pos}.{phase} {"failure"}" ::
    match failure with
    | some (ty, k) =>
      [.declare (outcomeName pos) (outcomeName pos) v s!"{pos}.{phase} {"failed outcome"}",
        .read s!"{pos}.{phase} {"error"}" (outcomeName pos) [.payload "Err" "error"], .leave (outcomeName pos),
        .construct s!"{pos}.0 {"failed"}" k [(.payload "Err" "error", s!"{pos}.{phase} {"error"}")] ty]
    | none => []

/-- The value a propagation returns: the failure it passes on. -/
def failedExit (sp : SourceStateParams σ) (fn : SourceFn) (pos : SPos) : Option SymExit :=
  (failureOf sp fn).map fun (_, k) => { value := s!"{pos}.0 {"failed"}", info := .propagated k }

theorem failureOf_some {ty : σ.Ty} {k : Nat} (result : (sp.declared fn.name).map (·.resultTy) = some ty)
    (tag : (σ.variants ty).bind (indexIn "Err") = some k) : failureOf sp fn = some (ty, k) := by
  obtain ⟨vs, variants, index⟩ := Option.bind_eq_some_iff.1 tag
  unfold failureOf
  rw [result]
  show (σ.variants ty >>= fun vs => indexIn "Err" vs >>= fun k => pure (ty, k)) = _
  rw [variants]
  show (indexIn "Err" vs >>= fun k => pure (ty, k)) = _
  rw [index]
  rfl

/-- What the row does once it has the outcome `h`: it binds a success's payload
to `x` and goes on at `next`, or returns a failure. -/
def settling (prm : RowParams) (src : Source) (fn : SourceFn) (pt : SourcePt) (act : ActId) (s : Tree) (x : String)
    (next : Option Arrival) (h : Held) : Row SourcePt :=
  propagateCont (prm.outcome src)
    (fun w => .write (Place.binding act (binderName x pt.pos)) (.owned w)
      ((if pt.phase == 1 then
          edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase (takenNames prm src pt.fn s pt.pos)
        else edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase []) next))
    (fun h => returningRow prm src fn pt act s [h]) h

theorem propagating_row {act : ActId} {pi : PosInfo} (kind : pi.stmt.prod = "let_stmt")
    (form : formOf pi.stmt = none) (noValue : valueForm? pi.stmt = none) {k : Tree} {x : Tok} {rest : List Tree}
    (kids : pi.stmt.kids = k :: .leaf x :: rest) {rhs : Tree}
    (ordinary : (k :: .leaf x :: rest).find? (·.prod == "ordinary_let_rhs") = none)
    (right : (k :: .leaf x :: rest).find? (·.prod == "propagate_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) (call : callOf prm src e = none)
    (object : objectOf prm src e = none) (library : instanceOf? prm src name none e = none) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withExpr prm src act pi.scope pi.fuel e fun h =>
        settling prm src fn ⟨name, pos, 0, caller⟩ act pi.stmt x.text pi.next h := by
  have first : (0 == 1) = false := rfl
  unfold settling returningRow
  first
    | (simp only [stmtRow, early0, kind, form, noValue, kids, ordinary, right, expr, call, object, library, first,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; done)
    | (simp only [stmtRow, early0, kind, form, noValue, kids, ordinary, right, expr, call, object, library, first,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)

end Edges

end FormsProof

namespace DescribeProof.InPlaceCalls

open FormsProof
open _root_.Kernel.DescribeProof.Formed (early0)

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {pt : SourcePt} {s e : Tree} {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ}

/-- The edge carrying the constructed error, with exactly the cleanup
acts used for a single return if the activation continues. -/
def failureEdges (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn) (pt : SourcePt)
    (s : Tree) (acts : List (Act σ)) (info : CallInfo σ) (applies : Option String) : List (SymEdge σ) :=
  let after := failing pt.pos 0 (failureOf sp fn) info.result
  match leavesVia prm fn s pt (takenAt prm src fn.name fn.body s pt.pos pt.phase) with
  | none => (failedExit sp fn pt.pos).toList.map fun x =>
      { src := pt, k := 1, dst := pt, passed := [], acts, call := some { info, after, applies }, exit := some x }
  | some p => mkEdge fn pt [] 1 (some ((pt.pos, p), [])) acts
      (some { info, after := after ++ returnRest σ prm fn pt s p, applies }) []

theorem propagation_edges (phase : pt.phase = 0) (kind : s.prod = "let_stmt") (form : formOf s = none)
    (noValue : valueForm? s = none) (passed : propagated? s = some e) {x : String} (binds : bindsAfter s = [x])
    (decl : declaredCall? prm sp src fn.name e = some dc) (inside : dc.endsRow = false)
    (nonempty : stmtEdges prm sp src fn pt s rd fuel ≠ []) :
    ∃ (acts : List (Act σ)) (info : CallInfo σ), info.resultTy = dc.decl.resultTy ∧
      stmtEdges prm sp src fn pt s rd fuel =
        mkEdge fn pt [] 0 (followingWith fn.body pt.pos) acts
          (some { info, after := succeeding pt.pos 0 x info.result, applies := dc.applies }) [] ++
        failureEdges prm sp src fn pt s acts info dc.applies := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  obtain rfl : ph = 0 := phase
  have test : testKind? s = none := by simp [testKind?, noValue, kind]
  have other : ("let_stmt" == "return_stmt") = false := by decide +kernel
  cases built : callInfoOf rd fuel dc (fun tag => s!"{pos}.{0} {tag}") s!"{pos}.0 {"result"}" s!"{pos}.0 {"call"}" with
  | none =>
    apply False.elim
    apply nonempty
    cases via : leavesVia prm fn s ⟨name, pos, 0, caller⟩ (takenAt prm src fn.name fn.body s pos 0) <;>
      simp only [stmtEdges, early0, test, kind, form, passed, decl, inside, built, via,
        Option.getD_none, Option.any_none, Option.toList_none, Option.toList_some, List.map_cons, List.map_nil,
        List.isEmpty_cons, List.isEmpty_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Bool.false_eq_true, ↓reduceIte]
  | some pair =>
    obtain ⟨acts, info⟩ := pair
    have names : info.result = s!"{pos}.0 {"result"}" ∧ info.resultTy = dc.decl.resultTy := by
      unfold callInfoOf callInfoBy at built
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 built
      cases eq
      exact ⟨rfl, rfl⟩
    refine ⟨acts, info, names.2, ?_⟩
    cases via : leavesVia prm fn s ⟨name, pos, 0, caller⟩ (takenAt prm src fn.name fn.body s pos 0) <;>
      simp only [stmtEdges, early0, test, kind, form, passed, decl, inside, built, failureEdges, via,
        binds, names.1, other, Option.isSome_some, Option.getD_none, Option.any_none, Option.toList_none,
        Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.isEmpty_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
    all_goals rfl

end DescribeProof.InPlaceCalls
end Kernel
