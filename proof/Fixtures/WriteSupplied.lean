import Whitefoot.CallProof.WriteSupplied

/-! # A declared length write and observations of the same word [PAR-1] -/

namespace WriteSupplied
open Kernel Kernel.CallProof

private def length : ComparedPart :=
  { argument := "window", place := (Place.binding ([], 0) "r").below [Layout.len],
    writes := true, declared := some { path := [], selection := .measure "len" } }

example : writingPart length length.place = true := by
  simp [writingPart, length, ov_covers_refl]
example : writingPart { length with contractRead := true } length.place = false := rfl
example : writingPart { length with descriptor := true } length.place = false := rfl
example : writingPart { length with support := true } length.place = false := rfl
example : writingPart { length with declared := none } length.place = false := rfl
example : writingPart { length with writes := false } length.place = false := rfl

open Kernel.Prelude

example
    {ctx : MemberCtx} {pos : SPos} {kids : List Tree} {semi : Tok}
    {externalName : String} {target : CallTarget} {callee : Fn Ty RelClause} {contract : Contract} {operation : String} {consts : List String}
    {decl : LinkedDecl} {name : String} {region : RowRegion} {number j h : Nat}
    {arg : Tree} {label : Option String} {q : Option ResolvedPlace}
    (resolve : resolveCall ctx.prm ctx.src (.node "call" kids) = .external externalName)
    (dispatch : instanceAt ctx.prm ctx.f.name (.node "call" kids) = some target)
    (instanceName : target.name = callee.name)
    (lookup : ctx.src.linked.lookup callee.name = some decl)
    (valid : (ctx.linkedAt? (.node "call" kids)).isSome = true)
    (link : linkedDecl callee contract (some operation) consts = some decl)
    (part : projectedWrite callee.boundary.row number name region = true)
    (names : ((linkedArgs decl (.node "call" kids)).map (·.1)).Nodup)
    (formal : (callee.boundary.params[j]?).map (·.name) = some name)
    (actual : (callArgs kids)[j]? = some (label, arg))
    (operand : (ctx.referredPlaces pos true arg)[h]? = some q) :
    WriteSyntax ctx pos (.node "expr_stmt" [.node "call" kids, .leaf semi])
      (q.bind (ctx.selectedRegion region)) :=
  supplied_syntax resolve dispatch instanceName lookup valid link part names formal actual operand

end WriteSupplied
