import Fixtures.InPlaceMoments

/-!
# Operand order at a declared operation (part L8, #2154)

The row computes a comparison from two literals. Only the reading of its
declaration varies. Read the result independently from the machine and from
the operands in the order required by `ReturnArgs`. Dropping the result
prevents a subsequent read from detecting the difference for us.
-/

namespace InPlaceOrder

open Kernel Fixture DeclaredPlaces StatementInstances

def text := program "" ["  below(a: 1_u64, b: 2_u64);", "  let y = 1_u64;"]

structure Comparison where
  problems : List String
  signature : Bool
  arguments : Bool
  written : List String
  declared : List String
  row : Bool
  byParameter : Bool
  reportedGiven : Bool
  deriving BEq, Repr

def compareAtCall (swap : Bool) : Option Comparison := do
  let tree ← treeOf text
  let src := readSource tree
  let prm := InPlaceResults.params
  let reading := InPlaceResults.reading tree
  let sp := { reading with declared := fun name => (reading.declared name).map fun d =>
    if swap && name == "<" then
      { d with
        params := d.params.reverse
        contract := { d.contract with params := d.contract.params.reverse }
        ctx := { d.ctx with params := d.ctx.params.reverse } }
    else d }
  let code : SourceCode := { source := src, params := prm }
  let sym := Kernel.srcCode prm sp src
  let pt : SourcePt := { fn := "main", pos := [0] }
  let m ← (machines code).find? fun m => (atPoint m).any (·.point == pt)
  let f ← atPoint m
  let strand ← m.strand? []
  let (_, _, actual, targs) ← InPlaceMoments.evaluated code sp m strand f
  let fn ← src.fn? pt.fn
  let (stmt, _, _) ← statementRead fn pt
  let e ← (rowExprs stmt).head?
  let dc ← declaredCall? prm sp src e
  let (_, before, info) ← sym.continuations.find? (·.1 == SPt.of pt)
  let st ← stateAt sym srcDerives (SPt.of pt)
  let here := st.applyAll before
  let v : SValuation := { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun _ => none }
  let names := info.ctx.params.map (·.1)
  let ordered ← names.mapM fun n => (info.values.lookup n).map (n, ·)
  let ws ← argsOf here v { info with values := ordered }
  let .ok result := prm.operation info.callee targs ws | none
  let row ← actual.bool?
  let byParameter ← result.bool?
  let facts : FactsSpec (sourceStateSettingOf (typeDeclsOf tree)) :=
    { src, sym, derives := srcDerives, hist := fun _ => (), referent := referentBinding }
  let [(_, seen)] := InPlaceMoments.seenOf code sp facts id | none
  return {
    problems := codeProblems prm src sym srcDerives
    signature := (dc.decl.sig dc.callee).formed
    arguments := info.argumentsFormed here
    written := dc.args.map (·.1)
    declared := names
    row
    byParameter
    reportedGiven := seen.given }

#eval InPlaceMoments.expect "comparison in declared order" (compareAtCall false)
  (some ⟨[], true, true, ["a", "b"], ["a", "b"], true, true, true⟩)

-- The existing formation checks look up each name separately.
#eval InPlaceMoments.expect "comparison with the declaration reversed" (compareAtCall true)
  (some ⟨[], true, true, ["a", "b"], ["b", "a"], true, false, false⟩)

end InPlaceOrder
