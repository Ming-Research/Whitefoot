import Fixtures.FragmentRelations

namespace RouteAmbiguity

open Kernel

/-- Adapt the source reader's enum inventory to the relation model. The mixed
case also uses the prelude's `Option` instantiated at `u64`. -/
def relationSetting (src : Source) : RelSetting :=
  { Fixture.fragmentSetting with
    variants := fun ty => do
      let .named [owner] := ty | Fixture.fragmentSetting.variants ty
      if owner == "Option" then return ["None", "Some"]
      let variants ← List.lookup owner src.enums
      return variants.map Prod.fst
    payloadField := fun ty variant field => do
      let .named [owner] := ty | none
      if owner == "Option" && variant == "Some" && field == "value" then
        return (0, .int .u64)
      let variants ← List.lookup owner src.enums
      let fields ← List.lookup variant variants
      let index ← fields.findIdx? (· == field)
      let decl ← src.decls.find? fun d => d.prod == "enum_decl" && typeName d.kids == owner
      let tag ← decl.kids.find? fun v => v.prod == "variant" && typeName v.kids == variant
      let payload ← tag.kids.find? (·.prod == "vfield_list")
      let fieldDecl ← payload.kids.find? fun f => f.prod == "vfield" && fieldName f == some field
      let fieldTy ← Fixture.typeAmong fieldDecl.kids
      return (index, fieldTy) }

/-- Return the route's source interval, condition failure and owner if the
model formed it. The function body is outside this judgment. -/
def probe (input : String) : Except String (Nat × Nat × Option Failure × List (String × Nat)) := do
  let tree ← match judgeRecord .source (bytesOf input) with
    | .derived tree _ => pure tree
    | .segment failures => throw s!"segment judgment: {repr failures}"
    | .complete failure => throw s!"complete derivation: {repr failure}"
  let src := readSource tree
  let some fn := src.decls.find? (·.prod == "fn_decl") | throw "missing function"
  let some contract := fn.kids.find? (·.prod == "contract_block") | throw "missing contract"
  let some block := RelRead.contractBlock contract | throw "unread contract"
  let [ensures] := block.ensures | throw "expected one postcondition"
  let some rt := ensures.route | throw "unread route"
  let some clause := contract.kids.find? (·.prod == "ensures_clause") | throw "missing clause"
  let some node := clause.kids.find? (·.prod == "result_route") | throw "missing route node"
  let some first := node.tokens.head? | throw "empty route"
  let some last := node.tokens.getLast? | throw "empty route"
  let σ := relationSetting src
  let results := Fixture.resultTys fn
  unless results.length == 2 do throw "expected two results read from the source"
  let ctx : PlaceCtx σ := { results }
  let formed := blockFormed σ ctx block
  let route := routeFailure σ ctx rt
  unless formed.map (·.condition) == route.map (·.condition) do
    throw s!"route and block judgments differ: {repr route} against {repr formed}"
  let routed := routedCtx σ ctx rt
  let remaining := routed.results.map Prod.fst
  let selected := (results.map Prod.fst).zipIdx |>.filter (fun (name, _) => !remaining.contains name)
  let fieldsAgree := match routed.routeFields with
    | [] => selected.isEmpty
    | [("payload", ty)] => !selected.isEmpty && σ.sameTy ty (σ.int 64 false)
    | _ => false
  unless fieldsAgree do
    throw "unexpected route fields"
  return (first.start, last.stop, formed, selected)

#eval show IO Unit from do
  for (name, expected) in [
    ("some_omitted", []), ("some_reversed", []),
    ("some_left", [("left", 0)]), ("some_right", [("right", 1)]), ("some_only_right", [("right", 1)]),
    ("some_same_type", []), ("item_left_bound", []), ("item_right_bound", []),
    ("item_reversed_left_bound", []), ("item_reversed_right_bound", []),
    ("some_prelude_right", [])] do
    let input ← IO.FS.readFile s!"Fixtures/RouteAmbiguityCases/{name}.wf"
    match probe input with
    | .error why => throw (IO.userError s!"{name}: {why}")
    | .ok (start, stop, failure, selected) =>
      let report := s!"{name}: syntax derived, route bytes [{start}, {stop}), " ++
        s!"formation {repr failure}, selected {repr selected}"
      IO.println report
      unless selected == expected &&
          (if expected.isEmpty then failure.map (fun f => (f.condition, f.stage)) == some (3, .resolution)
           else failure.isNone) do
        throw (IO.userError report)

end RouteAmbiguity
