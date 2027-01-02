import Whitefoot.ReadProgram.ListShapes
import Whitefoot.ReadProgram.Released
import Whitefoot.ReadProgram.Equations
import Whitefoot.ReadProgram.BorrowProjection
import Whitefoot.ReadProgram.RowFit
import Whitefoot.ReadProgram.Aggregates
import Fixtures.Review2427Laws

namespace Kernel.ReadProgram.Probes
open Fixtures Review2427 Laws

local instance admissionDecEq : DecidableEq Ty := Ty.decEq

def admission (p : SourceProgram) (lookup : ChapterInput → Laws.Lookup := scalarLookup) : List String := Id.run do
  let .ok r := readParallel given p | return ["body"]
  let src := r.built.source
  let prm := r.code.base.params
  let mut out := []
  if !r.unread.isEmpty then out := "unread" :: out
  for d in src.decls do
    for t in d.tokens do
      if let .ok v := literalValue t then
        if !InFormat v then out := "literal" :: out
  for f in src.fns do
    for x in typedExprs f do
      if !Laws.agrees r.built r.outer prm r.input (lookup r.input) f x then out := "row" :: out
      if let [.node "call" ck] := x.2.kids then
        if let .operation _ := resolveCall prm src (.node "call" ck) then
          if !(callTargs ck).all (fun a => (numTyNamed? a).isSome) then out := "numeric" :: out
  return out.eraseDups

def calls := [canonicalTimes, boundary "1_u64 +checked 2_u64", boundary "1_u64 +defined 2_u64", boundary "1_u64 == 2_u64",
    boundary "1_u64 +wrap 2_u64", boundary "cvt::<u8, u64>(1_u8)",
    boundary "cvt.checked::<u64, u8>(256_u64)", boundary "reinterpret::<u8, i8>(255_u8)",
    boundary "1_u64 < 2_u64", boundary "ineg.checked(1_i8)", guarded, many, wrapped "1_u64"]
#guard calls.all fun p => (admission p).isEmpty
#guard admission constParam == ["literal"]
#guard (samples[36]?).any fun p => !(check p).isEmpty

end Kernel.ReadProgram.Probes

namespace Kernel.ReadProgram.Probes
open Fixtures Review2427
#guard (samples ++ extras ++ afters).all fun p => !(admission p).contains "row"
end Kernel.ReadProgram.Probes

namespace Kernel.ReadProgram.Probes
open Fixtures Review2427

def hidden (pre : String) (expr : String) := bundle
  ("fn get<const n: u8>() -> result: unit pure {\n  " ++ pre ++ "let z = " ++ expr ++
  ";\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  let x = get::<2>();\n  return unit;\n}\n")

def hiddenLoop := shadow "" "for (x in 2_u64..4_u64) {\n    let z = x + x;\n  }"
def hiddenWord := "let n = 1_u64;\n  "
def shadowCases := [hidden "" "n + n", hidden hiddenWord "n + n", hidden hiddenWord "n +checked n",
  hidden hiddenWord "n + 1_u64", hiddenLoop,
  hidden "return unit;\n  let n = 1_u64;\n  " "n + n",
  hidden "let n = 1_i64;\n  " "ineg(n)"]

#guard shadowCases.all fun p => !(admission p).contains "row"
#guard shadowCases.all fun p => !(probe p).contains "row"

end Kernel.ReadProgram.Probes

namespace Kernel.ReadProgram.Probes
open Fixtures Review2427 Laws ReadBodies
local instance inputDecEq : DecidableEq Ty := Ty.decEq

-- Look at the vertices before applying FN-11. A structural vertex for
-- the statement after return has a site, but is unreachable.
def numbered (p : SourceProgram) : Option (List Bool) := do
  let r ← (readParallel given p).toOption
  let mut out := []
  for f in r.built.source.fns do
    let fn ← r.calls.functions.fn? f.name
    let body ← fn.body
    let reading ← r.calls.readings.lookup f.name
    for (_,s) in statementsOf f do
      let site ← r.built.siteOf (evaluatedNode s)
      let (j,_) ← reading.sites.find? fun (j,t) => body.statements.contains j && t == site
      out := out ++ [(reachableVertices body).contains j]
  return out

#guard numbered (boundary "False()") == some [true,true]
#guard numbered (afterReturn "let x = False(value: 1_u64);") == some [true,false]
#guard numbered (boundary "array_filled::<u64, 2>(value: 1_u64)") == some [true,true]
#guard [dispatch "x",splitField "x", wrapped "1_u64"].all fun p =>
  (numbered p).any fun xs => !xs.isEmpty && xs.all id

def propagation (p : SourceProgram) : Bool := Id.run do
  let .ok r := readParallel given p | return false
  let mut found := false
  for f in r.built.source.fns do
    let some fn := r.calls.functions.fn? f.name | return false
    let some body := fn.body | return false
    for (pos,s) in statementsOf f do
      if let some e := propagated? s.stmt then
        let some ty := r.params.exprTy f pos e | return false
        if !body.nodes.any (fun n => match n with
          | .propagate _ t => (show MT from ty) == MT.owned t
          | _ => false) then return false
        if ((r.params.declared f.name).map (·.resultTy) : Option MT) !=
            fn.boundary.results.head?.map MT.owned then return false
        found := true
  return found

#guard propagation (failing "False()")
#guard propagation (failing "True()")
#guard propagation wrongResult

def signatureFields (p : SourceProgram) : Bool := Id.run do
  let .ok r := readParallel given p | return false
  let mut seen := false
  for f in r.built.source.fns do
    if f.results.length == 1 then continue
    let some c := r.built.callable? f.name | return false
    if (r.built.parts.inv.find? (listId r.built.parts c.results.length)).isSome then return false
    if !c.results.all (fun x => (MT.ownedTy? x.2).isSome) then return false
    let some d := r.input.inv.find? (listId r.built.parts c.results.length) | return false
    if f.results != slotNames (c.results.map Prod.fst) || d.fields.map Field.name != f.results then return false
    if d.fields.map (·.ty.subst c.listed [] []) != c.listed || !c.listed.all (fun t => (partMode t).isSome)
      then return false
    if f.results.eraseDups != f.results then return false
    seen := true
  return seen

#guard signatureFields many
-- A list's fields are its ordinals, so two results of one name keep two fields.
-- The modules' judgment refuses the program [TYPE-6].
#guard signatureFields repeatedNames

def projections (p : SourceProgram) : List String := Id.run do
  let .ok r := readParallel given p | return ["read"]
  let prm := r.code.base.params
  let src := r.built.source
  let I := r.input
  let sp := r.params
  let some inp := bodyInputs r.built r.outer prm I | return ["signature"]
  let mut out := []
  for f in src.fns do
    let some types := bodyAt r.built f | return ["types"]
    let bs : List (String × Option MT) := bindingTypes src prm sp f
    if !bs.all (fun (key,t) => t.isSome && bs.lookup key == some t) then out := "binding" :: out
    for (pos,e) in typedExprs f do
      let some pi := posInfo f pos | return ["point"]
      let a : At Ty := { inp, f, types, pos, phase := 0, stmt := pi.stmt, scope := pi.scope, next := pi.next }
      if let some t := fixedType prm sp src (rootFor r.built r.outer prm I f) (Laws.pageOf I) f pos e then
        if t.isNone || (show Option MT from sp.exprTy f pos e) != t then out := "fixed" :: out
      for atom in valueOperands prm src e do
        match (atomOf a (fuelOf atom) atom).run {} with
        | .ok (.val _,_) => pure ()
        | _ => out := "operand" :: out
      if let some (tag,args) := constructionOf prm src e then
        if args.isEmpty && ((valueOf a e).run {}).toOption.isNone then out := "nullary" :: out
        if let some (.owned t) := (show Option MT from sp.exprTy f pos e) then
          let us := Kernel.fieldTypes I.cells t tag
          if !flagsFit I.cells t false tag || !us.any (fun xs =>
              (args.map (operandTy sp f pos) : List (Option MT)) == xs.map (some ∘ MT.owned)) then
            out := "fields" :: out
      if let some ty := (show Option MT from sp.exprTy f pos e) then
        if let some q := borrowedOutright e then
          match storageType types f pos q with
          | some (.owned t) =>
            if ty != .ref (RefKind.ofReferent t) then out := "owner" :: out
            if (descriptorBorrow? (prm.storage src) q).isSome then
              match t with
              | .run false el => if (partMode el).isNone then out := "descriptor" :: out
              | _ => out := "descriptor" :: out
          | _ => out := "owner" :: out
        if let some run := borrowedRun e then
          match ty, (show Option MT from sp.exprTy f pos (placeExpr run.base)) with
          | .ref (.run _ el), some (.owned t) =>
            if I.cells.keyed t || I.cells.elem t != some el || (partMode el).isNone then out := "element" :: out
          | _, _ => out := "base" :: out
  return out.eraseDups

#guard [Review2427.checked,guarded,canonicalTimes,wrapped "1_u64",many,nested,dispatch "x",splitField "x",
  failing "True()",boundary "False()"].all fun p => (projections p).isEmpty
#guard (projections wrongBorrow).contains "operand"
#guard (projections Review2427.twice).contains "owner"
#guard (projections (wrapped "1_u8")).contains "fields"
#guard (projections (runArray "[Run<u64>]")).contains "element"

end Kernel.ReadProgram.Probes

namespace Kernel.ReadProgram.Probes
open Fixtures Review2427 Laws

def rowSummary (p : SourceProgram) : List String := Id.run do
  let .ok r := readParallel given p | return ["no-body"]
  let mut xs := []
  for f in r.built.source.fns do
    for (pos,e) in typedExprs f do
      if let some (row,args) := rowApplied r.code.base.params r.built.source e then
        let ty := fun (o : Option MT) => (o.map MT.text).getD "-"
        xs := xs ++ [row ++ ":" ++ String.intercalate "," (args.map (ty ∘ operandTy r.params f pos)) ++ "→" ++
          ty (r.params.exprTy f pos e)]
  return xs

-- The second read reaches the key but has no original type answer.
#guard rowSummary (hidden "" "n + n") == ["+:u8,u8→u8"]
#guard rowSummary (hidden "return unit;\n  let n = 1_u64;\n  " "n + n") == ["+:u8,u8→-"]

end Kernel.ReadProgram.Probes

namespace Kernel.ReadProgram.Probes
open Fixtures Review2427

def judgedKey (p : SourceProgram) (g : Given) : Bool := Id.run do
  let .ok r := readParallel g p | return false
  let derives := fun s o => ObligationProblem.derives s o
  if !(stateRejections r.params r.built.source r.symbolic derives).isEmpty then return false
  let mut found := false
  for f in r.built.source.fns do
    for (_,e) in typedExprs f do
      let [.node "call" ck] := e.kids | continue
      let .operation name := resolveCall r.code.base.params r.built.source (.node "call" ck) | continue
      let args := callTargs ck
      if !operationKinds name (args.map fun _ => .ty) then return false
      if !(r.symbolic.transfers derives).any (fun (_,st,acts) => st.isSome && acts.any fun
          | .row _ key _ _ => key == rowKeyOf name args
          | _ => false) then return false
      found := true
  return found

#guard judgedKey (boundary "cvt::<u8, u64>(1_u8)") given
#guard !judgedKey spaceGraph { given with entry := some (.decl ⟨["my dir"], []⟩ "run") }

end Kernel.ReadProgram.Probes

namespace Kernel.ReadProgram.Probes
open Fixtures Review2427 Laws

def genericSum (ty arg : String) := bundle
  ("fn sum<T: Int>(x: T) -> result: T pure {\n  return x + x;\n}\n\nfn main() -> result: unit pure {\n  let z = sum::<" ++
    ty ++ ">(" ++ arg ++ ");\n  return unit;\n}\n")

#guard rowSummary (genericSum "u8" "2_u8") == ["+:u8,u8→u8"]
#guard rowSummary (genericSum "unit" "unit") == ["+:unit,unit→unit"]
#guard (admission (genericSum "unit" "unit")).contains "row"
#guard !(admission (genericSum "unit" "unit") resultLookup).contains "row"
#guard (admission (genericSum "u8" "2_u8") resultLookup).isEmpty
#guard (calls ++ samples ++ extras ++ afters ++ shadowCases).all fun p =>
  !(admission p resultLookup).contains "row"

end Kernel.ReadProgram.Probes

namespace Kernel.ReadProgram.Probes
open Fixtures Review2427 Laws
local instance originDecEq : DecidableEq Ty := Ty.decEq

-- Compare the record before substitution, its left atom and the two
-- expanded type answers. In particular this makes no closed row lookup.
def infixRecord (p : SourceProgram) : Bool := Id.run do
  let .ok r := readParallel given p | return false
  let mut seen := false
  for f in r.built.source.fns do
    let some body := recordBody r.built f | return false
    let some (ts,cs) := Kernel.instanceArgs r.built.inv
      (typeBinders body.scope.d.header.generics).length body.caller.inst.tys | return false
    let some fs := Kernel.instanceFns r.built.inv body.caller.inst.fns | return false
    let cx := (typeDecl body.scope r.built.inv).2
    for (pos,x) in typedExprs f do
      let some (key,[a,_]) := rowApplied r.code.base.params r.built.source x | continue
      let some (i,stmt) := body.statement pos | return false
      if !stmt.exprs.any (fun e => Id.run do
        let .infix name l _ _ := e | return false
        let some (.op op) := OpFamily.ofSpelling? name | return false
        let some m := exprMT cx (some i) e | return false
        return (integerResult op).isSome && key == rowKeyOf name [] &&
          (show Option MT from r.params.exprTy f pos x) == some (m.subst ts cs fs) &&
          (show Option MT from operandTy r.params f pos a) ==
            (exprMT cx (some i) (.atom l)).map (MT.subst ts cs fs)) then return false
      seen := true
  return seen

#guard [genericSum "unit" "unit", genericSum "u8" "2_u8", Review2427.checked,
  boundary "1_u64 +defined 2_u64",canonicalTimes].all infixRecord

end Kernel.ReadProgram.Probes
