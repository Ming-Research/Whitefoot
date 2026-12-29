import Whitefoot.ThirdCase
import Whitefoot.StateReading
import Whitefoot.RelRead
import Whitefoot.FirstCaseState
import Whitefoot.ChapterSetting
import Whitefoot.Prelude.LinkedSource
import Whitefoot.StateJudgments
import Whitefoot.TypeProof.Storage

/-! The heap case uses the same applications for the linked definitions,
the symbolic declarations and the window effects. The inputs to resolution
are explicit here, so that the source and its controls use the same reading. -/

namespace Kernel.HeapCase
open Prelude

def u8 : Ty := .int 8 false
def slots : Ty := Ty.prelude "Slots" [u8]
def box : Ty := Ty.prelude "Box" [slots]
def inv : Inventory := Inventory.of []
def cells := L3.actualCells inv L3.segmentsLengths

def apps : List Prelude.Application := [
  { id := "box_slots_new#0", name := "box_slots_new", types := [u8] },
  { id := "place_back#1", name := "place_back", types := [slots, u8] }]

def spec? (name : String) : Option Specialization := do
  let app ← apps.find? (·.id == name)
  specializationOf app.name app.types app.consts inv

def exitFn : Fn Ty RelClause :=
  { name := "std::process::exit_status", body := none, host := true,
    boundary := { params := [⟨"code", .owned, u8⟩], results := [exitStatusTy], waits := false,
                  requires := [], ensures := [], supplied := true, row := [] } }

def params (releaseRun : Bool) : RowParams where
  operation := tableOperation
  callee src path :=
    let path := src.expand path
    let name := "::".intercalate path
    if name == exitFn.name || apps.any (·.name == name) then .external name
    else if (src.fn? name).isSome then .function name
    else .unresolved name
  release pt act gone :=
    if releaseRun && pt.fn == "total" && gone.contains "run" then
      [(Place.binding act "run", releaseWalk cells box)]
    else []
  displaced _ _ _ := some (.held (releaseWalk cells Ty.u64))
  copyResult g i := if i < g.results.length then some (g.name == "total") else none
  step _ s := match s.kids with
    | [.leaf _, .leaf f] => if f.text == "inner" then some 0 else none
    | _ => none
  subscript _ _ := some directSubscript
  outcome _ _ := .error "no propagation in the heap case"

def calls (src : Source) : List ((String × Nat) × CallName) :=
  src.fns.flatMap fun f => f.positions.flatMap fun p =>
    match stmtAt f.body p with
    | some s => (s.stmt.own.filter (·.prod == "call")).filterMap fun c => do
        let .external n := resolveCall (params true) src c | none
        let t ← (c.kids.find? (·.prod == "callee")).bind (·.tokens.head?)
        let target ← if n == exitFn.name then some (CallName.host exitFn)
          else (apps.findIdx? (·.name == n)).map CallName.supplied
        return ((f.name, t.start), target)
    | none => []

structure Linked where
  src : Source
  prm : RowParams
  code : LinkedCode SourcePt

def link (src : Source) (inputs : Inputs) (releaseRun := true) : Option Linked := do
  let names := calls src
  let prm := params releaseRun
  let code ← LinkedCode.ofSource inv inputs prm src posInfo apps names
  return { src, code, prm := linkedParams prm cells apps (code.definitions.map (·.fn)) names }

def rows (keep : Cat → Bool) (name : String) : List (String × RowRegion) :=
  match spec? name with
  | some app =>
    let row := (app.fn.boundary.row.filter fun e => keep e.cat).map fun e => { e with cat := .writes }
    (({ app with fn := { app.fn with boundary := { app.fn.boundary with row } } } : Specialization).writes).getD []
  | none => []

def input : ChapterInput where
  symbolicLayout _ := (1, 1)
  inv := inv
  order := {}
  consts _ := none
  rowPaths f x := (rows (fun _ => true) f).filterMap fun (r, w) => if r == x then some w else none
  rowWrites := rows (· == .writes)
  rowOp f := (spec? f).bind fun app => if app.fn.name == "place_back" then some app.fn.name else none
  rowStored op os := do
    guard (op == "place_back")
    let ts ← os.mapM fun o => MT.ownedTy? o.1
    guard ((ts.zip os).all fun (t, o) => fitsTy cells t o.2)
    let r ← winPlaceBack.eval Layouts.machine ts (os.map (·.2))
    some (r.windows, r.result)
  rowRefs f := ((spec? f).map fun app =>
    app.fn.boundary.params.zipIdx.filterMap fun (x, i) => if x.mode == .owned then none else some (x.name, i)).getD []
  component f := [f]
  Carried := String × Stated
  carries _ := []
  carriedClause := id
  accessible _ _ := true
  partDepth := 4

def setting := input.chapterSetting
def derives : State setting → Obligation → Bool := ObligationProblem.derives

def tyOf (ts : List String) : Option Ty :=
  match String.join ts with
  | "u8" => some u8
  | "u64" => some (.int 64 false)
  | "Box<Slots<u8>>" => some box
  | "ExitStatus" => some exitStatusTy
  | _ => none

def typeAmong (kids : List Tree) : Option Ty :=
  (kids.find? fun k => k.prod == "type" || k.prod == "rtype").bind fun k =>
    tyOf (((if k.prod == "rtype" then (k.kids.find? (·.prod == "type")).getD k else k).tokens).map (·.text))

def written (src : Source) (name : String) : Option (List (String × MT × Bool) × Contract × MT) := do
  let decl ← src.decls.find? fun d => d.prod == "fn_decl" && (readFn d).name == name
  let params := ((decl.kids.filter (·.prod == "param_list")).flatMap fun pl => pl.kids.filter (·.prod == "param")).filterMap
    fun k => match k.kids with
      | .leaf x :: rest => (typeAmong rest).map fun t => (x.text, MT.owned t, false)
      | _ => none
  let [Tree.leaf r :: rest] := (decl.kids.filter (·.prod == "result_binding")).map fun (k : Tree) => k.kids | none
  let ty := MT.owned (← typeAmong rest)
  let bare : Contract := { params := params.map (·.1), result := r.text, requires := [], ensures := [] }
  return (params, ((writtenContract decl).getD bare).measures input.relSetting (params.map fun (x, t, _) => (x, t)) (some ty), ty)

def declared (src : Source) (name : String) : Option (DeclaredFn setting) :=
  match spec? name with
  | some app => app.declared setting some
  | none => if name == exitFn.name then
      some { params := ["code"], contract := { params := ["code"], result := "result", requires := [], ensures := [] },
             resultTy := .owned exitStatusTy,
             ctx := { params := [("code", .owned u8)], written := [], results := [("result", .owned exitStatusTy)], supplied := true } }
    else (written src name).map fun (ps, contract, ty) =>
      { params := contract.params, contract, resultTy := ty
        ctx := { params := ps.map fun (x, t, _) => (x, t), written := [], results := [(contract.result, ty)] } }

def tyOfName (x : String) : Option MT :=
  match x with
  | "run" | "built" => some (.owned box)
  | "at" => some (.owned Ty.u64)
  | "a" | "b" | "c" | "d" | "ab" | "cd" | "all" | "sum" | "late" => some (.owned u8)
  | _ => none

def placeTy (q : Tree) : Option MT := (RelRead.place (RelRead.fuelOf q) q).bind (typeOf input.relSetting tyOfName)

def atomTy (a : Tree) : Option MT :=
  match a.kids with
  | [.leaf t] =>
    match literalValue t with
    | .ok v => firstCaseLitTy v
    | .error _ => none
  | [.node "borrow_expr" [_, q]] => (placeTy q).bind firstCaseRefOf
  | [.leaf _, q] => placeTy q
  | [q] => placeTy q
  | _ => none

def exprTy (prm : RowParams) (src : Source) (f : SourceFn) (e : Tree) : Option MT :=
  match e.kids with
  | [a, .node "infix_tail" [op, _]] => if op.prod == "compare_op" then some (.owned Ty.bool) else atomTy a
  | [.node "atom" ak] => atomTy (.node "atom" ak)
  | [.node "call" ck] =>
    match (callOf prm src e).map (·.1.name), (instanceAt prm f.name (.node "call" ck)).map (·.name) with
    | some g, _ | none, some g => (declared src g).map (·.resultTy)
    | none, none => none
  | _ => none

def stateParams (l : Linked) : SourceStateParams setting where
  entry f := (written l.src f.name).map fun (ps, contract, _) => { fn := f.name, params := ps, contract, ctx := {} }
  declared := declared l.src
  litTy := firstCaseLitTy
  exprTy f _ := exprTy l.prm l.src f
  refOf := firstCaseRefOf
  stateOf := firstCaseStateOf
  headerInvariants f q :=
    match stmtAt f.body q with
    | some s => ((s.stmt.kids.filter (·.prod == "header_invariant")).filterMap RelRead.headerInvariant).map fun
        | .rel n r => .rel n (r.measures input.relSetting tyOfName)
        | .range c => .range (c.measures input.relSetting tyOfName)
    | none => []
  localInvariant f q :=
    match stmtAt f.body q with
    | some s => if s.stmt.prod == "invariant_stmt" then
        (RelRead.localInvariant s.stmt).map fun i => { i with rel := i.rel.measures input.relSetting tyOfName } else none
    | none => none
  separation _ _ := none
  rowReading st r args := (readOccurrence MT.ownedTy? st r args).map (.occurrence inv [])

def sym (l : Linked) := Kernel.srcCode l.prm (stateParams l) l.src

end Kernel.HeapCase
