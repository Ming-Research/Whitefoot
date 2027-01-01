import Whitefoot.Prelude.WindowEdits
import Whitefoot.Prelude.InstanceApplications
import Whitefoot.Prelude.LinkedPoints
import Whitefoot.RowPrefix
import Fixtures.CallFormsTesting
import Fixtures.CallValues
import Fixtures.ChapterSetting
import Fixtures.StatementStepsCorners
import Whitefoot.StateJudgments
import Whitefoot.Prelude.LinkedLayout
import Whitefoot.Prelude.LinkInputs
import Whitefoot.Prelude.LinkedWait
import Whitefoot.Prelude.LinkedPlaces
import Whitefoot.Prelude.LinkedSupply
import Whitefoot.Prelude.LinkedWindows

/-!
# States over calls of library and host functions (#2023)

The programs here call functions with no source body in every statement form
the rows run them in, and lists of results that hold calls. Each is linked with
the definitions its calls name (`CallForms.link`), and the state of each point is
read in the chapters' own setting, whose types, window rows and effect rows are
the prelude's. A program passes where

- the code has an edge for every call, each formed (`missingCalls`,
  `unformedCalls`, `incompleteFlow`), and derives what the calls and the
  operations owe (`callRejections`, `stateRejections`);
- at each machine of its run, the state of each point of the source covers the
  store there (`factsFrom`). A frame inside a supplied definition has no state,
  and none is asked of it (`Reader.InSource`);
- `incompleteFlow` names the source of each edge taken away alone
  (`unnoticedOf`).

`exprTy` reads the types of the bindings from a table written beside each
program, since no part gives the types of a linked program's expressions yet.
-/

namespace SuppliedCallStates

open Kernel Kernel.Prelude Fixture CallForms CallFormsTesting

/-! ## Programs and their setting -/

private def u8 : Ty := .int 8 false
private def u64 : Ty := .int 64 false
def ownTy (n : String) : Ty := .named (.program Kernel.bundleModule n) [] [] []
def slots1 : Ty := Ty.prelude "Slots" [u8] [.lit 1]
def slots2 : Ty := Ty.prelude "Slots" [u8] [.lit 2]
def boxed (t : Ty) : Ty := Ty.prelude "Box" [t]
def shared (t : Ty) : Ty := Ty.prelude "Shared" [t]
def optional (t : Ty) : Ty := Ty.prelude "Option" [t]

/-- The struct that holds the results of a function of several [FN-1]. -/
def listTy (fn : String) : Ty := ownTy (fn ++ " results")
def record (fields : List (String × Ty)) : Decl := { fields := fields.map fun (name, ty) => { name, ty } }

/-- A program: the instances its calls name, the types of its bindings, by
their names in the source, the types it declares, with a struct for each list of
results, and the invariants they carry. -/
structure Prog where
  what : String
  text : String
  picks : List Pick := []
  tys : List (String × MT) := []
  own : List (String × Decl) := []
  carried : List (Ty × String × Stated) := []
  env : Env := answering []
  handles : List (String × String) := []
  /-- The declaration the caller reads in place of an instance's own. -/
  declaredAs : List (String × String) := []
  /-- The parameters each source function writes through, as its row says. -/
  through : List (String × List String) := []
  /-- Source reads through reference parameters, distinct from writes. -/
  reads : List (String × List (String × RowRegion)) := []
  /-- Source writes limited to parts of a parameter. -/
  parts : List (String × List (String × RowRegion)) := []
  /-- Layout information for source operations such as reading a measure. -/
  typed : RowParams → RowParams := id
  /-- The types whose spelling `Prog.tyOf` does not have, and those of constructions, each
  by its callee as written. -/
  spelled : List (String × Ty) := []

def Prog.linked (p : Prog) : Option Linked :=
  link p.text p.picks p.handles p.env (typed := p.typed) (own := p.own)

def Prog.spec? (p : Prog) (name : String) : Option Specialization := do
  let ((n, ts, cs), _) ← p.picks.zipIdx.find? fun ((n, _, _), i) => s!"{n}#{i}" == name
  specializationOf n ts cs (Inventory.of p.own)

def host? (name : String) : Option (Fn Ty RelClause) := hostFns.find? (·.name == name)

/-- The entries of an instance's row of one category, by their regions. -/
def regions (app : Specialization) (keep : Cat → Bool) : List (String × RowRegion) :=
  (regionsOf app.fn.boundary.row keep).getD []

def Prog.rows (p : Prog) (keep : Cat → Bool) (name : String) : List (String × RowRegion) :=
  match p.spec? name, host? name with
  | some app, _ => regions app keep
  | _, some fn => (fn.boundary.row.filter fun e => keep e.cat).map fun e => (e.root, { path := [] })
  | _, _ =>
    (if keep .reads then (p.reads.lookup name).getD [] else []) ++
    (if keep .writes then
      ((p.through.lookup name).getD []).map (fun x => (x, { path := [] })) ++ (p.parts.lookup name).getD []
    else [])

def Prog.input (p : Prog) : ChapterInput where
  symbolicLayout := ChapterSettingCases.input.symbolicLayout
  inv := Inventory.of p.own
  order := {}
  consts _ := none
  rowPaths f x := (p.rows (· == .reads) f).filterMap fun (r, w) => if r == x then some w else none
  rowWrites := p.rows (· == .writes)
  rowOp f := (p.spec? f).bind fun app =>
    if (StateCounter.CallValues.records.lookup app.fn.name).isSome then some app.fn.name else none
  constructed _ _ := none
  rowRefs f := ((p.spec? f).map fun app =>
    app.fn.boundary.params.zipIdx.filterMap fun (x, i) => if x.mode == .owned then none else some (x.name, i)).getD []
  component f := [f]
  Carried := String × Stated
  carries
    | .owned t => (p.carried.filter fun c => c.1.beq t).map (·.2)
    | _ => []
  carriedClause := id
  accessible _ _ := true
  partDepth := 4

def Prog.setting (p : Prog) : StateSetting := p.input.chapterSetting

/-! ## What the code reads of a program -/

/-- The type a type's tokens spell. -/
def Prog.tyOf (p : Prog) (ts : List String) : Option Ty :=
  let known : List (String × Ty) :=
    [("u8", u8), ("u64", u64), ("unit", .unit), ("Bool", Ty.bool), ("Box<u8>", boxed u8), ("Slots<u8,1>", slots1),
     ("Slots<u8,2>", slots2),
     ("Slots<u64,2>", Ty.prelude "Slots" [u64] [.lit 2]),
     ("Slots<u64,4>", Ty.prelude "Slots" [u64] [.lit 4]),
     ("Shared<u8>", shared u8), ("Result<u8,u8>", Ty.prelude "Result" [u8, u8])] ++ p.spelled ++
      p.own.map fun (n, _) => (n, ownTy n)
  (known.lookup (String.join ts)).orElse fun _ =>
    if ts.contains "::" then some (.named (.host (String.join ts)) [] [] []) else none

def Prog.typeAmong (p : Prog) (kids : List Tree) : Option Ty :=
  (kids.find? fun k => k.prod == "type" || k.prod == "rtype").bind fun k =>
    p.tyOf (((if k.prod == "rtype" then (k.kids.find? (·.prod == "type")).getD k else k).tokens).map (·.text))

def Prog.paramTys (p : Prog) (decl : Tree) : List (String × MT × Bool) :=
  match decl.kids.find? (·.prod == "param_list") with
  | some pl => (pl.kids.filter (·.prod == "param")).filterMap fun k =>
      match k.kids with
      | .leaf x :: rest => (p.typeAmong rest).map fun t =>
          if hasLeaf rest "&" then (x.text, MT.ref (.one t), true) else (x.text, MT.owned t, false)
      | _ => none
  | none => []

/-- The name a function's contract gives what a call returns, and its type. -/
def Prog.resultOf (p : Prog) (name : String) (decl : Tree) : Option (String × MT) :=
  match (decl.kids.filter (·.prod == "result_binding")).map fun (k : Tree) => k.kids with
  | [Tree.leaf x :: rest] => (p.typeAmong rest).map fun t => (x.text, .owned t)
  | _ => some ("(results)", .owned (listTy name))

/-- What a source function's declaration says: its parameters, contract and
result. -/
def Prog.written (p : Prog) (src : Source) (name : String) : Option (List (String × MT × Bool) × Contract × MT) := do
  let decl ← src.decls.find? fun d => d.prod == "fn_decl" && (readFn d).name == name
  let params := p.paramTys decl
  let (result, ty) ← p.resultOf name decl
  let bare : Contract := { params := params.map (·.1), result, requires := [], ensures := [] }
  return (params, ((writtenContract decl).getD bare).measures p.input.relSetting (params.map fun (x, t, _) => (x, t)) (some ty), ty)

/-- The declaration of a host function, whose results a list names `a`, `b` and
`c`. -/
def hostDeclared (p : Prog) (fn : Fn Ty RelClause) : DeclaredFn p.setting :=
  let names := fn.boundary.params.map (·.name)
  let (resultTy, results) : MT × List (String × MT) := match fn.boundary.results with
    | [r] => (.owned r, [("result", .owned r)])
    | rs => (.owned (listTy fn.name), ["a", "b", "c"].zip (rs.map .owned))
  { params := names, contract := { params := names, result := "result", requires := [], ensures := [] }, resultTy
    ctx := { params := fn.boundary.params.map fun x => (x.name, if x.mode == .owned then .owned x.type else .ref (.one x.type))
             written := (p.rows (· == .writes) fn.name).map (·.1), results, supplied := true } }

def Prog.declared (p : Prog) (src : Source) (name : String) : Option (DeclaredFn p.setting) :=
  match p.spec? ((p.declaredAs.lookup name).getD name), host? name with
  | some app, _ => app.declared p.setting some
  | _, some fn => some (hostDeclared p fn)
  | _, _ => (p.written src name).map fun (ps, contract, ty) =>
      { params := contract.params, contract, resultTy := ty
        ctx := { params := ps.map fun (x, t, _) => (x, t), written := (p.rows (· == .writes) name).map (·.1),
                 results := [(contract.result, ty)] } }

/-- The type of a place, its base's from the table. -/
def Prog.placeTy (p : Prog) (place : Tree) : Option MT :=
  match place.kids with
  | .node "pbase" [.leaf x] :: steps => steps.foldl (init := p.tys.lookup x.text) fun t s =>
      t.bind fun t =>
        if isReferentStep s then
          match t with
          | .ref (.one u) => some (.owned u)
          | _ => none
        else
          match s.kids with
          | [.leaf _, .leaf f] =>
            if (p.input.measureCell t f.text).isSome then some (.owned u64)
            else (p.input.field t f.text).map (·.2)
          | .leaf o :: _ :: rest => if o.text == "[" && !hasNode rest "range_tail" then p.input.element t else none
          | _ => none
  | _ => none

def Prog.atomTy (p : Prog) (a : Tree) : Option MT :=
  match a.kids with
  | [.leaf t] =>
    match literalValue t with
    | .ok v => firstCaseLitTy v
    | .error _ => none
  | [.node "borrow_expr" [_, q]] =>
    match runBorrow? q with
    | none => (p.placeTy q).bind firstCaseRefOf
    | some run => do
      let some (.owned base) := p.placeTy run.base | none
      let some .contiguous := p.input.cells.rangeKind base | none
      let some (.owned elem) := p.input.element (.owned base) | none
      return .ref (.run false elem)
  | [.leaf _, q] => p.placeTy q
  | [q] => p.placeTy q
  | _ => none

def Prog.exprTy (p : Prog) (prm : RowParams) (src : Source) (f : SourceFn) (e : Tree) : Option MT :=
  match e.kids with
  | [a, .node "infix_tail" [op, _]] => if op.prod == "compare_op" then some (.owned Ty.bool) else p.atomTy a
  | [.node "atom" ak] => p.atomTy (.node "atom" ak)
  | [.node "call" ck] =>
    let call := Tree.node "call" ck
    match (callOf prm src e).map (·.1.name), (instanceAt prm f.name call).map (·.name) with
    | some g, _ | none, some g => (p.declared src g).map (·.resultTy)
    | none, none =>
      ((call.kids.find? (·.prod == "callee")).bind fun c => p.tyOf (c.tokens.map (·.text))).map .owned
  | _ => none

def Prog.stateParams (p : Prog) (l : Linked) : SourceStateParams p.setting where
  entry f := (p.written l.src f.name).map fun (ps, contract, _) => { fn := f.name, params := ps, contract, ctx := {} }
  declared := p.declared l.src
  litTy := firstCaseLitTy
  exprTy f _ := p.exprTy l.prm l.src f
  refOf := firstCaseRefOf
  stateOf := firstCaseStateOf
  headerInvariants _ _ := []
  localInvariant _ _ := none
  separation _ _ := none
  rowReading st r args := (readOccurrence MT.ownedTy? st r args).map (.occurrence (Inventory.of p.own) [])

def Prog.sym (p : Prog) (l : Linked) : SrcCode p.setting := Kernel.srcCode l.prm (p.stateParams l) l.src

def Prog.derives (p : Prog) : State p.setting → Obligation → Bool := ObligationProblem.derives

/-! ## The run, read at the points of the source -/

export Kernel.Prelude.LinkedPoints (pointOf linkedAt frameOf modeOf strandOf machineOf)

#guard [CallPoint.source (FirstCaseCorners.sp "main" [1]), .enter 3, .resume 2].all fun q => linkedAt (pointOf q) == q

-- Neither an incomplete address nor a member's saved caller can select
-- a definition. Only the first phase is a possible call destination.
#guard [ { suppliedPt 0 with pos := [] }, { suppliedPt 2 with pos := [2, 0] },
    { suppliedPt 3 with phase := 2 }, { suppliedPt 4 with caller := some (.call ([], 0)) } ].all fun q =>
  linkedAt q == .source q && linkPoint q [] == .source q
#guard linkPoint (suppliedPt 2) [] == .enter 2
#guard let q := pointOf (.resume 2)
  linkedAt q == .resume 2 && linkPoint q [] == .source q

private def suppliedAddresses : Bool := Id.run do
  let inv := Inventory.of []
  let array : Prelude.Application :=
    { id := "filled", name := "array_filled", types := [u8], consts := [.lit 1] }
  let create : Prelude.Application := { id := "new", name := "shared_new", types := [u8] }
  let some defs := sourceDefinitions inv {} [array, create] | return false
  let nameAt := fun q => (suppliedRow? defs q).map Prod.fst
  return nameAt (suppliedPt 0) == some "filled" && nameAt (resumePt 0) == none &&
    nameAt (suppliedPt 1) == some "new" && nameAt (resumePt 1) == some "new" &&
    nameAt (suppliedPt 2) == none && nameAt (resumePt 2) == none &&
    (sourceDefinitions inv {} [array, { create with id := array.id }]).isNone &&
    (sourceDefinitions inv {} [{ array with name := "missing" }]).isNone &&
    (sourceDefinitions inv {} []).isSome

#guard suppliedAddresses

-- Do not assume a second successful link. A change of inputs must
-- neither repair a missing instance nor remove a valid continuation.
example (inv : Inventory) (left right : Inputs) (apps : List Prelude.Application) :
    (sourceDefinitions inv left apps).map (List.map fun d => d.after.isSome) =
      (sourceDefinitions inv right apps).map (List.map fun d => d.after.isSome) :=
  linkDefinitions_phases inv left right apps suppliedPt resumePt

example (inv : Inventory) (left right : Inputs) (apps : List Prelude.Application)
    (prm : RowParams) (src : Source) (calls : List ((String × Nat) × CallName)) :
    (LinkedSites.ofSource inv left prm src apps calls).map (·.sites.base.source) =
      (LinkedSites.ofSource inv right prm src apps calls).map (·.sites.base.source) :=
  LinkedSites.source_independent inv left right prm src apps calls

-- A prior resolution belongs to one caller and token. A new choice
-- there takes priority, including when its index is missing.
private def retainedTargets : Bool := Id.run do
  let inv := Inventory.of []
  let tc := executionCells inv {}
  let some host := host? "std::process::exit_status" | return false
  let app : Prelude.Application :=
    { id := "filled", name := "array_filled", types := [u8], consts := [.lit 1] }
  let some [d] := sourceDefinitions inv {} [app] | return false
  let prior := linkedParams (CallForms.params []) tc [app] [d.fn]
    [(("main", 1), .host host), (("other", 1), .supplied 0), (("main", 2), .host host)]
  let linked := linkedParams prior tc [app] [d.fn] [(("main", 2), .supplied 1)]
  let stale := linkedParams prior tc [] [] []
  let renamed := linkedParams prior tc [{ app with id := "replacement" }]
    [{ d.fn with name := "replacement" }] []
  return (linked.target "main" 1).map (·.name) == some host.name &&
    (linked.target "other" 1).map (·.name) == some app.id &&
    (linked.target "main" 2).isNone && (linked.target "other" 2).isNone &&
    (stale.target "other" 1).isNone && (renamed.target "other" 1).isNone

#guard retainedTargets

/-- Direct exchange has no written type arguments. The two calls
need different definitions even when the declaration name is the same. -/
private def concreteApplications : Bool := Id.run do
  let entry : Modules.Inst := { fn := .decl bundleModule "main" }
  let inv := Inventory.of []
  let read := Prelude.Application.ofKey inv entry
  let bare : Modules.Inst := { fn := .prel "swap" }
  let some small := implicitKey? "swap" [u8, u8] | return false
  let some wide := implicitKey? "swap" [u64, u64] | return false
  let some a := read small | return false
  let some b := read wide | return false
  let key := fun n => ({ fn := .prel "array_filled", tys := [u64.toTyRef 0, [.const n]] } : Modules.Inst)
  let some c := read (key 1) | return false
  let some d := read (key 2) | return false
  let some defs := sourceDefinitions inv {} [a, b, c, d] | return false
  return (read bare).isNone && (read entry).isNone && (read { wide with fns := [small] }).isNone &&
    (implicitKey? "array_filled" [u64]).isNone &&
    a.id == ReadRecords.unitName entry small && a.id != b.id && a.types == [u8] && b.types == [u64] &&
    c.id != d.id && c.consts == [.lit 1] && d.consts == [.lit 2] &&
    defs.map (·.fn.name) == [a.id, b.id, c.id, d.id] &&
    (sourceDefinitions inv {} [a, b, a]).isNone

#guard concreteApplications

/-- Two dispatches at one row-visible activation number. These are
isolated row executions. The guard machine still has to produce the
installation and retirement history between them. -/
private def filledPairs : Option (List Bool) := do
  let entry : Modules.Inst := { fn := .decl bundleModule "main" }
  let key : Modules.Inst := { fn := .prel "array_filled", tys := [Ty.u64.toTyRef 0, [.const 1]] }
  let app ← Prelude.Application.ofKey ChapterSettingCases.input.inv entry key
  guard (app.id == ReadRecords.unitName entry key)
  let c ← LinkedSites.ofSource ChapterSettingCases.input.inv {} (CallForms.params [])
    { aliases := [], fns := [] } [app] []
  let [defn] := c.definitions | none
  let sel ← defn.selected
  let σ := ChapterSettingCases.σ
  let d ← sel.declared σ some
  let [("value", .owned ty)] := d.ctx.params | none
  let [⟨none, .rel len⟩, ⟨none, .range filled⟩] := d.contract.ensures | none
  let [binder] := filled.binders | none
  guard (defn.fn.name == app.id && sel.fn.name == app.name && defn.after.isNone &&
    ty == Ty.u64 && filled.name == "filled" && filled.guards.isEmpty && filled.concl.length == 1)
  let act : ActId := ([], 1)
  let atValue := Place.binding act "value"
  let runRow := fun (n : Nat) => do
    let v := Owned.int 64 false (Int.ofNat n)
    let s : Store := { roots := [(atValue.root, .owned v),
      (.binding act (entryName "value"), .owned v)], acts := [act] }
    let .ok after _ (.ret [arr]) := execRow {} (Code.rowAt c (suppliedPt 0) act) s [] | none
    guard (after.get? atValue == some (.owned v) && arr == Owned.fullArray [v] &&
      σ.typed v (.owned ty) && σ.typed arr d.resultTy)
    return (s, v, after, arr)
  let (s0, v0, t0, arr0) ← runRow 0
  let (s1, v1, t1, arr1) ← runRow 1
  let holds := fun (before : Store) (value : Owned) (after : Store) (arr : Owned) => do
    let result := d.contract.result
    let frame := returnFrame σ [⟨"value", atValue.root, .owned value, .owned ty⟩]
      ⟨result, .binding act result, .owned arr, d.resultTy⟩ before after (ValidityDigest.ofTrace #[])
    guard (evalRel σ.toRelSetting frame len == some true &&
      evalInt σ.toRelSetting frame binder.lo == some 0 && evalInt σ.toRelSetting frame binder.hi == some 1)
    let [eq] := filled.concl | none
    let atZero ← evalRel σ.toRelSetting (frame.bind binder.var 0) eq
    guard (atZero == decideRange σ.toRelSetting frame filled)
    return atZero
  return [← holds s0 v0 t0 arr0, ← holds s1 v1 t1 arr1,
    ← holds s0 v0 t1 arr1, ← holds s1 v1 t0 arr0]

#guard filledPairs == some [true, true, false, false]

/-- The second instance clears a one-element window at its caller's
place. The first instance has no continuation. -/
private def clearAtSource : Bool := Id.run do
  let inv := Inventory.of []
  let apps : List Prelude.Application := [
    { id := "filled", name := "array_filled", types := [u8], consts := [.lit 1] },
    { id := "empty", name := "clear", types := [slots1, u8] }]
  let some defs := sourceDefinitions inv {} apps | return false
  let prm := linkedParams (CallForms.params []) (executionCells inv {}) apps (defs.map (·.fn))
    [(("main", 7), .supplied 1)]
  let some target := prm.target "main" 7 | return false
  let .supplied entry := target.kind | return false
  let sites : SiteCode := { base := { source := { aliases := [], fns := [] }, params := prm }, sites := [] }
  let dispatch := linkedRow defs sites.rowAt
  let a : ActId := ([], 1)
  let caller : ActId := ([], 0)
  let p := Place.binding caller "w"
  let w := Owned.fullArray [.int 8 false 7]
  let st : Store := { roots := [(.binding caller "w", .owned w), (.binding a "window", .ref p)], acts := [a, caller] }
  let .outside why := sites.rowAt entry a | return false
  let .ok out _ (.scopeExit [] [] next) := execRow {} (dispatch entry a) st [] | return false
  let some (.owned v) := out.get? p | return false
  let some view := (WindowLayout.machine false).view v | return false
  let .finish (.ret [.unit]) := dispatch next a | return false
  let .outside _ := dispatch (resumePt 0) a | return false
  return why == whyUnlinked && entry == suppliedPt 1 && target.name == "empty" &&
    view.len == 0 && view.cap == 1 && next == resumePt 1

#guard clearAtSource

-- Distinguish the two pending owners and their walks before any
-- release runs. The array has no unused slot.
private def clearOwners (collide : Bool) : Bool := Id.run do
  let ty := shared u8
  let slots := Ty.prelude "Slots" [ty] [.lit 2]
  let app : Prelude.Application := { id := "discard", name := "clear", types := [slots, ty] }
  let some c := LinkedSites.ofSource (Inventory.of []) {} (CallForms.params [])
    { aliases := [], fns := [] } [app] [] | return false
  let a : ActId := ([], 1)
  let caller : ActId := ([], 0)
  let p := if collide then Place.binding a "%cleared0" else Place.binding caller "w"
  let w := Owned.fullArray [.handle ([], 3), .handle ([], 7)]
  let st : Store := { roots := [(p.root, .owned w), (.binding a "window", .ref p)], acts := [a, caller] }
  let .ok out _ (.scopeExit ["%cleared0", "%cleared1"] [(x, fx), (y, fy)] next) :=
    execRow {} (Code.rowAt c (suppliedPt 0) a) st [] | return false
  let some (.owned vx) := out.get? x | return false
  let some (.owned vy) := out.get? y | return false
  let .ok _ [] (.ret [.unit]) := execRow {} (Code.rowAt c next a) out [] | return false
  let some (.owned final) := out.get? p | return false
  let preserved := ((WindowLayout.machine false).view final).any (fun v => v.len == 0 && v.cap == 2)
  return (if collide then final == vx && !preserved else preserved) && x == Place.binding a "%cleared0" && y == Place.binding a "%cleared1" &&
    fx vx == [([], 3)] && fy vy == [([], 7)] && next == resumePt 0

#guard clearOwners false
-- A malformed binding aliases the first release destination. The
-- successful row alone does not imply that the empty window survives.
#guard clearOwners true

example {tys : List Ty} {vs : List Owned} {out : WinResult}
    (admits : (winClear.admits tys).isSome = true)
    (ev : winClear.eval Layouts.machine tys vs = some out) :
    out.result = .unit ∧ ∃ ty w L v, tys = [ty] ∧ vs = [w] ∧
      viewOf Layouts.machine ty w = some (L, v) ∧ out.released = v.elems.filter Owned.releaseWork :=
  clear_result admits ev

-- The redirected window, rather than a possibly shadowed caller
-- binding, must contain the evaluator's output when staging finishes.
example {tc : TypeCells Ty} {tys : List Ty} {a : ActId} {vs : List Owned}
    {q : Place} {old v : Owned} {out : WinResult} {next : SourcePt}
    {r : StrandReach} {s t : Store} {acc events : List RowEvent} {ctl : Control SourcePt}
    (one : out.windows = [v])
    (apart : ∀ x ∈ clearedOwners out.released,
      ((Place.binding a x.1).redirectBy r.redirect).overlaps (q.redirectBy r.redirect) = false)
    (ran : execRow r (windowEdits tc winClear tys a vs [(q, old)] out next) s acc = .ok t events ctl) :
    ownedAt t (q.redirectBy r.redirect) = some v :=
  whole_window_written (by rfl) one (fun _ => apart) ran

example {a : ActId} {vs : List Owned} {walk : Owned → List ObjId} {next : SourcePt}
    {r : StrandReach} {s t : Store} {acc events : List RowEvent} {ctl : Control SourcePt}
    (apart : placesApart ((clearedOwners vs).map fun x =>
      (Place.binding a x.1).redirectBy r.redirect) = true)
    (ran : execRow r (clearExit a walk vs next) s acc = .ok t events ctl) :
    ∀ x ∈ clearedOwners vs,
      t.get? ((Place.binding a x.1).redirectBy r.redirect) = some (.owned x.2) :=
  clear_owners_written apart ran

example {σ : StateSetting} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} {callee : String} {before s t : Store}
    {tc : TypeCells Ty} {tys : List Ty} {a : ActId} {vs : List Owned}
    {q : Place} {old : Owned} {out : WinResult} {next : SourcePt}
    {r : StrandReach} {acc events : List RowEvent} {ctl : Control SourcePt}
    (op : σ.rowOp callee = some "take_back")
    (gives : storeGives σ "take_back" before params = some (out.windows, out.result))
    (places : windowPlaces (σ := σ) params = [q])
    (target : q.redirectBy r.redirect = q)
    (held : ownedOf (some result.held) = some out.result)
    (ran : execRow r (windowEdits tc winTakeBack tys a vs [(q, old)] out next) s acc = .ok t events ctl) :
    out.windows.length = 1 ∧ rowExecuted σ callee params result before t = true :=
  whole_window_executed (row := winTakeBack) op gives places target held (by rfl)
    (by intro impossible; cases impossible) ran

private def freeAtSource : Bool := Id.run do
  let app : Prelude.Application := { id := "dispose", name := "free_empty", types := [slots1] }
  let some c := LinkedSites.ofSource (Inventory.of []) {} (CallForms.params [])
    { aliases := [], fns := [] } [app] [] | return false
  let a : ActId := ([], 1)
  let p := Place.binding a "window"
  let store := fun v => ({ roots := [(p.root, .owned v)], acts := [a] } : Store)
  let some empty := Prelude.emptyWindow slots1 1 | return false
  let first := Code.rowAt c (suppliedPt 0) a
  let .ok before _ (.scopeExit ["window"] [(owner, _)] next) :=
    execRow {} first (store empty) [] | return false
  let .finish (.ret [.unit]) := Code.rowAt c next a | return false
  let .stuck reason := execRow {} first (store (.fullArray [.int 8 false 7])) [] | return false
  return owner == p && before.get? owner == some (.owned empty) && next == resumePt 0 &&
    reason == "free_empty requires an empty window"

#guard freeAtSource

-- Invert the actual entry before any release or return. The result
-- includes the ordered argument reads, not just a successful lookup.
example {c : LinkedSites} {inv : Inventory} {inputs : Inputs} {apps : List Prelude.Application}
    {i : Nat} {app : Prelude.Application} {sel : Specialization} {row : WindowRow}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some row)
    (kept : row.consumes = false)
    {a : ActId} {reach : StrandReach} {s t : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (Code.rowAt c (suppliedPt i) a) s [] = .ok t events ctl) :
    ∃ hs es u vs ws reads out,
      ArgumentSteps (executionCells inv inputs) a reach s sel.fn.boundary.params hs es u ∧
      OperandReads reach u hs vs ws reads ∧
      row.eval Layouts.machine (sel.fn.boundary.params.map (·.type)) vs = some out ∧
      out.windows.length = ws.length ∧
      execRow reach (windowEdits (executionCells inv inputs) row
        (sel.fn.boundary.params.map (·.type)) a vs ws out (resumePt i)) u (([] ++ es) ++ reads) =
          .ok t events ctl ∧
      WindowExit (executionCells inv inputs) a
        (sel.fn.boundary.params.map (·.type)) row out (resumePt i) ctl :=
  (LinkedSites.window_entry linked index chosen lookup kept ran).2

#print axioms LinkedSites.rowsFromSupplyFor
#print axioms LinkedSites.entry_reading

/-- An ordinary point keeps its site. A supplied name only labels
rows that actually exist, even if the source fallback labels every point. -/
private def layoutRows : Bool := Id.run do
  let apps : List Prelude.Application := [
    { id := "made", name := "array_filled", types := [u8], consts := [.lit 1] },
    { id := "cell", name := "shared_new", types := [u8] }]
  let some c := LinkedSites.ofSource (Inventory.of []) {} (CallForms.params [])
    { aliases := [], fns := [] } apps [] | return false
  let main : SourcePt := { fn := "main", pos := [] }
  let layout := c.layout { site := fun _ => some ("main", 0), entry := fun _ => some main }
  return layout.entry "main" == some main && layout.site main == some ("main", 0) &&
    layout.entry "cell" == some (suppliedPt 1) && layout.entry "made" == some (suppliedPt 0) &&
    layout.supplied (suppliedPt 0) == some "made" && layout.supplied (resumePt 0) == none &&
    layout.supplied (suppliedPt 1) == some "cell" && layout.supplied (resumePt 1) == some "cell" &&
    layout.site (suppliedPt 1) == none && layout.site (resumePt 1) == none &&
    layout.supplied (suppliedPt 2) == none && layout.supplied { resumePt 1 with phase := 2 } == none &&
    layout.supplied main == none

#guard layoutRows

-- A fabricated begin cannot use a supplied continuation, even if its
-- test is always defined and its next point is a real resume.
example (o : ObjId) (h : Atomic) (i : Nat) :
    ¬ SuppliedAction ([], 0) (.atomicBegin o h (resumePt i)) := by
  intro bad
  cases bad

example {c : LinkedSites} {inv : Inventory} {env : Env} {apps : List Prelude.Application}
    (link : sourceDefinitions inv env.inputs apps = some c.definitions)
    {m : Machine SourcePt} (reach : Reaches c env (Machine.start c) m)
    {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {rest : List (Frame SourcePt)}
    (at_ : m.strand? s = some st) (frames : st.frames = f :: rest)
    {base : PointLayout SourcePt} {fn : String} (mark : (c.layout base).supplied f.point = some fn)
    (o : ObjId) (h : Atomic) (seen : List (Held × Nat)) (next : SourcePt) :
    st.mode ≠ .atomic o h seen next :=
  LinkedSites.not_waiting link reach at_ frames mark

-- The supplied name at a resume is present only when its row exists.
example {a b : LinkedSites} {inv : Inventory} {left right : Inputs} {apps : List Prelude.Application}
    (l : sourceDefinitions inv left apps = some a.definitions)
    (r : sourceDefinitions inv right apps = some b.definitions)
    (base : PointLayout SourcePt) : a.layout base = b.layout base :=
  LinkedSites.same_layout l r base

-- The release list and both positions of a close belong to this
-- invocation, even if a caller has a binding of the same name.
example (a b : ActId) (different : a ≠ b) (next : SourcePt) :
    ¬ SuppliedAction a (.close (Place.binding b "x") (resultPlace a) next) := by
  rintro ⟨⟨_, eq⟩, _⟩
  exact different (Root.binding.inj (congrArg Place.root eq.symm)).1

example (a b : ActId) (different : a ≠ b) (next : SourcePt) :
    ¬ SuppliedAction a (.scopeExit ["x", "y"]
      [(Place.binding a "x", fun _ => []), (Place.binding b "y", fun _ => [])] next) := by
  intro own
  obtain ⟨_, eq⟩ := own (Place.binding b "y", fun _ => []) (by simp)
  exact different (Root.binding.inj (congrArg Place.root eq.symm)).1

example (a : ActId) (next : SourcePt) (q : Place)
    (mem : q ∈ (Control.close (Place.binding a "shared") (resultPlace a) next).ownPlaces) :
    ∃ x, q = Place.binding a x :=
  SuppliedAction.binding (a := a) (ctl := .close (Place.binding a "shared") (resultPlace a) next)
    ⟨⟨"shared", rfl⟩, rfl⟩ mem

-- `supply_after_returns` excludes this row at a continuation: it asks for
-- another input and goes on at its own point. Its control is private and
-- its point exists, so only the claim that nothing follows refuses it.
private def reentering (i : Nat) : ActId → Row SourcePt :=
  fun a => .finish (.input (resultPlace a) (resumePt i))

example (i : Nat) (a : ActId) : Fine (Ends (resumePt i) True a) (reentering i a) :=
  .finish _ (.inl ⟨.input, trivial⟩)

example (i : Nat) (a : ActId) : ¬ Fine (Ends (resumePt i) False a) (reentering i a) := by
  intro fine
  rcases fine.exec (reach := {}) (s := {}) (acc := [])
    (show execRow {} (reentering i a) {} [] = .ok {} [] (.input (resultPlace a) (resumePt i)) from rfl) with
    ⟨_, impossible⟩ | ⟨_, returned⟩
  · exact impossible
  · cases returned

-- Use the real supplied address decoder, but substitute a faulty row.
-- Its reachable wait fails the operations condition even though the
-- row itself finishes and the target exists.
namespace FaultyWait

private def why := "a subscript past the elements of a range reference"
private def header : Atomic := { test := fun _ => .outside why }
private def initial : EntryStart :=
  { caller := [("cell", .handle ([], 0))]
    objects := [⟨.shared, 1, .unit, fun _ => []⟩] }

private structure Bad where
  fn : Fn Ty RelClause

private def table (b : Bad) : List (Definition SourcePt) :=
  [{ fn := b.fn, entry := suppliedPt 0,
     first := fun _ => .finish (.atomicBegin ([], 0) header (resumePt 0)) }]

private instance : Code Bad SourcePt where
  entry _ := suppliedPt 0
  rowAt b := linkedRow (table b) fun _ _ => .outside whyUnlinked

private def points (b : Bad) : PointLayout SourcePt where
  site _ := none
  entry _ := some (suppliedPt 0)
  supplied p := (suppliedRow? (table b) p).map Prod.fst

example (fn : Fn Ty RelClause) :
    ¬ SuppliedGuardsDefinedFor (Bad.mk fn) (points ⟨fn⟩) {} initial := by
  intro defined
  let b := Bad.mk fn
  let m := startWith b initial
  let n := (stepBy b {} m []).getD m
  let f : Frame SourcePt := { point := suppliedPt 0, act := initial.act, origin := [] }
  let st : Strand SourcePt :=
    { id := [], frames := [f], steps := 1, mode := .atomic ([], 0) header [] (resumePt 0) }
  have reach : Reaches b {} m n := .step _ n _ (.strand []) rfl (.refl _)
  exact defined n [] st f [] fn.name ([], 0) header [] (resumePt 0) reach rfl rfl rfl rfl why rfl
    (by decide +kernel)

end FaultyWait

example {c : LinkedSites} {inv : Inventory} {env : Env} {apps : List Prelude.Application}
    (link : sourceDefinitions inv env.inputs apps = some c.definitions)
    (base : PointLayout SourcePt) (start : EntryStart) (received : start.Formed) :
    SuppliedGuardsDefinedFor c (c.layout base) env start :=
  LinkedSites.guards_defined link received

/-- A bare object builder has no selected contract. It cannot be the
whole definition stored by the linker, even with the right instance name. -/
example {P : Type} {inv : Inventory} {inputs : Inputs} {apps : List Prelude.Application}
    {start : P} {source : List (Definition (CallPoint P)) → P → ActId → Row (CallPoint P)}
    {c : LinkedCode P} {i : Nat} (linked : LinkedCode.ofInstances inv inputs start apps source = some c)
    (tc : TypeCells Ty) (fn : Fn Ty RelClause) (param : BoundaryParam Ty) (op : ObjectOp) :
    c.definitions[i]? ≠ some (objectDefinition tc fn param op (.enter i) (.resume i)) := by
  intro found
  obtain ⟨_, _, _, _, _, _, eq⟩ := linkedDefinition linked found
  have bad := congrArg (fun d => d.selected) eq
  cases bad

/-- The constructors share their argument name. Only the selected
definition determines the kind and the instance to resume. -/
private def creationRows : Bool := Id.run do
  let apps : List Prelude.Application := [
    { id := "one", name := "shared_new", types := [u8] },
    { id := "two", name := "frozen_new", types := [u8] },
    { id := "three", name := "decision_cell_new", types := [] }]
  let some c := LinkedSites.ofSource (Inventory.of []) {} (CallForms.params [])
    { aliases := [], fns := [] } apps [] | return false
  let [one, two, three] := c.definitions | return false
  let names := fun (d : Definition SourcePt) => (d.fn.name, d.selected.map (·.fn.name))
  unless names one == ("one", some "shared_new") && names two == ("two", some "frozen_new") &&
    names three == ("three", some "decision_cell_new") do return false
  let a : ActId := ([], 1)
  let arg : Owned := .int 8 false 7
  let st : Store := { roots := [(.binding a "value", .owned arg)], acts := [a] }
  let runAt := fun pt => execRow {} (Code.rowAt c pt a) st []
  let .ok _ _ (.create .shared _ x p s) := runAt (suppliedPt 0) | return false
  let .ok _ _ (.create .frozen _ y q f) := runAt (suppliedPt 1) | return false
  let .ok _ _ (.create .word _ z r d) := runAt (suppliedPt 2) | return false
  let h := Owned.handle ([], 4)
  let returned : Store := { roots := [(.binding a resultName, .owned h)], acts := [a] }
  return x == arg && y == arg && z == .agg false 0 .nil &&
    p == resultPlace a && q == p && r == p &&
    s == resumePt 0 && f == resumePt 1 && d == resumePt 2 &&
    [s, f, d].all fun pt =>
      match execRow {} (Code.rowAt c pt a) returned [] with
      | .ok out _ (.ret [v]) => v == h && (out.get? p).isNone
      | _ => false

#guard creationRows

/-- A close initializes its own result. The resume consumes exactly
what is there, including Some(None) when the state is itself absent. -/
private def closeRows : Bool := Id.run do
  let app : Prelude.Application := { id := "close", name := "shared_close", types := [optional u8] }
  let some c := LinkedSites.ofSource (Inventory.of []) {} (CallForms.params [])
    { aliases := [], fns := [] } [app] [] | return false
  let a : ActId := ([], 2)
  let st : Store := { roots := [(.binding a "shared", .owned (.handle ([], 1)))], acts := [a] }
  let .ok initial _ (.close handle dest next) :=
    execRow {} (Code.rowAt c (suppliedPt 0) a) st [] | return false
  let noneValue : Owned := .agg false 0 .nil
  let someNone := Owned.agg false 1 (.full noneValue .nil)
  let some handed := initial.put dest (some (.owned someNone)) | return false
  let resume := Code.rowAt c next a
  let .ok early _ (.ret [x]) := execRow {} resume initial [] | return false
  let .ok late _ (.ret [y]) := execRow {} resume handed [] | return false
  let .stuck _ := execRow {} resume st [] | return false
  return handle == Place.binding a "shared" && dest == resultPlace a && next == resumePt 0 &&
    initial.get? dest == some (.owned noneValue) && x == noneValue && y == someNone &&
    (early.get? dest).isNone && (late.get? dest).isNone

#guard closeRows

/-- The caller's creation walk and the callee's actual control must both
use the release order of this run, even for the same specialization. -/
private def mapCreation (order : EntryOrder) (expected : List ObjId) : Bool := Id.run do
  let ty := Ty.prelude "ConcurrentHashMap" [shared u8]
  let text := FirstCaseCorners.textOf [
    "fn main(t: ConcurrentHashMap<Shared<u8>>) -> result: u8 pure {",
    "  let cell = shared_new::<ConcurrentHashMap<Shared<u8>>>(value: move t);",
    "  return 0_u8;", "}"]
  let picks : List Pick := [("shared_new", [ty], [])]
  let some l := CallForms.link text picks [] { inputs := { maps := { releases := order } } } | return false
  let some [((caller, token), .supplied 0)] := namedCalls l.src false picks | return false
  let some target := l.prm.target caller token | return false
  let some (.create .shared declared) := target.object | return false
  let value := fun n => some (Owned.agg false 1 (.full (.handle ([], n)) .nil))
  let some v := (Owned.emptyMap 0).setAt [Layout.slots, 500] (value 1) | return false
  let some w := v.setAt [Layout.slots, 16] (value 2) | return false
  let a : ActId := ([], 1)
  let store : Store := { roots := [(.binding a "value", .owned w)], acts := [a] }
  let .ok _ _ (.create .shared actual saved dest (.resume 0)) :=
    execRow {} (Code.rowAt l.code (.enter 0) a) store [] | return false
  return target.name == "shared_new#0" && saved == w && dest == resultPlace a &&
    actual saved == expected && declared w == expected

#guard mapCreation {} [([], 2), ([], 1)]
#guard mapCreation { arrange := List.reverse, perm := fun l => l.reverse_perm } [([], 1), ([], 2)]

def Prog.run (p : Prog) (l : Linked) : List (Machine SourcePt) :=
  (FirstCaseCorners.picked l.code p.env 4000 (Machine.start l.code)).map machineOf

/-- The row a frame of the linked code executes, and what it leaves. -/
def rowOf (l : Linked) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) :=
  (m.strand? s).map fun st => execRow st.reach (Code.rowAt l.code (linkedAt f.point) f.act) m.store []

/-- Read the callee's reference arguments at entry, before the returning
frame disappears. A private observation belongs to this activation even
when an earlier trip through the same call used the same symbolic name. -/
private def returnInputs {σ : StateSetting} (F : FactsSpec σ) (k : FactsCarry)
    (sa : StepArrival SourcePt) (edge : Arrive σ) (f : Frame SourcePt)
    (store : Store) (history : σ.History) (result : Held) : List (String × Option Held) := Id.run do
  let some q := edge.called | return []
  let .continuation pt acts info _ := SymCode.into F.sym q | return []
  let some st := Kernel.stateAt F.sym F.derives pt | return []
  let before := st.applyAll acts
  let m := (callReadMap σ before info).2
  if m.inputs.isEmpty then return []
  let a := arrivalRead σ F.hist F.referent (some k.records) sa.strand f k.prev
  let params : List (RootEntry σ.toRelSetting) := info.refs.filterMap fun (x, ref) => do
    let ty ← before.tyOf (before.canon ref)
    let h ← a.entry.get? (.binding f.act x)
    return ⟨x, .binding f.act x, h, ty⟩
  let out : RootEntry σ.toRelSetting :=
    ⟨info.contract.result, .binding f.act info.contract.result, result, info.resultTy⟩
  return m.batch σ (returnFrame σ params out a.entry store history)

/-- The witness of an activation that goes on after a call, with the call's
result: what the callee's last row returns, or what the host gave. -/
def resultWitness (l : Linked) {σ : StateSetting} (F : FactsSpec σ) (k : FactsCarry) (next : Machine SourcePt)
    (sa : StepArrival SourcePt) : Option (ActId × Wit) := do
  let act := sa.frame.act
  let w ← k.wits.lookup act
  let [edge] := F.sym.arrive w.last sa.frame.point | none
  let name ← edge.result
  let f ← sa.stepped
  let (v, inputs) ← match sa.how with
    | .back => match rowOf l k.prev sa.strand f with
      | some (.ok store events (.ret vs)) =>
        let v := Held.owned (packResults vs)
        let history := F.hist (k.prev.afterRow sa.strand store events).trace
        some (v, returnInputs F k sa edge f store history v)
      | _ => none
    | _ => do
      let v ← ((next.trace.toList.drop k.prev.trace.size).findSome? fun e => match e.kind with
        | .hostNow _ _ _ v _ _ => some v
        | _ => none).orElse fun _ => (k.prev.strand? sa.strand).bind fun st => match st.mode with
          | .host _ _ _ _ out => out
          | _ => none
      pure (v, [])
  let own := inputs.foldl (fun acc (x, h) =>
    h.toList.map (fun value => (x, value)) ++ acc.filter (·.1 != x)) w.own
  return (act, { w with own := (name, v) :: own.filter (·.1 != name) })

def Prog.facts (p : Prog) (l : Linked) (c : SrcCode p.setting) : FactsSpec p.setting :=
  { src := l.src, sym := c, derives := p.derives, hist := ValidityDigest.ofTrace, referent := referentBinding }

/-- The checks of a run's machines in order. -/
def linkedCarries {σ : StateSetting} (l : Linked) (F : FactsSpec σ) (ms : List (Machine SourcePt)) : List FactsCarry :=
  match ms with
  | [] => []
  | m :: rest =>
    (rest.foldl (init := [factsStart F m]) fun ks next =>
      match ks with
      | [] => []
      | k :: _ =>
        let arrivals := stepArrivals k.prev next
        let results := arrivals.filterMap (resultWitness l F k next)
        let wits := results ++ k.wits.filter fun w => (results.lookup w.1).isNone
        factsFrom F k.records wits k.problems arrivals next :: ks).reverse

def Prog.carried_ (p : Prog) (l : Linked) (c : SrcCode p.setting) (ms : List (Machine SourcePt)) : List FactsCarry :=
  linkedCarries l (p.facts l c) ms

/-- What fails at the machines, of the frames in the source alone. -/
def Prog.runProblems (p : Prog) (l : Linked) (c : SrcCode p.setting) (ms : List (Machine SourcePt)) : List String :=
  (((p.carried_ l c ms).getLast?.map (·.problems)).getD []).filterMap fun q =>
    if l.src.has q.point then some s!"{q.point.fn} at {q.point.pos}, phase {q.point.phase}: {q.text}" else none

/-- What the acceptance of a program's states refuses. -/
def Prog.refusals (p : Prog) (l : Linked) (c : SrcCode p.setting) : List String :=
  let states := Kernel.statesOf c p.derives
  let at_ := fun (q : SPt) => s!"{q.fn} at {q.pos}, phase {q.phase}{if q.tag.isEmpty then "" else ", " ++ q.tag}"
  (missingCalls l.prm (p.stateParams l) l.src c).map (fun (q, g) => s!"{at_ q}: the call of {g} has no edge") ++
    (unformedCalls c states).map (fun (q, g) => s!"{at_ q}: the call of {g} is not formed") ++
    (DeclaredPlaces.codeProblems l.prm l.src c p.derives) ++
    (callRejections c p.derives).map (fun r => s!"a requirement at {r.site} is not derived") ++
    (stateRejections (p.stateParams l) l.src c p.derives).map (fun r => s!"{at_ r.point}: refused")

def Prog.failures (p : Prog) : List String :=
  match p.linked with
  | none => [s!"{p.what}: it does not link"]
  | some l =>
    let c := p.sym l
    let ms := p.run l
    let ended := if (ms.getLast?.bind (·.ended)).isSome then [] else ["the run does not end"]
    ((p.refusals l c).take 6 ++ ended ++ (p.runProblems l c ms).take 4 ++
      (DeclaredPlaces.StatementStepsCorners.unnoticedOf l.prm l.src c p.derives).take 4).map (s!"{p.what}: " ++ ·)

/-- The refusals of a program that is to be refused. -/
def Prog.refused (p : Prog) : List String := (p.linked.map fun l => p.refusals l (p.sym l)).getD []

def report (what : String) (ps : List Prog) : IO Unit := do
  let bad := ps.flatMap Prog.failures
  unless bad.isEmpty do throw (IO.userError (what ++ ":\n" ++ "\n".intercalate bad))

/-! ## The programs -/

private def owned (xs : List String) (t : Ty) : List (String × MT) := xs.map (·, .owned t)
def ends (n : Nat) (code : Int) (before : List Owned := []) (writes : List Held := []) : Env :=
  answering ((before ++ [Fixture.statusV code]).zipIdx.map fun (v, i) => (([], n + i), v)) writes

def placing (n : Nat) : Prog :=
  { what := s!"{n} values placed in a window of one slot"
    text := FirstCaseCorners.textOf (mainOf (["  let w = slots_new::<u8, 1>();"] ++
      List.replicate n "  place_back(window: &w, value: 7_u8);" ++ [exits "3_u8"]))
    picks := ("slots_new", [u8], [.lit 1]) :: List.replicate n ("place_back", [slots1, u8], [])
    tys := owned ["w"] slots1, env := ends 0 3 }

/-- A host call whose outcome is propagated [ERR-3], as a success and as a
failure. -/
private def attempted : String := "fn shut(f: &u8, d: u8) -> r: Result<u8, u8> writes(f) waits {
  let u = propagate std::probe::attempt(into: f, n: d);
  return std::probe::attempt(into: f, n: u);
}

fn code_of(r: Result<u8, u8>) -> v: u8 pure {
  match r {
    Ok(value: a) => {
      return a;
    }
    Err(error: b) => {
      return b *wrap 10_u8;
    }
  }
}

fn main() -> status: std::process::ExitStatus pure waits {
  let x = 0_u8;
  let first = shut(f: &x, d: 1_u8);
  let second = shut(f: &x, d: 2_u8);
  let c = code_of(r: first);
  let e = code_of(r: second);
  let s = c +wrap e;
  return std::process::exit_status(code: s);
}
"

/-- A host call as a condition, once false and once true. -/
private def asked : String := FirstCaseCorners.textOf (mainOf ["  let n = 0_u8;",
  "  if std::probe::below(value: 1_u8, by: 2_u8) {", "    set n = 10_u8;", "  } else {", "    set n = 20_u8;", "  }",
  "  if std::probe::below(value: 2_u8, by: 1_u8) {", "    set n = n +wrap 1_u8;", "  } else {",
  "    set n = n +wrap 2_u8;", "  }", exits "n"])

private def pairOwn : List (String × Decl) := [("pair results", record [("boxed", boxed u8), ("plain", u8)])]
private def boxNews (n : Nat) : List Pick := List.replicate n ("box_new", [u8], [])

def forms : List Prog := [
  placing 1,
  { what := "supplied calls in every position", text := everywhere, own := pairOwn, env := ends 0 93
    picks := boxNews 5 ++ [("shared_new", [u8], []), ("shared_close", [u8], [])]
    tys := owned ["chosen", "other", "boxed"] (boxed u8) ++ owned ["b", "v", "first", "plain", "state", "s"] u8 ++
      owned ["c"] Ty.bool ++ owned ["cell"] (shared u8) },
  { what := "one function at two types", text := twoTypes, picks := twoPicks false, env := ends 0 2
    tys := owned ["cell"] (shared u8) ++ owned ["whole"] (boxed (shared u8)) },
  { what := "a waiting host call of three results", text := triple
    env := ends 0 70 [.agg false 0 (Parts.ofList ([1, 2, 4].map (some ∘ codeV)))] [.owned (codeV 50)]
    own := [("std::probe::triple results", record [("a", u8), ("b", u8), ("c", u8)])]
    tys := owned ["x", "y", "a", "b", "c", "s"] u8 },
  { what := "results taken back out of hidden bindings", text := takenBack, picks := takenBackPicks, env := takenBackEnv
    own := pairOwn, tys := owned ["x", "y"] (boxed u8) ++ owned ["b", "v", "n", "m", "s"] u8 },
  { what := "a propagated host outcome", text := attempted, env := ends 0 65 [okV 4, okV 5, errV 6] [.owned (codeV 50)]
    through := [("shut", ["f"])]
    tys := ("f", .ref (.one u8)) :: owned ["x", "d", "u", "a", "b", "c", "e", "s"] u8 ++
      owned ["r", "first", "second"] (Ty.prelude "Result" [u8, u8]) },
  { what := "a host call as a condition", text := asked, env := ends 0 21 [.agg false 0 .nil, .agg false 1 .nil]
    tys := owned ["n"] u8 },
  { what := "a discarded result", text := discarding, picks := boxNews 1, env := ends 0 3 },
  { what := "in-place updates by host functions", text := updating, env := updatingEnv
    own := [("Ticket", { record [("value", u8)] with modifier := .nocopy }), ("Pair", record [("low", u8), ("high", u8)])]
    tys := owned ["pair"] (ownTy "Pair") ++ owned ["t"] (ownTy "Ticket") ++ owned ["v", "s"] u8 },
  { what := "a started close", text := startedClose, picks := closePicks, env := ends 0 5
    tys := owned ["h"] (shared u8) ++ owned ["r"] (optional u8) ++ owned ["n", "v"] u8 },
  { what := "a list with a call after a start", text := listAfterStart, env := ends 0 25
    own := [("pair results", record [("first", u8), ("second", u8)])], tys := owned ["x", "b", "a", "c", "t", "s"] u8 },
  { what := "discarded results in a loop", text := inLoop, picks := boxNews 2 ++ [("shared_new", [u8], [])], env := ends 0 6
    tys := owned ["sum"] u8 ++ owned ["i"] u64 ++ owned ["b"] (boxed u8) },
  { what := "a discarded close", text := nestedClose "", picks := nestedPicks, env := ends 0 4
    tys := owned ["a"] (shared u8) ++ owned ["b"] (shared (shared u8)) },
  { what := "a discarded close, started", text := nestedClose "spawn ", picks := nestedPicks, env := ends 0 4
    tys := owned ["a"] (shared u8) ++ owned ["b"] (shared (shared u8)) }]

#eval report "calls of library and host functions" forms

end SuppliedCallStates
