import Fixtures.SuppliedCallStates
import Whitefoot.StateAcceptance

/-! Temporary probe of item #1902, removed after its run: `heap_run.wf` and its
wrong variants, linked with the prelude's definitions, in the chapters' own
setting. -/

namespace Tmp1902

open Kernel Kernel.Prelude Fixture CallForms CallFormsTesting SuppliedCallStates

def u8 : Ty := .int 8 false
def slots : Ty := Ty.prelude "Slots" [u8]
def box : Ty := Ty.prelude "Box" [slots]

def prog (what text : String) (status : Int) (handles : List (String × String)) : Prog :=
  { what, text, picks := [("box_slots_new", [u8], []), ("place_back", [slots, u8], [])], handles, env := ends 0 status
    tys := [("run", .owned box), ("built", .owned box), ("at", .owned (.int 64 false))] ++
      ["a", "b", "c", "d", "ab", "cd", "all", "sum", "late"].map (·, MT.owned u8) }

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

section
variable (p : Prog)

def written (src : Source) (name : String) : Option (List (String × MT × Bool) × Contract × MT) := do
  let decl ← src.decls.find? fun d => d.prod == "fn_decl" && (readFn d).name == name
  let params := ((decl.kids.filter (·.prod == "param_list")).flatMap fun pl => pl.kids.filter (·.prod == "param")).filterMap
    fun k => match k.kids with
      | .leaf x :: rest => (typeAmong rest).map fun t => (x.text, MT.owned t, false)
      | _ => none
  let [Tree.leaf r :: rest] := (decl.kids.filter (·.prod == "result_binding")).map fun (k : Tree) => k.kids | none
  let ty := MT.owned (← typeAmong rest)
  let bare : Contract := { params := params.map (·.1), result := r.text, requires := [], ensures := [] }
  return (params, ((writtenContract decl).getD bare).measures p.input.relSetting (params.map fun (x, t, _) => (x, t)) (some ty), ty)

def declared (src : Source) (name : String) : Option (DeclaredFn p.setting) :=
  match p.spec? name, host? name with
  | some app, _ => app.declared p.setting some
  | _, some fn => some (hostDeclared p fn)
  | _, _ => (written p src name).map fun (ps, contract, ty) =>
      { params := contract.params, contract, resultTy := ty
        ctx := { params := ps.map fun (x, t, _) => (x, t), written := [], results := [(contract.result, ty)] } }

def tyOfName (x : String) : Option MT := p.tys.lookup x

def placeTy (q : Tree) : Option MT := (RelRead.place (RelRead.fuelOf q) q).bind (typeOf p.input.relSetting (tyOfName p))

def atomTy (a : Tree) : Option MT :=
  match a.kids with
  | [.leaf t] =>
    match literalValue t with
    | .ok v => firstCaseLitTy v
    | .error _ => none
  | [.node "borrow_expr" [_, q]] => (placeTy p q).bind firstCaseRefOf
  | [.leaf _, q] => placeTy p q
  | [q] => placeTy p q
  | _ => none

def exprTy (prm : RowParams) (src : Source) (f : SourceFn) (e : Tree) : Option MT :=
  match e.kids with
  | [a, .node "infix_tail" [op, _]] => if op.prod == "compare_op" then some (.owned Ty.bool) else atomTy p a
  | [.node "atom" ak] => atomTy p (.node "atom" ak)
  | [.node "call" ck] =>
    match (callOf prm src e).map (·.1.name), (instanceAt prm f.name (.node "call" ck)).map (·.name) with
    | some g, _ | none, some g => (declared p src g).map (·.resultTy)
    | none, none => none
  | _ => none

def stateParams (l : Linked) : SourceStateParams p.setting where
  entry f := (written p l.src f.name).map fun (ps, contract, _) => { fn := f.name, params := ps, contract, ctx := {} }
  declared := declared p l.src
  litTy := firstCaseLitTy
  exprTy f _ := exprTy p l.prm l.src f
  refOf := firstCaseRefOf
  stateOf := firstCaseStateOf
  headerInvariants f q :=
    match stmtAt f.body q with
    | some s => ((s.stmt.kids.filter (·.prod == "header_invariant")).filterMap RelRead.headerInvariant).map fun
        | .rel n r => .rel n (r.measures p.input.relSetting (tyOfName p))
        | .range c => .range (c.measures p.input.relSetting (tyOfName p))
    | none => []
  localInvariant f q :=
    match stmtAt f.body q with
    | some s => if s.stmt.prod == "invariant_stmt" then
        (RelRead.localInvariant s.stmt).map fun i => { i with rel := i.rel.measures p.input.relSetting (tyOfName p) } else none
    | none => none
  separation _ _ := none
  rowReading st r args := (readOccurrence MT.ownedTy? st r args).map (.occurrence (Inventory.of p.own) [])

def pt (q : SPt) : String := s!"{q.fn} {q.pos} phase {q.phase} {q.tag}"

def obText : Obligation → String
  | .defined _ i _ => s!"defined {i}"
  | .holds _ i _ _ => s!"holds {i}"
  | _ => "other"

/-- The headers' rejections. -/
def headerRefusals (c : SrcCode p.setting) : List String :=
  c.table.filterMap fun x =>
    match x.2 with
    | .header e eacts h =>
      match stateAt c p.derives e with
      | some est => if (headerRejection p.derives h (est.applyAll eacts)
          ((SymCode.nextInputs c x.1).filterMap fun (q, acts) => (stateAt c p.derives q).map (·.applyAll acts))).isNone
          then none else some s!"header {pt x.1}"
      | none => some s!"header {pt x.1}: no state"
    | _ => none

def faultText : SiteFault → String
  | .noState => "no state"
  | .unread w => s!"unread {w}"
  | .operation _ => "an operation"
  | .obligation o => s!"obligation {obText o}"
  | .unformed _ => "unformed"
  | .shadowing n => s!"shadowing {n}"
  | .repeated n => s!"repeated {n}"

def refusals (l : Linked) (c : SrcCode p.setting) : List String :=
  let states := Kernel.statesOf c p.derives
  (missingCalls l.prm (stateParams p l) l.src c).map (fun (q, g) => s!"missing {pt q} {g}") ++
    (unformedCalls c states).map (fun (q, g) => s!"unformed call {pt q} {g}") ++
    (unformedSteps c p.derives states).map (fun q => s!"unformed step {pt q}") ++
    (DeclaredPlaces.codeProblems l.prm l.src c p.derives) ++ headerRefusals p c ++
    (callRejections c p.derives).map (fun r => s!"call {r.site} {obText r.obligation}") ++
    (stateRejections (stateParams p l) l.src c p.derives).map (fun r => s!"state {pt r.point} {faultText r.fault}")

def stopText : Stop → String
  | .stuck why => s!"stuck: {why}"
  | .waits _ => "waits"
  | .exhausted => "exhausted"
  | .ended => "ended"

def report : String :=
  match p.linked with
  | none => s!"{p.what}: does not link"
  | some l =>
    let c := Kernel.srcCode l.prm (stateParams p l) l.src
    let ms := FirstCaseCorners.picked l.code p.env 4000 (Machine.start l.code)
    let run := match ms.getLast? with
      | none => "no machine"
      | some m =>
        let t := m.trace.toList
        let stops := (stopsOf l.code p.env m).map fun (s, x) =>
          let at_ := ((m.strand? s).bind (·.frames.head?)).map fun f => let q := pointOf f.point; s!"{q.fn} {q.pos} {q.phase}"
          s!"{at_}: {stopText x}"
        let frees := t.filterMap fun e => match e.kind with | .free n => some n | _ => none
        s!"{ms.length} machines, ended {(m.ended.map statusOf)}, stops {if m.ended.isSome then [] else stops}, passed {
          ((hostCalls t).map fun x => x.2.map fun v => intOf v)}, frees {frees}, strands {m.strands.length}, wrong status {wrongStatus t}"
    let facts := if (ms.getLast?.bind (·.ended)).isSome then (p.runProblems l c (ms.map machineOf)).take 4 else ["not read"]
    s!"{p.what}: refused {refusals p l c}; run {run}; facts {facts}"

end

def sub (s a b : String) : String := b.intercalate (s.splitOn a)

#eval show IO Unit from do
  let heap ← IO.FS.readFile "../tests/programs/heap_run.wf"
  let own := [("total", "run")]
  let loop := "0_u64..4_u64"
  let programs : List Prog := [
    prog "as written" heap 12 own,
    prog "loop to 5" (sub heap loop "0_u64..5_u64") 12 own,
    prog "capacity 3" (sub heap "capacity: 4_u64" "capacity: 3_u64") 12 own,
    prog "loop to 3" (sub heap loop "0_u64..3_u64") 12 own,
    prog "no header invariant" (sub heap "0_u64..4_u64,\n    invariant grown: built.inner.len == at" loop) 12 own,
    prog "no local invariant" (sub heap "  invariant complete: built.inner.len >= 4_u64;\n" "") 12 own,
    prog "no requirement" (sub heap " contract {\n  requires run.inner.len >= 4_u64;\n}" "") 12 own,
    prog "read after move" (sub heap "  return exit_status(code: sum);" "  let late = built.inner[0_u64];\n  return exit_status(code: late);") 12 own,
    prog "value 4" (sub heap "value: 3_u8" "value: 4_u8") 16 own,
    prog "no release" heap 12 []]
  let mut lines : List String := []
  for p in programs do
    let t ← IO.monoMsNow
    let r := if p.what != "as written" && p.what != "no release" && p.text == heap then "UNCHANGED " ++ p.what else report p
    let n := r.length
    let u ← IO.monoMsNow
    lines := lines ++ [s!"{r} [{n} characters, {u - t} ms]"]
  throw (IO.userError ("probe1902 | " ++ "\n | ".intercalate lines))

end Tmp1902
