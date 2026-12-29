import Fixtures.CallFormsTesting
import Fixtures.CallValues
import Fixtures.ChapterSetting
import Fixtures.StatementStepsCorners
import Whitefoot.StateJudgments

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
  let row := (app.fn.boundary.row.filter fun e => keep e.cat).map fun e => { e with cat := .writes }
  (({ app with fn := { app.fn with boundary := { app.fn.boundary with row } } } : Specialization).writes).getD []

def Prog.rows (p : Prog) (keep : Cat → Bool) (name : String) : List (String × RowRegion) :=
  match p.spec? name, host? name with
  | some app, _ => regions app keep
  | _, some fn => (fn.boundary.row.filter fun e => keep e.cat).map fun e => (e.root, { path := [] })
  | _, _ => if keep .writes then
      ((p.through.lookup name).getD []).map (fun x => (x, { path := [] })) ++ (p.parts.lookup name).getD []
    else []

def Prog.input (p : Prog) : ChapterInput where
  inv := Inventory.of p.own
  order := {}
  consts _ := none
  rowPaths f x := (p.rows (fun _ => true) f).filterMap fun (r, w) => if r == x then some w else none
  rowWrites := p.rows (· == .writes)
  rowOp f := (p.spec? f).bind fun app =>
    if (StateCounter.CallValues.records.lookup app.fn.name).isSome then some app.fn.name else none
  rowStored op os := do
    guard (os.all fun o => ({ ChapterSettingCases.input with inv := Inventory.of p.own } : ChapterInput).typed o.2 o.1)
    let (row, _) ← StateCounter.CallValues.records.lookup op
    let r ← row.eval Layouts.machine (← os.mapM fun o => MT.ownedTy? o.1) (os.map (·.2))
    some (r.windows, r.result)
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
  | [.node "borrow_expr" [_, q]] => (p.placeTy q).bind firstCaseRefOf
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

/-- A point of the linked code as the rows name it: a definition's entry, where
they enter it, and its continuation a second phase of that. -/
def pointOf : CallPoint SourcePt → SourcePt
  | .source q => q
  | .enter i => suppliedPt i
  | .resume i => { suppliedPt i with phase := 1 }

def linkedAt (q : SourcePt) : CallPoint SourcePt :=
  if q.fn == suppliedFn then (if q.phase == 0 then .enter (q.pos.headD 0) else .resume (q.pos.headD 0)) else .source q

#guard [CallPoint.source (FirstCaseCorners.sp "main" [1]), .enter 3, .resume 2].all fun q => linkedAt (pointOf q) == q

def frameOf (f : Frame (CallPoint SourcePt)) : Frame SourcePt :=
  { point := pointOf f.point, act := f.act, dests := f.dests, children := f.children, origin := f.origin }

def modeOf : Mode (CallPoint SourcePt) → Mode SourcePt
  | .run => .run
  | .joining ss cells next => .joining ss cells (pointOf next)
  | .host k dest writes next out => .host k dest writes (pointOf next) out
  | .atomic o h seen next => .atomic o h seen (pointOf next)

def strandOf (s : Strand (CallPoint SourcePt)) : Strand SourcePt :=
  { id := s.id, frames := s.frames.map frameOf, mode := modeOf s.mode, pending := s.pending, holding := s.holding,
    readOnly := s.readOnly, completed := s.completed, member := s.member, starter := s.starter, redirect := s.redirect,
    within := s.within, withinReadOnly := s.withinReadOnly, resultTo := s.resultTo, result := s.result,
    resultRelease := s.resultRelease, steps := s.steps }

/-- A machine of the linked code with each point as the rows name it. -/
def machineOf (m : Machine (CallPoint SourcePt)) : Machine SourcePt :=
  { store := m.store, objects := m.objects, strands := m.strands.map strandOf, trace := m.trace, record := m.record,
    ended := m.ended, endedByHost := m.endedByHost, shared := m.shared, hostDone := m.hostDone, ends := m.ends,
    walks := m.walks, origins := m.origins, members := m.members, endedBindings := m.endedBindings,
    launches := m.launches.map fun (k, q) => (k, pointOf q) }

def Prog.run (p : Prog) (l : Linked) : List (Machine SourcePt) :=
  (FirstCaseCorners.picked l.code p.env 4000 (Machine.start l.code)).map machineOf

/-- The row a frame of the linked code executes, and what it leaves. -/
def rowOf (l : Linked) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) :=
  (m.strand? s).map fun st => execRow st.reach (Code.rowAt l.code (linkedAt f.point) f.act) m.store []

/-- The witness of an activation that goes on after a call, with the call's
result: what the callee's last row returns, or what the host gave. -/
def resultWitness (l : Linked) {σ : StateSetting} (c : SrcCode σ) (k : FactsCarry) (next : Machine SourcePt)
    (sa : StepArrival SourcePt) : Option (ActId × Wit) := do
  let act := sa.frame.act
  let w ← k.wits.lookup act
  let [edge] := c.arrive w.last sa.frame.point | none
  let name ← edge.result
  let f ← sa.stepped
  let v : Held ← match sa.how with
    | .back => match rowOf l k.prev sa.strand f with
      | some (.ok _ _ (.ret vs)) => some (.owned (packResults vs))
      | _ => none
    | _ => ((next.trace.toList.drop k.prev.trace.size).findSome? fun e => match e.kind with
        | .hostNow _ _ _ v _ _ => some v
        | _ => none).orElse fun _ => (k.prev.strand? sa.strand).bind fun st => match st.mode with
          | .host _ _ _ _ out => out
          | _ => none
  return (act, { w with own := (name, v) :: w.own.filter (·.1 != name) })

def Prog.facts (p : Prog) (l : Linked) (c : SrcCode p.setting) : FactsSpec p.setting :=
  { src := l.src, sym := c, derives := p.derives, hist := ValidityDigest.ofTrace, referent := referentBinding }

/-- The checks of a run's machines in order. -/
def Prog.carried_ (p : Prog) (l : Linked) (c : SrcCode p.setting) (ms : List (Machine SourcePt)) : List FactsCarry :=
  let F := p.facts l c
  match ms with
  | [] => []
  | m :: rest =>
    (rest.foldl (init := [factsStart F m]) fun ks next =>
      match ks with
      | [] => []
      | k :: _ =>
        let arrivals := stepArrivals k.prev next
        let results := arrivals.filterMap (resultWitness l c k next)
        let wits := results ++ k.wits.filter fun w => (results.lookup w.1).isNone
        factsFrom F k.records wits k.problems arrivals next :: ks).reverse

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
