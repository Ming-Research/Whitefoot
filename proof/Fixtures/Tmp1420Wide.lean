import Whitefoot.SecondCaseState
import Whitefoot.StateStatements
import Whitefoot.StateAcceptance
import Whitefoot.Prelude.Boundary
import Whitefoot.ObligationProblem.Derives

/-! Temporary probe of item #1420, removed after its run: the symbolic states
of `heap_run.wf` with the prelude's declarations for its two window calls. -/

namespace Tmp1420B

open Kernel

def u8 : Ty := .int 8 false
def u64 : Ty := .int 64 false
def slots : Ty := Ty.prelude "Slots" [u8]
def box : Ty := Ty.prelude "Box" [slots]

def isOwned (t : MT) (u : Ty) : Bool :=
  match t with
  | .owned v => v == u
  | _ => false

def rel : RelSetting :=
  { secondCaseRelSetting with
    field := fun t x => if isOwned t box && x == "inner" then some (0, MT.owned slots) else none
    element := fun t => if isOwned t slots then some (MT.owned u8) else none
    hasMeasure := fun t m => isOwned t slots && (m == "len" || m == "cap")
    measure := fun _ _ _ => none }

def spec (n : String) : Option Prelude.Specialization :=
  if n == "place_back" then Prelude.specializationOf n [slots, u8]
  else if n == "box_slots_new" then Prelude.specializationOf n [u8]
  else none


/-! A complete elimination over the rationals, with each bound tightened, in
place of the interval step: it combines bounds of several atoms. -/

def tight (l : Lin) : Lin :=
  let g : Int := Int.ofNat (l.terms.foldl (fun a (_, c) => Nat.gcd a c.natAbs) 0)
  if g ≤ 1 then l else { terms := l.terms.map fun (t, c) => (t, c / g), k := IntervalTheory.ceilDiv l.k g }

def coef (l : Lin) (t : Term) : Int := ((l.terms.find? fun (u, _) => u.beq t).map (·.2)).getD 0

def insertLin (acc : List Lin) (l : Lin) : List Lin :=
  if acc.any fun m => m.sameAtoms l && decide (m.k ≥ l.k) then acc
  else l :: acc.filter fun m => !m.sameAtoms l

def fm : Nat → List Lin → Bool
  | 0, _ => false
  | n + 1, ls =>
    if ls.any fun l => l.terms.isEmpty && decide (l.k > 0) then true
    else
      let atoms := (ls.flatMap fun l => l.terms.map (·.1)).foldl (fun acc t => if acc.any (·.beq t) then acc else t :: acc) []
      let cost := fun t => (ls.filter fun l => coef l t > 0).length * (ls.filter fun l => coef l t < 0).length
      match atoms with
      | [] => false
      | a :: rest =>
        let t := rest.foldl (fun b u => if cost u < cost b then u else b) a
        let ps := ls.filter fun l => coef l t > 0
        let ns := ls.filter fun l => coef l t < 0
        let zs := ls.filter fun l => coef l t == 0
        let new := ps.flatMap fun p => ns.map fun m => tight ((Lin.scale (-(coef m t)) p).plus (Lin.scale (coef p t) m))
        fm n ((zs ++ new).foldl insertLin [])

def contra (fs : List Rel) : Bool :=
  let ls := ((fs.flatMap (Rel.asBounds rel)).map tight).foldl insertLin []
  fm 60 ls

def setting : StateSetting :=
  { secondCaseStateSetting with
    toRelSetting := rel
    measureFacts := fun _ _ _ _ => []
    rowPaths := fun _ _ => []
    measurePath := fun t _ m => if isOwned t slots then (match m with | "len" => some [Layout.len] | "cap" => some [Layout.cap] | "head" => some [Layout.head] | _ => none) else none
    rowWrites := fun f => ((spec f).bind Prelude.Specialization.writes).getD []
    rowOp := fun f => if f == "place_back" then some "place_front" else none
    theoryContra := contra
    theorySup := IntervalTheory.sup rel }

def derives (st : State setting) (o : Obligation) : Bool := ObligationProblem.derives st o

def prm : Params :=
  { secondCaseParams with
    callee := fun src path =>
      match src.expand path with
      | [n] => if n == "place_back" || n == "box_slots_new" then .operation n else secondCaseParams.callee src path
      | _ => secondCaseParams.callee src path
    step := fun _ s => match s with
      | .field "inner" => some 0
      | _ => none }

def tys (fn : String) : List (String × MT) :=
  if fn == "total" then
    ("run", MT.owned box) :: ["a", "b", "c", "d", "ab", "cd", "all"].map (·, MT.owned u8)
  else [("built", .owned box), ("at", .owned u64), ("sum", .owned u8)]

def tyOf (fn : String) (x : String) : Option setting.Ty := (tys fn).lookup x

def placeTy (fn : String) (p : Tree) : Option MT :=
  (RelRead.place (RelRead.fuelOf p) p).bind (typeOf rel (tyOf fn))

def atomTy (fn : String) (a : Tree) : Option MT :=
  match a.kids with
  | [.leaf t] => match literalValue t with
    | .ok v => firstCaseLitTy v
    | .error _ => none
  | [.node "borrow_expr" [_, p]] => (placeTy fn p).bind fun
    | .owned t => some (MT.ref (.one t))
    | _ => none
  | [.leaf _, p] => placeTy fn p
  | [p] => placeTy fn p
  | _ => none

def contractOf (src : Source) (fn result : String) (resultTy : MT) : Option Contract := do
  let decl ← secondCaseDecl src fn
  let f := readFn decl
  let ty := fun x => if x == result then some resultTy else tyOf fn x
  match decl.kids.find? (·.prod == "contract_block") with
  | some n =>
    let c := (← RelRead.contractBlock n).contract f.params result
    return { c with requires := c.requires.map (·.measures rel ty),
                    ensures := c.ensures.map fun e => { e with body := e.body.measures rel ty } }
  | none => return { params := f.params, result, requires := [], ensures := [] }

def declared (src : Source) (n : String) : Option (DeclaredFn setting) :=
  if n == "std::process::exit_status" then
    some { params := ["code"], contract := { params := ["code"], result := "result", requires := [], ensures := [] },
           resultTy := MT.owned exitStatusTy,
           ctx := { params := [("code", MT.owned u8)], results := [("result", MT.owned exitStatusTy)] } }
  else if n == "total" then
    (contractOf src "total" "sum" (.owned u8)).map fun c =>
      { params := ["run"], contract := c, resultTy := MT.owned u8,
        ctx := { params := [("run", MT.owned box)], results := [("sum", MT.owned u8)] } }
  else (spec n).bind fun s => s.declared setting (fun t => (some t : Option MT))

def exprTy (src : Source) (fn : String) (e : Tree) : Option MT :=
  match e.kids with
  | [a, .node "infix_tail" [op, _]] => if op.prod == "compare_op" then some (MT.owned Ty.bool) else atomTy fn a
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .function g => (declared src g).map (·.resultTy)
    | .operation g => (declared src g).map (·.resultTy)
    | _ => none
  | [a] => atomTy fn a
  | _ => none

def headerInv (fn : String) : HeaderInvariant → HeaderInvariant
  | .rel n r => .rel n (r.measures rel (tyOf fn))
  | .range c => .range (c.measures rel (tyOf fn))

def sp (src : Source) : SourceStateParams setting where
  entry f := do
    let (ps, r, t) := if f.name == "total" then ([("run", MT.owned box, false)], "sum", MT.owned u8)
      else ([], "status", MT.owned exitStatusTy)
    let contract ← contractOf src f.name r t
    return { fn := f.name, params := ps, contract, ctx := {} }
  declared := declared src
  litTy := firstCaseLitTy
  exprTy := fun f _ e => exprTy src f.name e
  refOf := firstCaseRefOf
  stateOf := fun _ => none
  headerInvariants f q :=
    match stmtAt f.body q with
    | some s => ((s.stmt.kids.filter (·.prod == "header_invariant")).filterMap RelRead.headerInvariant).map (headerInv f.name)
    | none => []
  localInvariant f q :=
    match stmtAt f.body q with
    | some s => if s.stmt.prod == "invariant_stmt" then
        (RelRead.localInvariant s.stmt).map fun i => { i with rel := i.rel.measures rel (tyOf f.name) } else none
    | none => none

def len (x : String) : Term := .measure (.field (.name x) "inner") "len"
def lit (n : Int) : Term := .lit 64 false n
def goal (r : Rel) : Obligation := .holds .localInvariant 0 (.rel r) none

def showPt (p : SPt) : String := s!"{p.fn} {p.pos} phase {p.phase} {p.tag}"
def showOb : Obligation → String
  | .holds _ i _ _ => s!"clause {i}"
  | .defined _ i _ => s!"defined {i}"
  | _ => "other"

def sourceOf (text : String) : Option Source :=
  match judgeRecord .source (bytesOf text) with
  | .derived t _ => some (readSource t)
  | _ => none

mutual
def tx : Term → String
  | .lit _ _ z => toString z
  | .name x => s!"<{x}>"
  | .entry t => s!"entry({tx t})"
  | .field t f => s!"{tx t}.{f}"
  | .payload t v f => s!"{tx t}.{v}.{f}"
  | .deref t => s!"{tx t}^"
  | .index t i => s!"{tx t}[{tx i}]"
  | .measure t m => s!"|{tx t}|{m}"
  | .row r _ a => s!"{r}({txs a})"
  | .add a b => s!"({tx a}+{tx b})"
  | .sub a b => s!"({tx a}-{tx b})"
  | .mul a b => s!"({tx a}*{tx b})"
def txs : Terms → String
  | .nil => ""
  | .cons t r => s!"{tx t}, {txs r}"
end

def rx : Rel → String
  | .cmp op a b => s!"{tx a} {reprStr op} {tx b}"
  | _ => "other"

def sx (s : Stated) : String :=
  match s with
  | .rel r => rx r
  | _ => "range"

def factsAt (c : SrcCode setting) (fn : String) (pos : SPos) : String :=
  match stateAt c derives { fn, pos } with
  | none => "no state"
  | some st =>
    let q : Stated := .rel (.cmp .eq (len "built") (lit 0))
    let (st', m) := st.valuesFor ["built"] (requests := some q.readUses)
    s!"{st'.plainRels.map rx}; asked {(q.checkedValues setting m).map sx}"

def obText : Obligation → String
  | .defined _ i t => s!"defined {i} {tx t}"
  | .holds _ i g _ => s!"holds {i} {sx g}"
  | _ => "other"

/-- What each batch of each header does not derive, with the facts there. -/
def headerFailures (c : SrcCode setting) (pub : State setting → Obligation → Bool) : List String :=
  c.table.filterMap fun x =>
    match x.2 with
    | .header e eacts h =>
      match stateAt c pub e with
      | some est =>
        let formed := if (SymCode.formed c x.1).isSome then "not formed" else "formed"
        let nexts := (SymCode.nextInputs c x.1).filterMap fun (p, acts) => (stateAt c pub p).map (·.applyAll acts)
        let batches := baseBatchState (est.applyAll eacts) h :: nexts.map fun s => nextBatchState s h
        let bad := batches.map fun s => (h.batch.filter fun o => !derives s o).map obText
        let facts := match nexts with
          | s :: _ =>
            let s := nextBatchState s h
            let q : Stated := .rel (.cmp .eq (len "built") (.name "at"))
            let (s', m) := s.valuesFor ["built", "at"] (requests := some q.readUses)
            s!"{s'.plainRels.map rx}; asked {(q.checkedValues setting m).map sx}"
          | [] => "no next"
        let writes := h.writes.map fun (r, w) => s!"{r} {reprStr w.path} {w.word}"
        some s!"{showPt x.1}: {formed}, writes {writes}, not derived {bad}, next facts {facts}"
      | none => some ("no entering state " ++ showPt x.1)
    | _ => none

def details (c : SrcCode setting) (states : List (SPt × State setting)) : List String :=
  (c.continuations ++ c.starts).map fun (p, before, info) =>
    match states.lookup p with
    | none => s!"{showPt p}{info.callee}: no state"
    | some st =>
      let edges : List (Arrive setting) := c.arrivals.flatMap fun (key, es) => if SPt.of key.1 == p then es else []
      let ws : List String := edges.map fun (e : Arrive setting) => ", ".intercalate (e.writes.map fun (v, r) => s!"{v} at {r}")
      s!"{showPt p}{info.callee}: acts {st.actsFormed before}, args {info.argumentsFormed (st.applyAll before)}, edges {edges.length}, writes recorded {ws}"

def report (text : String) : String :=
  match sourceOf text with
  | none => "does not parse"
  | some src =>
    let c := Kernel.srcCode prm (sp src) src
    let one := fun (pub : State setting → Obligation → Bool) =>
      let owed := c.owedCalls.filterMap fun (p, before, info) => (callRejection derives (stateAt c pub p) before info)
      let owedText := owed.map fun r => s!"{r.site}: {obText r.obligation}"
      let headers := (headerFailures c pub).map fun s => (s.splitOn ", next facts").headD ""
      let unformed := (unformedCalls c (statesOf c pub)).map fun x => showPt x.1 ++ x.2
      s!"unformed {unformed}; headers {headers}; owed {owedText}; at main [1, 0, 0] cap = 4 {
        (stateAt c pub { fn := "main", pos := [1, 0, 0] }).map fun st => derives st (goal (.cmp .eq (.measure (.field (.name "built") "inner") "cap") (lit 4)))}, at [1] {
        (stateAt c pub { fn := "main", pos := [1] }).map fun st => derives st (goal (.cmp .eq (.measure (.field (.name "built") "inner") "cap") (lit 4)))}; at main [3] len >= 4 {
        (stateAt c pub { fn := "main", pos := [3] }).map fun st => derives st (goal (.cmp .ge (len "built") (lit 4)))}"
    s!"own: {one derives}"

def sub (s a b : String) : String := b.intercalate (s.splitOn a)

#eval show IO Unit from do
  let heap ← try IO.FS.readFile "../tests/programs/heap_run.wf" catch _ => IO.FS.readFile "tests/programs/heap_run.wf"
  let lines := [("as written", heap),
    ("loop to 5", sub heap "0_u64..4_u64" "0_u64..5_u64"),
    ("loop to 3", sub heap "0_u64..4_u64" "0_u64..3_u64"),
    ("capacity 3", sub heap "capacity: 4_u64" "capacity: 3_u64"),
    ("no header invariant", sub heap "0_u64..4_u64,\n    invariant grown: built.inner.len == at" "0_u64..4_u64"),
    ("no local invariant", sub heap "  invariant complete: built.inner.len >= 4_u64;\n" ""),
    ("no requirement", sub heap " contract {\n  requires run.inner.len >= 4_u64;\n}" "")]
  throw (IO.userError ("probe1420 place_front | " ++ "\n | ".intercalate
    ((lines.map fun (a, b) => a ++ ": " ++ (if a != "as written" && b == heap then "UNCHANGED TEXT" else report b)))))

end Tmp1420B
