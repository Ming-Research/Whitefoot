import Whitefoot.SiteTypes
import Whitefoot.StateJudgments

/-!
# The state a member of an overlap site is judged in (PAR-1, PAR-2)

[PAR-1] asks each member's obligations [DER-1] in the state before the
site's first member with what the member itself establishes, and [PAR-2]
those of an iteration in the loop's state after its endpoints, with the
binder in its range. The state part L8's code of the source has at a point of
a member may hold more: what an earlier member established, or a
header's invariant. So this file takes the source's symbolic code and
replaces the one rule by which control enters the member
(`SoloMember.code`): a statement of a run is entered from where the run is,
and an iteration from its header, which changes nothing and states no
invariant. Every rule after it is the source's own. The member's obligations
are then asked, by the one derivation, at the points of its region only
(`SoloMember.owesNothing`).

A member of a site inside another member is judged on that member's code, so
both layers' earlier members are left out, as [PAR-1] asks of the two taken
together.

No invariant is read here (`siteStateParams`): a fact that rests on one, an
inner loop's included, is not used, and a member that states one owes an
obligation this file does not form, which counts as not proved. That is a limit
of this reading and not [PAR-1]'s: there an invariant of a member is a fact of
the member where it is proved again, and a local one is no obligation (#2148).

What types give is the reading of `SiteTypes.lean`, and what declarations give
is the second whole program's (`SecondCaseState.lean`), over any source, with
the effect rows the source's functions declare; part L3 replaces both (#762).
-/

namespace Kernel

/-! ## Effect rows -/

/-- One entry of a declared effect row: whether it writes, the reference
parameter its path is rooted at, whether the path selects below that
parameter, and the steps it writes there [EFF-1]. -/
structure EffectEntry where
  writes : Bool
  param : String
  below : Bool
  steps : List Tree := []

/-- The declaration of a function of the source. -/
def Source.fnDecl? (src : Source) (name : String) : Option Tree :=
  src.decls.find? fun d => d.prod == "fn_decl" && (readFn d).name == name

/-- The entries of the effect row a function declaration writes [EFF-1]; an
entry of another shape counts as a write below a parameter no argument
names, and a declaration with no row as one such entry. -/
def rowEntries (d : Tree) : List EffectEntry :=
  let unknown : EffectEntry := { writes := true, param := "", below := true }
  match d.kids.find? (·.prod == "effects") with
  | none => [unknown]
  | some es =>
    (es.kids.filter (·.prod == "effect")).map fun e =>
      match e.kids.find? (·.prod == "effect_path") with
      | some ep =>
        match ep.kids with
        | .node "epbase" [.leaf x] :: rest =>
          { writes := hasLeaf e.kids "writes", param := x.text, below := !rest.isEmpty, steps := rest }
        | _ => unknown
      | none => unknown

/-! ## The symbolic code of a source -/

/-- Whether an effect entry may be of the parameter `x`: one this file does
not read may be of any. -/
def EffectEntry.mayName (e : EffectEntry) (x : String) : Bool := e.param == x || e.param.isEmpty

/-- What a function's effect row reads or writes at or below its reference
parameter `x`, each entry as the parameter's whole referent, which holds
every place the entry may name [EFF-1]. -/
def declaredRegions (src : Source) (writes : Bool) (fn x : String) : List RowRegion :=
  match src.fnDecl? fn with
  | some d => if (rowEntries d).any fun e => e.writes == writes && e.mayName x then [{ path := [] }] else []
  | none => []

/-- The cells by which a run of the elements of an array or of another run is
formed [REF-4]: the elements in the order of their offsets, one slot each. -/
def siteRunCells : TypeCells MT where
  copy _ := false
  dropStatus _ := .unavailable
  fields _ := []
  variants _ := []
  elem t := (siteSubscript? t).map MT.owned
  window _ := false
  subscript _ := directSubscript
  rangeKind t := (siteSubscript? t).map fun _ => .contiguous
  pageSize _ := 0
  segmentExtent _ _ _ := none
  segmented _ := false
  handle _ := false
  primitive t := (siteSubscript? t).isNone
  scalar
    | .owned (.int bits signed), v => v.isInt bits signed
    | _, _ => false
  releaseAction _ := false
  word := .owned (.int 64 false)

/-- What chapter 11 reads of a source: the second case's types with the
source's structs, and the effect rows the source's functions declare. -/
def siteStateSetting (src : Source) : StateSetting :=
  { secondCaseStateSetting with
    toRelSetting := siteRelSetting src
    typed := siteTyped src (typeFuel src * 2)
    theoryContra := ObligationProblem.contra (siteRelSetting src)
    theorySup := ObligationProblem.sup (siteRelSetting src)
    projectionTy := fun t => ((siteElement? t).map fun e => MT.owned (.run false e)).getD t
    measurePath := fun t _ m =>
      if m == "len" && (siteElement? t).isSome then some [Layout.len] else none
    apply := fun r vs =>
      let (row, ts) := rowKeyParts r
      (siteOperation row ts vs).toOption
    rowFacts := fun r args result =>
      match (rowKeyParts r).1, args with
      | "box_array_filled", [count, _] => [.cmp .eq (.measure (.field result "inner") "len") count]
      | _, _ => exactRowFacts r args result
    partSteps := fieldSteps src
    partDepth := ((src.structs.map fun s => fieldDepth src (typeFuel src) (.owned (structTy s.1))).foldl max 1)
    rangeCells := some siteRunCells
    rowPaths := declaredRegions src false
    rowWrites := fun fn => ((src.fn? fn).map (·.refParams)).getD [] |>.flatMap fun x =>
      (declaredRegions src true fn x).map (x, ·) }

/-- The interval of an integer value of a state [OP-18], from the greatest
integer its facts leave the value and the least: `StateSetting.theorySup` is the
least bound above which the theory step finds a contradiction with no case tried
(`ObligationProblem.sup_least`), so each end is the one [OP-18]'s search
(`intervalOf`) looks for. -/
def basisInterval {σ : StateSetting} (st : State σ) (x : String) (ty : IntTy) : Option Itv :=
  if basisContradictory σ st then none
  else
    let v := st.canon x
    let most := fun (t : Term) => σ.theorySup (st.plainRels ++ rangeRels σ st [v]) t
    some ⟨((most (.sub (tK 0) (.name v))).map (- ·)).getD ty.lo, (most (.name v)).getD ty.hi⟩

/-- An occurrence with the intervals of its operands: a constant's is its value,
and every other integer's is read of the state. -/
def allIntervals {σ : StateSetting} (st : State σ) (args : List String) (occ : Occurrence) : Occurrence :=
  let itvs := ((args.zip occ.tys).zip occ.ctx.itvs).map fun ((x, t), known) =>
    match known, t with
    | some i, _ => some i
    | none, .int bits signed => (IntTy.ofShape? bits signed).bind (basisInterval st x)
    | none, _ => none
  { occ with ctx := { occ.ctx with itvs } }

/-- The intervals of the operands of an exact multiplication, whose Domain
reads them [OP-17]. -/
def withIntervals {σ : StateSetting} (st : State σ) (args : List String) (occ : Occurrence) : Occurrence :=
  if occ.op != .mul then occ else allIntervals st args occ

/-- What the operation table says of a row's act, as `secondCaseRowReading`
says it, but that an exact multiplication of two values that are no constants
reads their intervals too. -/
def siteRowReading (src : Source) (st : State (siteStateSetting src)) (r : String) (args : List String) :
    Option RowReading :=
  if (rowKeyParts r).1 == "box_array_filled" then do
    let [t] := (rowKeyParts r).2 | none
    let [n, v] := args | none
    let e ← siteTyOf src [t]
    let nt ← st.tyOf (st.canon n)
    let vt ← st.tyOf (st.canon v)
    guard (nt.isInt 64 false && MT.same vt (.owned e))
    return .always
  else if (rowKeyParts r).1 == "array_filled" then
    match (rowKeyParts r).2, args, args.head?.bind fun x => st.tyOf (st.canon x) with
    | [t, n], [_], some ty =>
      match siteTyOf src [t], (arrayCount n).val with
      | some u, some _ => if MT.same ty (.owned u) then some .always else none
      | _, _ => none
    | _, _, _ => none
  else (readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args).map fun occ =>
    .occurrence (Inventory.of []) [] (withIntervals st args occ)

/-- The contract of the function named at an entry or a call [REL-6], each
measure it names read as one. -/
def siteContract (src : Source) (name : String) : Option Contract :=
  (src.fnDecl? name).bind fun d => (writtenContract d).map
    (Contract.measures (siteRelSetting src) ((siteParamTys src name).map fun (x, ty, _) => (x, ty))
      ((siteResult src name).map fun (_, t) => MT.owned t))

/-- The functions a call of the source may name, as `secondCaseDeclared` gives
them: the source's own, and the host function it declares. -/
def siteDeclared (src : Source) (name : String) : Option (DeclaredFn (siteStateSetting src)) :=
  if (src.fnDecl? name).isSome then do
    let contract ← siteContract src name
    let (r, t) ← siteResult src name
    let params := (siteParamTys src name).map fun (x, ty, _) => (x, ty)
    return { params := contract.params, contract, resultTy := MT.owned t,
             ctx := { params, results := [(r, MT.owned t)] } }
  else (secondCaseDeclared src name).map fun d =>
    { params := d.params, contract := d.contract, resultTy := d.resultTy,
      ctx := { params := d.ctx.params, results := d.ctx.results } }

/-- What the symbolic code reads of a source's types and declarations. It is
given no invariant, and no loop's certificate, whose steps are judged at two
iterations (`CertifiedAt.judge`). -/
def siteStateParams (prm : RowParams) (src : Source) : SourceStateParams (siteStateSetting src) where
  entry f := (siteContract src f.name).map fun contract =>
    { fn := f.name, params := siteParamTys src f.name, contract, ctx := {} }
  declared := siteDeclared src
  litTy := firstCaseLitTy
  exprTy := siteExprTy prm src
  refOf := firstCaseRefOf
  stateOf := fun _ => none
  headerInvariants _ _ := []
  localInvariant _ _ := none
  separation _ _ := none
  rowReading := siteRowReading src

/-- The symbolic code of one function of a source: the part `srcCode` gives
it. Every rule of a point of a function reads that function's points only. -/
def siteSym (prm : RowParams) (src : Source) (f : SourceFn) : SrcCode (siteStateSetting src) :=
  let c := settledFn prm (siteStateParams prm src) src (stepBound f) f
  { table := c.table, nexts := c.nexts, order := topo c.table, arrivals := c.arrivals, joins := c.joins,
    predecessors := c.preds, opened := c.opened, starts := c.starts, objects := c.objects,
    entryReads := c.entryReads, exits := c.exits, unsettled := if c.settled then [] else [f.name] }

/-- The one derivation, of a source's states. -/
def siteDerives (src : Source) : State (siteStateSetting src) → Obligation → Bool := ObligationProblem.derives

/-! ## What the operation table says of a row's result

The code records the equation of an exact `+`, `-` or `*` by a constant
(`exactRowFacts`). Two members are compared with what the table says of every
other row too, where it is a relation with no premise left. -/

/-- Whether a term is formed of literals, names, sums and multiples only. -/
def Term.isLinear : Term → Bool
  | .lit .. | .name _ => true
  | .add a b | .sub a b => a.isLinear && b.isLinear
  | .mul (.lit ..) a => a.isLinear
  | _ => false

/-- The comparisons a relation is the conjunction of, where that is all it is
and each is of two linear terms. -/
def Rel.comparisons : Rel → Option (List (Cmp × Term × Term))
  | .truth2 .band a b => do return (← a.comparisons) ++ (← b.comparisons)
  | .cmp op s t => if s.isLinear && t.isLinear then some [(op, s, t)] else none
  | _ => none

/-- Whether a premise of a result fact, a conjunction of `<=`, holds in a state
by the theory step with no case tried. -/
def premiseHolds {σ : StateSetting} (st : State σ) (g : Rel) : Bool :=
  g.comparisons.any fun cs => cs.all fun (op, s, t) =>
    op == .le && (σ.theorySup (st.plainRels ++ rangeRels σ st g.names) (.sub s t)).any (· ≤ 0)

/-- The comparisons a published fact gives in a state, and whether they are all
it says. They are not where its premise is not found to hold, where it reads
another row's value, of the family of `/`, and of a checked row's payload. -/
def ResultFact.comparisons {σ : StateSetting} (st : State σ) : ResultFact → List Rel × Bool
  | .plain r =>
    match r.comparisons with
    | some cs => (cs.map fun (op, s, t) => .cmp op s t, true)
    | none => ([], false)
  | .whenC c f => if c then f.comparisons st else ([], true)
  | .whenG g f => if premiseHolds st g then f.comparisons st else ([], false)
  | .family _ | .onOk _ => ([], false)

/-- What the operation table says of a value that is a row's result, beyond what
the code records, as comparisons over the values' names, and whether they are
all it says. The table reads its operands' intervals at the step [OP-17], so
they are read in the first of the states that has the value; `states` has the
latest first (`statesOf`). -/
def resultRels {src : Source} (states : List (SPt × State (siteStateSetting src)))
    (n : SNode (siteStateSetting src)) : List Rel × Bool :=
  match n.kind, states.reverse.find? (·.2.has n.name) with
  | .val (.row r args), some (_, st) =>
    if ["+", "-"].contains (rowKeyParts r).1 then ([], true)
    else
      match (readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args).map (allIntervals st args) with
      | none => ([], ((siteStateSetting src).range n.ty).isNone)
      | some occ =>
        match occ.op.select? (Inventory.of []) [] occ.targs occ.tys with
        | none => ([], false)
        | some (row, _) =>
          let names := ("r", Term.name n.name) :: args.zipIdx.map fun (x, i) => (opdName i, st.termOf x)
          let given := (row.stepFacts occ.op occ.ctx).map fun f => (f.substMany names).comparisons st
          (given.flatMap (·.1), given.all (·.2))
  | _, _ => ([], true)

/-! ## A member by itself -/

/-- A member of a site as its state is built: the statement at `here` of the
run that starts at `first`, or an iteration of the counted loop at `loop`. -/
inductive SoloMember where
  | statement (first here : SPos)
  | iteration (loop : SPos)
  deriving DecidableEq, Repr

namespace SoloMember

/-- The positions a member's statements stand at or below. -/
def region : SoloMember → SPos
  | .statement _ here => here
  | .iteration loop => loop ++ [0]

variable {σ : StateSetting}

/-- The symbolic code of the function `fn` with the member entered from its
launch alone. A statement's point has the state of the run's first one. An
iteration's header changes no root, summarizes none and states no invariant:
where the members may overlap, none reads what another writes, so each finds
what the launch holds; the binder and its range are the header's. -/
def code (m : SoloMember) (fn : String) (c : SrcCode σ) : SrcCode σ :=
  match m with
  | .statement first here =>
    let q : SPt := { fn, pos := here }
    if first == here then c
    else { c with table := c.table.map fun (p, i) => (p, if p == q then .step { fn, pos := first } [] else i) }
  | .iteration loop =>
    let q : SPt := { fn, pos := loop, tag := "header" }
    { c with
      table := c.table.map fun (p, i) => (p, match i with
        | .header e acts h => if p == q then .header e acts { h with writes := [], summaries := [], invariants := [] }
            else i
        | _ => i)
      nexts := c.nexts.filter (·.1 != q) }

/-- Whether a point is one of the member's. -/
def holds (m : SoloMember) (fn : String) (p : SPt) : Bool := p.fn == fn && m.region.isPrefixOf p.pos

/-- This reading cannot derive an invariant or certificate of the member
[REL-6, PAR-3] (#2148), including a construction's type invariants [GRAM-13].
Only the prelude's Bool constructors are known here to owe none. -/
def unreadObligation (m : SoloMember) (prm : RowParams) (src : Source) (f : SourceFn) : Bool :=
  (fnPositions f).any fun p => m.region.isPrefixOf p &&
    (stmtAt f.body p).any fun s =>
      s.stmt.own.any fun n =>
        ["invariant_stmt", "header_invariant", "apart_clause"].contains n.prod ||
          (n.prod == "call" && match resolveCall prm src n with
            | .construction tag fields => !boolConstruction src n tag fields
            | _ => false)

/-- What keeps a member's obligations from being proved, each by what it is
and where, on the code `c` the member is entered in (`code`): a point with no
state or no way on, a call or a step that is not formed, an obligation of an
operation, a subscript, a run of elements or a call that the one derivation
does not derive, or an invariant or a certificate of its own. Nothing here says
that every obligation was read and derived. -/
def unproved (m : SoloMember) (prm : RowParams) (src : Source) (f : SourceFn)
    (c : SrcCode (siteStateSetting src)) : List String :=
  let sp := siteStateParams prm src
  let derives := siteDerives src
  let states := statesOf c derives
  let mine := m.holds f.name
  let at_ := fun (what : String) (p : SPt) => s!"{what} at {p.pos}, phase {p.phase}"
  let judged := rowRejections sp c derives ++ subscriptRejections c derives ++ rangeRejections c derives
  (if m.unreadObligation prm src f then ["an invariant or a certificate"] else []) ++
    (if c.unsettled.isEmpty then [] else ["a header with no description"]) ++
    (if states.any fun x => mine x.1 then [] else [s!"no state at {m.region}"]) ++
    ((incompleteFlow prm src c states).map SPt.of |>.filter mine).map (at_ "no way on") ++
    ((missingCalls prm sp src c).filter fun x => mine x.1).map (fun x => at_ s!"the call of {x.2}" x.1) ++
    ((unformedCalls c states).filter fun x => mine x.1).map (fun x => at_ s!"the arguments of {x.2}" x.1) ++
    ((unformedSteps c derives states).filter mine).map (at_ "a step that is not formed") ++
    ((judged.map (·.point)).filter mine).map (at_ "an obligation") ++
    ((c.owedCalls.filter fun x => mine x.1).filter fun (p, before, info) =>
      (callRejection derives (states.lookup p) before info).isSome).map fun x =>
        at_ s!"a requirement of {x.2.2.callee}" x.1

/-- Whether each obligation of the member is read and derived. -/
def owesNothing (m : SoloMember) (prm : RowParams) (src : Source) (f : SourceFn)
    (c : SrcCode (siteStateSetting src)) : Bool := (m.unproved prm src f c).isEmpty

end SoloMember

/-- The code a member is judged on: the function's own, entered through each
enclosing member in turn, the outermost first, and then through the member. -/
def soloCode (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember) :
    SrcCode (siteStateSetting src) :=
  ms.foldl (fun c m => m.code f.name c) (siteSym prm src f)

end Kernel
