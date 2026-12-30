import Whitefoot.SiteTypes
import Whitefoot.Prelude.Boundary
import Whitefoot.StateReading
import Whitefoot.StateJudgments
import Whitefoot.Certificate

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

A member of a site inside another member is judged on that member's code
(`soloCode`), so the earlier members of both layers are left out, as [PAR-1] asks
of the two taken together. What the outer site's own judgment asks of a point
inside the inner member is asked there too, where both sites are granted: `fits`
(`SourceSites.lean`) judges the outer site again before it grants the inner one.

An invariant a member states is a fact of the member only where the member
proves it again by itself [PAR-1]. A local one enters where it is derived, with
its certificate's steps, and is no obligation of the member. The header
invariants of a loop inside the member are the most that its entering state and
each next-header input derive with only one another as facts (`undrawn`), and
one that is not among them, or that does not read, is an obligation not proved.
A local invariant whose certificate names a range fact or a type's invariant is
left for the local judgment. Separation certificates use the two lookups
of [PRF-2] in `SiteJudges.lean`.

`SiteTypes` supplies the single source's declared types, instantiated
fields and carried clauses. It shares the expression reader with
`SecondCaseState.lean`. The functions' effect rows come from the source.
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

/-- The clauses the actual types carry, including parts of runs [INV-2]. -/
def siteRelSetting (src : Source) : RelSetting :=
  let d := SiteTypes.read src
  { d.base with Carried := Lifted MT, carries := d.byInstance }

/-- The cells by which a run of the elements of an array or of another run is
formed [REF-4]: the elements in the order of their offsets, one slot each. -/
def siteRunCells : TypeCells MT where
  copy _ := false
  dropStatus _ := .unavailable
  fields _ := []
  variants _ := []
  elem t := (elementOf? t).map MT.owned
  window _ := false
  subscript _ := directSubscript
  rangeKind t := (elementOf? t).map fun _ => if isPagedRun t then .run else .contiguous
  pageSize _ := 0
  segmentExtent _ _ _ := none
  segmented _ := false
  handle _ := false
  primitive t := (elementOf? t).isNone
  scalar
    | .owned (.int bits signed), v => v.isInt bits signed
    | _, _ => false
  releaseAction _ := false
  word := .owned (.int 64 false)
  size t := (arrayOf? t).map Prod.snd
  noValue t := (runOf? t).isSome

/-- What chapter 11 reads of a source: the second case's types, the runs of
their elements, and the effect rows the source's functions declare. -/
def siteStateSetting (src : Source) : StateSetting :=
  let d := SiteTypes.read src
  let σ := siteRelSetting src
  { secondCaseStateSetting with
    toRelSetting := σ
    theoryContra := ObligationProblem.contra σ
    theorySup := ObligationProblem.sup σ
    carriedClause := Lifted.clause
    typed := if d.signatures.isEmpty then secondCaseTyped else d.cellsOf.typed
    partSteps := if d.signatures.isEmpty then fun _ => [] else d.cellsOf.partSteps
    partDepth := src.decls.foldl (fun n t => n + t.tokens.length) 0
    rangeCells := some siteRunCells
    measureFacts := d.cellsOf.chapterSetting.measureFacts
    measurePath := d.cellsOf.chapterSetting.measurePath
    rowSlots := d.cellsOf.rowSlots
    layoutSupport := d.cellsOf.chapterSetting.layoutSupport
    lookupReads := d.cellsOf.chapterSetting.lookupReads
    rowStored := d.cellsOf.rowStored
    rowOp := fun fn => (src.linked.lookup fn).bind (·.operation)
    rowRefs := fun fn => ((src.linked.lookup fn).map fun decl =>
      decl.params.zipIdx.filterMap fun ((x, mode, _), i) => if mode == .owned then none else some (x, i)).getD []
    rowPaths := fun fn x =>
      match src.linked.lookup fn with
      | some decl => decl.effects.filterMap fun (_, r, w) => if r == x then some w else none
      | none => declaredRegions src false fn x
    rowWrites := fun fn =>
      match src.linked.lookup fn with
      | some decl => (decl.effects.filter Prod.fst).map Prod.snd
      | none => ((src.fn? fn).map (·.refParams)).getD [] |>.flatMap fun x =>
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
  if (rowKeyParts r).1 == "array_filled" then
    match (rowKeyParts r).2, args, args.head?.bind fun x => st.tyOf (st.canon x) with
    | [t, n], [_], some ty =>
      match (intSuffixes.find? (·.1 == t)).map (·.2), (arrayCount n).val with
      | some (b, s), some _ => if MT.isInt ty b s then some .always else none
      | _, _ => none
    | _, _, _ => none
  else (readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args).map fun occ =>
    .occurrence (Inventory.of []) [] (withIntervals st args occ)

/-! ## Invariants -/

/-- The type of a name in scope, `scope` being the bindings in scope by source
name. -/
def scopedTy (prm : RowParams) (src : Source) (f : SourceFn) (scope : List (String × String)) (x : String) : Option MT :=
  (scope.lookup x).bind fun r => (siteBindings src f prm).lookup r

/-- Each invariant the header of the loop at a position writes, its measures
read by the types of the names in scope there, or none for one that does not
read [REL-1, STATE-5]. -/
def siteHeaderInvariants (prm : RowParams) (src : Source) (f : SourceFn) (q : SPos) : List (Option HeaderInvariant) :=
  match stmtAt f.body q with
  | some s => (s.stmt.kids.filter (·.prod == "header_invariant")).map fun n =>
      (RelRead.headerInvariant n).map (·.measures (siteRelSetting src) (scopedTy prm src f (headerScope f q s)))
  | none => []

/-- The local invariant the statement at a position is [REL-1]. -/
def localRead (prm : RowParams) (src : Source) (f : SourceFn) (q : SPos) : Option LocalInvariant :=
  (stmtAt f.body q).bind fun s =>
    if s.stmt.prod == "invariant_stmt" then
      (RelRead.localInvariant s.stmt).map (·.measures (siteRelSetting src) (scopedTy prm src f (scopeAt f q)))
    else none

/-- Both entry and continuation use the same declaration. A written
reference contributes its postconditions at the new referent version. -/
def siteContext (d : SiteTypes) (src : Source) (fn : String) : PlaceCtx (siteRelSetting src) :=
  let params := d.params src fn
  { params, results := (d.result src fn).toList
    written := params.filterMap fun (x, t) =>
      if t.isRef && !(declaredRegions src true fn x).isEmpty then some x else none
    supplied := (d.signatures.lookup fn).any (·.supplied) }

def siteContract (d : SiteTypes) (src : Source) (fn : String) : Option Contract := do
  let contract ← (src.fnDecl? fn).bind writtenContract
  return contract.measures (siteRelSetting src) (d.params src fn) ((d.result src fn).map Prod.snd)

/-- What the symbolic code reads of a source's types and declarations, its
invariants among them. It is given no loop's separation certificate, whose
steps are judged at two iterations (`CertifiedAt.judge`). -/
def siteStateParams (src : Source) (prm : RowParams := secondCaseParams) : SourceStateParams (siteStateSetting src) where
  entry f := do
    let d := SiteTypes.read src
    guard (d.ready f.name)
    let contract ← siteContract d src f.name
    let ctx := siteContext d src f.name
    return { fn := f.name, params := ctx.params.map fun (x, t) => (x, t, t.isRef), contract, ctx }
  declared n :=
    if let some decl := src.linked.lookup n then do
      let [result] := decl.results | none
      let resultTy := MT.owned result
      let params := decl.params.map fun (x, mode, t) =>
        (x, if mode == .owned then MT.owned t else .ref (RefKind.ofReferent t))
      let written := params.filterMap fun (x, _) =>
        if decl.effects.any fun (w, r, _) => w && r == x then some x else none
      return Prelude.declaredAt (siteStateSetting src) decl.contract (decl.operation.getD n)
        true params resultTy written decl.consts
    else if n == "std::process::exit_status" then
      (secondCaseDeclared src n).map fun d =>
        { params := d.params, contract := d.contract, resultTy := d.resultTy,
          ctx := { params := d.ctx.params, results := d.ctx.results, supplied := true } }
    else do
      let d := SiteTypes.read src
      guard (d.ready n)
      let contract ← siteContract d src n
      let (_, resultTy) ← d.result src n
      return { params := contract.params, contract, resultTy, ctx := siteContext d src n }
  litTy := firstCaseLitTy
  exprTy := (SiteTypes.read src).exprAt prm src
  refOf := firstCaseRefOf
  stateOf := fun _ => none
  headerInvariants f q := (siteHeaderInvariants prm src f q).filterMap id
  localInvariant := localRead prm src
  separation _ _ := none
  rowReading := siteRowReading src

/-- The symbolic code of one function of a source: the part `srcCode` gives
it. Every rule of a point of a function reads that function's points only. -/
def siteSym (prm : RowParams) (src : Source) (f : SourceFn) : SrcCode (siteStateSetting src) :=
  let c := settledFn prm (siteStateParams src prm) src (stepBound f) f
  { table := c.table, nexts := c.nexts, order := topo c.table, arrivals := c.arrivals, joins := c.joins,
    predecessors := c.preds, opened := c.opened, starts := c.starts, objects := c.objects,
    entryReads := c.entryReads, exits := c.exits, unsettled := if c.settled then [] else [f.name] }

/-! ## Publication at an operation [OP-17]

A value condition is a clause with no binders. An interval condition,
by contrast, is tested just once, in the state before the operation.
The selection of a checked payload is a route, like a routed guarantee.
All three therefore follow the ordinary join and member renamings. -/

/-- Separate the literals of a conjunction before giving them to the
instance judgment. -/
def resultParts : Rel → List Rel
  | .truth2 .band a b => resultParts a ++ resultParts b
  | r => [r]

/-- The quotient family has a variable coefficient. Keep it as a clause
until a literal selects a constant for that coefficient. Above the largest
unsigned value the conclusion already follows from the type. -/
def quotientClause (f : Nat → ResultFact) : Option RangeClause := do
  let .whenG (.cmp .le (.sub a (.mul _ b)) _) (.plain (.cmp .le q _)) := f 0 | none
  let j := Term.name "%quotient bound"
  return {
    name := "", binders := [⟨"%quotient bound", tK 0, tK (2 ^ 64)⟩],
    guards := [rLe (.sub a (.mul (.add j (tK 1)) b)) (tK (-1))], concl := [rLe q j] }

/-- A checked unary row's domain predicate has the type of the exact
occurrence, including its inferred type argument (as in judgeRowAct). -/
def resultDomain (occ : Occurrence) (args : List Term) (p : Rel) : Rel :=
  match occ.op with
  | .inegChecked => (domainAtom rowIneg { occ with op := .ineg } args).getD p
  | .iabsChecked => (domainAtom rowIabs { occ with op := .iabs } args).getD p
  | _ => p

/-- The facts at one occurrence, over its operands' values. -/
def resultClauses (occ : Occurrence) (v : String) (args : List Term) (guards : List Rel) (ok : Bool) :
    ResultFact → List (Stated × Option (String × String))
  | .whenC c f => if c then resultClauses occ v args guards ok f else []
  | .whenG g f => resultClauses occ v args (guards ++ resultParts g) ok f
  | .onOk f => resultClauses occ v args guards true f
  | f =>
    let r := if ok then Term.payload (.name v) "Ok" "value" else .name v
    let route := if ok then some (v, "Ok") else none
    let subst := ("r", r) :: args.zipIdx.map fun (t, i) => (opdName i, t)
    match f.substMany subst with
    | .plain p =>
      let p := if ok && (p matches .bare (.row _ [] _)) then resultDomain occ args p else p
      let gs := guards.map (·.substMany subst)
      if gs.isEmpty then (resultParts p).map fun q => (.rel q, route)
      else [(.range { name := "", binders := [], guards := gs, concl := resultParts p }, route)]
    | .family make => (quotientClause make).toList.map fun c => (.range c, route)
    | _ => []

/-- OP-17 facts can name a row application even if the source does not
evaluate it separately. A later application at those operands denotes the
same value. Use the row terms the relation translator interns. -/
def resultApplication (r : String) (args : List Term) : Term :=
  let (op, ts) := rowKeyParts r
  .row op ts (args.foldr Terms.cons .nil)

/-- Row terms are interned by syntax. Carry their names into the next
application at the point of evaluation. The table nests a power inside a
quotient, and either inside a product. Keep the original operands too:
division also states a product bound over the actual divisor's name. -/
def rowOperands {σ : StateSetting} (st : State σ) (x : Term) (ops : List String) : List (Cond × Term) :=
  ([], x) :: st.facts.filterMap fun f =>
    match f.source, f.stated with
    | .row, .rel (.cmp .eq a (.row op ts args)) =>
      if f.route.isNone && a.beq x && ops.contains op then some (f.cond, .row op ts args) else none
    | _, _ => none

def resultApplications {σ : StateSetting} (st : State σ) (r : String) (terms : List Term) : List (Cond × Term) :=
  match (rowKeyParts r).1, terms with
  | "ishl", _ => [([], resultApplication r terms)]
  | "/", [x, y] => (rowOperands st y ["ishl"]).map fun (c, d) => (c, resultApplication r [x, d])
  | "*", [x, y] =>
    let ys := rowOperands st y ["/", "ishl"]
    (rowOperands st x ["/", "ishl"]).flatMap fun (c, u) =>
      ys.filterMap fun (d, w) =>
        if c.any (fun a => d.any fun b => a.join == b.join && a.input != b.input) then none
        else some ((c ++ d).eraseDups, resultApplication r [u, w])
  | _, _ => []

abbrev SiteState (src : Source) := State (siteStateSetting src)

/-- The nonnegative integer bounds compared with one quotient. An equality
compares both ways. A lower bound k is the negation of the upper bound k-1. -/
def quotientBounds (q : Der.Atom) (l : Der.Lit) : List Nat :=
  let bounds := fun (e : Der.Affine) (both : Bool) =>
    match e.coeffs with
    | [(x, k)] =>
      if x != q || k == 0 then [] else
        let upper := if k > 0 then (-e.const) / k else e.const / (-k)
        let js := if both then
            if e.const % k == 0 then [upper, upper - 1] else []
          else if k > 0 then [upper] else [(e.const - 1) / (-k)]
        js.filterMap fun j => if j < 0 then none else some j.toNat
    | _ => []
  match l with
  | .le e => bounds e false
  | .eq e | .ne e => bounds e true
  | .excl e xs | .inSet e xs => xs.flatMap fun z => bounds (e - Der.Affine.ofConst z) true
  | _ => []

/-- [DER-1] Only the operation table publishes a row clause with a binder.
Specialize the variable coefficient before asking for an affine translation.
The uninstantiated clause stays in the stored state, under its own condition. -/
def rowFamily (f : Fact) : Option (RangeClause × String × Term) :=
  match f.source, f.stated with
  | .row, .range c =>
    match c.binders, c.concl with
    | [b], [.cmp .le q _] => some (c, b.var, q)
    | _, _ => none
  | _, _ => none

/-- Specializing keeps the originating fact's condition and Ok route.
Only the integer parameter disappears. -/
def quotientInstance (f : Fact) (c : RangeClause) (var : String) (j : Nat) : Fact :=
  let sub := [(var, tK j)]
  let given := { c with
    binders := []
    guards := c.guards.map (·.substMany sub)
    concl := c.concl.map (·.substMany sub) }
  { f with id := s!"{f.id} at {j}", stated := .range given }

/-- DER-2 counts a bound only once, even if both rounds select it. -/
def quotientIndices (first second : List Nat) : Option (List Nat) := do
  let js := (first ++ second).eraseDups
  guard (js.length <= 256)
  return js

open ObligationProblem in
def selectedFamilies {σ : StateSetting} (st : State σ) (ps : List Stated) (g : Stated)
    (families : List (Fact × RangeClause × String × Term)) : Option (State σ) := do
  let us := (ps ++ [g]).flatMap Stated.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (entryVersion st) (some us)
  let ps' ← ps.mapM (Stated.checkedValues σ m · [])
  let g' ← g.checkedValues σ m []
  let fs := t.facts ++ ps'.map premise
  let E := envOf t (mappedTyped st t m us) (mappedMade m us) fs [] false g'
  let (goal, more) ← (goalTr E false g').toOption
  let p := E.problem fs [] g' goal more
  let (base, schemas) := Der.St.init p .negated
  let opened := Der.openAll p base
  let first := opened.allLits
  let (next, inst) := Der.instRound schemas opened opened.reads first
  let (_, below) := Der.belowRound (Der.statedImpls p schemas.length ++ inst) next opened.reads
  -- Freeze the first round before inspecting its literals. In particular
  -- the order of two quotient rows cannot buy a third round [DER-1].
  let mut rows : List (Fact × RangeClause × String × Der.Atom × List Nat) := []
  let mut produced : List Der.Impl := []
  for (f, c, var, q) in families do
    let ctx : ObligationProblem.Ctx := { cond := f.cond }
    let some r := (termTr E ctx q).toOption | continue
    let some e := (r.num E ctx).toOption | continue
    let [(a, 1)] := e.coeffs | continue
    let js ← quotientIndices (first.flatMap (quotientBounds a)) []
    rows := (f, c, var, a, js) :: rows
    for j in js.filter (· < 2 ^ 64) do
      let some schema := (schemaTr E (quotientInstance f c var j)).toOption | continue
      let (made, _) := Der.instantiate next (originSchema p.vers schema) []
      produced := made ++ produced
  let second := Der.implLits ((inst ++ below).map (·.2) ++ produced)
  let mut out := st
  for (f, c, var, a, js) in rows.reverse do
    -- DER-2 counts distinct instances of the original fact across both rounds.
    let all ← quotientIndices js (second.flatMap (quotientBounds a))
    for j in all.filter (· < 2 ^ 64) do
      let given := quotientInstance f c var j
      out := out.addFact given.id given.cond given.stated given.source given.route
  return out

/-- The state a question uses. Only the finite instances of the stored
families selected by this question are presented to DER-1. -/
def rowProblem {σ : StateSetting} (st : State σ) (o : Obligation) : Option (State σ) :=
  let fs := st.facts.filterMap fun f => (rowFamily f).map (f, ·)
  if fs.isEmpty then some st else
    let base := { st with facts := st.facts.filter fun f => (rowFamily f).isNone }
    let (ps, g) := match o with
      | .entails ps g => (ps, g)
      | .holds _ _ g _ | .routed _ _ g => ([], g)
      | .defined _ _ t => ([], Stated.rel (.paired t t))
      | .scopedDefined _ _ bs t => ([], Stated.range ⟨"", bs, [], [.paired t t]⟩)
    selectedFamilies base ps g fs

def rowDerives {σ : StateSetting} (st : State σ) (o : Obligation) : Bool :=
  (rowProblem st o).any fun s => ObligationProblem.derives s o

/-- Try the table's domain relation first. A domain atom can also
discharge an obligation, but requires a second derivation only if the
first one failed. The last resort uses the ordinary judgment unchanged. -/
def siteRowFaults {src : Source} (sp : SourceStateParams (siteStateSetting src))
    (derives : SiteState src → Obligation → Bool) (st : SiteState src) (r : String)
    (args : List String) : List SiteFault :=
  match sp.rowReading st r args with
  | some (.occurrence inv bounds occ) =>
    if (occ.op.select? inv bounds occ.targs occ.tys).isNone then [.unread s!"the row {r}"]
    else
      let (view, operands) := st.bindOperands args
      let named := operands.zipIdx.map fun (t, i) => (opdName i, t)
      let ask := fun (g : Rel) => if derives view (.entails [] (.rel (g.substMany named))) then
        DerivedAs.derived else .unproved
      match judgeOp17 inv bounds ask false occ with
      | .accept => []
      | _ => judgeRowAct sp derives st r args
  | some .always => []
  | none => [.unread s!"the row {r}"]

/-- Add the table facts to the state the ordinary act produced. A repetition
may have narrower intervals even when the name is an alias. -/
def siteAct {src : Source} (st : SiteState src) (act : Act (siteStateSetting src)) : SiteState src := Id.run do
  let next := st.perform act
  let .row name r args _ := act | return next
  let some occ := readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args | return next
  let some (row, ty) := occ.op.select? (Inventory.of []) [] occ.targs occ.tys | return next
  if !occ.op.isChecked && !(ty matches .int ..) then return next
  if !occ.op.totalAt [] occ.targs && !(siteRowFaults (siteStateParams src) rowDerives st r args).isEmpty then
    return st.perform (.own name (.owned ty))
  if basisContradictory (siteStateSetting src) st then return next
  let occ := allIntervals st args occ
  let v := next.canon name
  let terms := args.map st.termOf
  let given := (row.stepFacts occ.op occ.ctx).flatMap (resultClauses occ v terms [] false)
  let mut out := next
  for ((s, route), i) in given.zipIdx do
    if !out.facts.any (fun f => f.plain && route.isNone && f.stated.same s) then
      out := out.addFact s!"{name}:result{i}" [] s .row route
  for ((cond, app), i) in (resultApplications st r terms).zipIdx do
    out := out.addFact s!"{name}:application{i}" cond (.rel (rEq (.name v) app)) .row
  return out

def siteActs {src : Source} (st : SiteState src) (acts : List (Act (siteStateSetting src))) : SiteState src :=
  acts.foldl siteAct st

/-- Evaluate each edge before its join, header, invariant or call. -/
def siteTransfer {src : Source} (derives : SiteState src → Obligation → Bool)
    (lookup : SPt → Option (SiteState src)) (into : Into (siteStateSetting src) SPt) : Option (SiteState src) :=
  let apply (p : SPt) (acts : List (Act (siteStateSetting src))) : Option (SiteState src) :=
    (lookup p).map fun st => siteActs st acts
  let out : Option (SiteState src) := match into with
    | .entry sig => some (stateAtEntry _ sig)
    | .step p acts => apply p acts
    | .join j f ins => do
      let fork ← lookup f
      let inputs ← ins.mapM fun (p, acts) => apply p acts
      return join _ j fork inputs
    | .header p acts h => (apply p acts).map fun st => header _ derives st h
    | .continuation p before info after =>
      (apply p before).map fun st => siteActs (callContinuation _ st info) after
    | .invariant p acts inv site => (apply p acts).map fun st => State.localInvariant derives st inv site
  out.map State.readMeasures

def siteStatesOf {src : Source} (c : SrcCode (siteStateSetting src)) (derives : SiteState src → Obligation → Bool) :
    List (SPt × SiteState src) :=
  c.order.foldl (fun acc p =>
    match siteTransfer derives (fun q => acc.lookup q) (SymCode.into c p) with
    | some st => (p, st) :: acc
    | none => acc) []

/-- A launch only needs its own predecessors. In particular there is no
need to derive the body again to look up the state before it. -/
def siteStateAt {src : Source} (c : SrcCode (siteStateSetting src)) (derives : SiteState src → Obligation → Bool)
    (point : SPt) : Option (SiteState src) :=
  let needed := c.order.reverse.foldl (init := [point]) fun seen p =>
    if seen.contains p then (SymCode.into c p).deps ++ seen else seen
  (siteStatesOf { c with order := c.order.filter needed.contains } derives).lookup point

/-- Each obligation is asked at the act that owes it. As in
`SrcCode.transfers`, include the edges returning to a header and starts. -/
def siteEdges {src : Source} (c : SrcCode (siteStateSetting src)) (states : List (SPt × SiteState src)) :
    List (SPt × Option (SiteState src) × List (Act (siteStateSetting src))) :=
  let fromPoint := fun (x : SPt × List (Act (siteStateSetting src))) => (x.1, states.lookup x.1, x.2)
  (c.table.flatMap fun (_, into) =>
    into.edges.map fromPoint ++ match into with
      | .continuation p before info after =>
        [(p, (states.lookup p).map fun st => callContinuation _ (siteActs st before) info, after)]
      | _ => []) ++ c.nexts.flatMap (fun x => x.2.map fromPoint) ++ c.starts.map fun (p, before, _) => fromPoint (p, before)

def siteActInputs {src : Source} (st : SiteState src) : List (Act (siteStateSetting src)) →
    List (SiteState src × Act (siteStateSetting src))
  | [] => []
  | [a] => [(st, a)]
  | a :: rest => (st, a) :: siteActInputs (siteAct st a) rest

/-- Stop at the last act under judgment. Subsequent acts cannot contribute
to its input. In particular, checking a row never republishes its own facts. -/
def siteInputsFor {src : Source} (st : SiteState src) (acts : List (Act (siteStateSetting src)))
    (wanted : Act (siteStateSetting src) → Bool) :=
  siteActInputs st (acts.reverse.dropWhile (fun a => !wanted a)).reverse

def siteFaults {src : Source} (sp : SourceStateParams (siteStateSetting src))
    (derives : SiteState src → Obligation → Bool) (st : Option (SiteState src))
    (acts : List (Act (siteStateSetting src))) : List SiteFault :=
  match st with
  | none => acts.filterMap fun a => if (a matches .row .. | .formRange .. | .slice ..) ||
      a.place?.any (fun p => !p.path.subscripts.isEmpty) then some .noState else none
  | some start => (siteInputsFor start acts fun a => (a matches .row .. | .formRange .. | .slice ..) ||
      a.place?.any (fun p => !p.path.subscripts.isEmpty)).zipIdx.flatMap fun ((here, a), i) =>
    let subs := a.place?.toList.flatMap (judgeSubscriptsWith derives siteActs start (acts.take i))
    subs ++ match a with
      | .row _ r args _ => siteRowFaults sp derives here r args
      | .formRange _ _ root path _ selector _ => judgeRange derives here root path selector
      | .slice _ _ ref mode lo hi _ _ => judgeRange derives here "" [] (.interval mode lo hi (some ref))
      | _ => []

/-- Whether the basis alone decides a clause in a state [DER-3], read as
`ObligationProblem.derivesStated` reads it. -/
def basisDecides {σ : StateSetting} (st : State σ) (g : Stated) : Bool :=
  open ObligationProblem in
  let us := g.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (entryVersion st) (some us)
  st.WellFormed && us.all (fun u => (st.names.lookup u.root).isNone || (σ.constant u.root).isNone) &&
    statedShapedB g &&
    match g.checkedValues σ m [] with
    | some g' => (problemOf t (mappedTyped st t m us) [] false g' (made := mappedMade m us)).any fun p =>
        decide p.WellFormed && Der.basis Der.TheoryChoice.first p
    | none => false

/-- The value a term names in a state, where it is a name. -/
def valueNamed {σ : StateSetting} (st : State σ) : Term → Option String
  | .name x =>
    match (st.names.lookup x).bind st.rootVer with
    | some ver => st.valueOf ver
    | none => if st.isVal x then some (st.canon x) else none
  | _ => none

/-- Whether two terms name one value of a state. -/
def sameValue {σ : StateSetting} (st : State σ) (s t : Term) : Bool :=
  s.beq t ||
    match valueNamed st s, valueNamed st t with
    | some x, some y => x == y
    | _, _ => false

/-- A binding of its own that names a value for the derivation. -/
def boundTo {σ : StateSetting} (st : State σ) (name v : String) : State σ :=
  st.declare name name v (name ++ " version")

/-- The name a product's value is given for the derivation (`boundTo`), which
reads a term's name as a binding. -/
def heldName (v : String) : String := "%held " ++ v

/-- Exact products available on every path so far, with one result
representing each pair of operands [STATE-3, PRF-1]. -/
abbrev HeldProducts := List (String × String × String)

def HeldProducts.hasPair (made : HeldProducts) (x y : String) : Bool :=
  made.any fun (a, b, _) => (a == x && b == y) || (a == y && b == x)

/-- Ask the domain immediately before each application. Even a result
aliased to a node from a single earlier arm can be established here. -/
def productsAfter (src : Source) (st : State (siteStateSetting src)) (acts : List (Act (siteStateSetting src)))
    (made : HeldProducts) : HeldProducts :=
  (siteInputsFor st acts (fun a => a matches .row ..)).foldl (init := made) fun acc (here, act) =>
    match act with
    | .row name r [a, b] _ =>
      let x := here.canon a
      let y := here.canon b
      if (rowKeyParts r).1 == "*" && !acc.hasPair x y &&
          (siteRowFaults (siteStateParams src) rowDerives here r [a, b]).isEmpty then
        (x, y, (here.perform act).canon name) :: acc
      else acc
    | _ => acc

/-- The join's fork is not an extra path. Header entry suffices since a
back edge cannot supply a product missing on the first visit. -/
def productsInto (src : Source) (states : List (SPt × State (siteStateSetting src)))
    (available : List (SPt × HeldProducts)) (into : Into (siteStateSetting src) SPt) : HeldProducts :=
  let incoming : List HeldProducts := into.edges.map fun (q, acts) =>
    match states.lookup q with
    | none => []
    | some st =>
      let made := productsAfter src st acts ((available.lookup q).getD [])
      match into with
      | .continuation _ _ info after =>
        productsAfter src (callContinuation _ (siteActs st acts) info) after made
      | _ => made
  match incoming with
  | [] => []
  | first :: rest => first.filter fun (x, y, _) => rest.all fun arm => HeldProducts.hasPair arm x y

/-- What part L10 reads at a local invariant's certificate of a source, `made`
being the products the state has. No
invariant a type declares and no range fact is among it, so a step that names
one fails here, and the invariant it stands under is no fact. -/
def stepSetting (src : Source) (made : List (String × String × String)) :
    CertSetting (siteStateSetting src).toRelSetting (stateDerivation (siteStateSetting src) rowDerives) where
  basis := fun (st : State (siteStateSetting src)) s => basisDecides st s
  outcome := fun _ _ => (.unproved, "")
  products := fun _ => made.map fun (x, y, v) => (.name x, .name y, .name (heldName v))
  same := fun (st : State (siteStateSetting src)) s t => sameValue st s t
  declared := fun _ => []
  held := fun _ _ _ => none

/-- What a certificate's place gives its steps in a state: the names live
there. -/
def stepScope (src : Source) (st : State (siteStateSetting src)) : Scope (siteStateSetting src).toRelSetting :=
  { ctx := { live := st.names.filterMap fun (x, r) => ((st.rootVer r).bind st.tyOf).map (x, ·) } }

/-- The one derivation, of a source's states, an obligation with a certificate
judged with its steps, in the state with each product it has named [PRF-1]. -/
def derivesWith (src : Source) (made : HeldProducts) (st : State (siteStateSetting src)) (o : Obligation) : Bool :=
  match o with
  | .holds _ _ _ (some _) =>
    let named := made.foldl (init := st) fun st (_, _, v) => boundTo st (heldName v) v
    (certified (stepSetting src made) fun _ => stepScope src st).derives named o
  | o => rowDerives st o

/-- Without an entering path there is no product to fold. -/
def siteDerives (src : Source) := derivesWith src []

/-- The derivation callback of L8 gets the entering state, not the point.
Identify its history by the names of its acts (including aliases) and joins.
Where several points have the same history, require coverage at all of them. -/
def productHistory {σ : StateSetting} (st : State σ) :=
  (st.nodes.map (·.name), st.aliases, st.joins.map (·.2.1))

/-- Carry products beside the states in dependency order, so that a
multiplication can itself use an earlier proved invariant. Only a scaled
local step needs this walk. Use the actual code after entering a member and
withholding its unproved operations. -/
def siteDerivationFor (src : Source) (c : SrcCode (siteStateSetting src)) :
    State (siteStateSetting src) → Obligation → Bool :=
  let products := Thunk.mk fun _ => Id.run do
    let mut states : List (SPt × State (siteStateSetting src)) := []
    let mut available : List (SPt × HeldProducts) := []
    let mut atProof := []
    for p in c.order do
      let into := SymCode.into c p
      let made := productsInto src states available into
      if let .invariant q acts _ _ := into then
        if let some st := states.lookup q then
          atProof := (productHistory (siteActs st acts), made) :: atProof
      if let some st := siteTransfer (derivesWith src made) (fun q => states.lookup q) into then
        states := (p, st) :: states
        available := (p, made) :: available
    return atProof
  fun st o =>
    match o with
    | .holds _ _ _ (some steps) =>
      if steps.any (fun | .scaled .. => true | _ => false) then
        let key := productHistory st
        let paths := products.get.filter fun x => x.1 == key
        !paths.isEmpty && paths.all fun x => derivesWith src x.2 st o
      else siteDerives src st o
    | _ => siteDerives src st o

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

/-- The loops inside the member with an invariant in the header that is not
derived by the member itself: `c`, the code the member is judged on, has fewer
there than the source writes [PAR-1, REL-6]. -/
def refusedHeaders (m : SoloMember) (prm : RowParams) (src : Source) (f : SourceFn) (c : SrcCode (siteStateSetting src)) : List SPt :=
  c.table.filterMap fun (p, i) =>
    match i with
    | .header _ _ h =>
      if m.holds f.name p && h.invariants.length < (siteHeaderInvariants prm src f p.pos).length then some p else none
    | _ => none

/-- What of a member's own points this reading does not follow, each by what it
is and where, on the code `c` the member is entered in, with its states: a header
with no description, a point with no state or no way on, or a call or a step that
is not formed. Nothing is known of what a state after one leaves out. -/
def gaps (m : SoloMember) (prm : RowParams) (src : Source) (f : SourceFn) (c : SrcCode (siteStateSetting src))
    (states : List (SPt × State (siteStateSetting src))) : List String :=
  let mine := m.holds f.name
  let at_ := fun (what : String) (p : SPt) => s!"{what} at {p.pos}, phase {p.phase}"
  (if c.unsettled.isEmpty then [] else ["a header with no description"]) ++
    (if states.any fun x => mine x.1 then [] else [s!"no state at {m.region}"]) ++
    ((incompleteFlow prm src c states).map SPt.of |>.filter mine).map (at_ "no way on") ++
    ((missingCalls prm (siteStateParams src prm) src c).filter fun x => mine x.1).map
      (fun x => at_ s!"the call of {x.2}" x.1) ++
    ((unformedCalls c states).filter fun x => mine x.1).map (fun x => at_ s!"the arguments of {x.2}" x.1) ++
    ((unformedSteps c (siteDerives src) states).filter mine).map (at_ "a step that is not formed")

/-- This reading cannot derive a construction's type invariants [GRAM-13].
Only the prelude's Bool constructors are known here to owe none. -/
def unreadConstruction (m : SoloMember) (prm : RowParams) (src : Source) (f : SourceFn) : Bool :=
  (fnPositions f).any fun p => m.region.isPrefixOf p &&
    (stmtAt f.body p).any fun s =>
      s.stmt.own.any fun n =>
        (n.prod == "call" && match resolveCall prm src n with
            | .construction tag fields => !boolConstruction src n tag fields
            | _ => false)

/-- What keeps a member's obligations from being proved, each by what it is
and where, on the code `c` the member is entered in (`code`): a point with no
state or no way on, a call or a step that is not formed (`gaps`), an obligation of an
operation, a subscript, a payload step, a run of elements or a call that the one derivation
does not derive, or an invariant in the header of a loop inside it. A local
invariant is no obligation of the member: it is one of the source in order, and
where the member does not derive it, it is no fact. A separation certificate
inside it is judged apart (`SourceSite.members`). Nothing here says that every
obligation was read and derived. -/
def unproved (m : SoloMember) (prm : RowParams) (src : Source) (f : SourceFn)
    (c : SrcCode (siteStateSetting src)) : List String :=
  let sp := siteStateParams src prm
  let derives := siteDerivationFor src c
  let states := siteStatesOf c derives
  let mine := m.holds f.name
  let at_ := fun (what : String) (p : SPt) => s!"{what} at {p.pos}, phase {p.phase}"
  let judged := ((siteEdges c states).flatMap fun (p, st, acts) =>
    if mine p then refusedAt p (siteFaults sp derives st acts) else []) ++ payloadRejections c derives
  (if m.unreadConstruction prm src f then ["an invariant or a certificate"] else []) ++
    (m.refusedHeaders prm src f c).map (at_ "an invariant of a header") ++
    m.gaps prm src f c states ++
    ((judged.map (·.point)).filter mine).map (at_ "an obligation") ++
    ((c.owedCalls.filter fun x => mine x.1).filter fun (p, before, info) =>
      (callRejection derives ((states.lookup p).map fun st => siteActs st before) [] info).isSome).map fun x =>
        at_ s!"a requirement of {x.2.2.callee}" x.1

/-- Whether each obligation of the member is read and derived. -/
def owesNothing (m : SoloMember) (prm : RowParams) (src : Source) (f : SourceFn)
    (c : SrcCode (siteStateSetting src)) : Bool := (m.unproved prm src f c).isEmpty

end SoloMember

/-- The code with some header invariants left out, each named by its header and
its number among those of `c`. -/
def SrcCode.without {σ : StateSetting} (c : SrcCode σ) (dropped : List (SPt × Nat)) : SrcCode σ :=
  if dropped.isEmpty then c
  else { c with table := c.table.map fun (p, i) => (p, match i with
    | .header e acts h => .header e acts { h with
        invariants := (h.invariants.zipIdx.filter fun x => !dropped.contains (p, x.2)).map (·.1) }
    | _ => i) }

abbrev HeaderWalkState (src : Source) :=
  List (SPt × SiteState src) × List (SPt × HeldProducts) × List (SPt × Nat)

/-- Check the base before any of this header's candidates enter the body. -/
def headerBase {src : Source} (fn : String) (m : SoloMember)
    (derives : SiteState src → Obligation → Bool) (states : List (SPt × SiteState src))
    (failed : List (SPt × Nat)) (p : SPt) (into : Into (siteStateSetting src) SPt) :
    Into (siteStateSetting src) SPt × List (SPt × Nat) :=
  match into with
  | .header e acts h =>
    if !m.holds fn p || h.invariants.isEmpty then (into, failed)
    else
      let base := (states.lookup e).map fun st => baseBatchState (siteActs st acts) h
      let (kept, lost) := h.invariants.zipIdx.partition fun (inv, k) =>
        !failed.contains (p, k) && base.any fun st =>
          let one := { h with invariants := [inv] }
          one.batch.all (derives st)
      let h := { h with invariants := kept.map (·.1) }
      (Into.header e acts h, failed ++ (lost.map fun x => (p, x.2)).filter (!failed.contains ·))
  | _ => (into, failed)

def headerWalker (src : Source) (fn : String) (m : SoloMember) (c : SrcCode (siteStateSetting src)) :
    HeaderWalkState src → SPt → HeaderWalkState src :=
  let derives := siteDerivationFor src c
  let track := c.table.any fun x => match x.2 with
    | .invariant _ _ inv _ => (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false)
    | _ => false
  fun (states, available, failed) p =>
    let (into, failed) := headerBase (src := src) fn m derives states failed p (SymCode.into c p)
    let made := if track then productsInto src states available into else []
    match siteTransfer (derivesWith src made) (fun q => states.lookup q) into with
    | some st => ((p, st) :: states, (p, made) :: available, failed)
    | none => (states, available, failed)

/-- The same walk on a prefix gives the inputs just before a header. -/
def headerWalk (src : Source) (fn : String) (m : SoloMember) (c : SrcCode (siteStateSetting src))
    (dropped : List (SPt × Nat)) (order : List SPt) : HeaderWalkState src :=
  order.foldl (headerWalker src fn m c) ([], [], dropped)

/-- Walk in the order of `statesOf`, testing each candidate at the base
of its header before publishing any of that batch. A failed base must not
prevent the others from entering the body, even at a header inside another
one. Only after this walk can the next-header inputs be judged [PAR-1]. -/
def underived (src : Source) (fn : String) (m : SoloMember) (c : SrcCode (siteStateSetting src))
    (dropped : List (SPt × Nat)) : List (SPt × Nat) :=
  let derives := siteDerivationFor src c
  let walk := headerWalk src fn m c dropped c.order
  let states := walk.1
  let failed := walk.2.2
  failed ++ c.table.flatMap fun (p, i) =>
    match i with
    | .header _ _ h =>
      if !m.holds fn p || h.invariants.isEmpty then []
      else
        let nexts := ((c.nexts.lookup p).getD []).map fun (q, acts) =>
          (states.lookup q).map fun (st : State (siteStateSetting src)) => nextBatchState (siteActs st acts) h
        h.invariants.zipIdx.filterMap fun (inv, k) =>
          let one := { h with invariants := [inv] }
          if failed.contains (p, k) || nexts.all (fun st => st.any fun x => one.batch.all (derives x))
          then none else some (p, k)
    | _ => []

/-- The invariants of the loops inside a member that the member does not derive
by itself: none of them to begin with, and each round with those that the round
before did not derive without the ones before it, until all that are left are
derived with those left [PAR-1]. Those left are the most there are, since leaving
a fact out derives nothing more. A round that goes on leaves one out, so `fuel`
above their number is enough. -/
def undrawn (src : Source) (fn : String) (m : SoloMember) (c : SrcCode (siteStateSetting src)) :
    Nat → List (SPt × Nat) → List (SPt × Nat)
  | 0, dropped => dropped
  | fuel + 1, dropped =>
    let next := underived src fn m c dropped
    if next.length == dropped.length then dropped else undrawn src fn m c fuel next

/-- How many header invariants the loops inside a member have. -/
def innerInvariants {σ : StateSetting} (fn : String) (m : SoloMember) (c : SrcCode σ) : Nat :=
  (c.table.map fun (p, i) =>
    match i with
    | .header _ _ h => if m.holds fn p then h.invariants.length else 0
    | _ => 0).sum

/-- The code entered through one member, with the invariants inside it that it
derives by itself. Without one there is nothing to derive. -/
def enterAlone (src : Source) (fn : String) (c : SrcCode (siteStateSetting src)) (m : SoloMember) :
    SrcCode (siteStateSetting src) :=
  let c := m.code fn c
  match innerInvariants fn m c with
  | 0 => c
  | n => c.without (undrawn src fn m c (n + 1) [])

/-- The code a member is judged on: the function's own, entered through each
enclosing member in turn, the outermost first, and then through the member. -/
def soloCode (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember) :
    SrcCode (siteStateSetting src) :=
  ms.foldl (enterAlone src f.name) (siteSym prm src f)

/-! ## A member with an obligation it does not prove

[PAR-3] judges a certificate whether or not the iteration proves its other
obligations by itself. What an operation's domain or a call's requirement gives
is then no fact of it where the iteration does not derive that domain or
requirement [PAR-1]. -/

/-- What of a member's code gives no fact: the rows, by their results' names,
whose domain is not derived; the calls, by their points, whose requirements are
not; and the header invariants left out for want of those facts, as in
`SrcCode.without`. -/
structure Withheld where
  rows : List String := []
  /-- Rows among these whose judgment is missing, even after their acts
  have been replaced by unknown values. They prevent a verdict. -/
  unread : List String := []
  calls : List SPt := []
  headers : List (SPt × Nat) := []
  deriving DecidableEq, Repr

/-- An act whose result, where it is one of those withheld, is a value of its own
of which only its type is known. -/
def Act.withholding {σ : StateSetting} (rows : List String) (a : Act σ) : Act σ :=
  match a with
  | .row name _ _ ty => if rows.contains name then .own name ty else a
  | _ => a

/-- Remove the postcondition positions of REL-3 from this continuation
only. The parameter requirements, row, argument reads and delivered result
remain, so `callReadMap` still forms each new version [CALL-6, PAR-1]. -/
def CallInfo.withoutPosts {σ : StateSetting} (info : CallInfo σ) : CallInfo σ :=
  { info with contract := { info.contract with ensures := [] },
              ctx := { info.ctx with results := [], written := [] } }

/-- The code with what gives no fact withheld: such a row's result is a value of
its own, such a call ensures nothing, and such an invariant is none. -/
def SrcCode.withholding {σ : StateSetting} (c : SrcCode σ) (w : Withheld) : SrcCode σ :=
  if w = {} then c
  else
    let acts := List.map (Act.withholding w.rows)
    let from_ : List (SPt × List (Act σ)) → List (SPt × List (Act σ)) := List.map fun (q, as) => (q, acts as)
    let c := c.without w.headers
    { c with
      table := c.table.map fun (p, i) => (p, match i with
        | .entry sig => .entry sig
        | .step q as => .step q (acts as)
        | .join j fork inputs => .join j fork (from_ inputs)
        | .header q as h => .header q (acts as) h
        | .continuation q as info after =>
          -- A joined delivery (phase 5) owes the requirements at its start.
          let owes := if q.phase == 5 then { q with phase := 0 } else q
          .continuation q (acts as) (if w.calls.contains owes then info.withoutPosts else info) (acts after)
        | .invariant q as inv site => .invariant q (acts as) inv site)
      nexts := c.nexts.map fun (p, inputs) => (p, from_ inputs) }

/-- The rows of a member whose domain, and the calls of it whose requirements, the
one derivation does not derive on the code `c`, but for those withheld already. -/
def SoloMember.refuses (m : SoloMember) (src : Source) (fn : String) (c : SrcCode (siteStateSetting src))
    (w : Withheld) : Withheld :=
  let c := c.withholding w
  let derives := siteDerivationFor src c
  let states := siteStatesOf c derives
  let rows := ((siteEdges c states).filter fun x => m.holds fn x.1).flatMap fun (_, st, acts) =>
    (st.toList.flatMap fun st => siteInputsFor st acts (fun a => a matches .row ..)).filterMap fun
      | (here, .row name r args _) =>
        let faults := siteRowFaults (siteStateParams src) derives here r args
        if faults.isEmpty then none else some (name, faults.any fun
          | .unread _ => true
          | _ => false)
      | _ => none
  { rows := (rows.map (·.1)).eraseDups
    unread := ((rows.filter (·.2)).map (·.1)).eraseDups
    calls := ((c.owedCalls.filter fun x => m.holds fn x.1 && !w.calls.contains x.1).filter fun (p, before, info) =>
      (callRejection derives ((states.lookup p).map fun st => siteActs st before) [] info).isSome).map (·.1) }

/-- What a member withholds: `w`, and each round what the round before refuses
without it, with the invariants inside the member that are then not derived, until
nothing more is refused. A round that goes on withholds a row or a call, so `fuel`
above their number is enough. -/
def SoloMember.withheldFrom (m : SoloMember) (src : Source) (fn : String) (c : SrcCode (siteStateSetting src)) :
    Nat → Withheld → Withheld
  | 0, w => w
  | fuel + 1, w =>
    let more := m.refuses src fn c w
    if more.rows.isEmpty && more.calls.isEmpty then w
    else
      let w := { w with
        rows := w.rows ++ more.rows
        unread := w.unread ++ more.unread
        calls := w.calls ++ more.calls }
      let c' := c.withholding { w with headers := [] }
      m.withheldFrom src fn c fuel
        { w with headers := undrawn src fn m c' (innerInvariants fn m c' + 1) w.headers }

/-- What a member withholds on the code it is entered in. -/
def SoloMember.withheld (m : SoloMember) (src : Source) (fn : String) (c : SrcCode (siteStateSetting src)) :
    Withheld :=
  let acts := c.table.flatMap fun (_, i) =>
    match i with
    | .entry _ => []
    | .step _ as | .header _ as _ | .invariant _ as _ _ => as
    | .join _ _ inputs => inputs.flatMap (·.2)
    | .continuation _ before _ after => before ++ after
  let acts := acts ++ (c.nexts.flatMap fun x => x.2.flatMap (·.2)) ++ c.starts.flatMap (·.2.1)
  m.withheldFrom src fn c (acts.length + c.owedCalls.length + 1) {}

/-- The code a member is judged on where some of its obligations are not proved. -/
def withheldCode (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember) (w : Withheld) :
    SrcCode (siteStateSetting src) := (soloCode prm src f ms).withholding w

end Kernel
