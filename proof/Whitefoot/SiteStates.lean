import Whitefoot.SecondCaseState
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
not derived here, since no lookup of [PRF-2] is made (#2149).

What types and declarations give is the second whole program's reading
(`SecondCaseState.lean`), over any source, with the effect rows the source's
functions declare; part L3 replaces it (#762).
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

/-- What the relation language reads of a source's types: the second case's,
and the run of elements a reference to one refers to [REF-4]. -/
def siteRelSetting : RelSetting :=
  { secondCaseRelSetting with
    referent := fun t =>
      match t with
      | .ref (.one t) => some (MT.owned t)
      | .ref (.run _ e) => some (MT.owned (.run false e))
      | _ => none }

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
  rangeKind t := (elementOf? t).map fun _ => .contiguous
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

/-- What chapter 11 reads of a source: the second case's types, the runs of
their elements, and the effect rows the source's functions declare. -/
def siteStateSetting (src : Source) : StateSetting :=
  { secondCaseStateSetting with
    toRelSetting := siteRelSetting
    theoryContra := ObligationProblem.contra siteRelSetting
    theorySup := ObligationProblem.sup siteRelSetting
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

/-- The intervals of the operands of an exact multiplication, whose Domain
reads them [OP-17]: a constant's is its value, and every other operand's is
read of the state. -/
def withIntervals {σ : StateSetting} (st : State σ) (args : List String) (occ : Occurrence) : Occurrence :=
  if occ.op != .mul then occ
  else
    let itvs := ((args.zip occ.tys).zip occ.ctx.itvs).map fun ((x, t), known) =>
      match known, t with
      | some i, _ => some i
      | none, .int bits signed => (IntTy.ofShape? bits signed).bind (basisInterval st x)
      | none, _ => none
    { occ with ctx := { occ.ctx with itvs } }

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
def scopedTy (src : Source) (f : SourceFn) (scope : List (String × String)) (x : String) : Option MT :=
  (scope.lookup x).bind fun r => (secondCaseBindings src f).lookup r

/-- Each invariant the header of the loop at a position writes, its measures
read by the types of the names in scope there, or none for one that does not
read [REL-1, STATE-5]. -/
def writtenInvariants (src : Source) (f : SourceFn) (q : SPos) : List (Option HeaderInvariant) :=
  match stmtAt f.body q with
  | some s => (s.stmt.kids.filter (·.prod == "header_invariant")).map fun n =>
      (RelRead.headerInvariant n).map (·.measures siteRelSetting (scopedTy src f (headerScope f q s)))
  | none => []

/-- The local invariant the statement at a position is [REL-1]. -/
def localRead (src : Source) (f : SourceFn) (q : SPos) : Option LocalInvariant :=
  (stmtAt f.body q).bind fun s =>
    if s.stmt.prod == "invariant_stmt" then
      (RelRead.localInvariant s.stmt).map (·.measures siteRelSetting (scopedTy src f (scopeAt f q)))
    else none

/-- What the symbolic code reads of a source's types and declarations, its
invariants among them. It is given no loop's separation certificate, whose
steps are judged at two iterations (`CertifiedAt.judge`). -/
def siteStateParams (src : Source) : SourceStateParams (siteStateSetting src) where
  entry f := ((secondCaseStateParams src).entry f).map fun e =>
    { fn := e.fn, params := e.params, contract := e.contract, ctx := {}, ranges := e.ranges }
  declared n := (secondCaseDeclared src n).map fun d =>
    { params := d.params, contract := d.contract, resultTy := d.resultTy,
      ctx := { params := d.ctx.params, results := d.ctx.results } }
  litTy := firstCaseLitTy
  exprTy := secondCaseExprTy src
  refOf := firstCaseRefOf
  stateOf := fun _ => none
  headerInvariants f q := (writtenInvariants src f q).filterMap id
  localInvariant := localRead src
  separation _ _ := none
  rowReading := siteRowReading src

/-- The symbolic code of one function of a source: the part `srcCode` gives
it. Every rule of a point of a function reads that function's points only. -/
def siteSym (prm : RowParams) (src : Source) (f : SourceFn) : SrcCode (siteStateSetting src) :=
  let c := settledFn prm (siteStateParams src) src (stepBound f) f
  { table := c.table, nexts := c.nexts, order := topo c.table, arrivals := c.arrivals, joins := c.joins,
    predecessors := c.preds, opened := c.opened, starts := c.starts, objects := c.objects,
    entryReads := c.entryReads, exits := c.exits, unsettled := if c.settled then [] else [f.name] }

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

/-- The exact products a state has, each as its operands and its result. Where
the step a product comes from is the member's, its domain is an obligation of the
member, and is asked again here, so that no fact rests on it unproved. -/
def heldProducts (src : Source) (st : State (siteStateSetting src)) : List (String × String × String) :=
  st.nodes.filterMap fun n =>
    match n.kind with
    | .val (.row r [x, y]) =>
      if (rowKeyParts r).1 == "*" &&
          (judgeRowAct (siteStateParams src) ObligationProblem.derives st r [x, y]).isEmpty then
        some (x, y, n.name)
      else none
    | _ => none

/-- What part L10 reads at a local invariant's certificate of a source, `made`
being the products the state has. No
invariant a type declares and no range fact is among it, so a step that names
one fails here, and the invariant it stands under is no fact. -/
def stepSetting (src : Source) (made : List (String × String × String)) :
    CertSetting (siteStateSetting src).toRelSetting (stateDerivation (siteStateSetting src) ObligationProblem.derives) where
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
def siteDerives (src : Source) (st : State (siteStateSetting src)) (o : Obligation) : Bool :=
  match o with
  | .holds _ _ _ (some _) =>
    let made := heldProducts src st
    let named := made.foldl (init := st) fun st (_, _, v) => boundTo st (heldName v) v
    (certified (stepSetting src made) fun _ => stepScope src st).derives named o
  | o => ObligationProblem.derives st o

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
def refusedHeaders (m : SoloMember) (src : Source) (f : SourceFn) (c : SrcCode (siteStateSetting src)) : List SPt :=
  c.table.filterMap fun (p, i) =>
    match i with
    | .header _ _ h =>
      if m.holds f.name p && h.invariants.length < (writtenInvariants src f p.pos).length then some p else none
    | _ => none

/-- What keeps a member's obligations from being proved, each by what it is
and where, on the code `c` the member is entered in (`code`): a point with no
state or no way on, a call or a step that is not formed, an obligation of an
operation, a subscript, a run of elements or a call that the one derivation
does not derive, or an invariant in the header of a loop inside it. A local
invariant is no obligation of the member: it is one of the source in order, and
where the member does not derive it, it is no fact. A separation certificate
inside it is judged apart (`SourceSite.members`). Nothing here says that every
obligation was read and derived. -/
def unproved (m : SoloMember) (prm : RowParams) (src : Source) (f : SourceFn)
    (c : SrcCode (siteStateSetting src)) : List String :=
  let sp := siteStateParams src
  let derives := siteDerives src
  let states := statesOf c derives
  let mine := m.holds f.name
  let at_ := fun (what : String) (p : SPt) => s!"{what} at {p.pos}, phase {p.phase}"
  let judged := rowRejections sp c derives ++ subscriptRejections c derives ++ rangeRejections c derives
  (m.refusedHeaders src f c).map (at_ "an invariant of a header") ++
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

/-- The code with some header invariants left out, each named by its header and
its number among those of `c`. -/
def SrcCode.without {σ : StateSetting} (c : SrcCode σ) (dropped : List (SPt × Nat)) : SrcCode σ :=
  if dropped.isEmpty then c
  else { c with table := c.table.map fun (p, i) => (p, match i with
    | .header e acts h => .header e acts { h with
        invariants := (h.invariants.zipIdx.filter fun x => !dropped.contains (p, x.2)).map (·.1) }
    | _ => i) }

/-- Of the headers inside a member, each invariant that its entering state or
one of its next-header inputs does not derive in the states `c.without dropped`
has, those dropped already among them [STATE-5, REL-6]. No other invariant of
the header is a fact of either state. -/
def underived (src : Source) (fn : String) (m : SoloMember) (c : SrcCode (siteStateSetting src))
    (dropped : List (SPt × Nat)) : List (SPt × Nat) :=
  let states := statesOf (c.without dropped) (siteDerives src)
  let after := fun (q : SPt) (acts : List (Act (siteStateSetting src))) =>
    (states.lookup q).map fun (st : State (siteStateSetting src)) => st.applyAll acts
  c.table.flatMap fun (p, i) =>
    match i with
    | .header e acts h =>
      if !m.holds fn p then []
      else
        let nexts := ((c.nexts.lookup p).getD []).map fun (q, acts) => after q acts
        h.invariants.zipIdx.filterMap fun (inv, k) =>
          let one := { h with invariants := [inv] }
          let holds := !dropped.contains (p, k) &&
            (after e acts).any (fun st => one.batch.all (siteDerives src (baseBatchState st h))) &&
            nexts.all fun st => st.any fun st => one.batch.all (siteDerives src (nextBatchState st h))
          if holds then none else some (p, k)
    | _ => []

/-- The code of a member with only those invariants of the loops inside it that
the member derives by itself: all of them to begin with, and each round without
those the round before did not derive, until all that are left are derived with
those left [PAR-1]. That is the most there are, since leaving a fact out derives
nothing more. A round that goes on leaves one out, so `fuel` above their number
is enough. -/
def undrawn (src : Source) (fn : String) (m : SoloMember) (c : SrcCode (siteStateSetting src)) :
    Nat → List (SPt × Nat) → SrcCode (siteStateSetting src)
  | 0, dropped => c.without dropped
  | fuel + 1, dropped =>
    let next := underived src fn m c dropped
    if next.length == dropped.length then c.without dropped else undrawn src fn m c fuel next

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
  | n => undrawn src fn m c (n + 1) []

/-- The code a member is judged on: the function's own, entered through each
enclosing member in turn, the outermost first, and then through the member. -/
def soloCode (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember) :
    SrcCode (siteStateSetting src) :=
  ms.foldl (enterAlone src f.name) (siteSym prm src f)

end Kernel
