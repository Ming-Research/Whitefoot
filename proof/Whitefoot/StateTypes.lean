module

public import Whitefoot.StateSourceEdges

/-!
# The types a reading gives are those the source writes

Part L8 takes the type of an expression, of a function's result and of an
object's state from a reader (`SourceStateParams`). Here each is tied to the
source. A signature's types are those its type nodes name, by one map of the
type nodes. A binding has the type its form gives it, one for the function. An
expression has the type its form, its callee's declaration and its bindings
fix [TYPE-5, CALL-6], and where its form fixes none (an operation row's
result, a construction, an object's creation) one that holds each value the
rows give it. `TypesRead` says so, and that the source is well typed by these
types, where the acts of an edge pass a value on: at a return, an argument,
an assignment, an exchange and a counted loop's endpoints.

A type the source fixes and the reading does not give is refused, and not
passed over: a place whose steps the setting does not know, for one, or a
binding with no type (`AllGiven`). Where nothing is asked of an expression, its
form says so (`fixedType`).

A name `σ.named` does not give, of a struct or a host type for one, is tied
by its uses alone: the same type node has one type at each.
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting}

/-- Each equation whose left side the source fixes holds. -/
def Fixes {α : Type} (l : List (Option α × Option α)) : Prop := ∀ x ∈ l, ∀ t, x.1 = some t → x.2 = some t

/-- Each equation holds, and both of its sides give the type. -/
def AllGiven {α : Type} (l : List (Option α × Option α)) : Prop := ∀ x ∈ l, ∃ t, x.1 = some t ∧ x.2 = some t

/-! ## A signature -/

/-- The first type a node's children write: a parameter's, or a result's
within its `rtype`. -/
def typeNodeAmong (kids : List Tree) : Option Tree :=
  (kids.find? fun k => k.prod == "type" || k.prod == "rtype").map fun k =>
    if k.prod == "rtype" then (k.kids.find? (·.prod == "type")).getD k else k

/-- A function's parameters, each with its type node and the children that
write its mode. -/
def writtenParams (decl : Tree) : List (String × Tree × List Tree) :=
  match decl.kids.find? (·.prod == "param_list") with
  | some pl => (pl.kids.filter (·.prod == "param")).filterMap fun p => do
      let x ← firstLeaf? p.kids
      return (x.text, ← typeNodeAmong p.kids, p.kids)
  | none => []

/-- A function's results, each with its type node. -/
def writtenResults (decl : Tree) : List (String × Tree) :=
  (decl.kids.filter (·.prod == "result_binding")).filterMap fun r => do
    let x ← firstLeaf? r.kids
    return (x.text, ← typeNodeAmong r.kids)

/-- The type of a field of a value of a type. -/
def fieldTyOf (t : Option σ.Ty) (field : String) : Option σ.Ty := t.bind fun t => pathTy σ t [.field field]

/-- What the type `ty` of a parameter written with the children `kids` has as
the type its type node names: a value's own, a reference's referent, and
the element of a run's [REF-1, REF-4]. -/
def writtenPart (kids : List Tree) (ty : Option σ.Ty) : Option σ.Ty :=
  if hasLeaf kids "&" then
    if hasLeaf kids "[" then (ty.bind σ.referent).bind σ.element else ty.bind σ.referent
  else ty

/-- What a type node of one word fixes of its type: a name the setting reads,
`Bool` and `unit`. -/
def namedEquations (sp : SourceStateParams σ) (typeAt : Tree → Option σ.Ty) (n : Tree) :
    List (Option σ.Ty × Option σ.Ty) :=
  match n.tokens.map (·.text) with
  | [x] => [(σ.named x, typeAt n), (if x == "Bool" then some σ.truth else none, typeAt n),
      (if x == "unit" then sp.litTy .unit else none, typeAt n)]
  | _ => []

/-- What a function's declaration fixes of the types it is entered with and
called for, where `typeAt` gives each type node's type. A function of several
results returns one value whose fields they are. -/
def signatureEquations (sp : SourceStateParams σ) (typeAt : Tree → Option σ.Ty) (decl : Tree) :
    List (Option σ.Ty × Option σ.Ty) :=
  let f := readFn decl
  let declared := (sp.declared f.name).map (·.resultTy)
  ((writtenParams decl).map (·.2.1) ++ (writtenResults decl).map (·.2)).flatMap (namedEquations sp typeAt) ++
    ((writtenParams decl).map fun (x, n, kids) =>
      (typeAt n, writtenPart kids ((sp.entry f).bind fun sig => (sig.params.lookup x).map (·.1)))) ++
    (if declared.isNone then []
    else
      match writtenResults decl with
      | [(_, n)] => [(typeAt n, declared)]
      | rs => rs.map fun (r, n) => (typeAt n, fieldTyOf declared r))

/-! ## A function's bindings and expressions -/

/-- The statements of a function by their positions. -/
def statementsOf (f : SourceFn) : List (SPos × Tree) :=
  (fnPositions f).filterMap fun pos => (stmtAt f.body pos).map (pos, ·)

/-- The atom, as an expression of its own. -/
def atomExpr (a : Tree) : Tree := .node "expr" [a]

/-- The read of the place, as an expression of its own. -/
def placeExpr (p : Tree) : Tree := .node "expr" [.node "atom" [p]]

/-- The run of elements an expression borrows, if it borrows one. -/
def borrowedRun (e : Tree) : Option RunBorrow :=
  match e.kids with
  | [.node "atom" [.node "borrow_expr" [_, p]]] => runBorrow? p
  | _ => none

/-- The run a place's first range step forms, one a later subscript, a length
or a second run goes on from, as a place of its own (`placeActs`,
`measureActs`). -/
def runWithin? (p : Tree) : Option Tree :=
  ((List.range p.kids.length).find? fun k => (p.kids[k]?).any fun s => hasNode s.kids "range_tail").map fun k =>
    Tree.node p.prod (p.kids.take (k + 1))

/-- The runs a place goes on from or ends in, as places of their own: its part up
to each range step. A length can be of a run taken of another (`measureActs`). -/
def runsWithin (p : Tree) : List Tree :=
  ((List.range p.kids.length).filter fun k => (p.kids[k]?).any fun s => hasNode s.kids "range_tail").map fun k =>
    Tree.node p.prod (p.kids.take (k + 1))

/-- The expressions the acts of a statement may ask the type of: those it
executes, each atom, call and place of them as one, each run a place goes on
from as a borrow of its own, and the place a run is taken of. -/
def typedTrees (s : Tree) : List Tree :=
  let ns := ownNodes true ((s.tokens.length + 1) * 128) s
  let atoms := (ns.filter fun n => n.prod == "atom" || n.prod == "call").map atomExpr
  let places := ns.filter (·.prod == "place")
  let formed := (places.flatMap runsWithin).map borrowOf
  ns.filter (·.prod == "expr") ++ atoms ++ places.map placeExpr ++ formed ++
    (atoms ++ formed).filterMap fun a => (borrowedRun a).map fun run => placeExpr run.base

/-- A statement up to its guard, if it has one. -/
def beforeGuard (s0 : Tree) : Tree := .node s0.stmt.prod (s0.stmt.kids.takeWhile fun k => !k.isLeafOf "when")

/-- The expressions a function types, each at the position it is read at: the
guard of an atomic statement is read inside its block, where the statement's
binding is in scope [SHARE-3], and not at the statement. -/
def typedExprs (f : SourceFn) : List (SPos × Tree) :=
  (statementsOf f).flatMap fun (pos, s) =>
    (typedTrees (beforeGuard s)).map (pos, ·) ++ (atomicGuard? s).toList.flatMap fun g => (typedTrees g).map (pos ++ [0, 0], ·)

/-- The type of an operand at a position. -/
def operandTy (sp : SourceStateParams σ) (f : SourceFn) (pos : SPos) (a : Tree) : Option σ.Ty :=
  sp.exprTy f pos (atomExpr a)

/-- Whether a place step is a subscript that selects no one part: a range, or
one whose first word is no atom. -/
def selectsMany (s : Tree) : Bool :=
  match s.kids with
  | .leaf o :: a :: more => o.text == "[" && (a.prod != "atom" || hasNode more "range_tail")
  | _ => false

/-- The binding a place starts from, whether its first step selects that
binding's referent, and its path below. It is none by the place's form alone,
where `placeActs` gives the place no acts, so that a point that evaluates it
has no edge, which acceptance refuses (`incompleteFlow`): its base is no
binding in scope, or a step below selects no one part, is a referent step
below another step, or is of no known form. A place with a range step is none
here too, and `afterRunTy` reads it. -/
def placeParts (f : SourceFn) (pos : SPos) (p : Tree) : Option (String × Bool × SPath) :=
  match p.kids with
  | .node "pbase" [.leaf x] :: steps => do
    let b ← List.lookup x.text (scopeAt f pos)
    let held := (steps.take 1).any isReferentStep
    let below := if held then steps.drop 1 else steps
    if below.any selectsMany then none else return (b, held, ← wildPath below)
  | _ => none

/-- Whether a type is of paged storage: its Subscript cell holds `page`
[TYPE-12]. -/
def pagedAt (σ : StateSetting) (t : σ.Ty) : Bool :=
  match σ.rangeCells with
  | some tc => decide (0 < tc.pageSize t)
  | none => false

/-- Whether a step from a base of the type is the page selector `.pages`,
which is no field. A field of that name of any other type is one [TYPE-10]. -/
def selectsPage (σ : StateSetting) (t : σ.Ty) : SStep → Bool
  | .field f => f == "pages" && pagedAt σ t
  | _ => false

/-- The map gives as the type of a page of a type one of a run of the same
elements [REF-4]. -/
def PageTypes (pageTy : σ.Ty → Option σ.Ty) : Prop :=
  ∀ t u, pageTy t = some u → ∃ e, σ.element t = some e ∧ σ.element u = some e

/-- The map that types no page, of a source that selects none. -/
theorem PageTypes.none : PageTypes (σ := σ) fun _ => Option.none := fun _ _ h => absurd h (by simp)

/-- The type of an entry a byte key selects of a map of the type, which the
setting's paths do not go to (`σ.element`), or none for any other type [OP-4]. -/
def entryTy (σ : StateSetting) (t : σ.Ty) : Option σ.Ty :=
  σ.rangeCells.bind fun tc => if tc.keyed t then tc.elem t else none

/-- The type one step reaches from a type: the setting's, or a map's entry where
the step is a subscript. -/
def reachTy (σ : StateSetting) (t : σ.Ty) (s : SStep) : Option σ.Ty :=
  (pathTy σ t [s]).or (match s with
    | .index _ => entryTy σ t
    | .field "all" => σ.rangeCells.bind fun tc => if tc.segmented t then tc.elem t else none
    | _ => none)

theorem reachTy_of_path {t u : σ.Ty} {s : SStep} (h : pathTy σ t [s] = some u) : reachTy σ t s = some u := by
  unfold reachTy
  rw [h]
  rfl

/-- The type a path reaches from a type (`reachTy`), where a page selector is
read apart from a field [TYPE-10]: `.pages.len` is the page count, a measure
that no field declares and that need not be stored [MSR-1], and `.pages[i]` is
a page, whose type `pageTy` gives. The selector has no other use. -/
def reachedPath (pageTy : σ.Ty → Option σ.Ty) : σ.Ty → SPath → Option σ.Ty
  | t, [] => some t
  | t, s :: rest =>
    if selectsPage σ t s then
      match rest with
      | [.field f] =>
        if f == "len" && σ.hasMeasure t MeasureCell.pageCount.name then some (σ.int 64 false) else none
      | .index _ :: rest => (pageTy t).bind fun u => reachedPath pageTy u rest
      | _ => none
    else (reachTy σ t s).bind fun u => reachedPath pageTy u rest

/-- A path from a type meets no page selector and no entry of a map. -/
def MeetsNoPage (σ : StateSetting) : σ.Ty → SPath → Prop
  | _, [] => True
  | t, s :: rest => selectsPage σ t s = false ∧ reachTy σ t s = pathTy σ t [s] ∧
      ∀ u, pathTy σ t [s] = some u → MeetsNoPage σ u rest

theorem pathTy_cons (t : σ.Ty) (s : SStep) (rest : SPath) :
    pathTy σ t (s :: rest) = (pathTy σ t [s]).bind fun u => pathTy σ u rest := by
  cases s with
  | field f => simp only [pathTy]; cases σ.field t f <;> rfl
  | payload v f => simp only [pathTy]; cases σ.payloadField t v f <;> rfl
  | index i => simp only [pathTy]; cases σ.element t <;> rfl

/-- Where no page or entry is selected, a path reaches the type `pathTy` gives. -/
theorem reachedPath_plain (pageTy : σ.Ty → Option σ.Ty) :
    ∀ (path : SPath) (t : σ.Ty), MeetsNoPage σ t path → reachedPath pageTy t path = pathTy σ t path
  | [], _, _ => rfl
  | s :: rest, t, ⟨plain, step, below⟩ => by
    rw [pathTy_cons, reachedPath.eq_def]
    dsimp only
    rw [ite_eq_right (by rw [plain]; decide), step]
    cases hu : pathTy σ t [s] with
    | none => rfl
    | some u => exact reachedPath_plain pageTy rest u (below u hu)

/-- The type a place's steps are taken from: its base's, or its referent's. -/
def startTy (base : Option σ.Ty) (held : Bool) : Option σ.Ty := if held then base.bind σ.referent else base

/-- The type a path reaches from a binding's type, or from its referent's. -/
def reachedTy (pageTy : σ.Ty → Option σ.Ty) (base : Option σ.Ty) (held : Bool) (path : SPath) : Option σ.Ty :=
  (startTy base held).bind fun t => reachedPath pageTy t path

/-- The type of a place with a range step: what the steps after its first one
reach from the run that step forms, the referent of the run's borrow [OP-4,
REF-4], and the run itself where the place ends there, as the base of a second
run does. `typedTrees` lists the borrow, and `TypesRead.runs` ties its
elements to those of the place the run is taken of. It is none by the place's
form where the run's base is no place `placeParts` reads, or a later step is a
second range or of no known form: `placeActs` gives such a place no acts, and
a borrow that ends in a second range is a run, typed as one. -/
def afterRunTy (sp : SourceStateParams σ) (pageTy : σ.Ty → Option σ.Ty) (f : SourceFn) (pos : SPos) (p : Tree) :
    Option (Option σ.Ty) := do
  let formed ← runWithin? p
  let run ← runBorrow? formed
  let _ ← placeParts f pos run.base
  let rest := p.kids.drop formed.kids.length
  if rest.any selectsMany then none
  else
    let path ← wildPath rest
    return reachedTy pageTy (sp.exprTy f pos (borrowOf formed)) true path

/-- The type of a place at a position, `rootTy` giving each binding's, where
its form fixes one: what its path reaches from its base, or from the run it
goes on from, which is none where the setting does not know a step. -/
def selectedTy (sp : SourceStateParams σ) (rootTy : String → Option σ.Ty) (pageTy : σ.Ty → Option σ.Ty) (f : SourceFn)
    (pos : SPos) (p : Tree) : Option (Option σ.Ty) :=
  match placeParts f pos p with
  | some (b, held, path) => some (reachedTy pageTy (rootTy b) held path)
  | none => afterRunTy sp pageTy f pos p

/-- The type of a place that is no measure, where its form fixes one. A place
that ends in a subscript by a key set has the type its borrow refers to, as a
run has (`afterRunTy`); `TypesRead.entries` ties it to the map's entries. -/
def sourcePlaceTy (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rootTy : String → Option σ.Ty)
    (pageTy : σ.Ty → Option σ.Ty) (f : SourceFn) (pos : SPos) (p : Tree) : Option (Option σ.Ty) :=
  match entriesBorrow? (prm.key src) p with
  | some _ => some ((sp.exprTy f pos (borrowOf p)).bind σ.referent)
  | none => selectedTy sp rootTy pageTy f pos p

theorem sourcePlaceTy_plain {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rootTy : String → Option σ.Ty}
    {pageTy : σ.Ty → Option σ.Ty} {f : SourceFn} {pos : SPos} {p : Tree} (h : entriesBorrow? (prm.key src) p = none) :
    sourcePlaceTy prm sp src rootTy pageTy f pos p = selectedTy sp rootTy pageTy f pos p := by
  unfold sourcePlaceTy
  rw [h]

theorem sourcePlaceTy_entries {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rootTy : String → Option σ.Ty}
    {pageTy : σ.Ty → Option σ.Ty} {f : SourceFn} {pos : SPos} {p : Tree} {r : Tree × Tree}
    (h : entriesBorrow? (prm.key src) p = some r) :
    sourcePlaceTy prm sp src rootTy pageTy f pos p = some ((sp.exprTy f pos (borrowOf p)).bind σ.referent) := by
  unfold sourcePlaceTy
  rw [h]

/-- Where no subscript is by a key, no borrow selects entries. -/
theorem entriesBorrow?_unkeyed {key : Tree → Option KeyOffset} (none_ : ∀ s, key s = none) (p : Tree) :
    entriesBorrow? key p = none := by
  unfold entriesBorrow?
  cases placedLast? p with
  | none => rfl
  | some r =>
    show (if key r.2.1 = some .set then some (r.1, r.2.2) else none) = none
    rw [none_]
    rfl

/-- The last step of a place whose borrow selects entries. -/
theorem entriesBorrow?_last {key : Tree → Option KeyOffset} {p : Tree} {r : Tree × Tree} (h : entriesBorrow? key p = some r) :
    ∃ s o a c, p.kids.getLast? = some s ∧ s.kids = [.leaf o, .node "atom" a, .leaf c] ∧ key s = some .set := by
  unfold entriesBorrow? placedLast? at h
  cases last : p.kids.getLast? with
  | none =>
    rw [last] at h
    cases h
  | some s =>
    rw [last] at h
    dsimp only at h
    split at h
    · next o ks c kids =>
      refine ⟨s, o, _, c, rfl, kids, ?_⟩
      rw [Option.bind_some] at h
      dsimp only at h
      split at h
      · assumption
      · cases h
    · cases h

/-- The place an expression borrows, where it borrows no run. -/
def borrowedOutright (e : Tree) : Option Tree :=
  match e.kids with
  | [.node "atom" [.node "borrow_expr" [_, p]]] => if (runBorrow? p).isSome then none else some p
  | _ => none

/-- The operands an expression takes the values of: an operation row's or a truth
row's, a construction's fields, and the endpoints of the run it borrows. -/
def valueOperands (prm : RowParams) (src : Source) (e : Tree) : List Tree :=
  match e.kids with
  | [a, .node "infix_tail" [_, b]] => [a, b]
  | [.node "truth_apply" (_ :: rest)] => rest.filter (·.prod == "atom")
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .operation _ | .construction _ _ => (callArgs ck).map (·.2)
    | _ => []
  | _ => ((borrowedRun e).map fun run => [run.lo, run.hi]).getD []

/-- The function a call in the function `caller` names, as a call reads it: of
the source, one a declaration names, or the instance of a library or host
function. -/
def calledDecl (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (call : Tree) :
    Option (DeclaredFn σ) :=
  match resolveCall prm src call with
  | .function g | .operation g => sp.declared g
  | .external _ => (instanceAt prm caller call).bind fun t => sp.declared t.name
  | _ => none

/-- The type the source fixes of an expression at a position, `rootTy` giving
each binding's and `pageTy` a page's: a comparison, domain query or truth row gives `Bool`.
A checked infix must have a type. Its row determines the result.
Other infix arithmetic gives the left operand's type [OP-17]; a call's its callee's declared result
[CALL-6]; an exchange's `unit`; a literal's its spelling's; a measure's `u64`
[OP-15]; and any other place's what it reaches (`sourcePlaceTy`), a page count
that the rows give no reading of, an element of a run and an entry of a map
among them.

The outer option is none where the form fixes no type, and the inner one
where it fixes one that the reading does not give, which `TypesRead` refuses.
The forms that fix none are a run of elements, another borrow, a
construction, an object's creation and the call of a row no declaration
names, of which `TypesRead.runs`, `.borrows`, `.constructions`, `.objects` and
`.rows` speak; and those the symbolic code gives no acts, so that acceptance
refuses the point: a call of a function with no declaration or of nothing
known, a word that is no literal, and a place `selectedTy` does not read. -/
def fixedType (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rootTy : String → Option σ.Ty)
    (pageTy : σ.Ty → Option σ.Ty) (f : SourceFn) (pos : SPos) (e : Tree) : Option (Option σ.Ty) :=
  match e.kids with
  | [a, .node "infix_tail" (op :: _)] =>
    if op.prod == "compare_op" then some (some σ.truth)
    else match OpFamily.ofSpelling? (String.join (op.tokens.map (·.text))) with
      | some (.op o) =>
        if o.isQuery then some (some σ.truth)
        else if o.isChecked then some (sp.exprTy f pos e) else some (operandTy sp f pos a)
      | _ => some (operandTy sp f pos a)
  | [.node "truth_apply" _] => some (some σ.truth)
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .exchange => some (sp.litTy .unit)
    | _ => (calledDecl prm sp src f.name (.node "call" ck)).map fun d => some d.resultTy
  | [.node "atom" [.leaf t]] =>
    match literalValue t with
    | .ok v => some (sp.litTy v)
    | .error _ => none
  | [.node "atom" [.leaf _, p]] => sourcePlaceTy prm sp src rootTy pageTy f pos p
  | [.node "atom" [p]] =>
    if (measured? prm src p).isSome then some (some (σ.int 64 false)) else sourcePlaceTy prm sp src rootTy pageTy f pos p
  | _ => none

/-- The bindings a statement introduces, each with the type its form gives
it: a `let`'s its initializer's, the success's payload's or each delivered
value's [TYPE-5, ERR-3, GIVE-1]; a list's or a destructuring's the field's; a
counted loop's binder and captures their endpoint's; an atomic statement's a
reference to its handle's state [SHARE-2]; and an arm's binder the payload's,
or a reference to it where the match selects through one [OWN-13]. A type
that is none here is one the reading does not give, which `TypesRead`
refuses. The statements left out bind nothing here: a `let` whose initializer
is a conditional or a `match` has its type from each delivery, and a result
list whose callee gives no names for its results has no edge (`listResults`). -/
def introduced (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pos : SPos) (s0 : Tree) :
    List (String × Option σ.Ty) :=
  let s := s0.stmt
  let expr := fun (n : Tree) => n.kids.find? (·.prod == "expr")
  let names := bindsAfter s0
  let lets : List (String × Option σ.Ty) :=
    if s.prod != "let_stmt" then []
    else
      match propagated? s, (s.kids.find? (·.prod == "ordinary_let_rhs")).bind expr with
      | some e, _ => names.map fun x =>
          (binderName x pos, (sp.exprTy f pos e).bind fun t => pathTy σ t [.payload "Ok" "value"])
      | none, some e => names.map fun x => (binderName x pos, sp.exprTy f pos e)
      | none, none =>
        match s.kids.find? (·.prod == "call"), s.kids.find? (·.prod == "place") with
        | some call, _ =>
          match listResults prm sp src f.name (atomExpr call) with
          | some rs => (rs.zip names).map fun (r, x) =>
              (binderName x pos, fieldTyOf (sp.exprTy f pos (atomExpr call)) r)
          | none => []
        | none, some p =>
          (((s.kids.filter (·.prod == "fieldbind_list")).flatMap Tree.kids).filterMap fun fb =>
            match fb.kids with
            | [.leaf fld, _, .leaf b] => some (binderName b.text pos, fieldTyOf (sp.exprTy f pos (placeExpr p)) fld.text)
            | _ => none)
        | none, none => []
  let gives : List (String × Option σ.Ty) :=
    if s.prod != "give_stmt" then []
    else
      match enclosingInit f.body pos, expr s with
      | some (q, x), some e => [(binderName x q, sp.exprTy f pos e)]
      | _, _ => []
  let counted : List (String × Option σ.Ty) :=
    if s.prod != "for_stmt" then []
    else
      match (s.kids.find? (·.prod == "for_binding")).map fun (b : Tree) => b.kids.filter (·.prod == "atom") with
      | some [lo, hi] => (bindsIn s0 0).map (fun x => (binderName x (pos ++ [0]), operandTy sp f pos lo)) ++
          [(hiddenName "lower" pos, operandTy sp f pos lo), (hiddenName "upper" pos, operandTy sp f pos hi)]
      | _ => []
  let states : List (String × Option σ.Ty) :=
    if s.prod != "atomic_stmt" then []
    else (atomicTargets s0).map fun (x, p) =>
      (binderName x (pos ++ [0]), ((sp.exprTy f pos (placeExpr p)).bind sp.stateOf).bind sp.refOf)
  let payloads : List (String × Option σ.Ty) :=
    match expr ((valueForm? s).getD s) with
    | none => []
    | some e => (armsOf s0).zipIdx.flatMap fun (arm, k) => (armBinders arm).map fun (fld, b) =>
        let ty := (sp.exprTy f pos (dispatchedExpr e)).bind fun t =>
          pathTy σ t [.payload (((firstLeaf? arm.kids).map (·.text)).getD "") fld]
        (binderName b (pos ++ [k]), if (scrutineeThrough? e).isSome then ty.bind sp.refOf else ty)
  lets ++ gives ++ counted ++ states ++ payloads

/-- What the source fixes of the types of a function's bindings and
expressions: a parameter's its entry's, any other binding's its form's, and
each expression's whose form fixes one (`fixedType`). `pageTy` gives a page's
type (`PageTypes`). -/
def typeEquations (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (rootTy : String → Option σ.Ty) (pageTy : σ.Ty → Option σ.Ty) : List (Option σ.Ty × Option σ.Ty) :=
  (((sp.entry f).map (·.params)).getD []).map (fun (x, ty, _) => (some ty, rootTy x)) ++
    ((statementsOf f).flatMap fun (pos, s) => (introduced prm sp src f pos s).map fun (b, ty) => (ty, rootTy b)) ++
    (typedExprs f).filterMap fun (pos, e) => (fixedType prm sp src rootTy pageTy f pos e).map fun ty => (ty, sp.exprTy f pos e)

/-- The condition a statement tests, with the position its names are in scope
at: a conditional's or a conditional initializer's, and the guard of an atomic
statement, whose binding it may read [SHARE-2]. -/
def conditionOf (pos : SPos) (s : Tree) : Option (SPos × Tree) :=
  if testKind? s = some "if_stmt" then (((valueForm? s).getD s).kids.find? (·.prod == "expr")).map (pos, ·)
  else (atomicGuard? s).map (pos ++ [0, 0], ·)

/-- The type of the place an exchange argument names [OP-11]. A borrow
writes the place itself. A reference binding supplies its referent type
without inventing a dereference expression for the reader to type. -/
def exchangedTy (sp : SourceStateParams σ) (f : SourceFn) (pos : SPos) (a : Tree) : Option σ.Ty :=
  match borrowedOutright (atomExpr a) with
  | some p => sp.exprTy f pos (placeExpr p)
  | none => (operandTy sp f pos a).bind σ.referent

/-- Where a value is passed on, the type of where it goes, and its own: a
returned value's the declared result, or the field of its result [REL-6];
an argument's the parameter's, by its name, or by its place where the callee is a
library or host function [CALL-6]; each exchanged place's the other's [OP-11]; an assigned value's its target's
[TYPE-5]; a counted loop's endpoints' that of the 1 its update adds
[GRAM-13]; and a condition's `Bool` (`conditionOf`). A type of where it goes that is none asks nothing: of an undeclared
function's result, which acceptance refuses at the function's end
(`exitRejections`); of an argument for no parameter, or a loop with no type
for its 1, which has no edge; and of an assigned place with none, whose
statement has none either (`selectedTy`). -/
def passedEquations (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :
    List (Option σ.Ty × Option σ.Ty) :=
  let result := (sp.declared f.name).map (·.resultTy)
  ((statementsOf f).flatMap fun (pos, s0) =>
    let s := s0.stmt
    if s.prod == "return_stmt" then
      match s.kids.filter (·.prod == "expr") with
      | [e] => [(result, sp.exprTy f pos e)]
      | es => (es.zip f.results).map fun (e, r) => (fieldTyOf result r, sp.exprTy f pos e)
    else if s.prod == "set_stmt" then
      match s.kids.find? (·.prod == "place"), s.kids.find? (·.prod == "expr") with
      | some p, some e => [(sp.exprTy f pos (placeExpr p), sp.exprTy f pos e)]
      | _, _ => []
    else if s.prod == "for_stmt" then
      match s.kids.find? (·.prod == "for_binding") with
      | some b => (b.kids.filter (·.prod == "atom")).map fun a => (sp.litTy (.int 64 false 1), operandTy sp f pos a)
      | none => []
    else []) ++
  ((statementsOf f).flatMap fun (pos, s) =>
    (conditionOf pos s.stmt).toList.map fun (at_, c) => (some σ.truth, sp.exprTy f at_ c)) ++
  (typedExprs f).flatMap fun (pos, e) =>
    match e.kids with
    | [.node "call" ck] =>
      match resolveCall prm src (.node "call" ck) with
      | .exchange =>
        match callArgs ck with
        | [(_, a), (_, b)] =>
          let x := exchangedTy sp f pos a
          let y := exchangedTy sp f pos b
          [(x, y), (y, x)]
        | _ => []
      | _ =>
        match calledDecl prm sp src f.name (.node "call" ck) with
        | some d => ((callArgs ck).zip d.params).map fun ((n, a), p) =>
            let x := match resolveCall prm src (.node "call" ck) with
              | .external _ => p
              | _ => n.getD p
            (d.ctx.params.lookup x, operandTy sp f pos a)
        | none => []
    | _ => []

/-! ## Values the rows give -/

/-- The values are of the types, one of each. -/
def TypedAs (σ : StateSetting) (ts : List σ.Ty) (ws : List Owned) : Prop :=
  ws.length = ts.length ∧ ∀ p ∈ ws.zip ts, σ.typed p.1 p.2 = true

/-- The operation row an expression applies, by the name its act gives it,
with its operands: an infix or a truth row by its spelling, or a call's, one
a declaration names among them. -/
def rowApplied (prm : RowParams) (src : Source) (e : Tree) : Option (String × List Tree) :=
  let spelled := fun (n : Tree) => String.join (n.tokens.map (·.text))
  match e.kids with
  | [a, .node "infix_tail" [op, b]] => some (rowKeyOf (spelled op) [], [a, b])
  | [.node "truth_apply" (row :: rest)] => some (rowKeyOf (spelled row) [], rest.filter (·.prod == "atom"))
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .operation row => some (rowKeyOf row (callTargs ck), (callArgs ck).map (·.2))
    | _ => none
  | _ => none

/-- The construction an expression writes: its tag, and the atom of each
declared field, in their order [GRAM-8]. -/
def constructionOf (prm : RowParams) (src : Source) (e : Tree) : Option (Nat × List Tree) :=
  match e.kids with
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .construction tag fields =>
      (fields.mapM fun x => ((callArgs ck).find? (·.1 == some x)).map (·.2)).map (tag, ·)
    | _ => none
  | _ => none

/-- What the type of the handle an object operation gives says of the
object's state: a shared object's state has the type of the value it is made
with, and a further handle's object the state of the handle it is taken from
[SHARE-1]. -/
def HandleState (sp : SourceStateParams σ) (op : ObjectOp) (handle : σ.Ty) (arg : Option σ.Ty) : Prop :=
  match op with
  | .create .shared _ => sp.stateOf handle = arg
  | .create .. => True
  | .share => ∃ r t, arg = some r ∧ σ.referent r = some t ∧ sp.stateOf handle = sp.stateOf t

/-- What the types at a borrow `&m[set]` of the type `ty` that selects entries
say: each place has the type the reference to it refers to, the map is one, the
set is a `KeySet`, and the selected entries are the map's [OP-4, PRE-1]. -/
def EntriesTyped (sp : SourceStateParams σ) (f : SourceFn) (pos : SPos) (m set : Tree) (ty : σ.Ty) : Prop :=
  ∃ (tc : TypeCells σ.Ty) (rm rs map keys view el : σ.Ty), σ.rangeCells = some tc ∧
    sp.exprTy f pos (borrowOf m) = some rm ∧ σ.referent rm = some map ∧
    sp.exprTy f pos (borrowOf set) = some rs ∧ σ.referent rs = some keys ∧
    sp.exprTy f pos (placeExpr set) = some keys ∧ tc.keySet keys = true ∧
    tc.keyed map = true ∧ tc.elem map = some el ∧ σ.referent ty = some view ∧ tc.entryView view = some el

/-! ## The condition -/

/-- A descriptor borrow refers to a contiguous run. In particular,
a paged container with the same elements is no such referent. -/
def contiguousTarget (σ : StateSetting) (t : σ.Ty) : Bool :=
  σ.rangeCells.any fun tc => tc.run t && tc.rangeKind t == some .contiguous

/-- The synthetic storage projection of a segment is its element.
Page paths already carry a run type. The source borrow itself always
refers to a contiguous run for either kind of descriptor. -/
def BorrowTarget (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (pos : SPos) (p : Tree) (target : σ.Ty) : Prop :=
  match descriptorBorrow? (prm.storage src) p with
  | none => sp.exprTy f pos (placeExpr p) = some target
  | some d =>
    contiguousTarget σ target = true ∧ ∃ el, σ.element target = some el ∧
      sp.exprTy f pos (placeExpr p) = some (match d.selector with | .page _ => target | _ => el)

/-- The types a reading gives are the source's.

- `signatures`: one map gives each type node of a signature a type, by which a
  function is entered and called; a word's is the type it names.
- `expressions`: one map gives each binding of a function a type and one gives
  each page it selects a type, a run of the paged type's elements
  (`PageTypes`), and each expression whose form fixes a type has it by those
  maps (`typeEquations`). A type that is fixed and not given is refused.
- `borrows`: the type of a borrow that is given refers to the type of the
  place it borrows, and that place has one [REF-1].
- `entries`: a borrow that selects entries of a map by a key set has the types
  of its map, its set and its result (`EntriesTyped`).
- `passed`: the source is well typed by them where a value is passed on
  (`passedEquations`).
- `rows`, `constructions`, `lists`, `objects`: the value an operation row, a
  construction, a result list or an object's creation makes of operands of
  their types is one of the type its expression has.
- `runs`: a borrowed run refers to elements of what it is taken of [REF-4].
- `unit`, `one`, `next`: so are the values the acts make that the source does
  not write, `unit`, a counted loop's 1 and the sums of its update. -/
structure TypesRead (src : Source) (prm : RowParams) (sp : SourceStateParams σ) : Prop where
  signatures : ∃ typeAt : Tree → Option σ.Ty, ∀ d ∈ src.decls, d.prod = "fn_decl" →
    (∀ n ∈ (writtenParams d).map (·.2.1) ++ (writtenResults d).map (·.2), (typeAt n).isSome = true) ∧
      Fixes (signatureEquations sp typeAt d)
  expressions : ∀ f ∈ src.fns, ∃ (rootTy : String → Option σ.Ty) (pageTy : σ.Ty → Option σ.Ty),
    PageTypes pageTy ∧ AllGiven (typeEquations prm sp src f rootTy pageTy)
  borrows : ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, ∀ (p : Tree) (ty : σ.Ty),
    borrowedOutright x.2 = some p → sp.exprTy f x.1 x.2 = some ty →
    ∃ t, σ.referent ty = some t ∧ BorrowTarget prm sp src f x.1 p t
  entries : ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, ∀ (p m set : Tree) (ty : σ.Ty),
    borrowedOutright x.2 = some p → entriesBorrow? (prm.key src) p = some (m, set) → sp.exprTy f x.1 x.2 = some ty →
    EntriesTyped sp f x.1 m set ty
  passed : ∀ f ∈ src.fns, Fixes (passedEquations prm sp src f)
  rows : ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, ∀ (r : String) (args : List Tree) (ty : σ.Ty) (ts : List σ.Ty)
      (ws : List Owned) (w : Owned),
    rowApplied prm src x.2 = some (r, args) → sp.exprTy f x.1 x.2 = some ty →
    args.map (operandTy sp f x.1) = ts.map some → TypedAs σ ts ws → σ.apply r ws = some w → σ.typed w ty = true
  constructions : ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, ∀ (tag : Nat) (args : List Tree) (ty : σ.Ty) (ts : List σ.Ty)
      (ws : List Owned),
    constructionOf prm src x.2 = some (tag, args) → sp.exprTy f x.1 x.2 = some ty →
    args.map (operandTy sp f x.1) = ts.map some → TypedAs σ ts ws →
    σ.typed (.agg false tag (Parts.ofList (ws.map some))) ty = true
  lists : ∀ f ∈ src.fns, f.results.length ≠ 1 → ∀ (d : DeclaredFn σ) (ts : List σ.Ty) (ws : List Owned),
    sp.declared f.name = some d → f.results.map (fieldTyOf (some d.resultTy)) = ts.map some → TypedAs σ ts ws →
    σ.typed (packResults ws) d.resultTy = true
  objects : ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, ∀ (op : ObjectOp) (a : Tree) (ty : σ.Ty),
    objectOf prm src x.2 = some (op, [a]) → sp.exprTy f x.1 x.2 = some ty →
    (∀ o, σ.typed (.handle o) ty = true) ∧ HandleState sp op ty (operandTy sp f x.1 a)
  runs : ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, ∀ (run : RunBorrow) (ty : σ.Ty),
    borrowedRun x.2 = some run → sp.exprTy f x.1 x.2 = some ty →
    ∃ target base, σ.referent ty = some target ∧ sp.exprTy f x.1 (placeExpr run.base) = some base ∧
      (σ.element target).isSome = true ∧ σ.element target = σ.element base
  unit : ∀ ty, sp.litTy .unit = some ty → σ.typed .unit ty = true
  one : ∀ ty, sp.litTy (.int 64 false 1) = some ty → σ.typed (.int 64 false 1) ty = true
  next : ∀ ty (w z : Owned), sp.litTy (.int 64 false 1) = some ty → σ.typed w ty = true →
    σ.apply (rowKeyOf "+" []) [w, .int 64 false 1] = some z → σ.typed z ty = true

/-- Either exchange destination determines the type of the other operand. -/
theorem TypesRead.exchange {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {f : SourceFn}
    (types : TypesRead src prm sp) (hf : f ∈ src.fns) {pos : SPos} {e : Tree} (mem : (pos, e) ∈ typedExprs f)
    {ck : List Tree} (kids : e.kids = [.node "call" ck]) (swap : resolveCall prm src (.node "call" ck) = .exchange)
    {n m : Option String} {a b : Tree} (args : callArgs ck = [(n, a), (m, b)]) :
    exchangedTy sp f pos a = exchangedTy sp f pos b := by
  have both : Fixes [(exchangedTy sp f pos a, exchangedTy sp f pos b),
      (exchangedTy sp f pos b, exchangedTy sp f pos a)] := by
    intro x hx
    apply types.passed f hf x
    unfold passedEquations
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(pos, e), mem, ?_⟩)
    simp only [kids, swap, args]
    exact hx
  cases left : exchangedTy sp f pos a with
  | some t => exact (both _ List.mem_cons_self t left).symm
  | none =>
    cases right : exchangedTy sp f pos b with
    | none => rfl
    | some t => exact left.symm.trans (both _ (List.mem_cons_of_mem _ List.mem_cons_self) t right)

/-- The types a function's equations give a parameter are its entry's. -/
theorem AllGiven.parameter {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {f : SourceFn}
    {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}
    (given : AllGiven (typeEquations prm sp src f rootTy pageTy)) {sig : EntrySig σ}
    (he : sp.entry f = some sig) {b : String} {ty : σ.Ty} {byRef : Bool} (hb : (b, ty, byRef) ∈ sig.params) :
    rootTy b = some ty := by
  have hm : (some ty, rootTy b) ∈ typeEquations prm sp src f rootTy pageTy := by
    unfold typeEquations
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [he]
    exact List.mem_map.mpr ⟨(b, ty, byRef), hb, rfl⟩
  obtain ⟨t, h₁, h₂⟩ := given _ hm
  exact h₂.trans h₁.symm

/-- A place below a parameter that names no measure and no selection of entries
has a type: the setting
knows each step from the type the function is entered with, and a page it
selects has a type. -/
theorem TypesRead.parameter_place {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (types : TypesRead src prm sp) {f : SourceFn} (hf : f ∈ src.fns) {sig : EntrySig σ} (he : sp.entry f = some sig)
    {b : String} {ty : σ.Ty} {byRef : Bool} (hb : (b, ty, byRef) ∈ sig.params) {pos : SPos} {ks : List Tree}
    (hx : (pos, placeExpr (.node "place" ks)) ∈ typedExprs f) (hm : measured? prm src (.node "place" ks) = none)
    (he' : entriesBorrow? (prm.key src) (.node "place" ks) = none) {held : Bool} {path : SPath}
    (hp : placeParts f pos (.node "place" ks) = some (b, held, path)) :
    ∃ pageTy : σ.Ty → Option σ.Ty, PageTypes pageTy ∧ ∃ t, reachedTy pageTy (some ty) held path = some t ∧
      sp.exprTy f pos (placeExpr (.node "place" ks)) = some t := by
  obtain ⟨rootTy, pageTy, pages, h⟩ := types.expressions f hf
  have root : rootTy b = some ty := h.parameter he hb
  have fixed : fixedType prm sp src rootTy pageTy f pos (placeExpr (.node "place" ks)) =
      some (reachedTy pageTy (some ty) held path) := by
    have read : fixedType prm sp src rootTy pageTy f pos (placeExpr (.node "place" ks)) =
        if (measured? prm src (.node "place" ks)).isSome then some (some (σ.int 64 false))
        else sourcePlaceTy prm sp src rootTy pageTy f pos (.node "place" ks) := by
      first
        | rfl
        | simp [fixedType, placeExpr, Tree.kids]
    rw [read, hm]
    show sourcePlaceTy prm sp src rootTy pageTy f pos (.node "place" ks) = _
    rw [sourcePlaceTy_plain he']
    unfold selectedTy
    rw [hp, ← root]
  have mem : (reachedTy pageTy (some ty) held path, sp.exprTy f pos (placeExpr (.node "place" ks))) ∈
      typeEquations prm sp src f rootTy pageTy := by
    unfold typeEquations
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hx, ?_⟩)
    show (fixedType prm sp src rootTy pageTy f pos (placeExpr (.node "place" ks))).map _ = _
    rw [fixed]
    rfl
  exact ⟨pageTy, pages, h _ mem⟩

/-- Such a place that selects no page has the type its path reaches. -/
theorem TypesRead.parameter_place_plain {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (types : TypesRead src prm sp) {f : SourceFn} (hf : f ∈ src.fns) {sig : EntrySig σ} (he : sp.entry f = some sig)
    {b : String} {ty : σ.Ty} {byRef : Bool} (hb : (b, ty, byRef) ∈ sig.params) {pos : SPos} {ks : List Tree}
    (hx : (pos, placeExpr (.node "place" ks)) ∈ typedExprs f) (hm : measured? prm src (.node "place" ks) = none)
    (he' : entriesBorrow? (prm.key src) (.node "place" ks) = none) {held : Bool} {path : SPath}
    (hp : placeParts f pos (.node "place" ks) = some (b, held, path))
    (plain : ∀ t, startTy (some ty) held = some t → MeetsNoPage σ t path) :
    ∃ t, (startTy (some ty) held).bind (fun t => pathTy σ t path) = some t ∧
      sp.exprTy f pos (placeExpr (.node "place" ks)) = some t := by
  obtain ⟨pageTy, _, t, reached, typed⟩ := types.parameter_place hf he hb hx hm he' hp
  refine ⟨t, ?_, typed⟩
  unfold reachedTy at reached
  cases hs : startTy (some ty) held with
  | none => rw [hs] at reached; exact absurd reached (by simp)
  | some s =>
    rw [hs] at reached
    exact (reachedPath_plain pageTy path s (plain s hs)).symm.trans reached

end Kernel
