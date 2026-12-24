import Whitefoot.StateSourceEdges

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
an assignment and a counted loop's endpoints.

A name `σ.named` does not give, of a struct or a host type for one, is tied
by its uses alone: the same type node has one type at each.
-/

namespace Kernel

variable {σ : StateSetting}

/-- Each equation whose left side the source fixes holds. -/
def Fixes {α : Type} (l : List (Option α × Option α)) : Prop := ∀ x ∈ l, ∀ t, x.1 = some t → x.2 = some t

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

/-- The expressions the acts of a statement may ask the type of: those it
executes, each atom, call and place of them as one, and the place a run is
taken of. -/
def typedTrees (s : Tree) : List Tree :=
  let ns := ownNodes true ((s.tokens.length + 1) * 128) s
  let atoms := (ns.filter fun n => n.prod == "atom" || n.prod == "call").map atomExpr
  ns.filter (·.prod == "expr") ++ atoms ++ (ns.filter (·.prod == "place")).map placeExpr ++
    atoms.filterMap fun a => (borrowedRun a).map fun run => placeExpr run.base

/-- The expressions a function types, each at the position it is read at: the
guard of an atomic statement is read inside its block [SHARE-3]. -/
def typedExprs (f : SourceFn) : List (SPos × Tree) :=
  (statementsOf f).flatMap fun (pos, s) =>
    (typedTrees s).map (pos, ·) ++ (atomicGuard? s).toList.flatMap fun g => (typedTrees g).map (pos ++ [0, 0], ·)

/-- The type of an operand at a position. -/
def operandTy (sp : SourceStateParams σ) (f : SourceFn) (pos : SPos) (a : Tree) : Option σ.Ty :=
  sp.exprTy f pos (atomExpr a)

/-- The type a place reaches below its base's: a referent step the
referent's, any other step the part's it selects. A range selects no one
part. -/
def reachedTy (base : Option σ.Ty) (steps : List Tree) : Option σ.Ty :=
  steps.foldl (init := base) fun t s => t.bind fun t =>
    if isReferentStep s then σ.referent t
    else if hasNode s.kids "range_tail" then none
    else (wildStep s).bind fun step => pathTy σ t [step]

/-- The function a call names, as a call reads it: of the source or one a
declaration names. -/
def calledDecl (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (call : Tree) : Option (DeclaredFn σ) :=
  match resolveCall prm src call with
  | .function g | .operation g => sp.declared g
  | _ => none

/-- The type the source fixes of an expression at a position, `rootTy` giving
each binding's: a comparison's and a truth row's is `Bool`; any other infix
row's its left operand's [OP-17]; a call's its callee's declared result
[CALL-6]; an exchange's `unit`; a literal's its spelling's; a place's what it
reaches; and a borrow's the reference to that. A run of elements, a
construction, an object's creation and the call of a row no declaration names
have none here: `TypesRead.runs`, `.constructions`, `.objects` and `.rows`
speak of them. -/
def fixedType (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rootTy : String → Option σ.Ty)
    (f : SourceFn) (pos : SPos) (e : Tree) : Option σ.Ty :=
  let placed := fun (p : Tree) =>
    match p.kids with
    | .node "pbase" [.leaf x] :: steps => ((scopeAt f pos).lookup x.text).bind fun b => reachedTy (rootTy b) steps
    | _ => none
  match e.kids with
  | [a, .node "infix_tail" (op :: _)] => if op.prod == "compare_op" then some σ.truth else operandTy sp f pos a
  | [.node "truth_apply" _] => some σ.truth
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .exchange => sp.litTy .unit
    | _ => (calledDecl prm sp src (.node "call" ck)).map (·.resultTy)
  | [.node "atom" [.leaf t]] =>
    match literalValue t with
    | .ok v => sp.litTy v
    | .error _ => none
  | [.node "atom" [.node "borrow_expr" [_, p]]] => if (runBorrow? p).isSome then none else (placed p).bind sp.refOf
  | [.node "atom" [.leaf _, p]] | [.node "atom" [p]] => placed p
  | _ => none

/-- The bindings a statement introduces, each with the type its form gives
it: a `let`'s its initializer's, the success's payload's or each delivered
value's [TYPE-5, ERR-3, GIVE-1]; a list's or a destructuring's the field's; a
counted loop's binder and captures their endpoint's; an atomic statement's a
reference to its handle's state [SHARE-2]; and an arm's binder the payload's,
or a reference to it where the match selects through one [OWN-13]. -/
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
          match callOf prm src (atomExpr call) with
          | some (g, _) => (g.results.zip names).map fun (r, x) =>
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
          [(binderName "%lower" pos, operandTy sp f pos lo), (binderName "%upper" pos, operandTy sp f pos hi)]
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
each expression's (`fixedType`). -/
def typeEquations (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (rootTy : String → Option σ.Ty) : List (Option σ.Ty × Option σ.Ty) :=
  (((sp.entry f).map (·.params)).getD []).map (fun (x, ty, _) => (some ty, rootTy x)) ++
    ((statementsOf f).flatMap fun (pos, s) => (introduced prm sp src f pos s).map fun (b, ty) => (ty, rootTy b)) ++
    (typedExprs f).map fun (pos, e) => (fixedType prm sp src rootTy f pos e, sp.exprTy f pos e)

/-- Where a value is passed on, the type of where it goes, and its own: a
returned value's the declared result, or the field of its result [REL-6];
an argument's the parameter's [CALL-6]; an assigned value's its target's
[TYPE-5]; and a counted loop's endpoints' that of the 1 its update adds
[GRAM-13]. -/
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
  (typedExprs f).flatMap fun (pos, e) =>
    match e.kids with
    | [.node "call" ck] =>
      match calledDecl prm sp src (.node "call" ck) with
      | some d => ((callArgs ck).zip d.params).map fun ((n, a), p) => (d.ctx.params.lookup (n.getD p), operandTy sp f pos a)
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

/-! ## The condition -/

/-- The types a reading gives are the source's.

- `signatures`: one map gives each type node of a signature a type, by which a
  function is entered and called; a word's is the type it names.
- `expressions`: one map gives each binding of a function a type, and each
  expression has the type its form fixes by it (`typeEquations`).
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
  expressions : ∀ f ∈ src.fns, ∃ rootTy : String → Option σ.Ty, Fixes (typeEquations prm sp src f rootTy)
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

end Kernel
