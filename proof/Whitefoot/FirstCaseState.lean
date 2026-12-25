import Whitefoot.FirstCase
import Whitefoot.StateSourceCode
import Whitefoot.Typing

/-!
# The first concurrent case's symbolic code

Part L8's symbolic code of the first case's source (`firstCaseSym`), in a
setting whose types are part L3's modes and types (`MT`). What the parts that
type and judge a source give stands here for the first case and its division
variants (`FirstCaseDivision.lean`), each read from the derivation tree of
the source it is given (`stateParamsOf`), so that every one of them gets its
symbolic code by the same rules:

* typing (L3): a parameter's and a result's declared type; a literal's
  suffix type; a binding's type, its initializer's. Creation and sharing
  use the instantiated PRE-1 result for the call in this source. Other
  calls and starting calls use the callee's declared result. A comparison
  yields `Bool`, any other infix operation its left operand's type, a
  borrow a reference to its place's type, a referent selection the referent's
  type; a counted loop's binder and captures the lower endpoint's type; an
  atomic statement's binding a reference to the state its handle names;
* the declared functions a call names (L6, L13): the source's functions and
  the host function `std::process::exit_status`, as appendix B declares it
  [HOST-1]; none of these sources' declarations writes a contract clause, so
  each contract is empty and no relation is read (L7);
* the operation table's rows (L5): `firstCaseParams.operation`'s values, the
  comparison and truth rows by their names, and the exact `+`;
* the one derivation (L9): it derives only that a comparison of two integer
  constants holds where it is true of their values, which a counted loop's
  header asks of its endpoints [STATE-5], and the theory step finds nothing
  contradictory.
-/

namespace Kernel

/-! ## The setting -/

/-- An integer type's least and greatest value. -/
def mtRange : MT → Option (Int × Int)
  | .owned (.int bits signed) =>
    if signed then some (-((2 : Int) ^ (bits - 1)), (2 : Int) ^ (bits - 1) - 1)
    else some (0, (2 : Int) ^ bits - 1)
  | _ => none

/-- The type of `std::process::ExitStatus`. -/
def exitStatusTy : Ty := .named (.host "std::process::ExitStatus") [] [] []

/-- Whether a value is a value of a type of the first case: an integer of
its type's width, signedness and range, a `Bool`, `unit`, a handle of a
`Shared`, and an exit status holding its `u8` code. -/
def mtTyped : Owned → MT → Bool
  | .int b s z, .owned (.int t u) =>
    b == t && s == u &&
      match mtRange (MT.owned (.int t u)) with
      | some (lo, hi) => decide (lo ≤ z) && decide (z ≤ hi)
      | none => false
  | .agg false k .nil, .owned t => t == Ty.bool && decide (k ≤ 1)
  | .unit, .owned .unit => true
  | .handle _, .owned (.named (.prelude "Shared") _ _ _) => true
  | .agg false 0 (.full (.int 8 false _) .nil), .owned t => t == exitStatusTy
  | _, _ => false

/-- What the relation language reads of the first case's types. -/
def firstCaseRelSetting : RelSetting where
  Ty := MT
  sameTy := MT.agrees
  named s := (intSuffixes.find? (·.1 == s)).map fun (_, bits, signed) => MT.owned (.int bits signed)
  int b s := MT.owned (.int b s)
  float w := some (MT.owned (.float w))
  isInteger t :=
    match t with
    | .owned (.int ..) => true
    | _ => false
  unsigned t :=
    match t with
    | .owned (.int _ false) => true
    | _ => false
  isEquality t :=
    match t with
    | .owned (.int ..) => true
    | .owned t => t == Ty.bool
    | .ref _ | .unread _ => false
  variants t :=
    match t with
    | .owned t => if t == Ty.bool then (Inventory.of []).variantNames Ty.bool else none
    | .ref _ | .unread _ => none
  field _ _ := none
  payloadField _ _ _ := none
  accessible _ _ := true
  referent t :=
    match t with
    | .ref (.one t) => some (MT.owned t)
    | _ => none
  element _ := none
  slot _ _ _ := none
  hasMeasure _ _ := false
  measure _ _ _ := none
  History := Unit
  refValid _ _ := true
  rowType r targs tys :=
    match targs.mapM MT.ownedTy?, tys.mapM MT.ownedTy? with
    | some ts, some us => (opRowType (Inventory.of []) [] r ts us).map MT.owned
    | _, _ => none
  rowTotal r targs :=
    match targs.mapM MT.ownedTy? with
    | some ts => opRowTotal [] r ts
    | none => false
  rowQuery := opRowQuery
  rowValue r targs tys vs :=
    match targs.mapM MT.ownedTy?, tys.mapM MT.ownedTy? with
    | some ts, some us => opRowValue r ts us vs
    | _, _ => none
  constant _ := none
  Carried := Unit
  carries _ := []

/-- What chapter 11 reads of the first case. -/
def firstCaseStateSetting : StateSetting :=
  { toRelSetting := firstCaseRelSetting
    truth := MT.owned Ty.bool
    typed := mtTyped
    range := mtRange
    rowCmp := cmpOfRow
    rowTruth := truthOfRow
    rowFacts := exactRowFacts
    commutes := exactRowCommutes
    apply := fun r ws =>
      let (row, targs) := rowKeyParts r
      (firstCaseParams.operation row targs ws).toOption
    measureFacts := fun _ _ _ _ => []
    constBounds := fun _ => none
    rowPaths := fun _ _ => []
    rowWrites := fun _ => []
    component := fun f => [f]
    carriedClause := fun _ => ("w", .rel (.cmp .eq (.lit 8 false 0) (.lit 8 false 0)))
    theoryContra := fun _ => false
    theorySup := fun _ _ => none
    -- No type of the first case has a field, a payload field or a `Box`'s content.
    partSteps := fun _ => []
    partDepth := 0 }

/-- The integer a term of a state is where it is a constant: a literal, a
value that is one, or a name the source reads, or a root, whose version
holds one. -/
def constantOf {σ : StateSetting} (st : State σ) : Term → Option Int
  | .lit _ _ z => some z
  | .name x =>
    let lit (v : String) : Option Int :=
      match st.termOf v with
      | .lit _ _ z => some z
      | _ => none
    let held (r : String) : Option Int :=
      (st.rootVer r).bind fun ver =>
        match st.node? ver with
        | some ⟨_, .ver (.value v), _⟩ => lit v
        | _ => none
    (lit x).orElse fun _ => ((st.names.lookup x).bind held).orElse fun _ => held x
  | _ => none

/-- A stand-in for part L9's one derivation of the first case's states: it
derives that a comparison of two integer constants holds where it is true of
their values [REL-1], as a counted loop's header asks of its endpoints
[STATE-5], and nothing else. That is a part of what the derivation's theory
step derives, an inequality set with no rational solution being
contradictory [DER-3]; without it a counted loop's header would hold no upper
bound (`Fixtures/FirstCaseStates.lean` shows the bound absent under a
derivation that derives nothing). -/
def firstCaseDerives (st : State firstCaseStateSetting) : Obligation → Bool
  | .holds _ _ (.rel (.cmp op a b)) _ =>
    match constantOf st a, constantOf st b with
    | some x, some y => op.eval x y
    | _, _ => false
  | _ => false

/-! ## Typing -/

/-- The type a type's tokens name: an integer type, `unit` or `Bool` by its
name, a prelude type of one type argument, or a host type by its path. -/
def firstCaseTyOf : List String → Option Ty
  | [n] =>
    match intSuffixes.find? (·.1 == n) with
    | some (_, bits, signed) => some (.int bits signed)
    | none => if n == "unit" then some .unit else if n == "Bool" then some Ty.bool else none
  | [n, "<", a, ">"] =>
    match intSuffixes.find? (·.1 == a) with
    | some (_, bits, signed) => some (Ty.prelude n [.int bits signed])
    | none => none
  | ts => if ts.contains "::" then some (.named (.host (String.join ts)) [] [] []) else none

/-- The type the first `type` node among a node's children names. -/
def firstCaseTypeAmong (kids : List Tree) : Option Ty :=
  (kids.find? fun k => k.prod == "type" || k.prod == "rtype").bind fun k =>
    let n := if k.prod == "rtype" then (k.kids.find? (·.prod == "type")).getD k else k
    firstCaseTyOf (n.tokens.map (·.text))

/-- The declaration node of a function of a source. -/
def firstCaseDecl (src : Source) (name : String) : Option Tree :=
  src.decls.find? fun d => d.prod == "fn_decl" && (readFn d).name == name

/-- A function's parameters with their modes and types, and whether each is
a reference parameter. -/
def firstCaseParamTys (src : Source) (name : String) : List (String × MT × Bool) :=
  match (firstCaseDecl src name).bind fun (d : Tree) => d.kids.find? (·.prod == "param_list") with
  | some pl =>
    (pl.kids.filter (·.prod == "param")).filterMap fun p =>
      match p.kids with
      | .leaf x :: rest =>
        (firstCaseTypeAmong rest).map fun t =>
          if hasLeaf rest "&" then (x.text, MT.ref (.one t), true) else (x.text, MT.owned t, false)
      | _ => none
  | none => []

/-- The one result of a function: its binder and type. A function of several
results has none, as a call of it gives a list, which is no type here. -/
def firstCaseResult (src : Source) (name : String) : Option (String × Ty) :=
  (firstCaseDecl src name).bind fun d =>
    match d.kids.filter (·.prod == "result_binding") with
    | [r] =>
      match r.kids with
      | .leaf x :: rest => (firstCaseTypeAmong rest).map (x.text, ·)
      | _ => none
    | _ => none

/-- The type of a literal's value. -/
def firstCaseLitTy : Owned → Option MT
  | .int bits signed _ => some (MT.owned (.int bits signed))
  | .unit => some (MT.owned .unit)
  | _ => none

/-- The functions a call of a source may name, each by the name its callee
resolves to: the source's functions, and `std::process::exit_status`,
`fn exit_status(code: u8) -> result: ExitStatus pure` in appendix B
[HOST-1]. Each call checks its arguments against the declared types
even though the contracts have no clauses. -/
def firstCaseDeclared (src : Source) (name : String) : Option (DeclaredFn firstCaseStateSetting) :=
  let decl := fun (names : List String) (params : List (String × MT)) (r : String) (ty : Ty) =>
    ({ params := names, contract := { params := names, result := r, requires := [], ensures := [] },
       resultTy := MT.owned ty, ctx := { params, results := [(r, MT.owned ty)] } } : DeclaredFn firstCaseStateSetting)
  if name == "std::process::exit_status" then
    some (decl ["code"] [("code", .owned (.int 8 false))] "result" exitStatusTy)
  else
    match src.fn? name, firstCaseResult src name with
    | some f, some (r, t) =>
      let params := (firstCaseParamTys src name).map fun (x, ty, _) => (x, ty)
      some (decl f.params params r t)
    | _, _ => none

/-- The type of a place, given the bindings in scope by source name: its
base binding's, each referent step selecting the referent. -/
def firstCasePlaceTy (env : List (String × MT)) (p : Tree) : Option MT :=
  match p.kids with
  | .node "pbase" [.leaf x] :: steps =>
    steps.foldl (fun t s =>
      t.bind fun t =>
        match t, isReferentStep s with
        | .ref (.one u), true => some (MT.owned u)
        | _, _ => none) (List.lookup x.text env)
  | _ => none

/-- The type of an atom, given the bindings in scope by source name: a
literal's, a borrow's reference to its place's type, a place's. -/
def firstCaseAtomTy (env : List (String × MT)) (a : Tree) : Option MT :=
  match a.kids with
  | [.leaf t] =>
    match literalValue t with
    | .ok v => firstCaseLitTy v
    | .error _ => none
  | [.node "borrow_expr" [_, p]] =>
    (firstCasePlaceTy env p).bind fun t =>
      match t with
      | .owned t => some (MT.ref (.one t))
      | .ref _ | .unread _ => none
  | [.leaf _, p] => firstCasePlaceTy env p
  | [p] => firstCasePlaceTy env p
  | _ => none

/-- The type of an expression of a source, given the bindings in scope by
source name; calls resolve under the rows' parameters `prm`. -/
def firstCaseExprTyIn (prm : RowParams) (src : Source) (env : List (String × MT)) (e : Tree) : Option MT :=
  match e.kids with
  | [a, .node "infix_tail" [op, _]] =>
    if op.prod == "compare_op" then some (MT.owned Ty.bool) else firstCaseAtomTy env a
  | [.node "atom" ak] => firstCaseAtomTy env (.node "atom" ak)
  | [.node "truth_apply" _] => some (MT.owned Ty.bool)
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .function g => (firstCaseResult src g).map fun (_, t) => MT.owned t
    | .object _ => do
      let callee ← ck.find? (·.prod == "callee")
      let [name] := src.expand (calleePath (callee.tokens.length * 4 + 8) callee) | none
      let ts ← (callTargs ck).mapM fun t => firstCaseTyOf [t]
      let fn ← Prelude.instanceOf name ts
      let [result] := fn.boundary.results | none
      return MT.owned result
    | .operation row =>
      match firstCaseDeclared src row with
      | some d => some d.resultTy
      | none =>
        match (callArgs ck).mapM (fun (_, a) => (firstCaseAtomTy env a).bind MT.ownedTy?),
            (callTargs ck).mapM (fun t => firstCaseTyOf [t]) with
        | some tys, some targs => (opRowType (Inventory.of []) [] row targs tys).map MT.owned
        | _, _ => none
    | _ => none
  | _ => none

/-- The type of a handle's object's state: a `Shared` handle's type argument
[SHARE-1]. -/
def firstCaseStateOf : MT → Option MT
  | .owned (.named (.prelude "Shared") [t] _ _) => some (MT.owned t)
  | _ => none

/-- The type of a reference to a value of a type. -/
def firstCaseRefOf : MT → Option MT
  | .owned t => some (MT.ref (.one t))
  | .ref _ | .unread _ => none

/-- The type of each binding of a function, by its root: its parameters,
then, statement by statement, each `let`'s initializer's type, or that of the
first expression delivered to it, a counted
loop's binder and captures the lower endpoint's, and an atomic statement's
binding a reference to its handle's state. -/
def firstCaseBindings (prm : RowParams) (src : Source) (f : SourceFn) : List (String × MT) :=
  let params := (firstCaseParamTys src f.name).map fun (x, t, _) => (x, t)
  let depth := (f.body.map (·.tokens.length)).sum + 1
  (positionsIn depth f.body []).foldl (init := params) fun acc pos =>
    let env := (scopeAt f pos).filterMap fun (n, b) => (List.lookup b acc).map (n, ·)
    match stmtAt f.body pos with
    | some s0 =>
      let s := s0.stmt
      if s.prod == "let_stmt" then
        match s.kids, (s.kids.find? (·.prod == "ordinary_let_rhs")).bind fun (r : Tree) => r.kids.find? (·.prod == "expr") with
        | _ :: .leaf x :: _, some e =>
          match firstCaseExprTyIn prm src env e with
          | some t => (binderName x.text pos, t) :: acc
          | none => acc
        | _, _ => acc
      else if s.prod == "give_stmt" then
        match enclosingInit f.body pos, (s.kids.find? (·.prod == "expr")).bind (firstCaseExprTyIn prm src env) with
        | some (q, x), some t => if (List.lookup (binderName x q) acc).isSome then acc else (binderName x q, t) :: acc
        | _, _ => acc
      else if s.prod == "for_stmt" then
        match (s.kids.find? (·.prod == "for_binding")).map fun (b : Tree) => b.kids.filter (·.prod == "atom") with
        | some (lo :: _) =>
          match firstCaseAtomTy env lo with
          | some t =>
            (bindsIn s 0).map (fun x => (binderName x (pos ++ [0]), t)) ++
              [(hiddenName "lower" pos, t), (hiddenName "upper" pos, t)] ++ acc
          | none => acc
        | _ => acc
      else if s.prod == "atomic_stmt" then
        match atomicTargets s with
        | [(x, target)] =>
          match (firstCaseAtomTy env (.node "atom" [target])).bind firstCaseStateOf with
          | some (.owned t) => (binderName x (pos ++ [0]), MT.ref (.one t)) :: acc
          | _ => acc
        | _ => acc
      else acc
    | none => acc

/-- The type of an expression at a position of a function of a source. -/
def firstCaseExprTy (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (e : Tree) : Option MT :=
  let tys := firstCaseBindings prm src f
  firstCaseExprTyIn prm src ((scopeAt f pos).filterMap fun (n, b) => (List.lookup b tys).map (n, ·)) e

/-- What the symbolic code of a source of the first case's kind reads of
typing and of its declarations, its calls resolving under the rows'
parameters `prm`: the first case's and each of its division variants'. -/
def stateParamsOf (prm : RowParams) (src : Source) : SourceStateParams firstCaseStateSetting where
  entry f := some { fn := f.name, params := firstCaseParamTys src f.name,
                    contract := { params := f.params, result := ((firstCaseResult src f.name).map Prod.fst).getD "",
                                  requires := [], ensures := [] },
                    ctx := {} }
  declared := firstCaseDeclared src
  litTy := firstCaseLitTy
  exprTy := firstCaseExprTy prm src
  refOf := firstCaseRefOf
  stateOf := firstCaseStateOf
  headerInvariants _ _ := []
  localInvariant _ _ := none
  rowReading st r args := (readOccurrence MT.ownedTy? st r args).map (.occurrence (Inventory.of []) [])

/-- The first case's symbolic code: part L8's code of its source under the
rows' parameters. -/
def firstCaseSym : SrcCode firstCaseStateSetting :=
  srcCode firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) firstCaseSource

end Kernel
