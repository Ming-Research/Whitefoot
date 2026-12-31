module

public import Whitefoot.SecondCase
public import Whitefoot.FirstCaseState
public import Whitefoot.StateReading

/-!
# The second whole program's symbolic code

Part L8's symbolic code of the second whole program's source
(`secondCaseSym`), the program of `SecondCase.lean`, in a setting whose types
are part L3's modes and types (`MT`), as the first concurrent case's is
(`FirstCaseState.lean`). What the parts that type and judge a source give
stands here for this program, each read from its derivation tree, and
`research/investigations/places-and-progress/SECOND-CASE.md` lists each
with its rule, owner and the points it is used at:

* typing (L3, #762): a parameter's and a result's declared type, after the
  source's aliases; `Array<T, N>` of an integer type at a literal length; a
  literal's suffix type; a binding's type, its initializer's: a call's
  result its callee's declared result, `array_filled::<T, N>`'s an
  `Array<T, N>`, a comparison `Bool`, any other infix operation its left
  operand's type, a borrow a reference to its place's type, a referent
  selection the referent's type and a subscript of an array its element
  type; a counted loop's binder and captures the lower endpoint's type;
* the declared functions a call names (L6, L13): the source's functions,
  each with the contract its `contract_block` gives as part L7's reader reads
  it (`RelRead.contractBlock`), and the host function
  `std::process::exit_status`, as appendix B declares it [HOST-1];
* the effect rows (L6): `fill` writes, and `total` reads, its reference
  parameter's whole referent [EFF-1];
* the operation table's rows (L5): `secondCaseParams.operation`'s values,
  the comparison and truth rows by their names, and the exact `+`;
* the one derivation (L9): `ObligationProblem.derives`, whose
  theory step and least bound the setting takes.
-/

@[expose] public section


namespace Kernel

/-! ## Types -/

/-- `Array<T, N>` at a literal length. -/
def arrayTy (t : Ty) (n : Nat) : Ty := Ty.prelude "Array" [t] [.lit n]

/-- Whether a type is the plain sequence a range's private projection is. No
storage holds one as an element [TYPE-12]. -/
def isRunTy : Ty → Bool
  | .run .. => true
  | _ => false

/-- The element type and the length of an `Array` at a literal length. The
length is a `u64` [MSR-1], and no element is itself the sequence a range's
projection is, whose slots would have no words beside them. -/
def arrayOf? : MT → Option (Ty × Nat)
  | .owned (.named (.prelude "Array") [t] [.lit n] _) =>
    if !isRunTy t && decide (n < 18446744073709551616) then some (t, n) else none
  | _ => none

/-- The element type of the plain sequence a range's private projection is. -/
def runOf? : MT → Option Ty
  | .owned (.run _ e) => if isRunTy e then none else some e
  | _ => none

/-- The element type of a type a subscript or a range selects elements of. -/
def elementOf? (t : MT) : Option Ty :=
  match runOf? t with
  | some e => some e
  | none => (arrayOf? t).map Prod.fst

/-- A subrange of a run that may cross pages can itself cross pages [REF-4]. -/
def isPagedRun (t : MT) : Bool := t matches .owned (.run true _)

/-- The type selected by a range, including the kind of the source run. -/
def sliceOf? (t : MT) : Option MT :=
  (elementOf? t).map fun e => .owned (.run (isPagedRun t) e)

/-- The type a referent step selects in both relations and places. -/
def secondCaseReferent : MT → Option MT
  | .ref (.one t) => some (.owned t)
  | .ref (.run paged e) => some (.owned (.run paged e))
  | _ => none

/-- How many elements a value of a type with elements has: an array its
type's length, a plain sequence its parts. -/
def lengthOf? (t : MT) (w : Owned) : Option Nat :=
  match runOf? t with
  | some _ => w.partCount
  | none => (arrayOf? t).map Prod.snd

/-- Whether a type is the integer type of a width and signedness. -/
def MT.isInt (t : MT) (bits : Nat) (signed : Bool) : Bool :=
  match t with
  | .owned (.int b s) => b == bits && s == signed
  | _ => false

/-- Whether each part is present and a value of the element type. -/
def partsTyped (t : Ty) : List (Option Owned) → Bool
  | [] => true
  | some v :: ps => mtTyped v (.owned t) && partsTyped t ps
  | none :: _ => false

/-- Whether a value is a value of a type of the program: an array holds its
length's elements, each of its element type [TYPE-12]; every other type is
read as the first case's are (`mtTyped`). -/
def secondCaseTyped (v : Owned) (t : MT) : Bool :=
  match arrayOf? t with
  | some (e, n) => v.arraySlots.any fun ps => ps.length == n && partsTyped e ps.toList
  | none => mtTyped v t

/-- What the relation language reads of the program's types: the first
case's, with an array's element type, slot map and `len` measure
[TYPE-12], and those of the plain sequence a range's projection is, which is
also what a reference to a run refers to [REF-4]. -/
def secondCaseRelSetting : RelSetting where
  Ty := MT
  sameTy := MT.same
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
  referent := secondCaseReferent
  element t :=
    match runOf? t with
    | some e => some (MT.owned e)
    | none => (arrayOf? t).map fun (e, _) => MT.owned e
  slotsPath t := if (runOf? t).isSome then [] else [Layout.slots]
  slot t w z := (lengthOf? t w).bind fun n => if 0 ≤ z ∧ z.toNat < n then some z.toNat else none
  hasMeasure t m := ((runOf? t).isSome || (arrayOf? t).isSome) && m == "len"
  measure t m w := if m == "len" then (lengthOf? t w).map Int.ofNat else none
  History := ValidityDigest
  refValid := ValidityDigest.valid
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

/-- Both effect rows name the whole referent [EFF-1]. -/
def secondCaseWhole : RowRegion := { path := [] }

/-- What chapter 11 reads of the program. -/
def secondCaseStateSetting : StateSetting :=
  { toRelSetting := secondCaseRelSetting
    truth := MT.owned Ty.bool
    rangeBinding := ValidityDigest.range
    projectionTy := fun t =>
      match arrayOf? t with
      | some (e, _) => .owned (.run false e)
      | none => t
    typed := secondCaseTyped
    range := MT.range
    rowCmp := cmpOfRow
    rowTruth := truthOfRow
    rowFacts := exactRowFacts
    commutes := exactRowCommutes
    apply := fun r ws =>
      let (row, targs) := rowKeyParts r
      (secondCaseParams.operation row targs ws).toOption
    measureFacts := fun t m _ res =>
      match arrayOf? t with
      | some (_, n) => if m == "len" then [.cmp .eq res (.lit 64 false n)] else []
      | none => []
    constBounds := fun _ => none
    rowPaths := fun fn x => if fn == "total" && x == "values" then [secondCaseWhole] else []
    rowWrites := fun fn => if fn == "fill" then [("values", secondCaseWhole)] else []
    component := fun f => [f]
    carriedClause := fun _ => ("w", .rel (.cmp .eq (.lit 8 false 0) (.lit 8 false 0)))
    theoryContra := ObligationProblem.contra secondCaseRelSetting
    theorySup := ObligationProblem.sup secondCaseRelSetting
    -- No type of the program has a field, a payload field or a `Box`'s content.
    partSteps := fun _ => []
    partDepth := 0 }

/-- The one derivation, of the program's states. -/
def secondCaseDerives : State secondCaseStateSetting → Obligation → Bool :=
  ObligationProblem.derives

/-! ## Typing -/

/-- The type a type's tokens name: `Array<T, N>` of an integer type at a
literal length; a name an alias of the source stands for, a host type by
its path; or a type the first case's reading names. -/
def secondCaseTyOf (src : Source) (ts : List String) : Option Ty :=
  match ts with
  | ["Array", "<", e, ",", n, ">"] =>
    match firstCaseTyOf [e], (arrayCount n).val with
    | some t, some k => some (arrayTy t k)
    | _, _ => none
  | [n] =>
    match src.aliases.lookup n with
    | some p => if p.length > 1 then some (.named (.host ("::".intercalate p)) [] [] []) else none
    | none => firstCaseTyOf [n]
  | n :: "<" :: args =>
    if (n == "Shared" || n == "SharedRead") && args.getLast? == some ">" then
      (firstCaseTyOf args.dropLast).map fun t => Ty.prelude n [t]
    else firstCaseTyOf ts
  | ts => firstCaseTyOf ts

/-- The type the first `type` node among a node's children names. -/
def secondCaseTypeAmong (src : Source) (kids : List Tree) : Option Ty :=
  (kids.find? fun k => k.prod == "type" || k.prod == "rtype").bind fun k =>
    let n := if k.prod == "rtype" then (k.kids.find? (·.prod == "type")).getD k else k
    secondCaseTyOf src (n.tokens.map (·.text))

/-- The declaration node of a function of the program. -/
def secondCaseDecl (src : Source) (name : String) : Option Tree :=
  src.decls.find? fun d => d.prod == "fn_decl" && (readFn d).name == name

/-- The type of a reference parameter from what is written after its name: to a
run of elements in brackets, or to the prelude's `Run`, whose elements may lie
in several pages, or to one value of the type written [TYPE-8, REF-4]. -/
def secondCaseRefTy (src : Source) (kids : List Tree) : Option MT :=
  if hasLeaf kids "[" then (secondCaseTypeAmong src kids).map fun e => MT.ref (.run false e)
  else
    match (kids.find? (·.prod == "type")).map fun k => k.tokens.map (·.text) with
    | some ("Run" :: "<" :: e) => (secondCaseTyOf src e.dropLast).map fun e => MT.ref (.run true e)
    | _ => (secondCaseTypeAmong src kids).map fun t => MT.ref (.one t)

/-- A function's parameters with their modes and types, and whether each is
a reference parameter. -/
def secondCaseParamTys (src : Source) (name : String) : List (String × MT × Bool) :=
  match (secondCaseDecl src name).bind fun (d : Tree) => d.kids.find? (·.prod == "param_list") with
  | some pl =>
    (pl.kids.filter (·.prod == "param")).filterMap fun p =>
      match p.kids with
      | .leaf x :: rest =>
        if hasLeaf rest "&" then (secondCaseRefTy src rest).map fun t => (x.text, t, true)
        else (secondCaseTypeAmong src rest).map fun t => (x.text, MT.owned t, false)
      | _ => none
  | none => []

/-- A function's result: its binder and type. -/
def secondCaseResult (src : Source) (name : String) : Option (String × Ty) :=
  (secondCaseDecl src name).bind fun d =>
    ((d.kids.filter (·.prod == "result_binding")).filterMap fun r =>
      match r.kids with
      | .leaf x :: rest => (secondCaseTypeAmong src rest).map (x.text, ·)
      | _ => none).head?

/-- The contract of the function named at an entry or a call [REL-6], each
measure it names read as one. -/
def secondCaseContract (src : Source) (name : String) : Option Contract :=
  (secondCaseDecl src name).bind fun d => (writtenContract d).map
    (Contract.measures secondCaseRelSetting ((secondCaseParamTys src name).map fun (x, ty, _) => (x, ty))
      ((secondCaseResult src name).map fun (_, t) => MT.owned t))

/-- The functions a call of the program may name, each by the name its
callee resolves to: the source's functions with their contracts, and
`std::process::exit_status`, `fn exit_status(code: u8) -> result: ExitStatus
pure` in appendix B [HOST-1]. -/
def secondCaseDeclared (src : Source) (name : String) : Option (DeclaredFn secondCaseStateSetting) :=
  if name == "std::process::exit_status" then
    some { params := ["code"], contract := { params := ["code"], result := "result", requires := [], ensures := [] },
           resultTy := MT.owned exitStatusTy,
           ctx := { params := [("code", MT.owned (.int 8 false))], results := [("result", MT.owned exitStatusTy)] } }
  else do
    let contract ← secondCaseContract src name
    let (r, t) ← secondCaseResult src name
    let params := (secondCaseParamTys src name).map fun (x, ty, _) => (x, ty)
    return { params := contract.params, contract, resultTy := MT.owned t,
             ctx := { params, results := [(r, MT.owned t)] } }

/-- The type of a place, given the bindings in scope by source name: its
base binding's, each referent step selecting the referent, each subscript of
an array or of a run its element, and each range a run of them [REF-4]. -/
def placeTyWith (field : MT → String → Option (Nat × MT)) (env : List (String × MT)) (p : Tree) : Option MT :=
  match p.kids with
  | .node "pbase" [.leaf x] :: steps =>
    steps.foldl (fun t s =>
      t.bind fun t =>
        if isReferentStep s then secondCaseReferent t
        else if let [.leaf _, .leaf x] := s.kids then (field t x.text).map Prod.snd
        else
          match s.kids with
          | .leaf _ :: a :: more =>
            if a.prod != "atom" then none
            else if hasNode more "range_tail" then sliceOf? t
            else (elementOf? t).map MT.owned
          | _ => none) (List.lookup x.text env)
  | _ => none

/-- The type of an atom, given the bindings in scope by source name: a
literal's, a borrow's reference to its place's type or to the run it names, a
place's. -/
def atomTyWith (field : MT → String → Option (Nat × MT)) (env : List (String × MT)) (a : Tree) : Option MT :=
  match a.kids with
  | [.leaf t] =>
    match literalValue t with
    | .ok v => firstCaseLitTy v
    | .error _ => none
  | [.node "borrow_expr" [_, p]] =>
    (placeTyWith field env p).bind fun t =>
      match t with
      | .owned t => some (MT.ref (RefKind.ofReferent t))
      | .ref _ | .unread _ => none
  | [.leaf _, p] => placeTyWith field env p
  | [p] => placeTyWith field env p
  | _ => none

/-- The prelude's nullary Bool constructions. A tag alone does not identify
the type. Check the resolved tag against the expanded name and exclude
competing constructors declared in the source. -/
def boolConstruction (src : Source) (call : Tree) (tag : Nat) (fields : List String) : Bool :=
  match src.expand (callPath call) with
  | [name] =>
    fields.isEmpty && (callArgs call.kids).isEmpty && (callTargs call.kids).isEmpty &&
      !src.structs.any (·.1 == name) && !src.enums.any (fun e => e.2.any (·.1 == name)) &&
      (Prelude.constructor? name).any fun c => c.owner == "Bool" && c.tag == tag
  | _ => false

/-- The type of an expression, given the bindings in scope by source name. -/
def exprTyWith (prm : RowParams) (src : Source) (field : MT → String → Option (Nat × MT))
    (objectTy : List (String × MT) → Tree → Option MT)
    (result : String → Option MT) (env : List (String × MT)) (e : Tree) : Option MT :=
  match e.kids with
  | [a, .node "infix_tail" [op, _]] =>
    if op.prod == "compare_op" then some (MT.owned Ty.bool) else atomTyWith field env a
  | [.node "atom" ak] => atomTyWith field env (.node "atom" ak)
  | [.node "truth_apply" _] => some (MT.owned Ty.bool)
  | [.node "call" ck] =>
    let call := Tree.node "call" ck
    match resolveCall prm src call with
    | .construction tag fields => if boolConstruction src call tag fields then some (.owned Ty.bool) else none
    | .function g => result g
    | .object _ => objectTy env e
    | .operation "array_filled" =>
      match callTargs ck with
      | [t, n] =>
        match firstCaseTyOf [t], (arrayCount n).val with
        | some u, some k => some (MT.owned (arrayTy u k))
        | _, _ => none
      | _ => none
    | .operation row =>
      match secondCaseDeclared src row with
      | some d => some d.resultTy
      | none =>
        match (callArgs ck).mapM (fun (_, a) => (atomTyWith field env a).bind MT.ownedTy?),
            (callTargs ck).mapM (fun t => firstCaseTyOf [t]) with
        | some tys, some targs => (opRowType (Inventory.of []) [] row targs tys).map MT.owned
        | _, _ => none
    | _ => none
  | _ => none

/-- A delivery supplies a type only until the receiving declaration
has one. Its expression is read in the delivering arm's scope. -/
def deliveryTypes (f : SourceFn) (pos : SPos) (s : Tree) (acc : List (String × MT))
    (read : Tree → Option MT) : List (String × MT) :=
  match enclosingInit f.body pos, (s.kids.find? (·.prod == "expr")).bind read with
  | some (q, x), some t =>
    if (acc.lookup (binderName x q)).isSome then acc else (binderName x q, t) :: acc
  | _, _ => acc

/-- One statement of the binding table, using the scope before that statement. -/
def bindingStep (f : SourceFn) (field : MT → String → Option (Nat × MT))
    (expr : List (String × MT) → Tree → Option MT)
    (inside : List (String × MT) → SPos → Tree → List (String × MT))
    (acc : List (String × MT)) (pos : SPos) : List (String × MT) :=
    let env := (scopeAt f pos).filterMap fun (n, b) => (List.lookup b acc).map (n, ·)
    match stmtAt f.body pos with
    | some s0 =>
      let s := s0.stmt
      let acc := inside env pos s ++ acc
      if s.prod == "let_stmt" then
        match s.kids, (s.kids.find? (·.prod == "ordinary_let_rhs")).bind fun (r : Tree) => r.kids.find? (·.prod == "expr") with
        | _ :: .leaf x :: _, some e =>
          match expr env e with
          | some t => (binderName x.text pos, t) :: acc
          | none => acc
        | _, _ => acc
      else if s.prod == "give_stmt" then
        deliveryTypes f pos s acc (expr env)
      else if s.prod == "for_stmt" then
        match (s.kids.find? (·.prod == "for_binding")).map fun (b : Tree) => b.kids.filter (·.prod == "atom") with
        | some (lo :: _) =>
          match atomTyWith field env lo with
          | some t =>
            (bindsIn s 0).map (fun x => (binderName x (pos ++ [0]), t)) ++
              [(hiddenName "lower" pos, t), (hiddenName "upper" pos, t)] ++ acc
          | none => acc
        | _ => acc
      else acc
    | none => acc

def bindingPositions (f : SourceFn) : List SPos :=
  positionsIn ((f.body.map (·.tokens.length)).sum + 1) f.body []

/-- The type of each binding of a function, by its root: its parameters,
then, statement by statement, each `let`'s initializer's type, or that of the
first expression delivered to it, and a counted loop's binder and captures the
lower endpoint's. The site reader supplies the bindings inside each block. -/
def bindingsWith (f : SourceFn) (params : List (String × MT)) (field : MT → String → Option (Nat × MT))
    (expr : List (String × MT) → Tree → Option MT)
    (inside : List (String × MT) → SPos → Tree → List (String × MT) := fun _ _ _ => []) : List (String × MT) :=
  (bindingPositions f).foldl (bindingStep f field expr inside) params

def secondCasePlaceTy := placeTyWith secondCaseRelSetting.field

def secondCaseAtomTy := atomTyWith secondCaseRelSetting.field

def secondCaseExprTyIn (prm : RowParams) (src : Source) :=
  exprTyWith prm src secondCaseRelSetting.field (firstCaseExprTyIn prm src) fun g =>
    (secondCaseResult src g).map fun (_, t) => MT.owned t

def secondCaseBindings (src : Source) (f : SourceFn) (prm : RowParams := secondCaseParams) : List (String × MT) :=
  bindingsWith f ((secondCaseParamTys src f.name).map fun (x, t, _) => (x, t))
    secondCaseRelSetting.field (secondCaseExprTyIn prm src)

/-- The type of an expression at a position of a function. -/
def secondCaseExprTy (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (e : Tree) : Option MT :=
  let tys := secondCaseBindings src f prm
  secondCaseExprTyIn prm src ((scopeAt f pos).filterMap fun (n, b) => (List.lookup b tys).map (n, ·)) e

/-- Whether `array_filled`'s row has a result at every value of its operand's
type: its type arguments read, and the operand is of the element type. -/
def arrayFilledReads (st : State secondCaseStateSetting) (targs args : List String) : Bool :=
  match targs, args, args.head?.bind fun x => st.tyOf (st.canon x) with
  | [t, n], [_], some ty =>
    match (intSuffixes.find? (·.1 == t)).map (·.2), (arrayCount n).val with
    | some (b, s), some _ => ty.isInt b s
    | _, _ => false
  | _, _, _ => false

/-- What the operation table says of a row's act: `array_filled` has a result
at every value of its element type, and every other row is an occurrence of
the table. -/
def secondCaseRowReading (st : State secondCaseStateSetting) (r : String) (args : List String) : Option RowReading :=
  if (rowKeyParts r).1 == "array_filled" then
    if arrayFilledReads st (rowKeyParts r).2 args then some .always else none
  else (readOccurrence MT.ownedTy? st r args).map (.occurrence (Inventory.of []) [])

/-- What the symbolic code of the program, or of a variant of its source,
reads of typing and of its declarations. -/
def secondCaseStateParams (src : Source) : SourceStateParams secondCaseStateSetting where
  entry f := do
    let contract ← secondCaseContract src f.name
    return { fn := f.name, params := secondCaseParamTys src f.name, contract, ctx := {} }
  declared := secondCaseDeclared src
  litTy := firstCaseLitTy
  exprTy := secondCaseExprTy secondCaseParams src
  refOf := firstCaseRefOf
  stateOf := fun _ => none
  headerInvariants _ _ := []
  localInvariant _ _ := none
  separation _ _ := none
  rowReading := secondCaseRowReading

/-- Part L8's symbolic code of a source under the rows' parameters: the
program's, or a variant's the fixtures and statements compare it with. -/
def secondCaseSymOf (src : Source) : SrcCode secondCaseStateSetting :=
  srcCode secondCaseParams (secondCaseStateParams src) src

/-- The program's symbolic code. -/
def secondCaseSym : SrcCode secondCaseStateSetting := secondCaseSymOf secondCaseSource

end Kernel
