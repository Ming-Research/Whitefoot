import Whitefoot.Permission
import Whitefoot.SecondCaseState

/-!
# The types a source's overlap sites are read with

The second whole program's reading (`SecondCaseState.lean`) with the source's own
structs, their fields, fixed arrays and boxed runtime arrays. Each field and
element must itself have a type read here, so none can hide a shared handle. A type this file
does not read leaves a binding or a place without one, and the reading of a site
then refuses what depends on it.

Part L3 replaces this file (#762).
-/

namespace Kernel

/-! ## Types -/

/-- The type of a struct of the source. -/
def structTy (name : String) : Ty := .named (.program default name) [] [] []

/-- The name of the struct of the source a type is, if it is one. -/
def structOf? : MT → Option String
  | .owned (.named (.program _ name) [] [] []) => some name
  | _ => none

/-- The fields a struct of the source declares, each with its type's tokens. -/
def structFields (src : Source) (name : String) : Option (List (String × List String)) :=
  (src.decls.find? fun d => d.prod == "struct_decl" && typeName d.kids == name && !(d.kids.any (·.prod == "generics"))).map
    fun d => (d.kids.filter (·.prod == "field")).filterMap fun f =>
      (fieldName f).bind fun x => (f.kids.find? (·.prod == "type")).map fun t => (x, t.tokens.map (·.text))

/-- A full array whose length is stored in the value alone. -/
def runtimeArray (e : Ty) : Ty := Ty.prelude "Array" [e]

def boxedArray (e : Ty) : Ty := Ty.prelude "Box" [runtimeArray e]

/-- Both forms of Array select their elements from the same slots. -/
def siteElement? : MT → Option Ty
  | .owned (.named (.prelude "Array") [e] [] _) => some e
  | t => (arrayOf? t).map Prod.fst

/-- An array subscript or a subscript relative to a run. -/
def siteSubscript? (t : MT) : Option Ty :=
  (siteElement? t).orElse fun _ => runOf? t

/-- A slice preserves the run kind of its base, including a paged run. -/
def siteSlice? (t : MT) : Option MT :=
  (siteSubscript? t).map fun e => .owned (.run (isPagedRun t) e)

def siteInner? : MT → Option Ty
  | .owned t => (boxContent t).filter fun u => (siteElement? (.owned u)).isSome
  | _ => none

def siteLength (t : MT) (v : Owned) : Option Nat :=
  if (siteElement? t).isSome then v.arraySlots.map (·.length) else lengthOf? t v

/-- The type some tokens name that holds no shared handle: an integer type,
`Bool`, `unit`, an `Array` of such a type at a literal length, a boxed runtime array, or a struct of
the source whose fields all have such types. `fuel` bounds the nesting. -/
def plainTyOf (src : Source) : Nat → List String → Option Ty
  | 0, _ => none
  | fuel + 1, ts =>
    match ts with
    | [n] =>
      match structFields src n with
      | some fields => if fields.all fun x => (plainTyOf src fuel x.2).isSome then some (structTy n) else none
      | none => if (src.aliases.lookup n).isSome then none else firstCaseTyOf [n]
    | "Box" :: "<" :: "Array" :: "<" :: rest =>
      match rest.reverse with
      | ">" :: ">" :: e => (plainTyOf src fuel e.reverse).map boxedArray
      | _ => none
    | "Array" :: "<" :: rest =>
      match rest.reverse with
      | ">" :: n :: "," :: e =>
        match plainTyOf src fuel e.reverse, (arrayCount n).val with
        | some t, some k => some (arrayTy t k)
        | _, _ => none
      | _ => none
    | _ => none

/-- The nesting of types this file follows. -/
def typeFuel (src : Source) : Nat := src.structs.length + 8

/-- The type a type's tokens name. -/
def siteTyOf (src : Source) (ts : List String) : Option Ty :=
  (plainTyOf src (typeFuel src) ts).orElse fun _ => secondCaseTyOf src ts

/-- The position and the type of a field of a struct of the source. -/
def fieldTy? (src : Source) (t : MT) (f : String) : Option (Nat × MT) :=
  if f == "inner" && (siteInner? t).isSome then (siteInner? t).map fun u => (0, .owned u)
  else (structOf? t).bind fun name => (structFields src name).bind fun fields =>
    (fields.findIdx? (·.1 == f)).bind fun i =>
      (fields[i]?).bind fun x => (siteTyOf src x.2).map fun u => (i, .owned u)

/-- The steps to the fields of a struct of the source. -/
def fieldSteps (src : Source) (t : MT) : List (SStep × MT) :=
  if let some u := siteInner? t then [(.field "inner", .owned u)]
  else (((structOf? t).bind (structFields src)).getD []).filterMap fun x =>
    (siteTyOf src x.2).map fun u => (SStep.field x.1, .owned u)

/-- The type of the places below one of type `t` by steps of these forms. -/
def siteTyBelow (src : Source) : MT → List CellStep → Option MT
  | t, [] => some t
  | _, .length :: _ => none
  | t, .field i :: rest =>
    ((fieldSteps src t)[i]?).bind fun x => siteTyBelow src x.2 rest
  | t, _ :: rest => (siteElement? t).bind fun e => siteTyBelow src (.owned e) rest

/-- The most fields below one another in a value of a type. -/
def fieldDepth (src : Source) : Nat → MT → Nat
  | 0, _ => 0
  | fuel + 1, t => ((fieldSteps src t).map fun x => fieldDepth src fuel x.2 + 1).foldl max 0

/-- Whether a value is one of a type read here. -/
def siteTyped (src : Source) : Nat → Owned → MT → Bool
  | 0, _, _ => false
  | fuel + 1, v, t =>
    match siteInner? t, siteElement? t, structOf? t with
    | some u, _, _ => (unbox v).any fun w => siteTyped src fuel w (.owned u)
    | _, some e, _ => v.arraySlots.any fun ps =>
      (arrayOf? t).all (fun x => ps.length == x.2) && ps.toList.all fun p => p.any (siteTyped src fuel · (.owned e))
    | none, none, some name =>
      let tys := (((structFields src name).getD []).map fun x => siteTyOf src x.2)
      match v with
      | .agg false 0 ps =>
        ps.length == tys.length && (ps.toList.zip tys).all fun
          | (some w, some u) => siteTyped src fuel w (.owned u)
          | _ => false
      | _ => false
    | none, none, none => mtTyped v t

/-- What the relation language reads of a source's types: the second whole
program's, with the fields of the source's structs. -/
def siteRelSetting (src : Source) : RelSetting :=
  { secondCaseRelSetting with
    field := fieldTy? src
    element := fun t => (siteSubscript? t).map MT.owned
    slot := fun t v z => (siteLength t v).bind fun n => if 0 ≤ z ∧ z.toNat < n then some z.toNat else none
    hasMeasure := fun t m => m == "len" && ((siteElement? t).isSome || (runOf? t).isSome)
    measure := fun t m v => if m == "len" then (siteLength t v).map Int.ofNat else none }

/-- Use the prelude's boxed full-array layout in the machine and symbolic rows. -/
def siteOperation (row : String) (ts : List String) (vs : List Owned) : Except String Owned :=
  match row, ts, vs with
  | "box_array_filled", [_], [count, value] =>
    match u64Of? count with
    | some n => .ok (rebox (Prelude.arrayFilled n value))
    | none => .error "expected a u64 array count"
  | _, _, _ => secondCaseParams.operation row ts vs

/-! ## Typing -/

/-- The type the first `type` node among a node's children names. -/
def siteTypeAmong (src : Source) (kids : List Tree) : Option Ty :=
  (kids.find? fun k => k.prod == "type" || k.prod == "rtype").bind fun k =>
    let n := if k.prod == "rtype" then (k.kids.find? (·.prod == "type")).getD k else k
    siteTyOf src (n.tokens.map (·.text))

/-- A function's parameters with their modes and types, and whether each is a
reference parameter. -/
def siteParamTys (src : Source) (name : String) : List (String × MT × Bool) :=
  match (secondCaseDecl src name).bind fun (d : Tree) => d.kids.find? (·.prod == "param_list") with
  | some pl =>
    (pl.kids.filter (·.prod == "param")).filterMap fun p =>
      match p.kids with
      | .leaf x :: rest =>
        if hasLeaf rest "&" then
          ((secondCaseRefTy src rest).orElse fun _ => (siteTypeAmong src rest).map fun t => MT.ref (.one t)).map
            fun t => (x.text, t, true)
        else (siteTypeAmong src rest).map fun t => (x.text, MT.owned t, false)
      | _ => none
  | none => []

/-- A function's result: its binder and type. -/
def siteResult (src : Source) (name : String) : Option (String × Ty) :=
  (secondCaseDecl src name).bind fun d =>
    ((d.kids.filter (·.prod == "result_binding")).filterMap fun r =>
      match r.kids with
      | .leaf x :: rest => (siteTypeAmong src rest).map (x.text, ·)
      | _ => none).head?

/-- The type of a place, given the bindings in scope by source name. -/
def sitePlaceTy (src : Source) (env : List (String × MT)) (p : Tree) : Option MT :=
  match p.kids with
  | .node "pbase" [.leaf x] :: steps =>
    steps.foldl (fun t s =>
      t.bind fun t =>
        if isReferentStep s then secondCaseReferent t
        else
          match s.kids with
          | [.leaf _, .leaf f] =>
            if f.text == "len" && (siteElement? t).isSome then some (.owned (.int 64 false))
            else (fieldTy? src t f.text).map (·.2)
          | .leaf _ :: a :: more =>
            if a.prod != "atom" then none
            else if hasNode more "range_tail" then siteSlice? t
            else (siteSubscript? t).map MT.owned
          | _ => none) (List.lookup x.text env)
  | _ => none

/-- The type of an atom, given the bindings in scope by source name. -/
def siteAtomTy (src : Source) (env : List (String × MT)) (a : Tree) : Option MT :=
  match a.kids with
  | [.leaf t] =>
    match literalValue t with
    | .ok v => firstCaseLitTy v
    | .error _ => none
  | [.node "borrow_expr" [_, p]] =>
    (sitePlaceTy src env p).bind fun t =>
      match t with
      | .owned t => some (MT.ref (RefKind.ofReferent t))
      | .ref _ | .unread _ => none
  | [.leaf _, p] => sitePlaceTy src env p
  | [p] => sitePlaceTy src env p
  | _ => none

/-- The type `array_filled::<T, N>` gives [PRE-1]. -/
def filledTy (src : Source) (ck : List Tree) : Option Ty :=
  match (ck.find? (·.prod == "targs")).map fun ta => (ta.kids.filter (·.prod == "targ")).map fun a => a.tokens.map (·.text) with
  | some [t, [n]] =>
    match siteTyOf src t, (arrayCount n).val with
    | some u, some k => some (arrayTy u k)
    | _, _ => none
  | _ => none

/-- The type of an expression, given the bindings in scope by source name: a
construction of a struct of the source is of that struct, a call of a function
of the source of its result's type, and one of `array_filled` of the array it
names. -/
def siteExprTyIn (prm : RowParams) (src : Source) (env : List (String × MT)) (e : Tree) : Option MT :=
  match e.kids with
  | [a, .node "infix_tail" [op, _]] =>
    if op.prod == "compare_op" then some (MT.owned Ty.bool) else siteAtomTy src env a
  | [.node "atom" ak] => siteAtomTy src env (.node "atom" ak)
  | [.node "call" ck] =>
    let call := Tree.node "call" ck
    match resolveCall prm src call with
    | .construction tag fields =>
      if boolConstruction src call tag fields then some (.owned Ty.bool)
      else
        match src.expand (callPath call) with
        | [n] => if (structFields src n).isSome then (siteTyOf src [n]).map .owned else none
        | _ => none
    | .function g => (siteResult src g).map fun x => .owned x.2
    | .operation "array_filled" => (filledTy src ck).map .owned
    | .operation "box_array_filled" =>
      match callTargs ck with
      | [t] => (siteTyOf src [t]).map fun e => .owned (boxedArray e)
      | _ => none
    | .operation row =>
      let result := match (callArgs ck).mapM (fun (_, a) => (siteAtomTy src env a).bind MT.ownedTy?),
          (callTargs ck).mapM (fun t => firstCaseTyOf [t]) with
        | some tys, some targs => (opRowType (Inventory.of []) [] row targs tys).map MT.owned
        | _, _ => none
      result.orElse fun _ => secondCaseExprTyIn prm src env e
    | _ => none
  | _ => secondCaseExprTyIn prm src env e

/-- The type of each binding of a function, by its root: its parameters, then,
statement by statement, each `let`'s initializer's type, and a counted loop's
binder and captures the lower endpoint's. -/
def siteBindings (prm : RowParams) (src : Source) (f : SourceFn) : List (String × MT) :=
  let params := (siteParamTys src f.name).map fun (x, t, _) => (x, t)
  let depth := (f.body.map (·.tokens.length)).sum + 1
  (positionsIn depth f.body []).foldl (init := params) fun acc pos =>
    let env := (scopeAt f pos).filterMap fun (n, b) => (List.lookup b acc).map (n, ·)
    match stmtAt f.body pos with
    | some s0 =>
      let s := s0.stmt
      if s.prod == "let_stmt" then
        match s.kids, (s.kids.find? (·.prod == "ordinary_let_rhs")).bind fun (r : Tree) => r.kids.find? (·.prod == "expr") with
        | _ :: .leaf x :: _, some e =>
          match siteExprTyIn prm src env e with
          | some t => (binderName x.text pos, t) :: acc
          | none => acc
        | _, _ => acc
      else if s.prod == "give_stmt" then
        match enclosingInit f.body pos, (s.kids.find? (·.prod == "expr")).bind (siteExprTyIn prm src env) with
        | some (q, x), some t => if (List.lookup (binderName x q) acc).isSome then acc else (binderName x q, t) :: acc
        | _, _ => acc
      else if s.prod == "for_stmt" then
        match (s.kids.find? (·.prod == "for_binding")).map fun (b : Tree) => b.kids.filter (·.prod == "atom") with
        | some (lo :: _) =>
          match siteAtomTy src env lo with
          | some t =>
            (bindsIn s 0).map (fun x => (binderName x (pos ++ [0]), t)) ++
              [(hiddenName "lower" pos, t), (hiddenName "upper" pos, t)] ++ acc
          | none => acc
        | _ => acc
      else acc
    | none => acc

/-- The type of an expression at a position of a function. -/
def siteExprTy (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (e : Tree) : Option MT :=
  let tys := siteBindings prm src f
  siteExprTyIn prm src ((scopeAt f pos).filterMap fun (n, b) => (List.lookup b tys).map (n, ·)) e

end Kernel
