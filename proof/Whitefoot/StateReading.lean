import Whitefoot.StateSource
import Whitefoot.DeclaredInvariants
import Whitefoot.Front

/-!
# A reading of the records that is true of them

Part L8 builds the symbolic code from a source, the rows' parameters and what
the parts that type the source give (`SourceStateParams`), in a setting that
gives the operation table and the type properties. Each is a parameter, so a
proof about the states of a program takes that they are read from its records
as chapters 3 to 6, 9 and 10 state them. `StateReading` says so. Acceptance
takes none of it: a reader that misreads a record accepts what its judgments
accept, and `Fixtures/SafetyControls.lean` shows one that does and is unsafe.

`StateReadingProof.lean` proves it of the readings of the two whole programs.
-/

namespace Kernel

/-! ## What a source writes -/

/-- The contract a function's declaration writes [REL-3], where it has one
result. A function that writes no block has the empty contract; a block that
does not read gives none. -/
def writtenContract (decl : Tree) : Option Contract := do
  let f := readFn decl
  let [result] := f.results | none
  match decl.kids.find? (·.prod == "contract_block") with
  | some n => return (← RelRead.contractBlock n).contract f.params result
  | none => return { params := f.params, result, requires := [], ensures := [] }

/-- The roots the statements of a function introduce, each by its key: its
parameters, and at each position what the statement binds after it, inside
each of its blocks, and a counted loop's two captures. -/
def bindingRoots (f : SourceFn) : List String :=
  f.params ++ (fnPositions f).flatMap fun pos =>
    match stmtAt f.body pos with
    | some s =>
      (bindsAfter s).map (binderName · pos) ++
        ((List.range (blocksOf s).length).flatMap fun k => (bindsIn s k).map (binderName · (pos ++ [k]))) ++
        (if s.stmt.prod == "for_stmt" then countedCaptures pos else [])
    | none => []

/-- The statements of a function by their positions. -/
def statementsOf (f : SourceFn) : List (SPos × Tree) :=
  (fnPositions f).filterMap fun pos => (stmtAt f.body pos).map (pos, ·)

/-- The expressions a function writes, each at the position of its
statement. -/
def expressionsOf (f : SourceFn) : List (SPos × Tree) :=
  (statementsOf f).flatMap fun (pos, s) => (s.own.filter (·.prod == "expr")).map (pos, ·)

/-- The expression an ordinary `let` gives the root `b`, with its position. -/
def initializerOf (f : SourceFn) (b : String) : Option (SPos × Tree) :=
  (statementsOf f).findSome? fun (pos, s0) =>
    let s := s0.stmt
    match s.prod == "let_stmt", s.kids, s.kids.find? (·.prod == "ordinary_let_rhs") with
    | true, _ :: .leaf x :: _, some rhs =>
      if binderName x.text pos == b then (rhs.kids.find? (·.prod == "expr")).map (pos, ·) else none
    | _, _, _ => none

section Types

variable {σ : StateSetting}

/-- The type the declarations and TYPE-5 give an expression at a position,
where one of them fixes it: a comparison's and a truth row's is `Bool`; any
other infix row's its left operand's [OP-17]; a call's its callee's declared
result [CALL-6]; a literal's its spelling's; and a read of a whole binding's
the parameter's declared type or its initializer's. -/
def writtenType (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pos : SPos) (e : Tree) :
    Option (Option σ.Ty) :=
  match e.kids with
  | [a, .node "infix_tail" (op :: _)] =>
    if op.prod == "compare_op" then some (some σ.truth) else some (sp.exprTy f pos (.node "expr" [a]))
  | [.node "truth_apply" _] => some (some σ.truth)
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .function g | .operation g => (sp.declared g).map fun d => some d.resultTy
    | _ => none
  | [.node "atom" [.leaf t]] =>
    match literalValue t with
    | .ok v => some (sp.litTy v)
    | .error _ => none
  | [.node "atom" [.node "place" [.node "pbase" [.leaf x]]]] => do
    let b ← (scopeAt f pos).lookup x.text
    match (sp.entry f).bind fun sig => sig.params.find? (·.1 == b) with
    | some (_, ty, _) => return some ty
    | none =>
      let (q, e') ← initializerOf f b
      return sp.exprTy f q e'
  | _ => none

/-- A header invariant with each last step that names a measure read as one
(`Rel.measures`). -/
def HeaderInvariant.measures (σ : RelSetting) (tyOf : String → Option σ.Ty) : HeaderInvariant → HeaderInvariant
  | .rel n r => .rel n (r.measures σ tyOf)
  | .range c => .range (c.measures σ tyOf)

/-- The same of a certificate's step. -/
def ProofUse.measures (σ : RelSetting) (tyOf : String → Option σ.Ty) : ProofUse → ProofUse
  | .cmp op a b => .cmp op (a.measures σ tyOf) (b.measures σ tyOf)
  | .named n args => .named n (args.map (Term.measures σ tyOf))
  | .scaled m op a b => .scaled m op (a.measures σ tyOf) (b.measures σ tyOf)

/-- The same of an invariant statement. -/
def LocalInvariant.measures (σ : RelSetting) (tyOf : String → Option σ.Ty) (i : LocalInvariant) : LocalInvariant :=
  { i with rel := i.rel.measures σ tyOf, certificate := i.certificate.map (·.map (ProofUse.measures σ tyOf)) }

/-! ## The condition -/

/-- The parameters and the setting of a symbolic code are read from the
source and the operation table the rows run. `bound` is what the store's
named constants hold at the start of an execution.

- `operation`: the setting applies a row as the rows do [OP-17].
- `occurrence`, `always`: what `rowReading` says of an act is the table's
  occurrence at the operands' types, or a row that has a result at every value
  of the operands' types.
- `derived`, `functions`, `keys`, `functionKeys`: each declaration is an item
  of a tree its record derives [GRAM-2], each function is a declaration's
  reading, and no two functions and no two bindings of one function have one
  key.
- `entry`, `contract`, `declared`: each function is entered with its declared
  parameters and written contract, and a call of it reads the same
  [FN-1, REL-3, CALL-6].
- `literals`, `types`: a literal is a value of the type it is given, and an
  expression has the type its declarations fix.
- `references`, `states`: a reference to a type refers to that type, and the
  type of an object's state is given of a handle's type alone [SHARE-1].
- `carried`: the types carry an invariant only where a struct declares one,
  and each struct's invariants read [INV-2].
- `headers`, `locals`: a loop's header has the invariants it writes, and a
  statement is a local invariant exactly where it is written as one
  [REL-1, GRAM-13].
- `constants`: a constant folded to an integer is bound to it at the start
  [CONST-2]. -/
structure StateReading (src : Source) (prm : RowParams) (sp : SourceStateParams σ)
    (bound : List (String × Owned)) : Prop where
  operation : ∀ (r : String) (ws : List Owned),
    σ.apply r ws = (prm.operation (rowKeyParts r).1 (rowKeyParts r).2 ws).toOption
  occurrence : ∃ ownTy : σ.Ty → Option Ty,
    (∀ (t : σ.Ty) (bits : Nat) (signed : Bool) (w : Owned), ownTy t = some (.int bits signed) →
      σ.typed w t = true → ∃ z, w = .int bits signed z) ∧
    ∀ (st : State σ) (r : String) (args : List String) (inv : Inventory) (bounds : List Bound) (occ : Occurrence),
      sp.rowReading st r args = some (.occurrence inv bounds occ) → readOccurrence ownTy st r args = some occ
  always : ∀ (st : State σ) (r : String) (args : List String), sp.rowReading st r args = some .always →
    ∀ ws : List Owned, ws.length = args.length →
      (∀ x w, (x, w) ∈ args.zip ws → ∃ t, st.tyOf (st.canon x) = some t ∧ σ.typed w t = true) →
      (σ.apply r ws).isSome = true
  derived : ∀ d ∈ src.decls, ∃ (kind : RecordKind) (bs : Bytes) (tree : Tree) (toks : List Tok),
    judgeRecord kind bs = .derived tree toks ∧ ∃ item ∈ tree.kids, d ∈ item.kids
  functions : ∀ f ∈ src.fns, ∃ d ∈ src.decls, d.prod = "fn_decl" ∧ readFn d = f
  functionKeys : (src.fns.map (·.name)).Nodup
  keys : ∀ f ∈ src.fns, (bindingRoots f).Nodup
  entry : ∀ f ∈ src.fns, ∃ sig, sp.entry f = some sig ∧ sig.fn = f.name ∧
    sig.params.map (·.1) = f.params ∧ ∀ p ∈ sig.params, p.2.2 = f.refParams.contains p.1
  contract : ∀ d ∈ src.decls, d.prod = "fn_decl" → (readFn d).results.length = 1 →
    (sp.entry (readFn d)).map (·.contract) = writtenContract d ∧ (writtenContract d).isSome = true
  declared : ∀ f ∈ src.fns, ∀ d, sp.declared f.name = some d → ∃ sig, sp.entry f = some sig ∧
    d.params = f.params ∧ d.contract = sig.contract ∧
    d.ctx.params = sig.params.map (fun (x, ty, _) => (x, ty)) ∧ d.ctx.results.map (·.2) = [d.resultTy]
  literals : ∀ d ∈ src.decls, ∀ t ∈ d.tokens, ∀ (v : Owned) (ty : σ.Ty),
    literalValue t = .ok v → sp.litTy v = some ty → σ.typed v ty = true
  types : ∀ f ∈ src.fns, ∀ x ∈ expressionsOf f, ∀ ty,
    writtenType prm sp src f x.1 x.2 = some ty → sp.exprTy f x.1 x.2 = ty
  references : ∀ t u : σ.Ty, sp.refOf t = some u → σ.referent u = some t
  states : ∀ t u : σ.Ty, sp.stateOf t = some u → ∀ w, σ.typed w t = true → ∃ o, w = .handle o
  carried : (∀ d ∈ src.decls, (writtenInvariants d).isSome = true) ∧
    ((∀ d ∈ src.decls, writtenInvariants d = some []) → ∀ t : σ.Ty, σ.carries t = [])
  headers : ∀ f ∈ src.fns, ∀ x ∈ statementsOf f, ∃ (hs : List HeaderInvariant) (tyOf : String → Option σ.Ty),
    (x.2.stmt.kids.filter (·.prod == "header_invariant")).mapM RelRead.headerInvariant = some hs ∧
      sp.headerInvariants f x.1 = hs.map (HeaderInvariant.measures σ.toRelSetting tyOf)
  locals : ∀ f ∈ src.fns, ∀ x ∈ statementsOf f,
    if x.2.stmt.prod = "invariant_stmt" then
      ∃ (i : LocalInvariant) (tyOf : String → Option σ.Ty), RelRead.localInvariant x.2.stmt = some i ∧
        sp.localInvariant f x.1 = some (i.measures σ.toRelSetting tyOf)
    else sp.localInvariant f x.1 = none
  constants : ∀ (x : String) (ty : σ.Ty) (z : Int), σ.constant x = some (ty, some z) →
    ∃ bits signed, (x, Owned.int bits signed z) ∈ bound ∧ σ.typed (.int bits signed z) ty = true

end Types

end Kernel
