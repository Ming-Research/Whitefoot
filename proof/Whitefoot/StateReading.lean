module

public import Whitefoot.OperandIntervals
public import Whitefoot.Arrivals
public import Whitefoot.RowExpressions
public import Whitefoot.StateRows
public import Whitefoot.StatePlaces
public import Whitefoot.DeclaredInvariants
public import Whitefoot.Front
public import Whitefoot.StuckOwners
public import Whitefoot.ReadTrees
public import Whitefoot.ObligationProblem.Theory
public import Whitefoot.BorrowRoots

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

@[expose] public section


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

/-- The type of a name a clause reads: one of `names`, or a named constant or
const generic [REL-5]. -/
def namesTy (σ : RelSetting) (names : List (String × σ.Ty)) (x : String) : Option σ.Ty :=
  match names.lookup x with
  | some ty => some ty
  | none => (σ.constant x).map (·.1)

/-- The names a postcondition's route binds, each with the type of the payload
field it stands for, `result` being the result's type [REL-3]. -/
def Route.names (σ : RelSetting) (result : Option σ.Ty) (rt : Route) : List (String × σ.Ty) :=
  rt.binds.filterMap fun b =>
    (result.bind fun ty => σ.payloadField ty rt.variant b.field).map fun p => (b.bound, p.2)

/-- A contract with each last step of a read that names a measure read as one
(`Stated.measures`). The names of its clauses have the types of the
function's signature: its parameters `params`, its result, in the
postconditions alone, and what a route binds. -/
def Contract.measures (σ : RelSetting) (params : List (String × σ.Ty)) (result : Option σ.Ty) (c : Contract) :
    Contract :=
  { c with
    requires := c.requires.map (Stated.measures σ (namesTy σ params))
    ensures := c.ensures.map fun e =>
      let routed := match e.route with
        | some rt => rt.names σ result
        | none => []
      let names := routed ++ params ++ (result.map fun ty => (c.result, ty)).toList
      { e with body := e.body.measures σ (namesTy σ names) } }

section Types

variable {σ : StateSetting}

/-- The contract a function's declaration writes, its measures read by the
types with which the function is entered and declared. -/
def readContract (sp : SourceStateParams σ) (decl : Tree) : Option Contract :=
  (writtenContract decl).bind fun c => (sp.entry (readFn decl)).map fun sig =>
    c.measures σ.toRelSetting (sig.params.map fun (x, ty, _) => (x, ty))
      ((sp.declared (readFn decl).name).map (·.resultTy))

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

/-- The same of a separation certificate. -/
def SeparationCertificate.measures (σ : RelSetting) (tyOf : String → Option σ.Ty) (c : SeparationCertificate) :
    SeparationCertificate :=
  { c with steps := c.steps.map (ProofUse.measures σ tyOf) }

/-! ## The invariants of a body [REL-1, STATE-5] -/

/-- Each binding of a function by its key, with the type the source fixes: a
parameter's its entry's, any other's its form's (`introduced`). These are the
types `TypesRead.expressions` gives the bindings. -/
def bindingTypes (src : Source) (prm : RowParams) (sp : SourceStateParams σ) (f : SourceFn) :
    List (String × Option σ.Ty) :=
  (((sp.entry f).map (·.params)).getD []).map (fun (x, ty, _) => (x, some ty)) ++
    (statementsOf f).flatMap fun (pos, s) => introduced prm sp src f pos s

/-- The type of a name a relation in a function's body reads, `scope` being the
bindings in scope there by source name: its binding's, or a named constant's
or const generic's where no binding has the name [REL-5]. -/
def scopeNameTy (src : Source) (prm : RowParams) (sp : SourceStateParams σ) (f : SourceFn)
    (scope : List (String × String)) (x : String) : Option σ.Ty :=
  match scope.lookup x with
  | some key => ((bindingTypes src prm sp f).lookup key).join
  | none => (σ.constant x).map (·.1)

/-- The bindings in scope at the header of the loop `s0` at `pos`: a counted
loop's binder, then those in scope at the loop [GRAM-13, STATE-5]. -/
def headerScope (f : SourceFn) (pos : SPos) (s0 : Tree) : List (String × String) :=
  boundIn s0 0 (pos ++ [0]) ++ scopeAt f pos

/-- Each loop's header has the invariants it writes, their measures read by the
types of the names in scope there. -/
def HeadersRead (src : Source) (prm : RowParams) (sp : SourceStateParams σ) : Prop :=
  ∀ f ∈ src.fns, ∀ x ∈ statementsOf f, ∃ hs : List HeaderInvariant,
    (x.2.stmt.kids.filter (·.prod == "header_invariant")).mapM RelRead.headerInvariant = some hs ∧
      sp.headerInvariants f x.1 =
        hs.map (HeaderInvariant.measures σ.toRelSetting (scopeNameTy src prm sp f (headerScope f x.1 x.2)))

/-- A statement is a local invariant exactly where it is written as one, its
measures read by the types of the names in scope there. -/
def LocalsRead (src : Source) (prm : RowParams) (sp : SourceStateParams σ) : Prop :=
  ∀ f ∈ src.fns, ∀ x ∈ statementsOf f,
    if x.2.stmt.prod = "invariant_stmt" then
      ∃ i : LocalInvariant, RelRead.localInvariant x.2.stmt = some i ∧
        sp.localInvariant f x.1 = some (i.measures σ.toRelSetting (scopeNameTy src prm sp f (scopeAt f x.1)))
    else sp.localInvariant f x.1 = none

/-- The type of a name a step of the separation certificate `c` of the loop
`s0` at `pos` reads: each of the certificate's two names stands for a value of
the binder [PAR-3], a `u64` [GRAM-13], and any other name has its type at the
loop's header. -/
def separationNameTy (src : Source) (prm : RowParams) (sp : SourceStateParams σ) (f : SourceFn) (pos : SPos)
    (s0 : Tree) (c : SeparationCertificate) (x : String) : Option σ.Ty :=
  if x == c.lower || x == c.higher then some (σ.int 64 false)
  else scopeNameTy src prm sp f (headerScope f pos s0) x

/-- A loop has a separation certificate exactly where its statement writes one,
the measures its steps name read by the types of the names in scope there. -/
def SeparationsRead (src : Source) (prm : RowParams) (sp : SourceStateParams σ) : Prop :=
  ∀ f ∈ src.fns, ∀ x ∈ statementsOf f,
    match x.2.stmt.kids.find? (·.prod == "apart_clause") with
    | some n => ∃ c : SeparationCertificate, RelRead.apartClause n = some c ∧
        sp.separation f x.1 = some (c.measures σ.toRelSetting (separationNameTy src prm sp f x.1 x.2 c))
    | none => sp.separation f x.1 = none

/-! ## The bindings whose referent the source fixes [REF-1, OWN-1] -/

/-- Whether a place at a position starts from the referent of its base, where
the base is a binding whose referent the source fixes. -/
def throughReferent (f : SourceFn) (pos : SPos) (p : Tree) : Bool :=
  match p.kids with
  | .node "pbase" [.leaf x] :: steps => ((scopeAt f pos).lookup x.text).all fun r =>
      !knownReference f r || (steps.take 1).any isReferentStep
  | _ => true

/-- Whether a borrowed place is the whole run a reference parameter is of,
through the parameter or a copy of it. -/
def borrowsRun (f : SourceFn) (pos : SPos) (p : Tree) : Bool :=
  match p.kids with
  | [.node "pbase" [.leaf x], s] => isReferentStep s && ((scopeAt f pos).lookup x.text).any fun r =>
      (referentAt f pos r).any fun root => f.rangeParams.any (referentName · == root)
  | _ => false

/-- Whether an expression at a position takes no value from such a binding but
a copy of its reference: the binding is read whole, neither moved nor borrowed,
and any other place based on it starts from its referent. The referent is
borrowed whole only where it is no run. -/
def copiesReferences (f : SourceFn) (pos : SPos) (e : Tree) : Bool :=
  match e.kids with
  | [.node "atom" [.node "borrow_expr" [_, p]]] => throughReferent f pos p && !borrowsRun f pos p
  | [.node "atom" [.leaf _, p]] => throughReferent f pos p
  | [.node "atom" [p]] => p.kids.length == 1 || throughReferent f pos p
  | _ => true

/-- Whether each expression of a function's body does, the `move` of the value
a destructuring takes apart among them (`rowExprs`). -/
def referencesCopied (f : SourceFn) : Bool :=
  (typedExprs f).all (fun x => copiesReferences f x.1 x.2) &&
    (statementsOf f).all fun x => (rowExprs x.2.stmt).all (copiesReferences f x.1)

/-- A binding whose referent the source fixes holds the reference it was bound
with wherever it is in scope.

- `used`: the body may pass the reference, bind an alias or go through it
  to its referent [REF-1]. The binding has a reference kind [TYPE-8] and
  supplies no own-mode root for a consumption [OWN-1]. The binding itself
  cannot be borrowed [REF-1]. A run is only the base of a subscript, a range
  or a measure, so no borrow is of the whole of one [TYPE-7].
- `released`: no edge releases it, since a reference owns nothing [STOR-3].
- `stored`: no borrow starts at a reference variable, one whose referent the
  source does not fix included, without going through its referent [REF-1]. -/
structure ReferencesRead (src : Source) (prm : RowParams) : Prop where
  used : ∀ f ∈ src.fns, referencesCopied f = true
  released : ∀ f ∈ src.fns, ∀ (pt : SourcePt) (gone : List String), pt.fn = f.name →
    ∀ r ∈ releasedRoots prm pt gone, knownReference f r = false
  stored : BorrowsStorage src prm

/-! ## The operation table's queries -/

/-- A setting's domain queries are the operation table's [REL-1, OP-17], where
`ownTy` gives the operation table's type of a type of the setting: its integer
types and the types it names are the table's, and a query's value at types and
values is the table's row's at the same. -/
structure QueriesRead (σ : RelSetting) (ownTy : σ.Ty → Option Ty) : Prop where
  ints : ∀ (bits : Nat) (signed : Bool), ownTy (σ.int bits signed) = some (.int bits signed)
  named : ∀ {n : String} {T : σ.Ty} {t : Ty}, σ.named n = some T → ownTy T = some t → numTyNamed? n = some t
  value : ∀ {q : String} {ts tys : List σ.Ty} {vs : List Val} {v : Val}, σ.rowValue q ts tys vs = some v →
    ∃ ts' tys', ts.mapM ownTy = some ts' ∧ tys.mapM ownTy = some tys' ∧ opRowValue q ts' tys' vs = some v

/-! ## A range parameter's elements -/

/-- An ordinary range parameter's version lists its elements directly [REF-4].
For selected map entries the capture gives the place at each offset [OP-4]. -/
def EntrySig.ListsRuns (sig : EntrySig σ) : Prop :=
  ∀ x t ty, (x, t, true) ∈ sig.params → (sig.ranges.lookup x).isSome = true → σ.referent t = some ty →
    σ.entryElement ty = none → ∀ (V : Owned) (z : Int), 0 ≤ z → z.toNat < V.partCount →
      (σ.slot ty V z).map (σ.toRelSetting.slotPath ty) = some [z.toNat]

/-! ## The arguments of a call -/

/-- Each call of a source function that a statement's row evaluates writes one
argument for each parameter [GRAM-8]. -/
def ArgumentsWritten (src : Source) (prm : RowParams) : Prop :=
  ∀ f ∈ src.fns, ∀ x ∈ statementsOf f, ∀ e ∈ rowExprs x.2.stmt, ∀ ck, e.kids = [.node "call" ck] →
    ∀ name g, resolveCall prm src (.node "call" ck) = .function name → src.fn? name = some g →
      (callArgs ck).length = g.params.length

/-! ## Calls of supplied instances -/

/-- The expression evaluated at this point of the source. A list stage
uses its current item, including the rewrite after a part move. For an
ordinary statement the held row itself only moves the owner, and the
rewritten statement evaluates its call at `afterPartMove`. -/
def InstanceExpression (prm : RowParams) (src : Source) (pt : SourcePt) (pi : PosInfo)
    (marked : Option String) (e : Tree) : Prop :=
  match listStage? prm src pt.fn pi.stmt pt.phase with
  | some (es, i, second) => marked = none ∧ DescribeProof.listedExpr pi.scope es i second = some e
  | none =>
    ∃ stmt, (pt.phase = 0 ∧ partMove? pi.scope pi.stmt = none ∧ stmt = pi.stmt ∨
      pt.phase = afterPartMove ∧ ∃ m, partMove? pi.scope pi.stmt = some m ∧ stmt = m.stmt) ∧
      (marked = none ∧ DescribeProof.RowCall stmt e ∨ marked = some "spawn" ∧ DescribeProof.RowStart stmt e)

/-- A call or start of a library or host instance writes one argument per
parameter [GRAM-8]. Compare before pairing names with operands, even if an
operand stops the row before it can pass the arguments. -/
def InstanceArgumentsWritten (src : Source) (prm : RowParams) : Prop :=
  ∀ ⦃pt : SourcePt⦄ ⦃f : SourceFn⦄ ⦃pi : PosInfo⦄ ⦃marked : Option String⦄ ⦃e : Tree⦄
    ⦃t : CallTarget⦄ ⦃as : List Tree⦄, src.fn? pt.fn = some f → posInfo f pt.pos = some pi →
      InstanceExpression prm src pt pi marked e → instanceOf? prm src pt.fn marked e = some (t, as) →
      as.length = t.params.length

/-- Each result of a library or host function that a call names is the field of
its index in the type of the value the call returns [FN-1]. The function has no
body in the source, so `PlacesRead.lists`, which reads the names from a
function's own, does not cover it. A list of one result is that value. -/
def InstanceResultsRead (src : Source) (prm : RowParams) (sp : SourceStateParams σ) : Prop :=
  ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, ∀ (t : CallTarget) (as : List Tree) (d : DeclaredFn σ),
    instanceOf? prm src f.name none x.2 = some (t, as) → sp.declared t.name = some d → d.ctx.results.length ≠ 1 →
      ∀ (k : Nat) (r : String), (d.ctx.results.map (·.1))[k]? = some r → (σ.field d.resultTy r).map (·.1) = some k

/-! ## The parts a statement moves -/

/-- The atoms that the subscripts of the place an operand borrows write: each
offset, and each end of a range. -/
def offsetsOf (a : Tree) : List Tree :=
  match a.kids with
  | [.node "borrow_expr" [_, .node "place" (_ :: steps)]] =>
    steps.flatMap fun step =>
      match step.kids with
      | _ :: .node "atom" ks :: rest =>
        .node "atom" ks :: (match rest with
          | .node "range_tail" [_, hi] :: _ => [hi]
          | _ => [])
      | _ => []
  | _ => []

/-- Number the original arguments before extracting the offset atoms.
Range endpoints and later subscripts keep the same supplier. -/
def borrowOccurrences (args : List Tree) : List (Nat × Tree) :=
  args.zipIdx.flatMap fun (a, i) => (offsetsOf a).map (i, ·)

theorem mem_borrowOccurrences {args : List Tree} {i : Nat} {t : Tree} :
    (i, t) ∈ borrowOccurrences args ↔ ∃ a, args[i]? = some a ∧ t ∈ offsetsOf a := by
  unfold borrowOccurrences
  constructor
  · intro h
    obtain ⟨⟨a, j⟩, arg, inside⟩ := List.mem_flatMap.mp h
    obtain ⟨u, mem, eq⟩ := List.mem_map.mp inside
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨a, List.mk_mem_zipIdx_iff_getElem?.mp arg, mem⟩
  · rintro ⟨a, arg, mem⟩
    exact List.mem_flatMap.mpr ⟨(a, i), List.mk_mem_zipIdx_iff_getElem?.mpr arg,
      List.mem_map.mpr ⟨t, mem, rfl⟩⟩

/-- What the row at `phase` evaluates before holding: the statement, or a return of the one
item a list's stage evaluates, with the stage after that item's parts are moved out. -/
def writtenSource (prm : RowParams) (src : Source) (caller : String) (stmt : Tree) (phase : Nat) :
    Option (Tree × Option Nat) :=
  match listStage? prm src caller stmt 0 with
  | none => some (stmt, none)
  | some _ => do
    let (es, i, second) ← listStage? prm src caller stmt phase
    let e ← es[i]?
    if phase == (if second then 21 + 2 * i else if i == 0 then 0 else 20 + 2 * i) then
      some (Tree.node "return_stmt" [e], some (21 + 2 * i))
    else none

/-- Whether the row at `phase` evaluates `written`, the one expression of `original`, as
`expr`: unchanged, or with the parts moved out before it held. -/
def evaluatesWritten (prm : RowParams) (src : Source) (fn : SourceFn) (pos : SPos) (phase : Nat)
    (expr original : Tree) (stage : Option Nat) (written : Tree) : Bool :=
  match partMove? (scopeAt fn pos) original with
  | none => phase != stage.getD afterPartMove && (stage.isSome || phase == 0) && written.same expr
  | some _ => phase == stage.getD afterPartMove &&
    ((heldRows prm src fn pos).find? fun row => row.1 == stage).any fun row =>
      match rowExprs row.2.stmt with
      | [generated] => generated.same expr && (row.2.written generated).same written
      | _ => false

/-- The expression before holding, for this exact evaluation row.
Select a return item before looking for its rewrite. In particular
phase 17 cannot use a rewrite of the entire return statement. -/
def writtenCallAt (prm : RowParams) (src : Source) (fn : SourceFn)
    (pos : SPos) (phase : Nat) (expr : Tree) : Option Tree := do
  let s ← stmtAt fn.body pos
  let (original, stage) ← writtenSource prm src fn.name s.stmt phase
  match rowExprs original with
  | [written] => if evaluatesWritten prm src fn pos phase expr original stage written then some written else none
  | _ => none

/-- Use the complete operand list, not the possibly truncated zip in
callOf. Check the declaration and the argument order before indexing. -/
def suppliedOperands (prm : RowParams) (src : Source) (callee : String)
    (written : Tree) : Option (List Tree) := do
  let (g, args) ← callOf prm src written
  if g.name == callee && args.map Prod.fst == g.params &&
      (operandsOf written).length == g.params.length then some (operandsOf written)
  else none

theorem suppliedOperands_at {prm : RowParams} {src : Source} {callee : String}
    {written : Tree} {args : List Tree} (found : suppliedOperands prm src callee written = some args) :
    ∃ g pairs, callOf prm src written = some (g, pairs) ∧ g.name = callee ∧
      pairs.map Prod.fst = g.params ∧ args.length = g.params.length ∧ args = operandsOf written := by
  unfold suppliedOperands at found
  obtain ⟨⟨g, pairs⟩, called, valid⟩ := Option.bind_eq_some_iff.mp found
  dsimp only at valid
  split at valid
  · rename_i checked
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    cases valid
    exact ⟨g, pairs, called, checked.1.1, checked.1.2, checked.2, rfl⟩
  · cases valid

/-- No subscript of the place an operand borrows moves a part of a binding, and
where the operand moves one itself, its place has no range step. -/
def directPart (a : Tree) : Bool :=
  ((offsetsOf a).all fun o => (movedPart? o).isNone) &&
    ((movedPart? a).isNone || match a.kids with
      | [.leaf _, .node _ (_ :: steps)] => steps.all fun step => !hasNode step.kids "range_tail"
      | _ => true)

/-- Each part of a binding that a statement moves is written as an operand of
it, and is a field: a consumption out of an element is refused [WIN-3], and an
offset is a `u64`, or names the bytes or the keys of a map [TYPE-12], so it has
nothing that a `move` could consume [OWN-16]. The first operand of an in-place
update is put back where it was taken, and is none of these [OP-12]. -/
def PartsMovedDirectly (src : Source) : Prop :=
  ∀ f ∈ src.fns, ∀ pos ∈ fnPositions f, ∀ s0, stmtAt f.body pos = some s0 → ∀ e ∈ rowExprs s0.stmt,
    ∀ a ∈ (operandsOf e).drop (updateOperands s0.stmt), directPart a = true

/-! ## The condition -/

/-- A struct declares an invariant. An enclosing type can carry it through
an owned part, such as an array element or an enum payload [INV-2].
Each carrier has no referent and its typed values are aggregates. -/
def StructCarriers (σ : StateSetting) : Prop :=
  ∀ t : σ.Ty, σ.carries t ≠ [] → σ.referent t = none ∧
    ∀ w, σ.typed w t = true → ∃ heap tag parts, w = .agg heap tag parts

/-- Route fields have internal names distinct from all constants of the
setting, including constants out of scope in this contract. A selected
route binds every field it lists, even one the clause never reads. -/
def RouteNamesApart (σ : StateSetting) (c : Contract) : Prop :=
  ∀ e ∈ c.ensures, ∀ rt, e.route = some rt → ∀ b ∈ rt.binds, (σ.constant b.bound).isNone = true

/-- What the facts a setting publishes of a row and of a measure's result
measure: a row's are the table's, and a measure's measures nothing. -/
structure StateProof.SourceCells (σ : StateSetting) : Prop where
  rows : σ.rowFacts = exactRowFacts
  measures : ∀ ty m t x, ∀ r ∈ σ.measureFacts ty m t (.name x), r.valueMeasures = []

/-- The parameters and the setting of a symbolic code are read from the
source and the operation table the rows run. `bound` is what the store's
named constants hold at the start of an execution.

- `table`, `operation`: at each value row of the operation table the rows run
  the table, and the setting applies a row as the rows do [OP-17].
- `instanceArguments`: a supplied instance takes all the written operands.
- `rowKeys`: where an expression the source types calls a row, the key the acts
  name the row by reads back as the row and the type arguments the call writes,
  so the setting applies the row the call runs [CALL-6].
- `instanceResults`: the results a supplied instance declares are the fields of
  its one value, in order.
- `parts`: a statement moves a part of a binding only as an operand of its own,
  and out of no element.
- `borrows`: no operand that a row, a construction or a run of elements takes the
  value of borrows a place: a row's operands have its types [OP-17], an aggregate
  holds no reference [TYPE-8], and an endpoint is a `u64` [REF-4]. A subscript is none
  of these, since a map takes a reference as its key [TYPE-12].
- `returned`: no expression of a return borrows a place, since a function returns
  owned values only [REF-3].
- `nullary`: a construction of a struct or variant without a field writes none
  [GRAM-8].
- `total`: a call that resolves to an operation a declaration names is a call
  of the declaration, which owes its requirements and applies no row
  (`declaredCall?`), so the operation has no Domain of its own to stop at: a
  row of the table is called through none, and no function of the source
  resolves to an operation [CALL-6, OP-7].
- `occurrence`, `always`: what `rowReading` says of an act is the table's
  occurrence at the operands' types, or a row that has a result at every value
  of the operands' types; and a domain atom over the same operands is the
  table's query of them (`QueriesRead`).
- `lengths`: a count up to a value a `u64` has is a value of `u64`, so that a
  run's length is one wherever an offset or an endpoint is past it [REF-4].
- `derived`, `functions`, `keys`, `functionKeys`: each declaration has the
  grammar's shape, over tokens the lexer forms and names the reader gives, none
  there twice (`Tree.Readable`) [GRAM-2, FN-6], each function is a declaration's reading,
  and no two functions and no two bindings of one function have one key.
- `entry`, `contract`, `declared`: each function is entered with its declared
  parameters, by value or by reference, and its written contract, each measure
  the contract names read as one by the types of the signature and the named
  constants (`readContract`) [TYPE-12]; a function of one result is declared,
  which gives the result's type; and a call of it reads the same [FN-1, REL-3,
  CALL-6].
- `listed`: at a formed entry the version of an ordinary range parameter
  lists its elements directly (`EntrySig.ListsRuns`) [REF-4].
- `routeNames`: a declaration's route binders and constants have distinct
  internal names (`RouteNamesApart`) [REL-5].
- `literals`: a literal is a value of the type it is given.
- `types`: the types of the parameters, the results, the bindings, the
  expressions and the objects' states are those the source writes
  (`TypesRead`, `StateTypes.lean`).
- `places`: the rows and the setting select the same places, fields, results
  and released bindings (`PlacesRead`, `StatePlaces.lean`).
- `rows`: the effect rows, the references to runs and the call graph are
  those the source writes, and what a declaration outside it promises holds of
  what the rows return (`RowsRead`, `StateRows.lean`).
- `known`: the body and its edges leave each binding whose referent the source
  fixes with the reference it was bound with (`ReferencesRead`) [OWN-1, REF-1].
- `references`, `states`: a reference to a type refers to that type, and the
  type of an object's state is given of a handle's type alone [SHARE-1].
- `carried`: the reader reads every declaration's invariants. If no struct
  declares an invariant, no type carries one [INV-2].
- `carriers`: a type carrying an invariant of its own or of an owned part
  has no referent and each of its typed values is an aggregate [INV-2, TYPE-2].
- `headers`, `locals`: a loop's header has the invariants it writes, and a
  statement is a local invariant exactly where it is written as one, each
  measure they name read as one by the types the program gives the names in
  scope there (`HeadersRead`, `LocalsRead`) [REL-1, GRAM-13].
- `separations`: a loop has a separation certificate exactly where its
  statement writes one, its measures read in the same way (`SeparationsRead`)
  [PAR-3].
- `constants`: a named constant is bound at the start to a value of its type,
  the integer it is folded to where it is folded to one, and its type is no
  reference's [CONST-2].
- `counts`: each value of `u64` is a value of the type a length is read at
  [MSR-1].
- `words`: a value of that type is one of `u64`, so that a loop's counter has
  the row of its update at each value it holds [GRAM-13].
- `step`: the 1 that a loop's update adds is a `u64` [GRAM-13].
- `arguments`: a call of a source function writes one argument for each
  parameter (`ArgumentsWritten`), so a row that pairs the two leaves no
  argument out [GRAM-8]. It speaks of source functions alone, and not of a
  prelude function or one a host module supplies. #2169 proves it of each
  accepted program.
- `integers`: an integer's value is of its own type alone, so that a clause
  given a literal for a name reads what the literal's node holds [TYPE-1].
- `unmeasured`: an integer's type has no measure [TYPE-12].
- `parameters`: a parameter's name is an IDENT, so it is no referent's name and
  none a statement declares (`referentBinding`, `declaredInBody`) [FORM-3].
- `required`: each type invariant that a function's entry takes as a
  requirement is one that a call of the function owes [REL-3].
- `cells`, `least`: the facts a state has of a row and of a measure, and the
  least bound of a form, are those the derivation reads (`SourceCells`,
  `ObligationProblem.sup`), so a fact's relation measures the source it is
  stated of and no other value [DER-1]. -/
structure StateReading (src : Source) (prm : RowParams) (sp : SourceStateParams σ)
    (bound : List (String × Owned)) : Prop where
  table : ∀ (row : String) (targs : List String) (ws : List Owned) (o : Op),
    OpFamily.ofSpelling? row = some (.op o) → prm.operation row targs ws = tableOperation row targs ws
  operation : ∀ (r : String) (ws : List Owned),
    σ.apply r ws = (prm.operation (rowKeyParts r).1 (rowKeyParts r).2 ws).toOption
  instanceArguments : InstanceArgumentsWritten src prm
  rowKeys : ∀ f ∈ src.fns, ∀ p ∈ typedExprs f, ∀ (ck : List Tree) (row : String), p.2.kids = [.node "call" ck] →
    resolveCall prm src (.node "call" ck) = .operation row →
      rowKeyParts (rowKeyOf row (callTargs ck)) = (row, callTargs ck)
  instanceResults : InstanceResultsRead src prm sp
  parts : PartsMovedDirectly src
  borrows : ∀ f ∈ src.fns, ∀ x ∈ typedExprs f,
    ∀ a ∈ valueOperands prm src x.2, borrowedOutright (atomExpr a) = none
  returned : ∀ f ∈ src.fns, ∀ x ∈ statementsOf f, x.2.stmt.prod = "return_stmt" →
    ∀ e ∈ x.2.stmt.kids.filter (·.prod == "expr"), borrowedOutright e = none
  nullary : ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, ∀ (ck : List Tree) (tag : Nat), x.2.kids = [.node "call" ck] →
    resolveCall prm src (.node "call" ck) = .construction tag [] → callArgs ck = []
  total : ∀ (path : List String) (row : String), prm.callee src path = .operation row →
    (sp.declared row).isSome = true → ∀ (targs : List String) (ws : List Owned) (why : String),
      prm.operation row targs ws = .error why → stuckOwner why ≠ some .operations
  occurrence : ∃ ownTy : σ.Ty → Option Ty,
    (∀ (t : σ.Ty) (bits : Nat) (signed : Bool) (w : Owned), ownTy t = some (.int bits signed) →
      σ.typed w t = true → ∃ z, w = .int bits signed z) ∧
    QueriesRead σ.toRelSetting ownTy ∧
    ∀ (st : State σ) (r : String) (args : List String) (inv : Inventory) (bounds : List Bound) (occ : Occurrence),
      sp.rowReading st r args = some (.occurrence inv bounds occ) →
        ∃ raw, readOccurrence ownTy st r args = some raw ∧ (occ = raw ∨ occ = withIntervals st args raw)
  always : ∀ (st : State σ) (r : String) (args : List String), sp.rowReading st r args = some .always →
    ∀ ws : List Owned, ws.length = args.length →
      (∀ x w, (x, w) ∈ args.zip ws → ∃ t, st.tyOf (st.canon x) = some t ∧ σ.typed w t = true) →
      (σ.apply r ws).isSome = true
  lengths : ∀ (n : Nat) (z : Int) (ty : σ.Ty), σ.typed (.int 64 false z) ty = true → (n : Int) ≤ z →
    typedHeld σ (.owned (.int 64 false n)) (σ.int 64 false) = true
  derived : ∀ d ∈ src.decls, d.Readable
  functions : ∀ f ∈ src.fns, ∃ d ∈ src.decls, d.prod = "fn_decl" ∧ readFn d = f
  functionKeys : (src.fns.map (·.name)).Nodup
  keys : ∀ f ∈ src.fns, (bindingRoots f).Nodup
  entry : ∀ f ∈ src.fns, ∃ sig, sp.entry f = some sig ∧ sig.fn = f.name ∧
    sig.params.map (·.1) = f.params ∧ ∀ p ∈ sig.params, p.2.2 = f.refParams.contains p.1
  contract : ∀ d ∈ src.decls, d.prod = "fn_decl" → (readFn d).results.length = 1 →
    (sp.entry (readFn d)).map (·.contract) = readContract sp d ∧ (writtenContract d).isSome = true ∧
      (sp.declared (readFn d).name).isSome = true
  declared : ∀ f ∈ src.fns, ∀ d, sp.declared f.name = some d → ∃ sig, sp.entry f = some sig ∧
    d.params = f.params ∧ d.contract = sig.contract ∧
    d.ctx.params = sig.params.map (fun (x, ty, _) => (x, ty)) ∧ d.ctx.results.map (·.2) = [d.resultTy]
  listed : ∀ f ∈ src.fns, ∀ sig, sp.entry f = some sig → sig.formed = true → sig.ListsRuns
  routeNames : ∀ name d, sp.declared name = some d → RouteNamesApart σ d.contract
  literals : ∀ d ∈ src.decls, ∀ t ∈ d.tokens, ∀ (v : Owned) (ty : σ.Ty),
    literalValue t = .ok v → sp.litTy v = some ty → σ.typed v ty = true
  types : TypesRead src prm sp
  places : PlacesRead src prm sp
  rows : RowsRead src prm sp
  known : ReferencesRead src prm
  references : ∀ t u : σ.Ty, sp.refOf t = some u → σ.referent u = some t
  states : ∀ t u : σ.Ty, sp.stateOf t = some u → ∀ w, σ.typed w t = true → ∃ o, w = .handle o
  carried : (∀ d ∈ src.decls, (writtenInvariants d).isSome = true) ∧
    ((∀ d ∈ src.decls, writtenInvariants d = some []) → ∀ t : σ.Ty, σ.carries t = [])
  carriers : StructCarriers σ
  headers : HeadersRead src prm sp
  locals : LocalsRead src prm sp
  separations : SeparationsRead src prm sp
  constants : ∀ (x : String) (ty : σ.Ty) (k : Option Int), σ.constant x = some (ty, k) →
    σ.referent ty = none ∧ ∃ w, (x, w) ∈ bound ∧ σ.typed w ty = true ∧
      ∀ z, k = some z → ∃ bits signed, w = .int bits signed z
  counts : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true
  words : ∀ z : Int, σ.typed (.int 64 false z) (σ.int 64 false) = true → inRange 64 false z = true
  step : sp.litTy (.int 64 false 1) = some (σ.int 64 false)
  arguments : ArgumentsWritten src prm
  integers : ∀ (bits : Nat) (signed : Bool) (z : Int) (ty : σ.Ty), σ.typed (.int bits signed z) ty = true →
    ty = σ.int bits signed
  unmeasured : ∀ (bits : Nat) (signed : Bool) (m : String) (w : Owned), σ.measure (σ.int bits signed) m w = none
  parameters : ∀ f ∈ src.fns, ∀ x ∈ f.params, referentBinding x = none ∧ declaredInBody x = false
  required : ∀ f ∈ src.fns, ∀ sig d, sp.entry f = some sig → sp.declared f.name = some d → ∀ x c,
    (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting sig.ctx →
      (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting d.ctx
  cells : StateProof.SourceCells σ
  least : σ.theorySup = ObligationProblem.sup σ.toRelSetting

end Types

end Kernel
