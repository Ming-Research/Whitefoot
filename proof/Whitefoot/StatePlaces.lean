module

public import Whitefoot.Delivery
public import Whitefoot.StateTypes

/-!
# The rows and a reading's setting select the same places

The machine finds the parts of a place by the rows' parameters
(`RowParams.step`, `.subscript`, `.measure`), and the symbolic state finds
them by its setting (`σ.field`, `.payloadField`, `.slot` below `.slotsPath`,
`.measure`). An act of the state describes the row's access only where both
select one place. `PlacesRead` says that they do, at each step of each place
the source writes, by the type the step's base has there; and so for the
other parts of a value the rows and the symbolic code find apart from each
other: a constructed, matched or destructured value's fields, a result list's
values, what a propagation passes on and the bindings an edge releases.

Where a parameter of the rows gives no answer, the row stops outside the
model, and nothing is asked. So a reading gives no subscript cell at a step
that selects an element of a run, which the rows take from the run itself
(`withElement`), and none at a base whose subscript selects no one slot. The
rows ask for a field, an arm's variant, a subscript cell and a measure by
where the source writes it, and the reader answers by the type there, so one
name may stand at different places of two types.
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting}

/-! ## A step -/

/-- The setting agrees with the rows on constants and on words stored at
nonempty paths below a value. An ordinary range reference carries its
length, so reading it selects no place. For a selection of `n` map entries,
the rows read the count at `[Layout.lengths, n]` in the map's read-only table.
A page count is that of the length stored below the container [TYPE-12]. -/
def MeasureSelects (σ : StateSetting) (t : σ.Ty) (m : String) : MeasureRead → Prop
  | .constant n => σ.hasMeasure t m = true ∧ ∀ w, σ.typed w t = true → σ.measure t m w = some (n : Int)
  | .word path => path ≠ [] ∧ σ.hasMeasure t m = true ∧ ∀ w, σ.typed w t = true →
      ∃ z, w.at? path = some (.int 64 false z) ∧ σ.measure t m w = some z
  | .pages path size => path ≠ [] ∧ σ.hasMeasure t m = true ∧ ∀ w, σ.typed w t = true →
      ∃ z : Nat, w.at? path = some (.int 64 false z) ∧ σ.measure t m w = some (pageCount size z : Int)
  | .elements | .entries => True

/-- The setting selects the slot of each offset below the length that a
subscript cell does, by the head and the capacity the value stores where the
cell reads them. -/
def SlotSelects (σ : StateSetting) (t : σ.Ty) (sub : Subscript) : Prop :=
  ∀ w, σ.typed w t = true → ∃ n h c : Nat, σ.measure t "len" w = some (n : Int) ∧
    (sub.reads = true → w.at? [Layout.head] = some (.int 64 false h) ∧ w.at? [Layout.cap] = some (.int 64 false c)) ∧
    (sub.reads = false → h = 0 ∧ c = 0) ∧
    ∀ z : Nat, z < n → ∃ k, σ.slot t w (z : Int) = some k ∧
      σ.toRelSetting.slotPath t k = Layout.slotPath (sub.slot h c z)

/-- What the rows' subscript cell at a bracketed step is of the type `t`: for a
range, the cell the setting forms runs of `t` with (`σ.rangeCells`); for one
element, a cell that selects the setting's slots. -/
def SubscriptSelects (prm : RowParams) (src : Source) (σ : StateSetting) (t : σ.Ty) (s : Tree) : Prop :=
  ∀ sub, prm.subscript src s = some sub →
    if hasNode s.kids "range_tail" = true then ∃ tc, σ.rangeCells = some tc ∧ tc.subscript t = sub else SlotSelects σ t sub

/-- A subscript by a key is one of a map: the type has entries, no element the
setting's paths go to and no subscript cell [OP-4]. -/
def KeySelects (prm : RowParams) (src : Source) (σ : StateSetting) (t : σ.Ty) (s : Tree) : Prop :=
  ∀ k, prm.key src s = some k → (entryTy σ t).isSome = true ∧ σ.element t = none ∧ prm.subscript src s = none

/-- The setting takes a place's step from a base of the type `t` as the rows
do. A name is a measure only as a place's last step (`measured?`), and one the
rows read as a measure is no field of the type [MSR-1], so a place that ends in
one has no part a write could go to. Only a step after the page selector names
the page count (`PagesSelect`). -/
def StepSelects (prm : RowParams) (src : Source) (σ : StateSetting) (t : σ.Ty) (last : Bool) (s : Tree) : Prop :=
  match s.kids with
  | [.leaf _, .leaf f] =>
    match (if last then prm.measure src s else none) with
    | some how => σ.field t f.text = none ∧ MeasureSelects σ t f.text how ∧ ∀ path size, how ≠ .pages path size
    | none => ∀ i, prm.step src s = some i → (σ.field t f.text).map (·.1) = some i
  | [.leaf _, .leaf v, .leaf _, .leaf f] =>
    ∀ i, prm.step src s = some i → (σ.payloadField t v.text f.text).map (·.1) = some i
  | .leaf _ :: _ :: _ => SubscriptSelects prm src σ t s ∧ KeySelects prm src σ t s
  | _ => True

/-- Whether a place's step from a base of the type is the page selector. -/
def pageStep (σ : StateSetting) (t : σ.Ty) (s : Tree) : Bool := (wildStep s).any (selectsPage σ t)

/-- A type that is not paged has no page selector. -/
theorem pageStep_unpaged {t : σ.Ty} (unpaged : pagedAt σ t = false) (s : Tree) : pageStep σ t s = false := by
  unfold pageStep
  cases wildStep s with
  | none => rfl
  | some step => cases step <;> simp [selectsPage, unpaged]

mutual
/-- The setting takes each of a place's steps as the rows do, from a base of
the type `t`, and knows the type each step but the last reaches. After a
range step the base is a run of the same elements. The page selector is no
field, to the setting or to the rows [TYPE-10]. -/
def StepsSelect (prm : RowParams) (src : Source) (σ : StateSetting) : σ.Ty → List Tree → Prop
  | _, [] => True
  | t, s :: rest =>
    if pageStep σ t s = true then
      σ.field t "pages" = none ∧ prm.step src s = none ∧ PagesSelect prm src σ t rest
    else StepSelects prm src σ t rest.isEmpty s ∧
      (hasNode s.kids "range_tail" = true → StepsSelect prm src σ t rest) ∧
      (hasNode s.kids "range_tail" = false → rest ≠ [] → ∀ step, wildStep s = some step →
        ∃ u, reachTy σ t step = some u ∧ StepsSelect prm src σ u rest)

/-- The same of the steps after the page selector of the type `t`: the page
count, which is the setting's measure and no length of a run, or a subscript,
which selects a page by the type's cell and by no key [TYPE-10, OP-4]. -/
def PagesSelect (prm : RowParams) (src : Source) (σ : StateSetting) : σ.Ty → List Tree → Prop
  | _, [] => False
  | t, s :: rest =>
    match s.kids with
    | [.leaf _, .leaf f] => f.text = "len" ∧ rest = [] ∧ prm.step src s = none ∧
        ∀ how, prm.measure src s = some how → how ≠ .elements ∧ MeasureSelects σ t MeasureCell.pageCount.name how
    | .leaf _ :: .node _ _ :: _ => (hasNode s.kids "range_tail" = false ∧ prm.key src s = none) ∧
        (∀ sub, prm.subscript src s = some sub → ∃ tc, σ.rangeCells = some tc ∧ tc.subscript t = sub) ∧
        PageSelects prm src σ t rest
    | _ => False

/-- The same of the steps from a page of the type `t`, a run of its elements
[REF-4]: the run's own length, not the container's; one element, which the
rows take from the run, by no cell and no key (`withElement`); or a run of it. -/
def PageSelects (prm : RowParams) (src : Source) (σ : StateSetting) : σ.Ty → List Tree → Prop
  | _, [] => True
  | t, s :: rest =>
    match s.kids with
    | [.leaf _, .leaf f] => f.text = "len" ∧ rest = [] ∧ prm.step src s = none ∧
        ∀ how, prm.measure src s = some how → how = .elements
    | .leaf _ :: .node _ _ :: _ => (prm.subscript src s = none ∧ prm.key src s = none) ∧
        (hasNode s.kids "range_tail" = true → PageSelects prm src σ t rest) ∧
        (hasNode s.kids "range_tail" = false → ∃ e, σ.element t = some e ∧ StepsSelect prm src σ e rest)
    | _ => False
end

/-- What `StepsSelect` asks at a step that selects no page. -/
theorem stepsSelect_cons {prm : RowParams} {src : Source} {t : σ.Ty} {s : Tree} {rest : List Tree}
    (plain : pageStep σ t s = false) :
    StepsSelect prm src σ t (s :: rest) = (StepSelects prm src σ t rest.isEmpty s ∧
      (hasNode s.kids "range_tail" = true → StepsSelect prm src σ t rest) ∧
      (hasNode s.kids "range_tail" = false → rest ≠ [] → ∀ step, wildStep s = some step →
        ∃ u, reachTy σ t step = some u ∧ StepsSelect prm src σ u rest)) := by
  rw [StepsSelect, ite_eq_right (by rw [plain]; decide)]

/-- The binding in scope a place starts from, whether its first step selects
that binding's referent, and its steps below. -/
def placeBase? (f : SourceFn) (pos : SPos) (p : Tree) : Option (String × Bool × List Tree) :=
  match p.kids with
  | .node "pbase" [.leaf x] :: steps => (List.lookup x.text (scopeAt f pos)).map fun b =>
      let held := (steps.take 1).any isReferentStep
      (b, held, if held then steps.drop 1 else steps)
  | _ => none

/-- The type a place's steps are taken from: its base binding's, or its
referent's. -/
def baseTy (σ : StateSetting) (rootTy : String → Option σ.Ty) (b : String) (held : Bool) : Option σ.Ty :=
  if held then (rootTy b).bind σ.referent else rootTy b

/-- The setting takes the steps of a place at a position as the rows do, from
the type its base has. -/
def PlaceSelects (prm : RowParams) (src : Source) (f : SourceFn) (rootTy : String → Option σ.Ty) (pos : SPos)
    (p : Tree) : Prop :=
  ∀ b held steps, placeBase? f pos p = some (b, held, steps) →
    ∃ t, baseTy σ rootTy b held = some t ∧ StepsSelect prm src σ t steps

/-! ## The parts of an aggregate -/

/-- What the rows take a variant for is what the setting does: its tag, and
the index of each payload field. -/
def VariantRead (σ : StateSetting) (t : σ.Ty) (v : String) (tag : Nat) (fields : List String) : Prop :=
  (σ.variants t).bind (indexIn v) = some tag ∧
    ∀ (k : Nat) (g : String), fields[k]? = some g → (σ.payloadField t v g).map (·.1) = some k

/-- The same of a struct, which has no variant and the tag 0. -/
def StructRead (σ : StateSetting) (t : σ.Ty) (tag : Nat) (fields : List String) : Prop :=
  σ.variants t = none ∧ tag = 0 ∧ ∀ (k : Nat) (g : String), fields[k]? = some g → (σ.field t g).map (·.1) = some k

/-- The type a destructuring names, as its row resolves it. -/
def destructuredPath (s : Tree) : List String :=
  match s.kids with
  | _ :: .leaf t :: _ => [t.text]
  | _ :: n :: _ => calleePath (n.tokens.length * 4 + 8) n
  | _ => []

/-- The field and the binder of one entry of a list of fields. -/
def bindOf (fb : Tree) : Option (String × String) :=
  match fb.kids with
  | [.leaf x, _, .leaf y] => some (x.text, y.text)
  | _ => none

/-- The fields a destructuring binds, each with its binder. -/
def fieldsBound (kids : List Tree) : List (String × String) :=
  ((kids.filter (·.prod == "fieldbind_list")).flatMap Tree.kids).filterMap bindOf

/-- What a propagation passes on of a value of a type, which is a success or a
failure: a success's payload, and a failure whose value is the one a
construction of the failure's payload makes at the function's result type, of
which type it is [ERR-3]. -/
def OutcomeRead (σ : StateSetting) (prm : RowParams) (src : Source) (t : σ.Ty) (result : Option σ.Ty) (w : Owned) :
    Prop :=
  ∃ (vs : List String) (tag : Nat) (parts : Parts), σ.variants t = some vs ∧ w = .agg false tag parts ∧
    ((indexIn "Ok" vs = some tag ∧ ∃ k y, (σ.payloadField t "Ok" "value").map (·.1) = some k ∧
      parts.get? k = some (some y) ∧ prm.outcome src w = .ok (true, y)) ∨
    (indexIn "Err" vs = some tag ∧ ∃ k y r failure, (σ.payloadField t "Err" "error").map (·.1) = some k ∧
      parts.get? k = some (some y) ∧ result = some r ∧ (σ.variants r).bind (indexIn "Err") = some failure ∧
      (σ.payloadField r "Err" "error").map (·.1) = some 0 ∧
      σ.typed (.agg false failure (Parts.ofList [some y])) r = true ∧
      prm.outcome src w = .ok (false, .agg false failure (Parts.ofList [some y]))))

/-! ## The offsets of a map -/

/-- The rows take a step of a place to be a subscript by the kind of key its
offset's type is: a `KeySet`, or a reference to a run of bytes [OP-4]. -/
def KeyOperand (prm : RowParams) (src : Source) (sp : SourceStateParams σ) (f : SourceFn) (pos : SPos) (s : Tree) : Prop :=
  ∀ (o : Tok) (a : Tree) (more : List Tree) (k : KeyOffset), s.kids = .leaf o :: a :: more → prm.key src s = some k →
    ∃ t, operandTy sp f pos a = some t ∧
      match k with
      | .set => (σ.rangeCells.any fun tc => tc.keySet t) = true
      | .bytes => (σ.referent t).bind σ.element = some (σ.int 8 false)

/-! ## The condition -/

/-- An edge releases each binding by itself: whether it does and by what walk
is the binding's own at the point, whichever others leave with it, and it
releases them in the order they leave in [STOR-3]. -/
def ReleasesEach (prm : RowParams) : Prop :=
  ∀ pt : SourcePt, ∃ walk : String → Option (Owned → List ObjId), ∀ (act : ActId) (gone : List String),
    prm.release pt act gone = gone.filterMap fun b => (walk b).map fun w => (Place.binding act b, w)

/-! ## The places of a second row -/

/-- The part moves whose held values are at a point of a function: that of its
statement, or, at a stage of a return whose result list holds a call or makes a
handle, that of the expression the stage evaluates, as `symEdgesOf` reads them. Two
expressions of one list hold their values in slots of the same name, one after
the other, so the stage says whose they are. -/
def heldMoves (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (phase : Nat) : List PartMove :=
  match stmtAt f.body pos with
  | none => []
  | some s =>
    match listStage? prm src f.name s.stmt phase with
    | some (es, i, _) => (es[i]?.bind fun e => partMove? (scopeAt f pos) (.node "return_stmt" [e])).toList
    | none => (partMove? (scopeAt f pos) s.stmt).toList

/-- Whole statements have one rewrite, also used by their continuations.
A staged return instead rewrites each expression separately. Pair each such
rewrite with its evaluation phase, excluding saving and collection rows. -/
def heldRows (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) :
    List (Option Nat × PartMove) :=
  match stmtAt f.body pos with
  | none => []
  | some s =>
    let scope := scopeAt f pos
    match listStage? prm src f.name s.stmt 0 with
    | none => (partMove? scope s.stmt).toList.map (none, ·)
    | some (es, _, _) => (List.range es.length).filterMap fun i => do
        let e ← es[i]?
        let m ← partMove? scope (.node "return_stmt" [e])
        return (some (21 + 2 * i), m)

/-- The executable places of the generated row, including nested subscripts.
Use full suffixes, so an invented mixture of held and written endpoints
cannot stand for a step of this row. -/
def heldSteps (m : PartMove) : List Tree :=
  let nodes := ownNodes true (m.stmt.size + 1) m.stmt
  (nodes.filter fun n => ["call", "expr", "place"].contains n.prod).flatMap fun n =>
    (Tree.all n.size n).filter (·.prod == "psuffix")

def PartMove.SameCells (m : PartMove) (prm : RowParams) (src : Source) : Prop :=
  ∀ s ∈ heldSteps m, prm.subscript src (m.written s) = prm.subscript src s

/-- The rows' subscript cell at each step of a place over held values is the one at
the step the source writes. The second row of a statement that moves a part reads
such places: it borrows a place with the slot of a held value for a subscript or an
endpoint of a run (`holdOperand`), and `PartMove.written` gives the source's place.
A step keeps its bracket, by which the source tells it from every other. -/
def HeldCells (prm : RowParams) (src : Source) (f : SourceFn) : Prop :=
  ∀ pos ∈ fnPositions f, ∀ row ∈ heldRows prm src f pos, row.2.SameCells prm src

/-- A descriptor is read from the owner, before the final selector.
Its subscript translates element offsets after the extent is known.
A segment number itself has no individual slot. -/
def DescriptorCellsRead (src : Source) (prm : RowParams) (sp : SourceStateParams σ) : Prop :=
  ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, ∀ p d, borrowedOutright x.2 = some p →
    descriptorBorrow? (prm.storage src) p = some d →
    ∃ t tc, sp.exprTy f x.1 (placeExpr d.base) = some t ∧ σ.rangeCells = some tc ∧
      prm.storage src d.base = some (tc.selectorCells t) ∧
      (d.selector = .segment → p.kids.getLast?.bind (prm.subscript src) = none)

/-- The rows and the setting select the same places.

- `places`: under the types `TypesRead` gives a function's bindings, each
  place the source writes takes the same step in both: a field's and a payload
  field's index, a subscript's slot with the path to it, a measure's value and
  a run's slots.
- `heldCells`: a subscript or a run's endpoint that a statement's second row
  reads from a held value has the cell of the step the source writes.
- `keys`: a subscript by a key has an offset of its kind (`KeyOperand`).
- `sets`: a subscript by a key set is the last step of its place, whose borrow
  selects entries [OP-4].
- `measures`: a step the rows read as a measure is no field to them [OP-15], so
  no walk of a place goes on below it. A measure that a field declares is that
  field [MSR-1], and the rows read it as one.
- `constructions`, `arms`, `destructured`: a constructed value has the tag and
  the order of fields its type has, and an arm or a destructuring reads the
  fields its variant or struct has, among them each one it binds [GRAM-8].
- `matched`: the value a match dispatches on has a type.
- `integers`: a match with an arm that names a literal or a constant is on a
  value of an integer type [GRAM-12].
- `lists`: a result list's values are the fields of its one value, in order.
- `outcomes`: a propagation finds the success and the failure the setting's
  `Ok` and `Err` are (`OutcomeRead`).
- `releases`, `remains`: an edge releases whole bindings of its activation,
  each by itself (`ReleasesEach`), and what a move out of a part leaves is what
  the bindings it ends still hold [STOR-3, WIN-3]. -/
structure PlacesRead (src : Source) (prm : RowParams) (sp : SourceStateParams σ) : Prop where
  places : ∀ f ∈ src.fns, ∃ (rootTy : String → Option σ.Ty) (pageTy : σ.Ty → Option σ.Ty),
    PageTypes pageTy ∧ AllGiven (typeEquations prm sp src f rootTy pageTy) ∧
    ∀ x ∈ typedExprs f, ∀ p, x.2 = placeExpr p → PlaceSelects prm src f rootTy x.1 p
  descriptors : DescriptorCellsRead src prm sp
  heldCells : ∀ f ∈ src.fns, HeldCells prm src f
  keys : ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, ∀ p, x.2 = placeExpr p → ∀ s ∈ p.kids, KeyOperand prm src sp f x.1 s
  sets : ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, ∀ p, x.2 = placeExpr p → ∀ (above : List Tree) (s next : Tree)
    (rest : List Tree), p.kids = above ++ s :: next :: rest → prm.key src s ≠ some .set
  measures : ∀ s how, prm.measure src s = some how → prm.step src s = none
  constructions : ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, ∀ (ck : List Tree) (tag : Nat) (fields : List String) (t : σ.Ty),
    x.2.kids = [.node "call" ck] → resolveCall prm src (.node "call" ck) = .construction tag fields →
    sp.exprTy f x.1 x.2 = some t →
    StructRead σ t tag fields ∨ ((∀ g ∈ fields, σ.field t g = none) ∧ VariantRead σ t (calleeVariant ck) tag fields)
  arms : ∀ f ∈ src.fns, ∀ x ∈ statementsOf f, ∀ arm ∈ armsOf x.2, ∀ (n : Tok) (tag : Nat) (fields : List String)
      (e : Tree) (t : σ.Ty),
    firstLeaf? arm.kids = some n → n.shape = .upper → prm.arm src arm = some (tag, fields) →
    ((valueForm? x.2.stmt).getD x.2.stmt).kids.find? (·.prod == "expr") = some e →
    sp.exprTy f x.1 (dispatchedExpr e) = some t →
    VariantRead σ t n.text tag fields ∧ ∀ b ∈ armBinders arm, b.1 ∈ fields
  matched : ∀ f ∈ src.fns, ∀ x ∈ statementsOf f, armsOf x.2 ≠ [] → ∀ e : Tree,
    ((valueForm? x.2.stmt).getD x.2.stmt).kids.find? (·.prod == "expr") = some e →
    (sp.exprTy f x.1 (dispatchedExpr e)).isSome = true
  integers : ∀ f ∈ src.fns, ∀ x ∈ statementsOf f, ∀ arm ∈ armsOf x.2, ∀ (n : Tok) (e : Tree) (t : σ.Ty),
    firstLeaf? arm.kids = some n → n.shape ≠ .upper → n.text ≠ "else" →
    ((valueForm? x.2.stmt).getD x.2.stmt).kids.find? (·.prod == "expr") = some e →
    sp.exprTy f x.1 (dispatchedExpr e) = some t → (σ.range t).isSome = true
  destructured : ∀ f ∈ src.fns, ∀ x ∈ statementsOf f, hasNode x.2.stmt.kids "fieldbind_list" = true →
    x.2.stmt.prod = "let_stmt" → ∀ (p : Tree) (tag : Nat) (fields : List String) (t : σ.Ty),
    x.2.stmt.kids.find? (·.prod == "place") = some p →
    prm.callee src (destructuredPath x.2.stmt) = .construction tag fields →
    sp.exprTy f x.1 (placeExpr p) = some t →
    StructRead σ t tag fields ∧ ∀ b ∈ fieldsBound x.2.stmt.kids, b.1 ∈ fields
  lists : ∀ f ∈ src.fns, f.results.length ≠ 1 → ∀ d, sp.declared f.name = some d → ∀ (k : Nat) (r : String),
    f.results[k]? = some r → (σ.field d.resultTy r).map (·.1) = some k
  outcomes : ∀ f ∈ src.fns, ∀ x ∈ statementsOf f, ∀ (e : Tree) (t : σ.Ty), propagated? x.2.stmt = some e →
    sp.exprTy f x.1 e = some t → ∀ w, σ.typed w t = true →
    OutcomeRead σ prm src t ((sp.declared f.name).map (·.resultTy)) w
  releases : ReleasesEach prm
  remains : ∀ (pt : SourcePt) (act : ActId) (ended : List String) (left : List (Place × (Owned → List ObjId))),
    prm.remaining pt act ended = some left → left.map (·.1) = ended.map (Place.binding act)

/-! ## The bindings an edge releases -/

/-- The bindings the symbolic code releases among those that leave are the ones
the rows have a walk for at the point. -/
theorem releasedRoots_filter {prm : RowParams} {pt : SourcePt} {walk : String → Option (Owned → List ObjId)}
    (h : ∀ (act : ActId) (gone : List String),
      prm.release pt act gone = gone.filterMap fun b => (walk b).map fun w => (Place.binding act b, w))
    (gone : List String) : releasedRoots prm pt gone = gone.filter fun b => (walk b).isSome := by
  unfold releasedRoots
  rw [h]
  induction gone with
  | nil => rfl
  | cons b gone ih =>
    cases e : walk b with
    | none =>
      have skip : (b :: gone).filterMap (fun b => (walk b).map fun w => (Place.binding ([], 0) b, w)) =
          gone.filterMap (fun b => (walk b).map fun w => (Place.binding ([], 0) b, w)) := by
        simp only [List.filterMap_cons, e, Option.map_none]
      have off : ((b :: gone).filter fun b => (walk b).isSome) = gone.filter fun b => (walk b).isSome := by
        simp only [List.filter_cons, e, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [skip, off]
      exact ih
    | some w =>
      have take : (b :: gone).filterMap (fun b => (walk b).map fun w => (Place.binding ([], 0) b, w)) =
          (Place.binding ([], 0) b, w) :: gone.filterMap (fun b => (walk b).map fun w => (Place.binding ([], 0) b, w)) := by
        simp only [List.filterMap_cons, e, Option.map_some]
      have on : ((b :: gone).filter fun b => (walk b).isSome) = b :: gone.filter fun b => (walk b).isSome := by
        simp only [List.filter_cons, e, Option.isSome_some, ↓reduceIte]
      rw [take, on]
      exact congrArg (List.cons b) ih

/-- The rows release the places of the bindings the symbolic code does, in its
order. -/
theorem ReleasesEach.places {prm : RowParams} (each : ReleasesEach prm) (pt : SourcePt) (act : ActId)
    (gone : List String) :
    (prm.release pt act gone).map (·.1) = (releasedRoots prm pt gone).map (Place.binding act) := by
  obtain ⟨walk, h⟩ := each pt
  rw [releasedRoots_filter h, h]
  induction gone with
  | nil => rfl
  | cons b gone ih =>
    cases e : walk b with
    | none =>
      have skip : (b :: gone).filterMap (fun b => (walk b).map fun w => (Place.binding act b, w)) =
          gone.filterMap (fun b => (walk b).map fun w => (Place.binding act b, w)) := by
        simp only [List.filterMap_cons, e, Option.map_none]
      have off : ((b :: gone).filter fun b => (walk b).isSome) = gone.filter fun b => (walk b).isSome := by
        simp only [List.filter_cons, e, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [skip, off]
      exact ih
    | some w =>
      have take : (b :: gone).filterMap (fun b => (walk b).map fun w => (Place.binding act b, w)) =
          (Place.binding act b, w) :: gone.filterMap (fun b => (walk b).map fun w => (Place.binding act b, w)) := by
        simp only [List.filterMap_cons, e, Option.map_some]
      have on : ((b :: gone).filter fun b => (walk b).isSome) = b :: gone.filter fun b => (walk b).isSome := by
        simp only [List.filter_cons, e, Option.isSome_some, ↓reduceIte]
      rw [take, on]
      exact congrArg (List.cons (Place.binding act b)) ih

/-- What leaves together is released one part after the other. -/
theorem ReleasesEach.append {prm : RowParams} (each : ReleasesEach prm) (pt : SourcePt) (act : ActId)
    (xs ys : List String) : prm.release pt act (xs ++ ys) = prm.release pt act xs ++ prm.release pt act ys := by
  obtain ⟨walk, h⟩ := each pt
  rw [h, h, h, List.filterMap_append]

/-- The same of the bindings the symbolic code releases. -/
theorem ReleasesEach.roots_append {prm : RowParams} (each : ReleasesEach prm) (pt : SourcePt) (xs ys : List String) :
    releasedRoots prm pt (xs ++ ys) = releasedRoots prm pt xs ++ releasedRoots prm pt ys := by
  obtain ⟨walk, h⟩ := each pt
  rw [releasedRoots_filter h, releasedRoots_filter h, releasedRoots_filter h, List.filter_append]

/-- A released place is that of a binding that leaves. -/
theorem ReleasesEach.leaving {prm : RowParams} (each : ReleasesEach prm) (pt : SourcePt) (act : ActId)
    (gone : List String) {x : Place × (Owned → List ObjId)} (mem : x ∈ prm.release pt act gone) :
    ∃ r ∈ gone, x.1 = Place.binding act r := by
  have there : x.1 ∈ (prm.release pt act gone).map (·.1) := List.mem_map_of_mem mem
  rw [each.places] at there
  obtain ⟨r, released, eq⟩ := List.mem_map.1 there
  obtain ⟨walk, h⟩ := each pt
  rw [releasedRoots_filter h] at released
  exact ⟨r, (List.mem_filter.1 released).1, eq.symm⟩

end Kernel
