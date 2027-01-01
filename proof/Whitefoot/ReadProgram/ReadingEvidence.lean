module

public import Whitefoot.ReadProgram.BorrowProjection
public import Whitefoot.ReadProgram.Equations
public import Whitefoot.ReadProgram.ListShapes
public import Whitefoot.ReadProgram.Released
public import Whitefoot.ReadProgram.SelectionReading
public import Whitefoot.ReadProgram.PrefixReading
public import Whitefoot.ReadProgram.FormReading

/-! # The premises used by the row and expression proofs, on the code with releases -/

@[expose] public section


namespace Kernel.ReadProgram.Laws
local instance evidenceDecEq : DecidableEq Ty := Ty.decEq

variable {g : Given} {program : SourceProgram} {r : Parallel}
local notation "prm" => r.code.base.params
local notation "src" => r.built.source
local notation "sp" => r.params

theorem readerTexts (read : readParallel g program = .ok r)
    (supplied : ∀ caller at_ t entry, (prm).target caller at_ = some t → t.kind = .supplied entry →
      entry.caller = none ∧ entry.phase = 0 ∧ (src).fn? entry.fn = none)
    (host : ∀ caller n t fn writes ends, StartWritten src caller n → instanceAt prm caller n = some t →
      t.kind = .host fn writes ends → judgedWaits prm caller n t.waits = true →
      judgedReferences prm caller n t.referenceParams ≠ []) :
    Kernel.ReaderTexts prm r.code.base.source := by
  have same : r.code.base.source = src := by
    rw [(parallelSource read).2.2.1,(parallelSource read).1]
    rfl
  rw [same]
  obtain ⟨op,callee,outcome⟩ := diagnostics read
  exact ⟨op,callee,outcome,supplied,host⟩

/-- Source links shared between expression and place proofs. These concern
original types and declarations. A row comparison is required only
when some typed operands give a result. -/
structure TypeLinks : Prop where
  distinct : DistinctNames r.input
  lists : ListSignatures r.built
  forms : ∀ f ∈ (src).fns, ∃ bt, SourceForms r f bt
  storage : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ q ty,
    borrowedOutright x.2 = some q → (sp).exprTy f x.1 x.2 = some ty →
    BorrowedStorage r.built prm f x.1 q ty
  passes : ∀ f ∈ (src).fns, ∀ q ∈ passedEquations prm sp src f, q.1.isSome = true →
    PassedAt r.built r.calls f q.1 q.2
  operands : ReturningRows r.built r.outer prm r.input (resultLookup r.input)
  fields : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ k args ty,
    constructionOf prm src x.2 = some (k, args) → (sp).exprTy f x.1 x.2 = some ty →
    ∃ t us, ty = MT.owned t ∧ flagsFit r.input.cells t false k = true ∧
      Kernel.fieldTypes r.input.cells t k = some us ∧
      args.map (operandTy sp f x.1) = (us.map MT.owned).map some
  ranges : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ run ty,
    borrowedRun x.2 = some run → (sp).exprTy f x.1 x.2 = some ty →
    RangeSource r.built r.outer prm r.input f x.1 run ty

theorem TypeLinks.locals (links : TypeLinks (r := r)) (read : readParallel g program = .ok r)
    (f : SourceFn) (hf : f ∈ (src).fns) : LocalTypes r.built r.outer prm r.input f := by
  obtain ⟨_,forms⟩ := links.forms f hf
  exact forms.localTypes r read

theorem typesRead (read : readParallel g program = .ok r)
    (ok : letI := r.built.typeSys; Accepted r.calls.functions r.calls.nodeStates)
    (links : TypeLinks (r := r))
    (signatures : ∃ typeAt : Tree → Option MT, ∀ d ∈ (src).decls, d.prod = "fn_decl" →
      (∀ n ∈ (writtenParams d).map (·.2.1) ++ (writtenResults d).map (·.2), (typeAt n).isSome = true) ∧
        Fixes (signatureEquations sp typeAt d))
    (entries : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ (p m set : Tree) (ty : MT),
      borrowedOutright x.2 = some p → entriesBorrow? ((prm).key src) p = some (m,set) →
      (sp).exprTy f x.1 x.2 = some ty → EntriesTyped sp f x.1 m set ty) :
    Kernel.TypesRead src prm sp := by
  refine ⟨signatures, TypesRead.expressions _ _ _ _ (links.locals read), TypesRead.borrows _ _ _ _ links.storage,
    entries, TypesRead.passed _ _ _ _ r.calls ok links.passes, TypesRead.rows read links.operands,
    TypesRead.constructions _ _ _ _ links.fields,
    TypesRead.lists _ _ _ _ links.distinct (listDeclarations _ _ _ _ rfl links.lists), ?_,
    TypesRead.runs _ _ _ _ links.ranges, TypesRead.unit r.built r.outer prm r.input,
    TypesRead.one r.built r.outer prm r.input, TypesRead.next r.built r.outer prm r.input⟩
  obtain ⟨tc,h⟩ := releases read
  intro f hf x hx op a ty obj
  unfold Parallel.params
  rw [h] at obj ⊢
  exact TypesRead.objects r.built r.outer (selectedOf r.built) r.input f hf x hx op a ty obj

open ReadBodies

structure PlaceLinks : Prop where
  slots : SlotBounds r.input
  selected : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ q, x.2 = placeExpr q →
    ∀ key held steps, placeBase? f x.1 q = some (key,held,steps) →
      ∃ ty t, (key,some ty) ∈ bindingTypes src prm sp f ∧
        @startTy r.input.chapterSetting (some ty) held = some t ∧ Prefixes r t steps
  nodes : PropagationNodes r.built r.outer (selectedOf r.built) r.input r.calls
  constructions : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ ck k names ty, x.2.kids = [.node "call" ck] →
      resolveCall prm src (.node "call" ck) = .construction k names → (sp).exprTy f x.1 x.2 = some ty →
      AtStatement r.built r.calls f x.1 (∃ t, ty = MT.owned t ∧
        (k = 0 ∧ DeclaredFields r.input t names ∨ DeclaredVariant r.input t (calleeVariant ck) k names))
  arms : ∀ f ∈ (src).fns, ∀ x ∈ statementsOf f, ∀ arm ∈ armsOf x.2, ∀ n k names e ty,
      firstLeaf? arm.kids = some n → n.shape = .upper → (prm).arm src arm = some (k,names) →
      (evaluatedNode x.2).kids.find? (·.prod == "expr") = some e →
      (sp).exprTy f x.1 (dispatchedExpr e) = some ty → AtStatement r.built r.calls f x.1
        ((∃ t, ty = MT.owned t ∧ DeclaredVariant r.input t n.text k names) ∧
          Finishes (patternOf names (armBinders arm)))
  destructured : ∀ f ∈ (src).fns, ∀ x ∈ statementsOf f, hasNode x.2.stmt.kids "fieldbind_list" = true →
      x.2.stmt.prod = "let_stmt" → ∀ q k names ty, x.2.stmt.kids.find? (·.prod == "place") = some q →
      (prm).callee src (destructuredPath x.2.stmt) = .construction k names →
      (sp).exprTy f x.1 (placeExpr q) = some ty → AtStatement r.built r.calls f x.1
        ((∃ t, ty = MT.owned t ∧ k = 0 ∧ DeclaredFields r.input t names) ∧
          Finishes (patternOf names (fieldsBound x.2.stmt.kids)))

/-- The remaining place projections, supplied by the descriptor, dispatch
and release readings. -/
structure OtherPlaces : Prop where
  descriptors : DescriptorCellsRead src prm sp
  heldCells : ∀ f ∈ (src).fns, HeldCells prm src f
  keys : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ p, x.2 = placeExpr p → ∀ s ∈ p.kids, KeyOperand prm src sp f x.1 s
  sets : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ p, x.2 = placeExpr p → ∀ (above : List Tree) (s next : Tree)
    (rest : List Tree), p.kids = above ++ s :: next :: rest → (prm).key src s ≠ some .set
  matched : ∀ f ∈ (src).fns, ∀ x ∈ statementsOf f, armsOf x.2 ≠ [] → ∀ e : Tree,
    ((valueForm? x.2.stmt).getD x.2.stmt).kids.find? (·.prod == "expr") = some e →
    ((sp).exprTy f x.1 (dispatchedExpr e)).isSome = true
  integers : ∀ f ∈ (src).fns, ∀ x ∈ statementsOf f, ∀ arm ∈ armsOf x.2, ∀ (n : Tok) (e : Tree) (t : MT),
    firstLeaf? arm.kids = some n → n.shape ≠ .upper → n.text ≠ "else" →
    ((valueForm? x.2.stmt).getD x.2.stmt).kids.find? (·.prod == "expr") = some e →
    (sp).exprTy f x.1 (dispatchedExpr e) = some t → (r.input.chapterSetting.range t).isSome = true
  releases : ReleasesEach prm
  remains : ∀ (pt : SourcePt) (act : ActId) (ended : List String) (left : List (Place × (Owned → List ObjId))),
    (prm).remaining pt act ended = some left → left.map (·.1) = ended.map (Place.binding act)

theorem placesRead (read : readParallel g program = .ok r)
    (ok : letI := r.built.typeSys; Accepted r.calls.functions r.calls.nodeStates)
    (links : TypeLinks (r := r)) (sites : PlaceLinks (r := r)) (other : OtherPlaces (r := r)) :
    Kernel.PlacesRead src prm sp := by
  refine ⟨PlacesRead.places _ _ _ _ (links.locals read) ?_,
    other.descriptors, other.heldCells, other.keys, other.sets, ?_,
    PlacesRead.constructions _ _ _ _ r.calls ok links.distinct sites.constructions,
    PlacesRead.arms _ _ _ _ r.calls ok links.distinct sites.arms, other.matched, other.integers,
    PlacesRead.destructured _ _ _ _ r.calls ok links.distinct sites.destructured,
    PlacesRead.lists _ _ _ _ links.distinct (listDeclarations _ _ _ _ rfl links.lists),
    outcomesOfCalls read ok sites.nodes, other.releases, other.remains⟩
  · intro f hf x hx q form key held steps base
    obtain ⟨ty,t,mem,start,walk⟩ := sites.selected f hf x hx q form key held steps base
    exact ⟨ty,t,mem,start,prefixesSelect read sites.slots walk⟩
  obtain ⟨tc,h⟩ := releases read
  rw [h]
  exact PlacesRead.measures r.built r.outer

end Kernel.ReadProgram.Laws
