module

public import Whitefoot.SafetyProof.SiteResults
public import Whitefoot.DescribeProof.Expressions.Operations
public import Whitefoot.DescribeProof.RootTypes.Evaluated

/-!
# The operations among an expression's acts have their rows' types [OP-17, STATE-3]

An expression evaluates its operands and then makes at most one operation. Where
the roots of a state have the types of their names, each operand's name stands
for a value of the type the source gives the operand (`parts_types`), so the row
the state selects is the one the source's types select, and the act states the
type that row gives (`expr_results`). Nothing is asked of a run.
-/

@[expose] public section


namespace Kernel.SiteResults

open StateProof StateProof.Extend DescribeProof DescribeProof.RootTypes
open SiteEdges (ResultsTyped)

/-! ## The acts -/

section Acts

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ}

/-- The one operation after acts that make none is the last act. -/
private theorem last_row {name name' r r' : String} {args args' : List String} {ty ty' : σ.Ty} :
    ∀ {xs pre post : List (Act σ)}, RowFree xs →
      xs ++ [.row name r args ty] = pre ++ .row name' r' args' ty' :: post →
      pre = xs ∧ r' = r ∧ args' = args ∧ ty' = ty
  | [], pre, post, _, eq => by
    cases pre with
    | nil =>
      cases eq
      exact ⟨rfl, rfl, rfl, rfl⟩
    | cons a pre =>
      have rest : ([] : List (Act σ)) = pre ++ .row name' r' args' ty' :: post := (List.cons.inj eq).2
      cases pre <;> cases rest
  | x :: xs, pre, post, free, eq => by
    cases pre with
    | nil =>
      have same : x = .row name' r' args' ty' := (List.cons.inj eq).1
      have plain := free x List.mem_cons_self
      rw [same] at plain
      cases plain
    | cons a pre =>
      obtain ⟨same, rest⟩ := List.cons.inj eq
      obtain ⟨one, two⟩ := last_row (fun b mem => free b (List.mem_cons_of_mem _ mem)) rest
      exact ⟨by rw [one, same], two⟩

/-- An expression that applies no row makes no operation. -/
private theorem expr_rowFree {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)} {truth : σ.Ty}
    (none_ : rowApplied prm src e = none) (made : exprActs prm sp src rd truth fuel name e = some (acts, x)) :
    RowFree acts := by
  have whole := made
  unfold rowApplied at none_
  unfold exprActs at made
  dsimp only at none_ made
  split at made
  · next hk =>
    rw [hk] at none_
    cases none_
  · exact atom_rowFree made
  · next hk =>
    rw [hk] at none_
    cases none_
  · next ck hk =>
    split at made
    · next row target =>
      rw [hk] at none_
      have none_ : (match resolveCall prm src (.node "call" ck) with
          | .operation row => some (rowKeyOf row (callTargs ck), (callArgs ck).map Prod.snd)
          | _ => none) = none := none_
      rw [target] at none_
      cases none_
    · next target => exact exchange_rowFree hk target whole
    · obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
      cases made
      exact rowFree_one rfl
    · obtain ⟨parts, each, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
      cases made
      exact rowFree_append (parts_of _ 0 _ each).rowFree (rowFree_one rfl)
    · cases made
  · cases made

/-- After the acts of an expression's operands each operand's name stands for a
value of the type the reading gives the operand. -/
private theorem parts_types (laws : StateLaws σ) {B : String → Option σ.Ty} {fuel : Nat} {as : List Tree}
    {ps : List (List (Act σ) × String)} (made : DescribeProof.PartsOf rd fuel as ps) :
    ∀ {st : State σ}, WF st → st.actsFormed (ps.flatMap (·.1)) = true → Rooted rd B st →
      (∀ a ∈ as, AtomTyped rd B a) →
      (ps.map (·.2)).map (valueTy (st.applyAll (ps.flatMap (·.1)))) = as.map fun a => rd.exprTy (atomExpr a) := by
  induction made with
  | nil => exact fun _ _ _ _ => rfl
  | @cons a as p ps name one more ih =>
    intro st w formed rooted typed
    obtain ⟨acts, x⟩ := p
    rw [List.flatMap_cons] at formed ⊢
    obtain ⟨first, rest⟩ := formed_append formed
    have still := Formed.atom_rootless one
    obtain ⟨u, value, type⟩ := atom_value laws one w first rooted (typed a List.mem_cons_self)
    have w' := applyAll_wf laws w first
    have tail := ih w' rest (rooted.along laws w first still) fun b hb => typed b (List.mem_cons_of_mem _ hb)
    have kept : valueTy ((st.applyAll acts).applyAll (ps.flatMap (·.1))) x = some u :=
      FormsProof.type_kept laws (wellFormed_iff.2 w') rest more.rootless value
    rw [State.applyAll_append, List.map_cons, List.map_cons, List.map_cons, tail, kept, type]

end Acts

/-! ## The source's types -/

variable {prm : RowParams} {src : Source} {bound : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove}
  {rd : ActReads (siteStateSetting src)} {rootTy B : String → Option (siteStateSetting src).Ty}
  {pageTy : (siteStateSetting src).Ty → Option (siteStateSetting src).Ty}

/-- The types of the names in scope at a position, as the site's reading has them. -/
private def scopeTypes (prm : RowParams) (src : Source) (f : SourceFn) (q : SPos) : List (String × MT) :=
  (scopeAt f q).filterMap fun (n, b) => (((SiteTypes.read src).bindings src f prm).lookup b).map (n, ·)

private theorem site_expr (e : Tree) : (siteSourceParams src prm).exprTy f q e =
    (SiteTypes.read src).expr prm src f.name (scopeTypes prm src f q) e := rfl

/-- The type the walk's reading gives an expression that applies an operation is
the one the row gives that the operands' types select. -/
theorem row_type
    (undeclared : ∀ path row, prm.callee src path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared src row = none)
    (reads : SiteReads src prm bound) (hf : f ∈ src.fns) (atoms : HeldAtoms m.held)
    (types : ∀ e, rd.exprTy e = (siteSourceParams src prm).exprTy f q (m.written e))
    (lits : rd.litTy = (siteSourceParams src prm).litTy)
    {e : Tree} (mem : (q, m.written e) ∈ typedExprs f) {r : String} {args : List Tree}
    (applied : rowApplied prm src e = some (r, args)) {ty : MT} (typed : rd.exprTy e = some ty) {tys targs : List Ty}
    (operands : (args.map fun a => rd.exprTy (atomExpr a)).mapM (fun t => t.bind MT.ownedTy?) = some tys)
    {o : Op} (spelled : OpFamily.ofSpelling? (rowKeyParts r).1 = some (.op o))
    (named : (rowKeyParts r).2.mapM numTyNamed? = some targs)
    {row : ScalarRow} {rt : Ty} (selected : o.select? (Inventory.of []) [] targs tys = some (row, rt))
    (loud : QuotientProof.silent o rt = false) : ty = MT.owned rt := by
  obtain ⟨parts, _⟩ := applied_typed (written := m.written) reads hf ⟨m, atoms, fun _ => rfl, types, lits⟩ mem applied
  have is' : (m.written e).prod = "expr" := typed_prod _ mem
  have is : e.prod = "expr" := (written_prod atoms e).symm.trans is'
  obtain ⟨ks, shape⟩ := node_of is' (by decide)
  have other : ∀ ak, ks ≠ [.node "atom" ak] := by
    rintro ak rfl
    obtain ⟨l, rfl⟩ := node_of is (by decide)
    rw [written_node (by decide) (by decide)] at shape
    have shape : l.map m.written = [.node "atom" ak] := (Tree.node.inj shape).2
    obtain ⟨k, rfl, one⟩ := List.map_eq_singleton_iff.1 shape
    have is : k.prod = "atom" := by rw [← written_prod atoms, one] <;> rfl
    obtain ⟨l, rfl⟩ := node_of is (by decide)
    have applied : (none : Option (String × List Tree)) = some (r, args) := applied
    cases applied
  rw [shape] at mem
  obtain ⟨s, W, S, _⟩ := typed_sourced reads hf mem other
  have derived : ∀ k ∈ ks, k.prod ∈ exprNames → RootTypes.Each RootTypes.Derived k := fun k hk named =>
    W.derived _ (S.own k hk named) named
  have applied := applied_back atoms is (fun k hk named => by
    rw [shape] at hk
    exact derived k hk named) applied
  rw [shape] at applied
  have typed := (types e).symm.trans typed
  rw [shape, site_expr] at typed
  refine applied_result undeclared derived (fun ck row kids target => reads.rowKeys f hf _ mem ck row kids target)
    applied (fun a ha => ?_) typed ?_ spelled named selected loud
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    rw [written_prod atoms]
    exact (parts b hb).1
  · rw [← operands, mapM_over, mapM_over]
    refine mapM_same fun a _ => ?_
    rw [types, written_expr, site_expr]
    rfl

/-- **Each operation among an expression's acts has its row's type.** -/
theorem expr_results
    (undeclared : ∀ path row, prm.callee src path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared src row = none)
    (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (map : MapRead prm (siteSourceParams src prm) src f rootTy pageTy)
    (walk : WalkTypes prm (siteSourceParams src prm) src f q m rd rootTy B)
    {e : Tree} (mem : (q, m.written e) ∈ typedExprs f) {fuel : Nat} {name x : String}
    {acts : List (Act (siteStateSetting src))}
    (made : exprActs prm (siteSourceParams src prm) src rd (siteStateSetting src).truth fuel name e = some (acts, x))
    {st : SiteState src} (wf : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (rooted : Rooted rd B st) : ResultsTyped st acts := by
  intro pre name' r' args' ty' post occ row rt split_ read selected loud
  have w := wellFormed_iff.1 wf
  cases applied : rowApplied prm src e with
  | none =>
    have plain := expr_rowFree applied made (.row name' r' args' ty')
      (by rw [split_]; exact List.mem_append_right _ List.mem_cons_self)
    cases plain
  | some found =>
    obtain ⟨r, args⟩ := found
    obtain ⟨value, has, gives⟩ := expr_value laws made w formed rooted (expr_typed reads laws hf map walk mem)
    obtain ⟨_, _, ps, ty, _, _, parts, shape, same, _⟩ := operation_shape applied made Unit default [] 0
    subst shape
    subst same
    obtain ⟨rfl, rfl, rfl, rfl⟩ := last_row parts.rowFree split_
    obtain ⟨w', last, end_⟩ := last_formed laws w formed
    rw [end_, value_row laws w' last] at has
    have typed : rd.exprTy e = some ty' := gives.trans has.symm
    obtain ⟨each, _⟩ := applied_typed (written := m.written) reads hf
      ⟨m, walk.atoms, fun _ => rfl, walk.exprs, walk.lits⟩ mem applied
    have types := parts_types laws parts w (formed_append formed).1 rooted fun a ha => by
      obtain ⟨is, inside⟩ := each a ha
      obtain ⟨ak, rfl⟩ := node_of is (by decide)
      refine atom_typed reads laws hf map walk ?_
      rw [← written_expr]
      exact inside
    obtain ⟨spelled, named, operands, _⟩ := readOccurrence_spec read
    refine row_type undeclared reads hf walk.atoms walk.exprs walk.lits mem applied typed ?_ spelled named selected loud
    rw [← types, mapM_over]
    exact operands

#print axioms row_type
#print axioms expr_results

end Kernel.SiteResults
