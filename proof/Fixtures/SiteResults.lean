import Whitefoot.SafetyProof.SiteResults
import Whitefoot.SafetyProof.ExprResults

/-! # The type the source gives an operation is the one its row gives [OP-17] -/

namespace Kernel.SiteResults
open DescribeProof.RootTypes (exprNames)

/-- The reading of a site types an expression that applies an operation, checked
ones among them, by the row its operands select. No run is given. -/
example {d : SiteTypes} {prm : RowParams} {src : Source} {caller : String} {env : List (String × MT)}
    (undeclared : ∀ path row, prm.callee src path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared src row = none)
    {ks : List Tree} (derived : ∀ k ∈ ks, k.prod ∈ exprNames → DescribeProof.RootTypes.Each DescribeProof.RootTypes.Derived k)
    (keys : ∀ ck row, ks = [.node "call" ck] → resolveCall prm src (.node "call" ck) = .operation row →
      rowKeyParts (rowKeyOf row (callTargs ck)) = (row, callTargs ck))
    {r : String} {args : List Tree} (applied : rowApplied prm src (.node "expr" ks) = some (r, args))
    (atoms : ∀ a ∈ args, a.prod = "atom")
    {ty : MT} (typed : d.expr prm src caller env (.node "expr" ks) = some ty)
    {tys targs : List Ty}
    (operands : args.mapM (fun a => (d.expr prm src caller env (atomExpr a)).bind MT.ownedTy?) = some tys)
    {o : Op} (spelled : OpFamily.ofSpelling? (rowKeyParts r).1 = some (.op o))
    (named : (rowKeyParts r).2.mapM numTyNamed? = some targs)
    {row : ScalarRow} {rt : Ty} (selected : o.select? (Inventory.of []) [] targs tys = some (row, rt))
    (loud : QuotientProof.silent o rt = false) : ty = MT.owned rt :=
  applied_result undeclared derived keys applied atoms typed operands spelled named selected loud

/-- A result type other than the row's is refused. -/
example {inv : Inventory} {t : Ty} {row : ScalarRow} {rt : Ty}
    (selected : Op.select? inv [] .addWrap [] [t, t] = some (row, rt)) (int : ∃ b s, rt = .int b s) :
    t = rt := by
  obtain ⟨b, s, rfl⟩ := int
  exact first_type selected

/-- So each operation among an expression's acts has its row's type, from any
state whose roots have their names' types. No run is given. -/
example {prm : RowParams} {src : Source} {bound : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove}
    {rd : ActReads (siteStateSetting src)} {rootTy B : String → Option (siteStateSetting src).Ty}
    {pageTy : (siteStateSetting src).Ty → Option (siteStateSetting src).Ty}
    (undeclared : ∀ path row, prm.callee src path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared src row = none)
    (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (map : DescribeProof.RootTypes.MapRead prm (siteSourceParams src prm) src f rootTy pageTy)
    (walk : DescribeProof.RootTypes.WalkTypes prm (siteSourceParams src prm) src f q m rd rootTy B)
    {e : Tree} (mem : (q, m.written e) ∈ typedExprs f) {fuel : Nat} {name x : String}
    {acts : List (Act (siteStateSetting src))}
    (made : exprActs prm (siteSourceParams src prm) src rd (siteStateSetting src).truth fuel name e = some (acts, x))
    {st : SiteState src} (wf : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (rooted : DescribeProof.RootTypes.Rooted rd B st) : SiteEdges.ResultsTyped st acts :=
  expr_results undeclared reads laws hf map walk mem made wf formed rooted

end Kernel.SiteResults
