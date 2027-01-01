import Whitefoot.SafetyProof.EdgeResults

/-! # The operations of an edge a site judges have their rows' types [OP-17, STATE-3, PAR-1] -/

namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges StateProof.Extend DescribeProof

variable {prm : RowParams} {src : Source} {f : SourceFn} {ms : List SoloMember} {D : SPt → Prop} {p : SPt}
  {st : SiteState src} {bound : List (String × Owned)}

/-- An operation anywhere on a judged edge has its row's type, with no run in
hand and nothing said of the operation. -/
example
    (undeclared : ∀ path row, prm.callee src path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared src row = none)
    (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (F : PointsFormed (soloCode prm src f ms) (siteJudge prm src f ms) D)
    {pre post : List (Act (siteStateSetting src))} {name r : String} {args : List String} {ty : MT}
    (edge : SiteEdge prm src f ms D p st (pre ++ .row name r args ty :: post)) {occ : Occurrence} {row : ScalarRow}
    {rt : Ty} (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? (st.applyAll pre) r args = some occ)
    (selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt))
    (loud : QuotientProof.silent occ.op rt = false) : ty = MT.owned rt :=
  site_results undeclared reads laws hf starts F edge pre name r args ty post occ row rt rfl read selected loud

/-- A counted binder's step that states another type than its literal's is no such step. -/
example {ty : MT} {root a one next : String} (other : ty ≠ MT.owned (.int 64 false)) :
    ¬ RowBlocks.Counted (siteSourceParams src prm) [.read a root [],
      .lit one (.int 64 false 1) (MT.owned (.int 64 false)),
      .row next (rowKeyOf "+" []) [a, one] ty] := by
  rintro ⟨_, _, _, _, _, _, eq⟩
  cases eq
  exact other rfl

/-- An evaluation reads the edges of a site with nothing said of its operations. -/
example {R : Reader} {parts : SiteParts R} {program : SourceProgram} {fr : Frame SourcePt} {fn : SourceFn}
    {ms : List SoloMember} {D : SPt → Prop}
    {B : SiteState (R.source program) → ArrivalAt (siteStateSetting (R.source program)) → (SValuation → Prop) → Prop}
    {row : List RowEvent → List (Act (siteStateSetting (R.source program))) → SiteState (R.source program) →
      ArrivalAt (siteStateSetting (R.source program)) → (SValuation → Prop) → Prop}
    (undeclared : ∀ path row, (R.params program).callee (R.source program) path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared (R.source program) row = none)
    (reads : SiteReads (R.source program) (R.params program) (Code.consts (P := SourcePt) (R.code program)))
    (laws : StateLaws (siteStateSetting (R.source program))) (found : (R.source program).fn? fr.point.fn = some fn)
    (starts : ∀ sig, (siteStateParams (R.source program) (R.params program)).entry fn = some sig → sig.formed = true)
    (F : PointsFormed (soloCode (R.params program) (R.source program) fn ms)
      (siteJudge (R.params program) (R.source program) fn ms) D) :
    EdgeFacts (siteReader R parts) program fr fn
      (siteSource (R.params program) (R.source program) fn ms D (SPt.of fr.point) B row) :=
  judged_facts undeclared reads laws found starts F

example {R : Reader} {parts : SiteParts R} {program : SourceProgram} {fr : Frame SourcePt} {fn : SourceFn}
    {ms : List SoloMember} {D : SPt → Prop}
    {B : SiteState (R.source program) → ArrivalAt (siteStateSetting (R.source program)) → (SValuation → Prop) → Prop}
    {row : List RowEvent → List (Act (siteStateSetting (R.source program))) → SiteState (R.source program) →
      ArrivalAt (siteStateSetting (R.source program)) → (SValuation → Prop) → Prop}
    (undeclared : ∀ path row, (R.params program).callee (R.source program) path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared (R.source program) row = none)
    (reads : SiteReads (R.source program) (R.params program) (Code.consts (P := SourcePt) (R.code program)))
    (laws : StateLaws (siteStateSetting (R.source program))) (found : (R.source program).fn? fr.point.fn = some fn)
    (starts : ∀ sig, (siteStateParams (R.source program) (R.params program)).entry fn = some sig → sig.formed = true)
    (F : PointsFormed (soloCode (R.params program) (R.source program) fn ms)
      (siteJudge (R.params program) (R.source program) fn ms) D)
    {acts : List (Act (siteStateSetting (R.source program)))} {st : SiteState (R.source program)}
    {a : ArrivalAt (siteStateSetting (R.source program))} {held : SValuation → Prop}
    (on : (siteSource (R.params program) (R.source program) fn ms D (SPt.of fr.point) B row).At acts st a held) :
    ∃ st0 a0 before after inputs out,
      SiteEdge (R.params program) (R.source program) fn ms D (SPt.of fr.point) st0 (before ++ acts ++ after) ∧
      B st0 a0 inputs ∧ st = st0.applyAll before ∧ SiteSteps.Performs st0 before a0 a inputs out ∧
      SiteBeside held out st (siteActs st0 before) a :=
  judged_performs (parts := parts) undeclared reads laws found starts F on

end Kernel.SiteEdges
