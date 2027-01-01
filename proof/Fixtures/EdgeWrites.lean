import Whitefoot.SafetyProof.EdgeWrites

/-! # The writes of an edge a site judges [EFF-1, PAR-1] -/

namespace Kernel.SiteEdges

open StateProof SiteSteps ReferentVersions

variable {prm : RowParams} {src : Source} {f : SourceFn} {ms : List SoloMember} {D : SPt → Prop} {p : SPt}
  {st : SiteState src} {acts pre post : List (Act (siteStateSetting src))} {bound : List (String × Owned)}

/-- A part of a judged edge has its support from the declaration and the
start of the activation. Only a write through a reference is asked about. -/
example {α : Type} {body : Body α} {id : ActId} {a : ArrivalAt (siteStateSetting src)}
    {prior : SValuation → Prop} {v : SValuation}
    (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src))
    (cells : SourceCells (siteStateSetting src))
    (hf : f ∈ src.fns) (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (F : PointsFormed (soloCode prm src f ms) (siteJudge prm src f ms) D)
    (edge : SiteEdge prm src f ms D p st (pre ++ post)) (measured : Measured st a prior v) (typed : RowsTyped st v)
    (start : RowStart (siteFixes src prm f).known body id st a)
    (declared : ∀ sig, (siteStateParams src prm).entry f = some sig → EntrySelected _ sig body.row)
    (through : ∀ before ref path wk ver after, pre = before ++ .through ref path wk ver :: after →
      ∀ d mid, Performs st before a d prior mid → FillsAt (siteActs st before) [.through ref path wk ver] d mid) :
    StepsSupport body.row id st pre a prior :=
  edge_support reads laws cells hf starts F edge measured typed start declared through

/-- A binding the source writes to on a judged edge is no parameter's referent. -/
example (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (F : PointsFormed (soloCode prm src f ms) (siteJudge prm src f ms) D)
    {y ver : String} {path : SPath} {wk : WriteKind} :
    ¬ SiteEdge prm src f ms D p st (pre ++ .write (referentName y) path wk ver :: post) := fun edge =>
  (edge.names reads laws hf starts F (.write (referentName y) path wk ver) (by simp)).1 y rfl

end Kernel.SiteEdges
