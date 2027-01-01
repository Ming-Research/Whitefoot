import Whitefoot.SiteMeasures
import Whitefoot.DescribeProof.ReferentVersions.ActivationRows

/-! A direct write needs no evidence of a value written through a reference. -/

namespace Kernel.SiteSteps

open StateProof ReferentVersions

example {src : Source} {α : Type} {body : Body α} {id : ActId}
    {s : SiteState src} {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation}
    {root ver : String} {path : SPath} {wk : WriteKind} {known : List (String × FormalReads)}
    (laws : StateLaws (siteStateSetting src)) (cells : SourceCells (siteStateSetting src))
    (h : Measured s a prior v) (typed : RowsTyped s v) (start : RowStart known body id s a)
    (formed : EdgeFormed s [.write root path wk ver])
    (shape : EdgeShape (σ := siteStateSetting src) (.write root path wk ver))
    (own : ∀ y, root ≠ referentName y) (real : wk ≠ .effect)
    (selected : RowsSelected _ s body.row) :
    StepsSupport body.row id s [.write root path wk ver] a prior :=
  support_direct laws cells h typed start formed shape own real selected

end Kernel.SiteSteps
