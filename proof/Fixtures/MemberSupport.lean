import Whitefoot.SiteMeasures

/-! A run of operations, selections and bindings needs no evidence of a parameter
edit. This includes steps that record facts and steps with known results. -/

namespace Kernel.SiteSteps

open StateProof DescribeProof.FormalsApart

example {src : Source} {α : Type} {body : Body α} {saved : Store} {id : ActId}
    {s : SiteState src} {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation}
    {acts : List (Act (siteStateSetting src))}
    (laws : StateLaws (siteStateSetting src)) (cells : SourceCells (siteStateSetting src))
    (h : Measured s a prior v) (typed : RowsTyped s v) (sep : Separate s a)
    (apart : ParameterWritesApart saved body id)
    (shape : ∀ act ∈ acts, EdgeShape act) (quiet : ∀ act ∈ acts, act.writes = false) :
    StepsSupport body.row id s acts a prior :=
  support_of_no_writes laws cells h typed sep apart shape quiet

end Kernel.SiteSteps
