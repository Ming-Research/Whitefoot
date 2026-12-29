import Whitefoot.SafetyProof.MemberLayers

namespace Probe.MemberLayers
open Kernel

variable {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember}
  {p first : SPos}

/-- A later statement starts at the first statement, even inside a
member whose own entry removed invariants. -/
example {i : Into (siteStateSetting src) SPt} (later : first ≠ p)
    (found : (soloCode prm src f outer).table.lookup { fn := f.name, pos := p } = some i) :
    (soloCode prm src f (outer ++ [.statement first p])).table.lookup { fn := f.name, pos := p } =
      some (.step { fn := f.name, pos := first } []) :=
  MemberEntry.statementEntry later found

example {e : SPt} {acts : List (Act (siteStateSetting src))} {h : HeaderInfo}
    (found : (soloCode prm src f outer).table.lookup { fn := f.name, pos := p, tag := "header" } =
      some (.header e acts h)) :
    let c := soloCode prm src f (outer ++ [.iteration p])
    let q : SPt := { fn := f.name, pos := p, tag := "header" }
    c.table.lookup q = some (.header e acts { h with writes := [], summaries := [], invariants := [] }) ∧
      c.nexts.lookup q = none :=
  MemberEntry.iterationEntry found

end Probe.MemberLayers
