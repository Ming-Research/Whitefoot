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

namespace Probe.MemberLayers
open Kernel

/-- Even a single scaled step needs a matching history in the entered
code. Missing histories cannot discharge the obligation vacuously. -/
example {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember}
    {m : SoloMember} {st : State (siteStateSetting src)} {place : PlaceKind} {n : Nat}
    {goal : Stated} {steps : List ProofUse}
    (scaled : steps.any (fun | .scaled .. => true | _ => false) = true)
    (derived : siteDerivationFor src (soloCode prm src f (outer ++ [m])) st
      (.holds place n goal (some steps)) = true) :
    ∃ made, derivesWith src made st (.holds place n goal (some steps)) = true := by
  obtain ⟨⟨made,found⟩,all⟩ := MemberEntry.scaledHistory scaled derived
  exact ⟨made, all made found⟩

end Probe.MemberLayers
