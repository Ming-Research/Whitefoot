import Whitefoot.CellStatements
import Fixtures.AccumulatedForms

namespace Probe.MemberOldValue
open Kernel

/-- The read and every later use of a temporary are checked in the same
member, without executing any of the later statements. -/
example {prm : RowParams} {src : Source} {s : SourceSite} (site : s ∈ sitesOf prm src)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo)
    {i : Nat} (listed : i < (s.cells prm src).length)
    {p : SPos} (here : p ∈ m.positions f) {a : FootAccess SitePlace} {old : Bool}
    (read : a ∈ (s.ctx prm src f m).statementAccesses p) (use : a.use = .cellRead i old) :
    old = true ∧ ∀ q ∈ m.positions f, ∀ t, (s.ctx prm src f m).stmt? q = some t →
      (s.ctx prm src f m).misuses q t i = false :=
  MemberEntry.oldRead site fn member listed here read use

end Probe.MemberOldValue
