import Whitefoot.SafetyProof.MemberOldValue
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

namespace Probe.MemberOldValue
open Kernel AccumulatedForms

/-- In each loop the first statement copies s to t. Check that read
and the next use separately, including where no site is granted. -/
private def throughTemporary (body : List String) : Option Bool := do
  let src := withArray 64 ("    let t = s;" :: body)
  let f ← src.fn? "main"
  let c := MemberCtx.of DerivedSites.params src f [] (.iteration [2]) [binderName "s" [0]]
  guard ((c.statementAccesses [2,0,0]).any fun a => match a.use with
    | .cellRead 0 true => true
    | _ => false)
  let t ← c.stmt? [2,0,1]
  return c.misuses [2,0,1] t 0

#eval show IO Unit from do
  let update := "    set s = t +wrap 1_u64;"
  unless throughTemporary [update] == some false do throw <| IO.userError "lost old value"
  unless throughTemporary ["    let x = a[t];", update] == some true do throw <| IO.userError "index"
  unless throughTemporary ["    let d = t - 1_u64;", update] == some true do throw <| IO.userError "subtraction"

end Probe.MemberOldValue
