import Fixtures.AccumulatedForms
import Fixtures.CellDomains
import Fixtures.CopyStepValues
import Whitefoot.ConcurrencyProof.SourceTargetRights

namespace Review2391.Launch
open Kernel DerivedSites MemberProbe

-- Compare the full index with the singleton reading on a two-reference call.
def effects : Option (List (Nat × String × String) × List (Nat × String × String)) := do
  let a ← AccumulatedForms.accepted.find? (·.name == "a call that accumulates two bindings by two rows")
  let s ← AccumulatedForms.siteAt a.source "main" a.first false
  let f ← a.source.fn? s.fn
  let m ← s.solo.head?
  let d ← (s.cells params a.source)[1]?
  guard (sitePermitted params a.source s)
  let seen := fun (ctx : MemberCtx) => ctx.view.accesses.filterMap fun x =>
    match x.use with
    | .callWrite i fn p => some (i, fn, p)
    | _ => none
  return (seen (s.ctx params a.source f m), seen ((MemberCtx.of params a.source f s.outer m).withCells [d.root]))

#guard effects.any fun (full, one) =>
  full.contains (0,"both","p") && full.contains (1,"both","q") && !full.contains (1,"both","p") &&
  one.contains (0,"both","q") && !one.contains (0,"both","p")

def launchWidths := [0,1].map fun i =>
  (CellDomains.launch (CellDomains.input i) 80 (Machine.start CellDomains.code)).toOption
#guard (match launchWidths with
  | [some (p, 8, 8), some (q, 64, 64)] => p == q
  | _ => false)

open Probe.JoinCopies Probe.CopyStepValues
#guard writes outerOnly == some [ordinary, ordinary] && writes both == some [joined, joined]
#guard atReduction outerOnly 3 fuel (Machine.start outerOnly) && atReduction both 1 fuel (Machine.start both)
#guard acrossSibling trial (.int 8 false 1) (.int 8 false 2) (some (.owned (.int 8 false 0)))
#guard acrossSibling mark (.int 8 false 7) (.int 8 false 7) none

end Review2391.Launch
