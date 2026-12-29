import Whitefoot.SafetyProof.MemberOperands
import Whitefoot.SourceRowsProof

namespace Probe.MemberArguments
open Kernel Kernel.MemberEntry

/-- Inspect a failure without requiring a successful instruction or
a later control. The marked row ends as soon as it has all the operands. -/
example {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
    {scope : List (String × String)} {fuel : Nat} {args : List Tree}
    {k : List Held → Row SourcePt} {s t : Store} {events : List RowEvent} {why : String}
    (path : RowPrefix r (withAtoms prm src act scope fuel args k) s (.outside why) t events) :
    let marked := withAtoms prm src act scope fuel args (fun hs => Row.finish (.goto hs))
    RowPrefix r marked s (.outside why) t events ∨
      ∃ hs u pre rest, events = pre ++ rest ∧
        RowPrefix r marked s (.finish (.goto hs)) u pre ∧
        RowPrefix r (k hs) u (.outside why) t rest :=
  argumentsOutside path

end Probe.MemberArguments
