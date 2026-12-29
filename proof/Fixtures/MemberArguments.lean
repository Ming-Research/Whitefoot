import Whitefoot.SafetyProof.MemberOperands
import Whitefoot.SafetyProof.MemberArguments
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

/-- The marker follows the same outer bindings as the relocated row. -/
example {r : StrandReach} {prm : RowParams} {src : Source} {act own : ActId}
    {scope : List (String × String)} {fuel : Nat} {args : List Tree}
    {k : List Held → Row SourcePt} {s t : Store} {events : List RowEvent} {why : String}
    (w : MemberAt)
    (path : RowPrefix r (w.row own (withAtoms prm src act scope fuel args k))
      s (.outside why) t events) :
    let marked := argumentHomes w own
      (withAtoms prm src act scope fuel args (fun hs => Row.finish (.goto hs)))
    RowPrefix r marked s (.outside why) t events ∨
      ∃ hs u pre rest, events = pre ++ rest ∧
        RowPrefix r marked s (.finish (.goto hs)) u pre ∧
        RowPrefix r (w.row own (k hs)) u (.outside why) t rest :=
  (arguments.member w own).outsideCut path

end Probe.MemberArguments
