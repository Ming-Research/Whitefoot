import Whitefoot.OverlapCase
import Fixtures.Examples

namespace Probe.ParallelDump
open Kernel

def params : RowParams :=
  { firstCaseParams with release := releasesOf [
      (("main", binderName "left" [0]), "u64"), (("main", binderName "right" [1]), "u64"),
      (("main", binderName "sum" [4]), "u64"), (("store", "value"), "u64")] }

def code : SiteCode := ⟨{ source := overlapCaseSource, params }, overlapCaseSites⟩

def dump (env : Env) : Nat → Machine SourcePt → List String
  | 0, _ => ["fuel"]
  | k + 1, m =>
    let here := match m.strand? [] with
      | some st => match st.frames with
        | f :: _ =>
          let row := match execRow st.reach (Code.rowAt code f.point f.act) m.store [] with
            | .ok _ evs ctl => s!"{reprStr (evs.filterMap fun | RowEvent.access a _ => some a | _ => none)} binds {(evs.filter fun | RowEvent.refBind .. => true | _ => false).length} => {match ctl with
                | .goto p => s!"goto {reprStr p}"
                | .call e args d p => s!"call {reprStr e} {reprStr args} {reprStr d} {reprStr p}"
                | .ret rs => s!"ret {reprStr (rs.map Held.owned)}"
                | .overlap ms _ p => s!"overlap {reprStr ms} {reprStr p}"
                | .scopeExit ends rel p => s!"exit {ends} {reprStr (rel.map fun (r : Place × (Owned → List ObjId)) => r.1)} {reprStr p}"
                | .endExecution n a s _ => s!"end {n} {reprStr (a.map Held.owned)} {reprStr s}"
                | .host .. => "host"
                | _ => "other"}"
            | .stuck why => s!"stuck {why}"
          s!"{reprStr f.point} act {reprStr f.act} pending {st.pending.length} frames {st.frames.length}\n    {row}"
        | [] => "no frame"
      | none => "no strand"
    here :: match nextMachines code env m with
      | n :: _ => dump env k n
      | [] => ["final"]

#eval IO.println ("\n".intercalate (dump {} 60 (Machine.start code)))
end Probe.ParallelDump
