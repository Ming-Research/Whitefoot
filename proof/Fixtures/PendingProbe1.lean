import Fixtures.PendingTerm

namespace MemberProbe.CopyCases.Pending
open Kernel DerivedSites

partial def showRow (n : Nat) : Row SourcePt → String
  | .read p k => s!"read {reprStr p}; " ++ showRow n (k (.owned (.int 64 false 1)))
  | .consume p k _ => s!"consume {reprStr p}; " ++ showRow n (k (.owned (.int 64 false 1)))
  | .write p v r => s!"write {reprStr p} := {reprStr v}; " ++ showRow n r
  | .claim p _ _ => s!"claim {reprStr p}"
  | .outside why => s!"outside {why}"
  | .finish c => match c with
    | .goto q => s!"goto {reprStr q}"
    | .ret vs => s!"ret {vs.length}"
    | .scopeExit ends rel q => s!"scopeExit {ends} rel {reprStr (rel.map (·.1))} to {reprStr q}"
    | .call e args dests next => s!"call {reprStr e} {reprStr args} {reprStr dests} {reprStr next}"
    | .overlap ms cs q => s!"overlap {reprStr ms} cells {cs.length} {reprStr q}"
    | _ => "other"

#eval show IO Unit from do
  for (fn, pos, ph) in [("put", [0], 0), ("put", [1], 0), ("put", [1], 4), ("put", [2], 0), ("work", [0], 0), ("work", [0], 2),
      ("work", [0], 19), ("work", [0], 21), ("work", [1], 0), ("work", [1], 4), ("main", [0], 0), ("main", [2], 0), ("main", [3], 0), ("main", [3], 4)] do
    IO.println s!"{fn} {pos} {ph}: {showRow 0 (Code.rowAt termCode (⟨fn, pos, ph, none⟩ : SourcePt) ([], 0))}"

/-- The machines of the executions that lead to `last`. -/
partial def leading (last m : Machine SourcePt) (path : List StrandId) : List (List StrandId × Nat) :=
  let here := (m.trace.toList == (last.trace.toList.take m.trace.size))
  if !here then [] else
  (path.reverse, m.trace.size) :: (strandSteps termCode taking.unordered m).flatMap fun (s, u) => leading last u (s :: path)

def ms : Nat → Machine SourcePt
  | 0 => Machine.start termCode
  | n + 1 =>
    let m := ms n
    (stepBy termCode taking.unordered m (pick m)).getD m

#eval show IO Unit from do
  for p in [14, 15] do
    let l := leading (ms p) (ms 0) []
    IO.println s!"{p}: {l.length}"
    for x in l do IO.println s!"  {x}"

end MemberProbe.CopyCases.Pending
