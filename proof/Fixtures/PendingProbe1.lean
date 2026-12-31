import Fixtures.PendingTerm
import Fixtures.FiniteRun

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

def whoP (k : Nat) : StrandId :=
  ([[], [0], [0], [1], [1], [], [], [], [], [], [2], [2], [2, 0], [2, 1], [2, 1], [2, 1]] : List StrandId).getD k []

/-- The machines of the executions that lead to `last`. -/
partial def leading (last : List Event) (m : Machine SourcePt) (path : List StepSource) : List (List StepSource × Nat) :=
  if !m.trace.toList.isPrefixOf last then [] else
  (path.reverse, m.trace.size) :: (stepSources m).flatMap fun s =>
    match stepAt termCode taking.unordered m s with
    | some u => leading last u (s :: path)
    | none => []

def machines : Nat → Machine SourcePt → List (Machine SourcePt)
  | 0, m => [m]
  | n + 1, m => m :: machines n ((stepBy termCode taking.unordered m (whoP (16 - (n + 1)))).getD m)

#eval show IO Unit from do
  let all := machines 16 (Machine.start termCode)
  let mut k := 0
  for m in all do
    IO.println s!"== {k} trace {m.trace.size} ended {m.ended.isSome}"
    for y in m.strands do
      IO.println s!"  strand {y.id} origin {y.origin} pending {y.pending.length} redirect {y.redirect.length} frames"
      for f in y.frames do IO.println s!"    {reprStr f.act} {reprStr f.point}"
    IO.println s!"  members {reprStr m.members}"
    for (r, h) in m.store.roots do IO.println s!"  {reprStr r} = {reprStr h} keys {reprStr h.support.places}"
    IO.println s!"  holds a {m.store.holdsReference (.binding ([], 0) "a@[0]")} b {m.store.holdsReference (.binding ([], 0) "b@[1]")}"
    k := k + 1
  for p in [14, 16] do
    match all[p]? with
    | some last =>
      let l := leading last.trace.toList (Machine.start termCode) []
      IO.println s!"{p}: {l.length}"
      for x in l do IO.println s!"  {x.1.length} {x.2}"
    | none => pure ()

end MemberProbe.CopyCases.Pending
