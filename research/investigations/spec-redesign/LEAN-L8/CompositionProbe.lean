import Fixtures.JoinPartBounds
import Whitefoot.StateProof.Compose
import Whitefoot.StateProof.Entry
import Whitefoot.StateProof.Invariant
import Whitefoot.StateProof.ReadMap
import Whitefoot.StateProof.JoinParts
import Whitefoot.StateProof.Header
import Whitefoot.StateProof.Header.Invariants
import Whitefoot.StateProof.Header.Binder
import Whitefoot.StateProof.Header.Kept
import Whitefoot.StateProof.Header.Summaries
import Whitefoot.StateProof.Call
import Whitefoot.StateProof.CallReads
import Whitefoot.StateProof.CallWrites
import Whitefoot.SafetyProof.MemberEntry
import Whitefoot.Determinism

namespace CompositionProbe
open Kernel Kernel.StateProof

example : ValueActsCovered := ValueActs.valueActsCovered transfersExtend
example : EdgeActsCovered := edgeActsCovered_of transfersExtend valuesForCovered
example : EntryCovered := entryCovered_of transfersExtend readMapMeans valuesForCovered
example : JoinBoundsHold := joinBoundsHold_of transfersExtend
example : JoinKeepsCovered := joinKeepsCovered_of (joinBoundsHold_of transfersExtend) transfersExtend
example : HeaderCoversEveryIteration :=
  headerCoversEveryIteration_of headerExtends headerIterationsKept headerSummariesAgree
    headerBinderCovered headerInvariantsCovered
example : CallReadMapAgrees := callReadMapAgrees_of transfersExtend tableReads
example : CallContinuationCovered :=
  callContinuationCovered_of readMapMeans callWritesCovered (callReadMapAgrees_of transfersExtend tableReads)
example : LocalInvariantHolds := localInvariantHolds_of transfersExtend valuesForCovered readMapMeans
example : UninhabitedBodyDerivesAll := uninhabitedBodyDerivesAll_of transfersExtend

-- The isolated replay theorem can be used at the failing step, even
-- when the original environment can report exhaustion elsewhere.
theorem taken {C P Q : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}
    (joins : MemberJoinTransfers) (reach : Reaches c env (Machine.start c) m)
    (facts : Reaches c env.noExhaustion (Machine.start c) m → MemberFacts c env.noExhaustion J V den T m)
    {y : StrandId} {k : MemberKey} (mem : (y, k) ∈ m.members) (yes : k.taken = true)
    (why : String) (stuck : stepStrand c env m y = .stop (.stuck why)) : False := by
  have room : m.exhausted env = false := by
    cases e : m.exhausted env with
    | false => rfl
    | true =>
      cases a : m.ended with
      | some z => simp [stepStrand, a] at stuck
      | none =>
        cases b : m.strand? y with
        | none => simp [stepStrand, a, b] at stuck
        | some st => cases d : st.completed <;> simp [stepStrand, a, b, d, e] at stuck
  exact MemberEntry.actual joins C P Q c env.noExhaustion J V den T m
    (facts (reaches_noExhaustion reach)) y k mem yes why
    ((stepStrand_noExhaustion c env m y room).trans stuck)

open RelProbe StateProbe StateCounter

def model : StateSetting := { JoinPartBounds.px with rowPaths := fun _ _ => [{path := []}] }
def start (run : Bool) : State model :=
  let sig : EntrySig model :=
    { fn := "f", params := [("p", T.ref (T.arr (T.arr u64)), true)], ctx := {},
      ranges := if run then [("p", .contiguous)] else [],
      contract := { params := ["p"], result := "result", requires := [], ensures := [] } }
  (entryRoots model sig).addValue "i" (.lit (.int 64 false 0)) u64

def row (run via : Bool) : State model :=
  let s := start run
  let r := if via then s.readThrough "row" "&p" [.index "i"] else s.readInto "row" "p^" [.index "i"]
  r.measureOf "len" "row" "len"

def kind (s : State model) : String :=
  match s.node? "row" with
  | some ⟨_, .val (.read ..), _⟩ => "read"
  | some ⟨_, .val (.slot ..), _⟩ => "slot"
  | some ⟨_, .val (.refRead ..), _⟩ => "refRead"
  | _ => "other"

def detected (s : State model) : Bool :=
  s.measuresOfVer (entryVerName "p^") == [([.index "i"], "len")] &&
    s.measureAt? (entryVerName "p^") [.index "i"] "len" == some "len"

#guard [row false false, row false true, row true false, row true true].all fun s =>
  s.WellFormed && s.isVal "len"
#guard kind (row false true) == "read" && detected (row false true)
#guard kind (row true false) == "slot" && !(detected (row true false))
#guard kind (row true true) == "refRead" && !(detected (row true true))

end CompositionProbe
