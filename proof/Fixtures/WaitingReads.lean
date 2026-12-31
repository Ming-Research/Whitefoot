import Whitefoot.DescribeProof.Expressions.WaitingHandles
import Whitefoot.DescribeProof.Expressions.GuardPositions
import Fixtures.GuardEntry
import Fixtures.DeclaredPlaces
import Whitefoot.DescribeProof.Expressions.WaitingCuts

/-!
# Source and waiting-frame inputs to the expression walks (#2225)
-/

namespace WaitingReads

open Kernel Kernel.DescribeProof

example : ∀ (R : Reader) src, R.Reads src → GuardPositions (R.source src) :=
  guardPositions_of_reads

example (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (others : OthersAndAtomic) :
    EveryDescribed GuardsTake :=
  guards_of_reads places forms entries selections covered formed typed ways selects refs known led keys others

example : StepStaysCovered → EveryDescribed HandlesRead := handlesRead_of_waiting

-- The reads at one machine take the steps that led to it, and no other run.
example {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (h : LandsAt w permits src env start received m) (covered : StepStaysCovered)
    (tries : AttemptsMatch w src env start received)
    (rows : ∀ n ∈ prior, RowsStayLocalIn (R.started src start received) env n)
    (so : DescribedSoFar (R := R) src env start received m prior) : HandlesRead R src env start m prior :=
  handles_read_at h covered tries rows so

-- #2154 has the coverage in scope and passes no separate handle premise.
example (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (others : OthersAndAtomic) :
    EveryDescribed HandlesTake :=
  handles_of_waiting places forms entries selections covered formed typed ways selects refs known led keys others

-- A strand that waits stands at the entry. A reading the guard has at that
-- phase only (#2201) therefore still serves every wait.
example {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {fn : SourceFn} {st : Strand SourcePt} {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : SourcePt} {callers : List (Frame SourcePt)}
    (h : LandsAt w permits src env start received m) (covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (look : m.strand? s = some st) (mode : st.mode = .atomic o hd seen next)
    (frames : st.frames = f :: callers) (found : (R.source src).fn? f.point.fn = some fn) :
    f.point.phase = 0 :=
  (WaitingCuts.waiting_origin h covered so look mode frames found).2.1

-- The two occurrences spell the same expression. Only their positions
-- differ. This probes the parsed tree, independently of type acceptance.
private def sameSpelling : Option (Bool × Bool × Bool × Bool) := do
  let tree ← DeclaredPlaces.treeOf ("fn test(x: &Shared<Bool>) -> result: Bool reads(x) waits {\n" ++
    "  atomic x = &x^ when x^ {\n    return x^;\n  }\n}\n")
  let f ← (readSource tree).fn? "test"
  let s ← stmtAt f.body [0]
  let (_, p) ← (atomicTargets s).head?
  let g ← atomicGuard? s
  return (g.tokens.map (·.text) == (placeExpr p).tokens.map (·.text),
    TypedWalks.typed f [0] (placeExpr p), TypedWalks.typed f [0] g, TypedWalks.typed f [0, 0, 0] g)

#guard sameSpelling == some (true, true, false, true)

end WaitingReads
