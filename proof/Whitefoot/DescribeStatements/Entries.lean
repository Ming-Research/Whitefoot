module

public import Whitefoot.DescribeStatements.ClauseReads
public import Whitefoot.DescribeStatements.Headers

/-!
An activation begins at an entry and resumes a call at its
continuation. `DescribeProof/Entries.lean` assembles these from the entry
and call statements. See `research/investigations/spec-redesign/LEAN-L8/Entry.md`,
`BodyReturn.md`, `InPlaceCall.md` and `2023.md` for their assignments.
-/

@[expose] public section


namespace Kernel

variable {R : Reader}

/-! ## Piece 3: entries and returns (#1912) -/

/-- What an activation's first arrival and a call's return are of the symbolic
code. A call runs a body, calls the host or evaluates an operation in place.
Each has a continuation. `RowsTake` gives there
only the evaluation of the call's arguments (`calls`), and its other fields
speak of points that make no call. This structure says what the call then
gives.

- `enters`: the first arrival of an activation of a function of the source is
  reached from a run at its function's entry, whose arrival meets
  `EntryArrival`.
- `returns`: where the activation arrived before at a point that makes a call,
  its arrival is reached from a run at the call's continuation. The run is
  what the call gives the caller: what it wrote (`CallReturned`, with
  `writesAlike` at each place its row names and `shownAlike` at each part it
  brings into view), the source of each referent its clauses read
  (`ReturnSelectionSource`), the postconditions its callee's exits owe, and
  the acts that take its result. Of a call made in place it is that the step
  ran the row's function (`rowExecuted`) at operands that agree with the
  symbolic ones (`rowAgrees`).
- `ends`: a row that returns what a call it makes gave it, in place or by a
  body, is at an end that names it. -/
structure EntersAndReturns (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  enters : ∀ s f, Ready m s f → R.InSource src f.point → Reader.Arrives (m :: prior) s f →
    R.lastPoint src prior s f = none →
    ∃ start sig, SymCode.into (R.symbolic src) start = .entry sig ∧ R.ReachedFrom src m prior s f start
  returns : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ p, R.lastPoint src prior s f = some p →
    PassesCall (R.symbolic src) (SPt.of p) →
    ∃ start before info after, SymCode.into (R.symbolic src) start = .continuation (SPt.of p) before info after ∧
      R.ReachedFrom src m prior s f start
  ends : R.Described src env start (m :: prior) → ∀ s f st, Ready m s f → m.strand? s = some st →
    PassesCall (R.symbolic src) (SPt.of f.point) →
    ∀ store events rs,
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs) →
      R.EndsAt src m prior s f rs (m.afterRow s store events)

/-! ## What piece 3 gives -/

/-- Entries and returns, where a callee's row reaches its ends as `RowTakesActs`
says, other sources keep what a state reads, and the clauses' reads are
available. The requirements hold at an entry because the caller's state, which
derives them, covers the call, and the postconditions at a return because the
callee's covers its end: so a run is covered (`StepStaysCovered`) by code that
is formed (`AcceptedCodeFormed`). A call can be the last act of a loop's body:
the versions over the back edge that leaves its return take
`HeaderPartsFollow`, as after an overlap site (`SiteStepsTaken`). -/
def EntriesAndReturns : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs → ClauseReadsAvailable →
    HeaderPartsFollow → EveryDescribed EntersAndReturns

end Kernel
