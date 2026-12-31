module

public import Whitefoot.SafetyPremises.Common

@[expose] public section


namespace Kernel

variable {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
  (received : start.Formed)

/-! ## Chapter 9 -/

/-- What `CallStepsProgress` takes beside what acceptance, the trusted base
and the other chapters give (part L6).

- `realizes`: the code realizes the calls, `RealizesCalls` (part L2, #1225;
  the map between the two views' nodes, #762).
- `structural`: the code's control follows the bodies' graphs (part L2,
  #1225).
- `members`: each overlapped member stays at its run's points and ends where
  the witness says (part L2, #1225). The witness reads both classes from a
  point of the code (#762): a point where a member executes carries its
  caller (`SourcePt.caller`), and the phase says where a member ends
  (`SourcePt.returnsMember`).
- `cells`: the type cells, the types' integers, variants and results, and the
  witness's reading of a variant and of the two tags agree
  (`CellsMatchTypes`; #762). `actualCellsMatch` proves it of the cells read
  from a program's declarations. -/
structure CallPremises : Prop where
  realizes : RaceFreeRuns (R.started src start received) env →
    RealizesCalls (R.started src start received) env (R.functions src) (w.realization src)
  structural : ControlCellsStructural (R.started src start received) (R.functions src) (w.realization src)
  members : MembersRealized (R.started src start received) (R.functions src) (w.realization src)
  cells : letI := R.bodyTypes src; CellsMatchTypes (R.cells src) w.variantOf w.okTag w.errTag

end Kernel
