module

public import Whitefoot.CallProof.Beginnings
public import Whitefoot.DescribeProof.EntrySteps
public import Whitefoot.EntryReturnStatements

/-!
# The rows that begin an activation are the source's (part L8, #2176)

Chapter 9 places each frame of an execution at a node of a body, where an
overlapped member ends, or in a definition the build supplies (`CallProof.At`).
The row of a definition begins no activation (`SuppliedConfined`), and that of a
member's end returns. So a row that calls, starts or transfers stands at a node,
in a function of the source (`PointsPlaced.source`). This takes no node of a
library point, and no reason for which the code stops there.
-/

@[expose] public section


namespace Kernel.DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits}

/-- The premises chapter 9's statements about points take. -/
theorem points_laid (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) :
    letI := R.bodyTypes src
    CallProof.Laid (R.functions src) (R.started src entryStart received) (w.realization src) :=
  letI := R.bodyTypes src
  { accepted := h.accepts.calls
    nodes := (h.calls.realizes free).1
    structural := h.calls.structural
    members := h.calls.members
    supplied := h.base.supplied }

/-- A row that ends in a control only a node owns, and does not return, stands
in the source. -/
theorem row_source (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt}
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store}
    {events : List RowEvent} {ctl : Control SourcePt}
    (row : RanRow (R.started src entryStart received) m s st f callers store events ctl)
    (owned : ¬ ownedByNoKind ctl) (goes : ∀ rs, ctl ≠ .ret rs) : R.InSource src f.point := by
  letI := R.bodyTypes src
  have laid := points_laid h free
  obtain ⟨fn, at_, _⟩ := CallProof.chained_all (laid.chained reach st (List.mem_of_find?_eq_some row.found)) f
    (by rw [row.frames]; exact List.mem_cons_self)
  have ran := row.ran
  cases at_ with
  | node _ _ site _ =>
    have site : (R.layout src).site f.point = some (fn, _) := site
    exact h.placed.source _ (.inl (by rw [site]; rfl))
  | ended last =>
    have last : w.memberEnd f.point = some fn := last
    exact h.placed.source _ (.inr (by rw [last]; rfl))
  | @supplied fd hf hb host marked =>
    rcases ((laid.supplied.2 fn fd hf hb host).2 f.point f.act marked).exec ran with ⟨kind, _⟩ | ⟨rs, eq, _⟩
    · exact absurd kind owned
    · exact absurd eq (goes rs)

/-- A row that calls or starts stands in the source. -/
theorem enters_source (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt}
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store}
    {events : List RowEvent} {ctl : Control SourcePt}
    (row : RanRow (R.started src entryStart received) m s st f callers store events ctl)
    {entry : SourcePt} {args : List (String × Held)} (enters : EntryRows.Entering ctl entry args) :
    R.InSource src f.point := by
  rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
    exact row_source h free reach row id (by intro _ eq; cases eq)

end Kernel.DescribeProof
