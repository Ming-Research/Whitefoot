module

public import Whitefoot.DescribeProof.Entries
public import Whitefoot.DescribeProof.MeasuredOccurrences
public import Whitefoot.SafetyProof.ReaderPath

/-! # The paths of the executions that overlap no members

`ArrivalPaths` lists, for each strand that executes a row of the source next, the
edges its activation took (`StatePath`). An edge carries the acts it took and
what a header, a local invariant or a return read there. That the state at
the path's end covers the arrival is `StatePath.record`'s conclusion, which
`ArrivalPaths.covered` reads at every machine of an execution. -/

@[expose] public section


namespace Kernel
open DescribeProof StateProof

/-- What the safety composition takes of the arrivals of executions that overlap
no members, as the source's statements have them: the edges that led to each.
`piecesDescribe` gives it of the executions that launch no group, and #2253
owes it of the others whose members run in order.

- `reads`: the program's symbolic code is the one chapter 12 reads.
- `paths`: each strand that executes a row of the source next has a path of edges
  to its arrival. -/
structure ArrivalPaths (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) : Prop where
  reads : R.Reads src
  paths : RaceFreeRuns (R.started src start received) env → ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
    Execution (R.started src start received) env (m :: prior) → NoneTaken m →
    ∀ s f, Ready (m.asStatements (R.code src)) s f → R.InSource src f.point →
      ∃ row alive inside inputs, StatePath (R.symbolic src) (R.derives src) row f.readAct alive inside (SPt.of f.point)
        (R.reading src (m.asStatements (R.code src)) (prior.map (Machine.asStatements (R.code src))) s f) inputs

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The state at each ready strand's point covers it, at every machine of the
execution: each machine ends an execution of its own, and the fold of a path
finds the valuation. -/
theorem ArrivalPaths.covered (h : ArrivalPaths R src env start received) (accepts : R.Accepts src)
    (laws : StateLaws (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src))
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) (none_ : NoneTaken m) :
    ArrivalsCoveredIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of (R.InSource src)
      ((m :: prior).map (Machine.asStatements (R.code src))) := by
  have rules : MeasureRules R src := ⟨accepts, h.reads, laws⟩
  refine property_in_view ex (Machine.asStatements (R.code src)) (Machine.asStatements_ids _)
    (fun pt a => ∃ st, stateAt (R.symbolic src) (R.derives src) (SPt.of pt) = some st ∧ Covers (R.setting src) st a) ?_
  intro n ys sub s f ready source
  obtain ⟨_, _, _, _, path⟩ := h.paths free n ys (execution_suffix _ n ys ex sub)
    (noneTaken_suffix prior m n ys ex none_ sub) s f ready source
  obtain ⟨st, v, record⟩ := path.record (rules.code sound)
  exact ⟨st, record.lookup, v, record.measured.covered⟩

#print axioms ArrivalPaths.covered

end Kernel
