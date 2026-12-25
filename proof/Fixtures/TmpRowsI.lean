import Fixtures.RowPrograms

namespace Probe.TypedRows

open Kernel RowPoints

theorem calls_formed : SourceFormed calls.base.params calls.base.source := by
  obtain ⟨toks, parses⟩ := overlapCaseParses
  exact formed_of parses (by decide +kernel) (by decide +kernel)

theorem loops_formed : SourceFormed loops.base.params loops.base.source := by
  obtain ⟨toks, parses⟩ := firstCaseParses
  exact formed_of parses (by decide +kernel) (by decide +kernel)


end Probe.TypedRows
