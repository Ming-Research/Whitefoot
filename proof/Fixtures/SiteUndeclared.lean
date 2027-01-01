import Whitefoot.ReadProgram.SiteUndeclared

/-! # A scalar row names no function of the site's own reading [OP-17, HOST-1] -/

namespace Kernel.ReadProgram.Laws

/-- So the condition of `site_results` holds of each program the reader reads. -/
example {g : Given} {program : SourceProgram} {r : Parallel} (read : readParallel g program = .ok r) :
    ∀ path row, r.code.base.params.callee r.built.source path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared r.built.source row = none :=
  siteUndeclared read

/-- The prelude's host function is declared, so the condition is not true of each name. -/
example (src : Source) : secondCaseDeclared src "std::process::exit_status" ≠ none := by
  unfold secondCaseDeclared
  rw [ite_eq_left (beq_self_eq_true _)]
  exact fun h => by cases h

end Kernel.ReadProgram.Laws
