import Whitefoot.TypeProof.Dependencies

/-! # Conditional composition of the FN-2 and FN-3 checks -/

namespace Kernel
namespace L3

theorem applicationChecks_of {sc : NameScope}
    (reports : ApplicationReports sc)
    (expand : ArgumentsPass sc.pr sc.l3 sc.p → CompleteRecords sc.p → ExpansionWitnesses sc)
    (kinds : ArgumentsPass sc.pr sc.l3 sc.p → KindChecks sc) : ApplicationChecks sc := by
  refine ⟨reports, kinds, ?_⟩
  intro args records
  have lists := expand args records
  have checks := kinds args
  refine ⟨lists.written, ?_, ?_⟩
  · intro q items binding
    obtain ⟨dst, xs, read⟩ := lists.binding q items binding
    exact ⟨dst, xs, read, checks.binding q items binding dst xs read⟩
  · intro c mem
    obtain ⟨id, xs, read⟩ := lists.initializer c mem
    exact ⟨id, xs, read, checks.initializer c mem id xs read⟩

end L3

theorem expandedArguments_of (cycles : BindingCycleChecks) (reports : ApplicationReportChecks)
    (expand : ArgumentExpansionExists) (kinds : ArgumentKindsAndScope)
    (numbering : ArgumentNumbering) (origins : ParameterOrigins)
    (subst : ArgumentSubstitution) (arity : InstantiationArity) (encoding : ArgumentEncoding) :
    ExpandedArguments := by
  refine ⟨?_, numbering, origins, subst, arity, encoding⟩
  intro pr l3 p m hm clean
  refine ⟨cycles pr l3 p m hm clean, ?_⟩
  intro file d mem
  exact L3.applicationChecks_of (reports pr l3 p m hm clean file d mem)
    (expand pr l3 p m hm clean file d mem) (kinds pr l3 p m hm clean file d mem)

end Kernel
