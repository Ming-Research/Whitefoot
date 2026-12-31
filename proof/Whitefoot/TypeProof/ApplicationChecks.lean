module

public import Whitefoot.TypeProof.ApplicationConstructions
public import Whitefoot.TypeProof.ApplicationTrace
public import Whitefoot.TypeProof.ArgumentWitnesses
public import Whitefoot.TypeProof.BindingCycles

/-! # Application reports and their sources, piece 2

The two laws used below concern the reader and substitution. In particular
no successful verdict on the enclosing declaration is needed. -/

@[expose] public section


namespace Kernel

open L3.ApplicationReports

theorem applicationReportChecks_of (subst : ArgumentSubstitution) (encoding : ArgumentEncoding) :
    ApplicationReportChecks := by
  intro pr l3 p m hm _ file d mem
  have record := inRecord (pr := pr) (l3 := l3) hm mem
  obtain ⟨u, unit⟩ := record.selected
  have headers := callableHeaders unit
  refine ⟨introduction_reports _, direct_checks encoding unit, raw_checks_of encoding headers,
    binding_refusal encoding rfl, binding_uses hm mem, binding_entries_of encoding headers,
    initializer_refusal _ encoding, fun _ h => staged_mem mem h, ?_⟩
  constructor
  · intro o q items id xs ks eq token expected wrong
    rw [← eq] at expected wrong ⊢
    exact localReport encoding token expected wrong
  · intro s a used id xs sub known wrong
    exact coverage_of (outer encoding unit) used sub known wrong
  · intro s a id xs sel ks use expected wrong
    exact origins encoding subst record use expected wrong

/-- Both laws are proved, so the reports hold of every program. -/
theorem applicationReportChecks : ApplicationReportChecks :=
  applicationReportChecks_of argumentSubstitution argumentEncoding

-- The remaining checks can use the two laws already supplied to the composition.
example (cycles : BindingCycleChecks) (expand : ArgumentExpansionExists)
    (kinds : ArgumentKindsAndScope) (numbering : ArgumentNumbering) (sources : ParameterOrigins)
    (subst : ArgumentSubstitution) (arity : InstantiationArity) (encoding : ArgumentEncoding) :
    ExpandedArguments :=
  expandedArguments_of cycles (applicationReportChecks_of subst encoding) expand kinds
    numbering sources subst arity encoding

-- With the proved laws and the expansion witnesses, ExpandedArguments
-- needs only the cycle checks, which bindingCycleChecks proves, and the
-- kind checks.
example (cycles : BindingCycleChecks) (kinds : ArgumentKindsAndScope) : ExpandedArguments :=
  let reports := applicationReportChecks
  expandedArguments_of cycles reports (argumentExpansionExists_of cycles reports) kinds
    argumentNumbering parameterOrigins argumentSubstitution instantiationArity argumentEncoding

theorem argumentExpansionExists : ArgumentExpansionExists :=
  argumentExpansionExists_of bindingCycleChecks applicationReportChecks

theorem parameterHeadExpansions : ParameterHeadExpansions :=
  parameterHeadExpansions_of bindingCycleChecks applicationReportChecks

end Kernel
