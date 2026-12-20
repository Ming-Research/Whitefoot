import Whitefoot.SecondCaseProof.Parses

/-!
# Acceptance of the second program

The caller owes `count <= 4` [REL-6]. In `fill` the loop gives
`i < count`, so the requirement supplies the remaining bound for the
assignment [OP-4]. The loop in `total` has a literal upper bound.
-/

namespace Kernel

-- Locate the first projection that does not reduce in the kernel.
example : (arrayCount "4").val = some 4 := by decide +kernel
example : "%lower".startsWith "%" = true := by decide +kernel
example : (secondCaseContract secondCaseSource "fill").isSome = true := by decide +kernel
example : (secondCaseParamTys secondCaseSource "fill").length = 3 := by decide +kernel
example : (secondCaseSource.decls.filterMap fun decl =>
    if decl.prod == "fn_decl" && (secondCaseContractOf decl).isNone then some (readFn decl).name else none).isEmpty = true := by
  decide +kernel
example : secondCaseSym.order.isEmpty = false := by decide +kernel
example : secondCaseStates.isEmpty = false := by decide +kernel
example : (incompleteFlow secondCaseParams secondCaseSource secondCaseSym secondCaseStates).isEmpty = true := by
  decide +kernel
example : (missingCalls secondCaseParams (secondCaseStateParams secondCaseSource) secondCaseSource secondCaseSym).isEmpty = true := by
  decide +kernel
example : (unformedCalls secondCaseSym secondCaseStates).isEmpty = true := by decide +kernel
example : (giveFailures secondCaseTree).isEmpty = true := by decide +kernel
example : (sourceRejections secondCaseParams secondCaseSource secondCaseTyping).isEmpty = true := by decide +kernel
example : accepted secondCaseCells secondCasePr secondCaseProg = true := by decide +kernel
example : (callRejections secondCaseSym secondCaseDerives).isEmpty = true := by decide +kernel
example : secondCaseIndices.all (fun u => (u.failure secondCaseStates secondCasePr).isNone) = true := by
  decide +kernel

/-- The parsed program passes all parts of the combined judgment. -/
theorem secondCaseAccepted : SecondCaseAccepted :=
  ⟨secondCaseParses, by decide +kernel⟩

/-- With the requirement removed, the other checks pass and the only
failure is the unproved bound on the assignment in `fill`. -/
theorem secondCaseRequirementNeeded : SecondCaseRequirementNeeded :=
  ⟨secondCaseUnboundParses, by decide +kernel⟩

end Kernel
