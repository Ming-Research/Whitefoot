import Whitefoot.DescribeProof.ReferentVersions.UseSources
import Whitefoot.DescribeProof.ReferentVersions.SourceVersions
import Whitefoot.DescribeProof.ReferentVersions.TrackedTargets
import Fixtures.ReferentCombinations

/-! # Direct uses and future uses through a copied reference (#2263) -/

namespace ParameterTargets

open Kernel Kernel.ReferentVersions

#print axioms source_versions
#print axioms OriginCases.trackedTargets
#print axioms ReferentVersionsAt.targets
#print axioms FixedUse.valid

#print axioms fixed_direct
#print axioms spare_selected
#print axioms spare_leave

end ParameterTargets
