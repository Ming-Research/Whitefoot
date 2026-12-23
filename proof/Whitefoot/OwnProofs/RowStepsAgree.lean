import Whitefoot.OwnProofs.Exits
import Whitefoot.OwnProofs.OtherStrands

/-!
# The row steps that keep the invariant (#1514)

The statements of `OwnProofs/Interface.lean` about one kind of row step each,
closed from the row's own lemmas and from `otherStrandsAgree`, which gives the
frames of every strand but the stepping one.
-/

namespace Kernel

theorem scopeExitStepAgrees : ScopeExitStepAgrees :=
  scopeExitStepAgrees_of_obligations rowEventsAgreeShared suspendedFramesAgree otherExitStacksAgree

end Kernel
