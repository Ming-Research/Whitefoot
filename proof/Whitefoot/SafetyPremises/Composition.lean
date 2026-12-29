import Whitefoot.SafetyPremises.Ownership
import Whitefoot.SafetyPremises.Calls
import Whitefoot.SafetyPremises.States
import Whitefoot.SafetyPremises.Contexts
import Whitefoot.SafetyPremises.Rows

namespace Kernel

variable {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
  (received : start.Formed)

/-- What each chapter's statements take of one program under one
environment, from one start of its entry. -/
structure ChapterPremises : Prop where
  ownership : OwnershipPremises w src env start received
  calls : CallPremises w src env start received
  states : StatePremises (R := R) src env start received
  contexts : ContextPremises w src env start received
  rows : RowPremises w src env start received

end Kernel
