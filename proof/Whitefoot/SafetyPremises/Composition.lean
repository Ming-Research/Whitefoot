module

public import Whitefoot.SafetyPremises.Ownership
public import Whitefoot.SafetyPremises.Calls
public import Whitefoot.SafetyPremises.States
public import Whitefoot.SafetyPremises.Contexts
public import Whitefoot.SafetyPremises.Rows

@[expose] public section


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
