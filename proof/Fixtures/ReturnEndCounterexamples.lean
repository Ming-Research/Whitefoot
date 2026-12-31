import Whitefoot.DescribeStatements.Common

/-!
# What the slots of a frame do not say of a started call

`Reader.SlotsHold`, which the description of an execution carries across rows,
speaks of the slots of the row a frame stands at. It holds alike whatever
contexts the frame waits for (`slots_any`), and so does the arrival it is read
of (`reading_any`). So that the names of a started call's arguments still hold
at its join what the started function was given [CALL-6] is said apart, by
`Reader.StartedHold`.
-/

namespace ReturnEndCounterexamples

open Kernel

variable {R : Reader} {src : SourceProgram}

/-- The slots of a frame hold alike whatever contexts it waits for. -/
theorem slots_any {f : Frame SourcePt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (h : R.SlotsHold src f a inputs) (children : List StrandId) :
    R.SlotsHold src { f with children := children } a inputs := h

/-- So is the arrival read alike. -/
theorem reading_any (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt)
    (children : List StrandId) :
    R.reading src m prior s { f with children := children } = R.reading src m prior s f := rfl

end ReturnEndCounterexamples
