import Whitefoot.DescribeProof.Compose

/-!
# What the description of an execution leaves open about a call's end

`ReturnsGiveGuarantees` (`Whitefoot/EntryReturnStatements.lean`) derives a
postcondition at the callee's end and states it at the caller's return, of the
store the callee left. Two facts it needs are not in the statements it takes
(#1994).

- `Reader.EndsAt` says that some run reaches an end that names the value
  returned, and nothing of the store it reaches it with: where it holds of an
  execution, it holds of that execution followed by any machine, of any store
  and any history (`endsAt_any`). So what the end's state derives of `p^` says
  nothing of what the callee left there.
- `Reader.SlotsHold`, which the description carries across rows, speaks of the
  slots of the row a frame stands at. It says nothing of the calls the
  activation started and has not joined: it holds alike whatever contexts the
  frame waits for (`slots_any`), and so does the arrival it is read of
  (`reading_any`). So no statement says at a join that the names of the
  arguments still hold what the started function was given [CALL-6].
-/

namespace ReturnEndCounterexamples

open Kernel DescribeProof

variable {R : Reader} {src : SourceProgram}

/-- An end stays one whatever machines follow, of any store. -/
theorem endsAt_any {ms : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {rs : List Owned}
    (h : R.EndsAt src ms s f rs) (more : List (Machine SourcePt)) : R.EndsAt src (more ++ ms) s f rs := by
  obtain ⟨x, exit, at_, last, to_, traced, names⟩ := h
  exact ⟨x, exit, at_, last, to_, traced_later traced more, names⟩

/-- The slots of a frame hold alike whatever contexts it waits for. -/
theorem slots_any {f : Frame SourcePt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (h : R.SlotsHold src f a inputs) (children : List StrandId) :
    R.SlotsHold src { f with children := children } a inputs := h

/-- So is the arrival read alike. -/
theorem reading_any (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt)
    (children : List StrandId) :
    R.reading src m prior s { f with children := children } = R.reading src m prior s f := rfl

end ReturnEndCounterexamples
