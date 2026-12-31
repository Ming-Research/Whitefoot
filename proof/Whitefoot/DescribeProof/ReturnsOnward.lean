module

public import Whitefoot.DescribeProof.BodyDelivery
public import Whitefoot.DescribeProof.JoinDelivery

/-!
# How ordinary calls and joined calls resume (part L8, #2187)

Use the callee's guarantees at the return. In the join case the arguments
were evaluated earlier, so the proof also uses the description at each
earlier machine and the entry of the child that was actually started.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof

/-- Assemble the two uses of `call_way` given the acts receiving an ordinary
call's result. -/
theorem returnsGoOn_of
    (body : CallsWriteBack → OfCalls fun R src _ _ m prior => BodyTakesResult R src m prior) :
    ReturnsGoOn := by
  intro callees reach returned suppliedReads entries closes joined inPlace parts windows back writes covered formed typed
    others rows ways references reads R w permits src env start received h free m prior so
  have known := codeKnown covered formed startedCallsPrecede h.static
  have follow : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q :=
    fun p q e eacts acts info est st T => parts formed R src h.accepts h.reads h.laws q e p eacts acts info est st T
  have gives := callees reach returned suppliedReads entries closes inPlace writes covered formed typed others rows
    ways references reads R w permits src env start received h free m prior so
  have takes := body back writes covered formed typed others rows ways references reads
    R w permits src env start received h free m prior so
  exact ⟨body_goes_on h covered formed free known follow so
      (reads covered formed R w permits src env start received h free m prior so) gives.body
      (windows writes covered formed typed others rows ways references reads R w permits src env start received h free m
        prior so) takes,
    join_goes_on h covered free known follow so
      (fun n later sub => (rows covered formed typed others R w permits src env start received h free n later
        (soFar_before so sub)).calls)
      (joined covered formed typed others rows ways references R w permits src env start received h free m prior so)
      (reach covered formed typed others rows ways references reads R w permits src env start received h free m prior so)
      gives.joined
      (fun n later sub => others covered formed R w permits src env start received h free n later (soFar_before so sub))⟩

end Kernel.DescribeProof
