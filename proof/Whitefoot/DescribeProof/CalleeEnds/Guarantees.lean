module

public import Whitefoot.DescribeProof.CalleeEnds.Joined

/-! # What a returning frame guarantees its caller (#2189) -/

@[expose] public section


namespace Kernel

open DescribeProof.CalleeEnds

/-- A callee that ends by a chain of transfers rests on what `BodyReturn`'s
statements ask of each transfer too: that what it writes resolves, that the
lengths follow it, and that nothing it writes is read after it. -/
theorem calleesGuarantee (frames : FramesAgree) (reach : ParametersReachStorage) (led : CallPlacesLed)
    (resolve : DescribeProof.Returns.WrittenPartsResolve) (lengths : DescribeProof.Returns.LengthsFollowed)
    (apartAfter : DescribeProof.Returns.TransferWritesApartAfter) : CalleesGuarantee := by
  intro joins _ supplied entered closed inPlace writes covered formed typed others rows ways references reads
    R w permits src env start received pr free m prior so
  exact ⟨body_gives supplied entered closed inPlace frames reach led resolve lengths apartAfter writes covered formed typed others rows ways references
    reads R w permits src env start received pr free m prior so,
    joined_gives joins supplied entered closed inPlace frames reach led resolve lengths apartAfter writes covered formed typed others rows ways references
      reads R w permits src env start received pr free m prior so⟩

#print axioms calleesGuarantee

end Kernel
