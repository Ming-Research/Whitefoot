module

public import Whitefoot.DescribeProof.CalleeEnds.Joined

/-! # What a returning frame guarantees its caller (#2189) -/

@[expose] public section


namespace Kernel

open DescribeProof.CalleeEnds

theorem calleesGuarantee : CalleesGuarantee := by
  intro frames reach led resolve lengths apartAfter joins supplied entered closed inPlace writes covered formed typed
    others rows ways references reads R w permits src env start received pr free m prior so
  exact ⟨body_gives supplied entered closed inPlace frames reach led resolve lengths apartAfter writes covered formed
      typed others rows ways references reads R w permits src env start received pr free m prior so,
    joined_gives joins supplied entered closed inPlace frames reach led resolve lengths apartAfter writes covered
      formed typed others rows ways references reads R w permits src env start received pr free m prior so⟩

#print axioms calleesGuarantee

end Kernel
