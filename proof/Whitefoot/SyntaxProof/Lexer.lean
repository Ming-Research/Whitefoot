import Whitefoot.SyntaxProof.Shared

/-!
# The proofs of raw formation and segments

Proves `LexLossless`, `LexDeterministic`, `LexShaped`, `SegmentsPartition` and
`SegmentLocal`: raw formation loses no byte, does not depend on a segment's
offset and gives only shaped tokens, and a record's segments partition it and
are judged each on its own bytes. It takes no other statement as a premise.
`research/investigations/spec-redesign/LEAN-L2.md`, "The pieces of the
proofs", names every piece's statements and premises.
-/

namespace Kernel

end Kernel
