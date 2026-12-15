import Whitefoot.TypeProof.Storage

/-! # Construction and readback of a run of segments (#1068)

A run of segments built from a list of lengths [OP-13] stores its segment
count as its `len` word, its element total as its `cap` word, `head` 0, its
elements in its slots and its boundaries, one more than the lengths, as the
part after them. Reading the boundaries back gives the lengths it was built
from, before and after the slots are hidden (`segmentMetadata`).
-/

namespace Kernel
namespace L3

/-- The boundaries of segments of the given lengths: one more than the
lengths, each the sum of the lengths before it [OP-13]. -/
def boundariesOf : List Nat → List Nat
  | [] => [0]
  | n :: ns => 0 :: (boundariesOf ns).map (n + ·)

/-- The distances between successive boundaries. -/
def gapsOf : List Nat → List Nat
  | a :: b :: rest => (b - a) :: gapsOf (b :: rest)
  | _ => []

/-- The numbers parts of integer words hold. -/
def wordsOf : Parts → Option (List Nat)
  | .nil => some []
  | .full (.int _ _ z) rest => (wordsOf rest).map (z.toNat :: ·)
  | _ => none

/-- A run of segments of lengths `ns`, each element `fill` [OP-13]. -/
def segmentsMake (ns : List Nat) (fill : Owned) : Owned :=
  .agg false 0 (.full (u64V ns.length) (.full (u64V ns.sum) (.full (u64V 0)
    (.full (.agg false 0 (Parts.ofList (List.replicate ns.sum (some fill))))
      (.full (.agg false 0 (Parts.ofList ((boundariesOf ns).map fun b => some (u64V b)))) .nil)))))

/-- The lengths a run of segments' boundaries give, read from the part after
its slots. -/
def segmentsLengths (v : Owned) : Option (List Nat) :=
  match v.at? [Layout.slots + 1] with
  | some (.agg _ _ ps) => (wordsOf ps).map gapsOf
  | _ => none

/-- The construction of OP-13 and the reader of the boundaries it fixes. -/
def segmentOps : SegmentOps := { make := segmentsMake, lengths := segmentsLengths }

end L3
end Kernel
