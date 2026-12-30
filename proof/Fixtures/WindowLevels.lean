import Whitefoot.DescribeProof.Returns.WindowLevels

/-! # Controls for a complete level on the way through a retained slot

These are model values. The deliberately mixed descriptor and the
changed linear origin test the comparison independently of typing.
-/

namespace WindowLevelChecks

open Kernel Kernel.DescribeProof.Returns

private def nested (n : Nat) : Owned := .agg false 0 (.full (u64V n) .nil)
private def slots (a b : Owned) : Parts := .full a (.full b .nil)
private def pair (len head x y : Nat) : Owned :=
  windowNode len 2 head (slots (nested x) (nested y))

private def old := pair 1 0 7 8
private def actual := pair 2 1 9 10
private def mixed := pair 2 0 7 10
private def retained := pair 2 1 7 10
private def wrong := pair 2 1 11 10
private def path : Path := [Layout.slots, 0, 0]

private def perWord (a b c : Owned) : Bool :=
  [Layout.len, Layout.cap, Layout.head].all fun j =>
    decide (c.at? [j] = a.at? [j]) || decide (c.at? [j] = b.at? [j])

#guard perWord old actual retained
#guard writesAlike retained actual path
#guard !perWord old actual mixed
#guard !writesAlike (pair 2 1 7 10) (pair 2 0 7 10) path
#guard !writesAlike wrong actual path

end WindowLevelChecks
