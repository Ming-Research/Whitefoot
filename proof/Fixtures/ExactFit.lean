import Whitefoot.OpFit
import Whitefoot.TypeProof.Segments

/-!
# Values that differ from one of their type in a scalar, a flag or a word

`looser` is the check of a shape alone: any scalar fits any primitive type and
any integer is a storage's word. Each value below fits it and does not fit its
type by the cells part L3 gives, but for the values marked as controls.
-/

namespace Kernel.ExactFit

private def cells : TypeCells Ty := L3.actualCells (Inventory.of []) fun _ => none
private def looser : TypeCells Ty := { cells with scalar := fun _ _ => true }

/-- Whether only the check of a shape accepts a value. -/
private def onlyShape (t : Ty) (v : Owned) : Bool := fitsTy looser t v && !fitsTy cells t v

-- A subscript's offset is a `u64` [OP-4].
#guard onlyShape Ty.u64 (.int 8 false 5)
#guard onlyShape Ty.u64 (.int 64 true 5)
#guard onlyShape Ty.u64 (.int 64 false (-1))
#guard onlyShape Ty.u8 (.int 8 false 256)
#guard onlyShape Ty.u64 .unit
#guard onlyShape (.float 32) (.float 64 0)
-- The controls.
#guard fitsTy cells Ty.u64 (.int 64 false 5)
#guard fitsTy cells Ty.u8 (.int 8 false 255)
#guard fitsTy cells (.float 32) (.float 32 0)

/-- An array of two bytes whose three words are the given values [WIN-1]. -/
private def bytes (len cap head : Owned) : Owned :=
  .agg false 0 (.full len (.full cap (.full head (.full
    (.agg false 0 (.full (.int 8 false 1) (.full (.int 8 false 2) .nil))) .nil))))

private def pair : Ty := Ty.prelude "Array" [Ty.u8] [.lit 2]
private def short (n : Int) : Owned := .int 8 false n

#guard onlyShape pair (bytes (short 2) (u64V 2) (u64V 0))
#guard onlyShape pair (bytes (u64V 2) (short 2) (u64V 0))
#guard onlyShape pair (bytes (u64V 2) (u64V 2) (short 0))
#guard fitsTy cells pair (bytes (u64V 2) (u64V 2) (u64V 0))

-- An element is judged by its own type.
#guard onlyShape (Ty.prelude "Array" [Ty.u64] [.lit 2]) (bytes (u64V 2) (u64V 2) (u64V 0))

/-! ## Nodes, storage words and boundaries

Each refused value has the parts of one of its type, and differs from the
control beside it in the one thing its comment names. -/

private def own : List (String × Decl) :=
  [("Pair", { fields := [{ name := "a", ty := Ty.u8 }, { name := "b", ty := Ty.u8 }] }), ("Never", { kind := .enum })]
private def program : TypeCells Ty := L3.actualCells (Inventory.of own) L3.segmentsLengths
private def b8 (n : Int) : Owned := .int 8 false n
private def node (heap : Bool) (tag : Nat) (ps : List (Option Owned)) : Owned := .agg heap tag (Parts.ofList ps)
private def win (heap : Bool) (tag : Nat) (len cap head : Int) (slots : List (Option Owned)) (rest : List (Option Owned) := []) :
    Owned :=
  node heap tag ([some (.int 64 false len), some (.int 64 false cap), some (.int 64 false head), some (node false 0 slots)] ++ rest)
private def bytes3 : List (Option Owned) := [some (b8 5), some (b8 6), some (b8 7)]
private def runOf (bs : List Int) : Owned := win false 0 3 3 0 bytes3 [some (node false 0 (bs.map fun n => some (.int 64 false n)))]
private def segT : Ty := Ty.prelude "Segments" [Ty.u8]
private def arrT : Ty := Ty.prelude "Array" [Ty.u8] [.lit 3]
private def slotsT : Ty := Ty.prelude "Slots" [Ty.u8]
private def ringT : Ty := Ty.prelude "Ring" [Ty.u8]
private def boxT : Ty := Ty.prelude "Box" [Ty.u8]
private def pairT : Ty := .named (.program bundleModule "Pair") [] [] []
private def neverT : Ty := .named (.program bundleModule "Never") [] [] []
private def optT : Ty := Ty.prelude "Option" [Ty.u8]
private def mapT : Ty := Ty.prelude "ConcurrentHashMap" [Ty.u8]
private def two : List (Option Owned) := [some (b8 1), some (b8 2)]

-- Boundaries start at zero, never go back and end at the number of elements,
-- one more than the segments [OP-13]. The second segment of the control is empty.
#guard fitsTy program segT (runOf [0, 2, 2, 3])
#guard fitsTy program segT (win false 0 0 0 0 [] [some (node false 0 [some (.int 64 false 0)])])
#guard !fitsTy program segT (runOf [0, 3, 1, 3])
#guard !fitsTy program segT (runOf [1, 2, 2, 3])
#guard !fitsTy program segT (runOf [0, 1, 2, 2])
#guard !fitsTy program segT (runOf [0, 2, 3])
#guard !fitsTy program segT (runOf [0, 1, 2, 2, 3])
-- The boundaries are a node of the run's own allocation.
#guard !fitsTy program segT (win false 0 3 3 0 bytes3
  [some (node true 0 ([0, 2, 2, 3].map fun n => some (.int 64 false n)))])
-- An array's elements start at slot 0, and it has as many as its type says.
#guard fitsTy program arrT (win false 0 3 3 0 bytes3)
#guard !fitsTy program arrT (win false 0 3 3 1 bytes3)
#guard !fitsTy program arrT (win false 0 2 2 0 two)
-- An array is a node of what holds it, with no tag.
#guard !fitsTy program arrT (win true 0 3 3 0 bytes3)
#guard !fitsTy program arrT (win false 1 3 3 0 bytes3)
-- `Slots` start at slot 0 too.
#guard fitsTy program slotsT (win false 0 2 4 0 (two ++ [none, none]))
#guard !fitsTy program slotsT (win false 0 2 4 1 (two ++ [none, none]))
-- A ring's head is below its capacity, and 0 in an empty ring of none.
#guard fitsTy program ringT (win false 0 3 4 2 [some (b8 7), none, some (b8 5), some (b8 6)])
#guard fitsTy program ringT (win false 0 0 0 0 [])
#guard !fitsTy program ringT (win false 0 3 4 6 [some (b8 7), none, some (b8 5), some (b8 6)])
#guard !fitsTy program ringT (win false 0 0 0 1 [])
-- A `Box` is an allocation, and a struct is none and has no tag.
#guard fitsTy program boxT (node true 0 [some (b8 1)])
#guard !fitsTy program boxT (node false 0 [some (b8 1)])
#guard !fitsTy program boxT (node true 1 [some (b8 1)])
#guard fitsTy program pairT (node false 0 two)
#guard !fitsTy program pairT (node true 0 two)
#guard !fitsTy program pairT (node false 1 two)
#guard fitsTy program optT (node false 1 [some (b8 1)])
#guard !fitsTy program optT (node true 1 [some (b8 1)])
-- A map's capacity is a `u64` [MAP-1].
#guard fitsTy program mapT (.emptyMap (2 ^ 64 - 1))
#guard !fitsTy program mapT (.emptyMap (2 ^ 64))
-- A release obligation on a type parameter does not make it a Box.
#guard !fitsTy program (.param 0) (.agg true 0 .nil)
#guard fitsTy program (.param 0) (.agg false 0 .nil)
-- An enum without variants has no value, and neither has the run a reference
-- to elements names.
#guard !fitsTy program neverT (node false 0 [])
#guard !fitsTy program (.run false Ty.u8) (win false 0 3 3 0 bytes3)

/-! ## A place that waits for its result

The container of a consumed update target fits but at that place, which holds
nothing until the result arrives. What the container keeps beside it is judged
as ever. -/

private def pending : Owned := win false 0 3 4 2 [none, none, some (b8 5), some (b8 6)]
#guard fitsTyExcept program ringT pending [[Layout.slots, 0]]
#guard !fitsTy program ringT pending
#guard !fitsTyExcept program ringT (win false 0 3 4 6 [none, none, some (b8 5), some (b8 6)]) [[Layout.slots, 0]]
#guard fitsTyExcept program pairT (node false 0 [none, some (b8 2)]) [[0]]
#guard !fitsTyExcept program pairT (node false 1 [none, some (b8 2)]) [[0]]

-- Box<Segments<Array<u8, 2>>> with lengths [0, 2, 0] [OP-13].
-- Only the last byte of the second array awaits its result. The first
-- array still starts at zero [WIN-1], and both arrays still have size 2.
private def nestedT : Ty := Ty.prelude "Box" [Ty.prelude "Segments" [pair]]
private def nested (first second : Owned) (bounds : List Int) : Owned :=
  node true 0 [some (win false 0 3 2 0 [some first, some second]
    [some (node false 0 (bounds.map fun n => some (.int 64 false n)))])]
private def complete : Owned := win false 0 2 2 0 two
private def missing : Owned := win false 0 2 2 0 [some (b8 1), none]
private def lastByte : List Path := [[0, Layout.slots, 1, Layout.slots, 1]]

#guard fitsTy program nestedT (nested complete complete [0, 0, 2, 2])
#guard !fitsTy program nestedT (nested complete missing [0, 0, 2, 2])
#guard fitsTyExcept program nestedT (nested complete missing [0, 0, 2, 2]) lastByte
#guard !fitsTyExcept program nestedT (nested missing complete [0, 0, 2, 2]) lastByte
#guard !fitsTyExcept program nestedT (nested (win false 0 2 2 1 two) missing [0, 0, 2, 2]) lastByte
#guard !fitsTyExcept program nestedT (nested complete (win false 0 3 3 0 bytes3) [0, 0, 2, 2]) lastByte
-- Only the final step decreases. The last boundary still equals the total.
#guard !fitsTyExcept program nestedT (nested complete missing [0, 0, 3, 2]) lastByte

-- A cleared ring retains its origin [OP-17]. Its constant capacity
-- [TYPE-12] is independent of both the origin and the occupied length.
private def fixedRing : Ty := Ty.prelude "Ring" [Ty.u8] [.lit 2]
#guard fitsTy program fixedRing (win false 0 0 2 1 [none, none])
#guard !fitsTy program fixedRing (win false 0 0 3 1 [none, none, none])

end Kernel.ExactFit
