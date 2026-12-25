import Whitefoot.OpFit

/-!
# Fits that differ only in a scalar's width, sign or range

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

end Kernel.ExactFit
