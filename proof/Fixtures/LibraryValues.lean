import Whitefoot.PreludeFit

/-!
# Values the library builds, judged by the whole fit

`PreludeFit` proves that the nodes of these values are their types'. Here the
constructions and the window rows run, and `fitsTy` judges each value they
give, its elements and its storage's shape included.
-/

namespace Kernel.LibraryValues

private def cells : TypeCells Ty := L3.actualCells (Inventory.of []) L3.segmentsLengths
private def b8 (n : Nat) : Owned := .int 8 false n
private def u8 : Ty := Ty.u8

/-! ## Constructions [OP-13] -/

private def built (name : String) (cs : List CArg) (t : Ty) (args : List Owned) : Bool :=
  (Prelude.constructionResult cells name [u8] cs t args).any (fitsTy cells t)

private def boxed (n : String) (e : Ty := u8) : Ty := Ty.prelude "Box" [Ty.prelude n [e]]

#guard built "box_new" [] (Ty.prelude "Box" [u8]) [b8 1]
#guard built "array_filled" [.lit 3] (Ty.prelude "Array" [u8] [.lit 3]) [b8 1]
#guard built "array_filled" [.lit 0] (Ty.prelude "Array" [u8] [.lit 0]) [b8 1]
#guard built "slots_new" [.lit 2] (Ty.prelude "Slots" [u8] [.lit 2]) []
#guard built "ring_new" [.lit 2] (Ty.prelude "Ring" [u8] [.lit 2]) []
#guard built "ring_new" [.lit 0] (Ty.prelude "Ring" [u8] [.lit 0]) []
#guard built "slots_from_array" [.lit 2] (Ty.prelude "Slots" [u8] [.lit 2]) [Prelude.arrayFilled 2 (b8 1)]
#guard built "slots_into_array" [.lit 2] (Ty.prelude "Array" [u8] [.lit 2]) [Prelude.arrayFilled 2 (b8 1)]
#guard built "box_array_filled" [] (boxed "Array") [u64V 3, b8 1]
#guard built "box_slots_new" [] (boxed "Slots") [u64V 3]
#guard built "box_ring_new" [] (boxed "Ring") [u64V 3]
#guard built "box_paged_new" [] (boxed "Paged") [u64V 3]
-- A construction at a type of another constant size gives no value of it.
#guard !built "array_filled" [.lit 3] (Ty.prelude "Array" [u8] [.lit 2]) [b8 1]

-- Segments with empty ones first, between and last, all empty, and none.
private def segments (ns : List Nat) : Bool :=
  fitsTy cells (boxed "Segments") (rebox (L3.segmentsMake ns (b8 1)))
#guard segments [0, 2, 0, 1, 0]
#guard segments [0, 0]
#guard segments []
#guard fitsTy cells (Ty.prelude "ConcurrentHashMap" [u8]) (.emptyMap 4)
#guard fitsTy cells (Ty.prelude "KeySet") (Prelude.KeySet.owned { capacity := 4, bytes := 7, keys := [[], [0, 255]] })

/-! ## Window rows [OP-10] -/

/-- The window at `t` after rows applied to it in turn, each given the
arguments beside its name; none where a row has no value or a window it leaves
does not fit. -/
private def after (t : Ty) (w : Owned) : List (WindowRow × List (Ty × Owned)) → Option Owned
  | [] => some w
  | (row, args) :: rest =>
    match row.eval Layouts.machine (t :: args.map (·.1)) (w :: args.map (·.2)) with
    | some { windows := [w'], .. } => if fitsTy cells t w' then after t w' rest else none
    | _ => none

private def back (n : Nat) : WindowRow × List (Ty × Owned) := (winPlaceBack, [(u8, b8 n)])
private def front (n : Nat) : WindowRow × List (Ty × Owned) := (winPlaceFront, [(u8, b8 n)])
private def headOf (w : Owned) : Option Nat := natAt? w [Layout.head]
private def ring3 : Ty := Ty.prelude "Ring" [u8] [.lit 3]
private def newRing : Owned := (Prelude.emptyWindow ring3 3).getD .unit

-- The head goes round the end of the storage from below and from above.
#guard (after ring3 newRing [back 1, back 2, back 3, (winTakeFront, []), (winTakeFront, []), back 4]).bind headOf == some 2
#guard (after ring3 newRing [back 1, back 2, back 3, (winTakeFront, []), (winTakeFront, []), (winTakeFront, []), back 4]).bind
  headOf == some 0
#guard (after ring3 newRing [front 1, back 2]).bind headOf == some 2
#guard (after ring3 newRing [front 1, back 2, (winTakeBack, []), (winClear, [])]).bind headOf == some 2
#guard (after ring3 newRing [front 1, back 2, (winInsertAt, [(Ty.u64, u64V 1), (u8, b8 9)]),
  (winRemoveAt, [(Ty.u64, u64V 0)])]).isSome
#guard (after ring3 newRing [front 1]).any fun w =>
  match winAppend.eval Layouts.machine [ring3, ring3] [w, w] with
  | some { windows := [d, s], .. } => fitsTy cells ring3 d && fitsTy cells ring3 s
  | _ => false
#guard (after ring3 newRing [front 1, back 2]).any fun w =>
  match winSplitOff.eval Layouts.machine [ring3, Ty.u64, ring3] [w, u64V 1, newRing] with
  | some { windows := [s, d], .. } => fitsTy cells ring3 s && fitsTy cells ring3 d
  | _ => false

-- Growth gives a box whose content has the new capacity.
private def newBox (n : String) : Owned := ((Prelude.emptyWindow (Ty.prelude n [u8]) 1).map rebox).getD .unit
#guard (after (boxed "Slots") (newBox "Slots") [(winGrow, [(Ty.u64, u64V 5)])]).isSome
#guard (after (boxed "Paged") (newBox "Paged") [(winGrowPaged, [(Ty.u64, u64V 5)])]).isSome

end Kernel.LibraryValues
