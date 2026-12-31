module

public import Whitefoot.OpLayout
public import Whitefoot.OpFacts
public import Whitefoot.Ops

/-!
# The operation table's window rows (OP-17, OP-10)

A data row from `place_back` to `free_empty` is one `WindowRow`, called
through its record [PRE-1]. A window row is pure: it reads the window
contents it is given and gives their new contents and its result; reading the
window and writing its content are the accesses of the construct that applies
it [GRAM-13, part L2]. The rows see a window through `View`, the window as
a layout (`Layouts`) reads its content, the machine's being part L4's
(`Layouts.machine`), so their Result values are list operations on the
elements in logical order. Which references into a window a row ends is
`WinOp.invalidation`, what part L4's reference validity reads of a window
operation [REF-2].
-/

@[expose] public section


namespace Kernel

/-- The window shapes the window rows name. -/
inductive WinShape where
  | slotsConst
  | slots
  | ringConst
  | ring
  | paged
  deriving DecidableEq, Repr

/-- The shape of a window type: `Slots<T, n>`, `Slots<T>`, `Ring<T, n>`,
`Ring<T>` or `Paged<T>`. -/
def shapeOf : Ty → Option WinShape
  | .named (.prelude "Slots") [_] [_] _ => some .slotsConst
  | .named (.prelude "Slots") [_] [] _ => some .slots
  | .named (.prelude "Ring") [_] [_] _ => some .ringConst
  | .named (.prelude "Ring") [_] [] _ => some .ring
  | .named (.prelude "Paged") [_] [] _ => some .paged
  | _ => none

/-- Whether a shape is a ring, whose head the rows keep or move. -/
def WinShape.isRing : WinShape → Bool
  | .ringConst | .ring => true
  | _ => false

/-- A window type's element type. -/
def winElem : Ty → Option Ty
  | .named _ (e :: _) _ _ => some e
  | _ => none

/-- The content type of a `Box<X>`. -/
def boxContent : Ty → Option Ty
  | .named (.prelude "Box") [x] [] _ => some x
  | _ => none

/-- A cell's content, `Box`'s one part. -/
def unbox : Owned → Option Owned
  | .agg true 0 (.full c .nil) => some c
  | _ => none

/-- A cell holding a content. -/
def rebox (c : Owned) : Owned := .agg true 0 (.full c .nil)

/-- What a window row gives: the new content of each window the row leaves, in
operand order; its result; the elements whose lifetime the step ends, in the
order they take their release; and the element counts of the storage it
requests, whose sizes OP-9 computes (`sizeRequest`). -/
structure WinResult where
  windows : List Owned
  result : Owned
  released : List Owned := []
  allocates : List Nat := []

-- spec OP-17 f301ab36dc6c541e
-- spec OP-17 8747302e03387aa7
/-- A data row of the operation table called through its record. `shapes` are
the shapes its Operand types cell admits at the window parameter, and `boxed`
says that the operand is a cell whose content is the window, as growth's box
is. A window marked left is read before the step and holds the row's content
after it, a window marked consumed is consumed by the step (`consumes`); w,
dst and src are the windows' contents before the step and w', dst' and src'
after it, the names the Result facts' relations give them. `domain` and
`domRel` state the condition the row is defined under, which is its record's
requirements [PRE-1]: the call owes those, as every call owes its callee's
(part L7's `owedAtCall`, REL-6), and nothing further for the row. -/
structure WindowRow where
  op : WinOp
  shapes : List WinShape
  boxed : Bool := false
  consumes : Bool := false
  admits : List Ty → Option Ty
  domain : Layouts → List Ty → List Owned → Bool
  domRel : Option Rel
  eval : Layouts → List Ty → List Owned → Option WinResult
  facts : List Ty → List Rel

/-- The window a content of a type holds, with its layout. -/
def viewOf (lay : Layouts) (t : Ty) (w : Owned) : Option (WindowLayout × View) :=
  match lay t with
  | some L => (L.view w).map (L, ·)
  | none => none

/-- `len(x)`, `cap(x)` or `head(x)` of a named window content. -/
def tM (x m : String) : Term := .measure (.name x) m

/-- `x < y`. -/
def rLt (x y : Term) : Rel := .cmp .lt x y

/-- Each cap and, for a ring, each head unchanged: `ring` is the shape of the
windows the pairs name, so a row over windows of two shapes gives each its
own. -/
def keptFacts (ring : Bool) (pairs : List (String × String)) : List Rel :=
  pairs.flatMap fun (x, x') =>
    rEq (tM x' "cap") (tM x "cap") :: (if ring then [rEq (tM x' "head") (tM x "head")] else [])

/-- Whether a window type's shape is a ring. -/
def isRingTy (t : Ty) : Bool := ((shapeOf t).map WinShape.isRing).getD false

/-- Whether the shape of the first operand type is a ring. -/
def firstIsRing (tys : List Ty) : Bool :=
  match tys.head? with
  | some t => isRingTy t
  | none => false

/-- Whether a window operand type has one of a row's shapes, with element
type `e`. -/
def winAdmits (shapes : List WinShape) (w : Ty) (e : Ty) : Bool :=
  match shapeOf w, winElem w with
  | some s, some e' => shapes.contains s && e' == e
  | _, _ => false

/-- A `u64` operand's value. -/
def u64Of? : Owned → Option Nat
  | .int 64 false x => if 0 ≤ x then some x.toNat else none
  | _ => none

/-- The shapes of `place_back` and `clear`. -/
def backShapes : List WinShape := [.slotsConst, .slots, .ringConst, .ring, .paged]

/-- The shapes of `insert_at`, `remove_at`, `append` and `split_off`. -/
def indexShapes : List WinShape := [.slotsConst, .slots, .ringConst, .ring]

/-- The shapes of `place_front` and `take_front`. -/
def ringShapes : List WinShape := [.ringConst, .ring]

-- spec TABLE.operation 6fb9b3012afba2fc
-- spec OP-10 45d5a3491381bf4a
/-- `place_back`: defined when len(w) < cap(w); w' holds w's elements and then
v, which fills the append slot, the boundary moving by one. -/
def winPlaceBack : WindowRow where
  op := .placeBack
  shapes := backShapes
  admits
    | [w, e] => if winAdmits backShapes w e then some .unit else none
    | _ => none
  domain lay tys vs :=
    match tys, vs with
    | t :: _, w :: _ => ((viewOf lay t w).map fun (_, v) => decide (v.len < v.cap)).getD false
    | _, _ => false
  domRel := some <| rLt (tM "w" "len") (tM "w" "cap")
  eval lay tys vs :=
    match tys, vs with
    | [t, _], [w, x] => do
      let (L, v) ← viewOf lay t w
      if v.len < v.cap then
        let w' ← L.store w { v with elems := v.elems ++ [x] }
        pure { windows := [w'], result := .unit }
      else none
    | _, _ => none
  facts tys :=
    [rEq (tM "w'" "len") (.add (tM "w" "len") (tK 1))] ++ keptFacts (firstIsRing tys) [("w", "w'")]

-- spec TABLE.operation 6eafb2756840f08e
/-- `take_back`: defined when len(w) >= 1; w[len(w) - 1], the element of the
last filled slot, handed over, and w' holds w[0..len(w) - 1). -/
def winTakeBack : WindowRow where
  op := .takeBack
  shapes := backShapes
  admits
    | [w] =>
      match winElem w with
      | some e => if winAdmits backShapes w e then some e else none
      | none => none
    | _ => none
  domain lay tys vs :=
    match tys, vs with
    | t :: _, w :: _ => ((viewOf lay t w).map fun (_, v) => decide (1 ≤ v.len)).getD false
    | _, _ => false
  domRel := some <| rLe (tK 1) (tM "w" "len")
  eval lay tys vs :=
    match tys, vs with
    | [t], [w] => do
      let (L, v) ← viewOf lay t w
      let x ← v.elems.getLast?
      let w' ← L.store w { v with elems := v.elems.dropLast }
      pure { windows := [w'], result := x }
    | _, _ => none
  facts tys :=
    [rEq (.add (tM "w'" "len") (tK 1)) (tM "w" "len")] ++ keptFacts (firstIsRing tys) [("w", "w'")]

-- spec TABLE.operation 4f1099334df1bfff
-- spec OP-10 74e40513081b3398
/-- `insert_at`: defined when i <= len(w) and len(w) < cap(w); w' holds
w[0..i), then v, then w[i..len(w)), the elements from index i on moving up
one slot by one copy. A slot keeps its place, so a surviving slot reference
names its slot, whose occupant may have changed. -/
def winInsertAt : WindowRow where
  op := .insertAt
  shapes := indexShapes
  admits
    | [w, i, e] => if winAdmits indexShapes w e && i == Ty.u64 then some .unit else none
    | _ => none
  domain lay tys vs :=
    match tys, vs with
    | t :: _, [w, i, _] =>
      match viewOf lay t w, u64Of? i with
      | some (_, v), some k => decide (k ≤ v.len) && decide (v.len < v.cap)
      | _, _ => false
    | _, _ => false
  domRel := some <| rAnd (rLe (.name "i") (tM "w" "len")) (rLt (tM "w" "len") (tM "w" "cap"))
  eval lay tys vs :=
    match tys, vs with
    | [t, _, _], [w, i, x] => do
      let (L, v) ← viewOf lay t w
      let k ← u64Of? i
      if decide (k ≤ v.len) && decide (v.len < v.cap) then
        let w' ← L.store w { v with elems := v.elems.take k ++ [x] ++ v.elems.drop k }
        pure { windows := [w'], result := .unit }
      else none
    | _, _ => none
  facts tys :=
    [rEq (tM "w'" "len") (.add (tM "w" "len") (tK 1))] ++ keptFacts (firstIsRing tys) [("w", "w'")]

-- spec TABLE.operation fc44d25d0e5afe1c
-- spec OP-10 74e40513081b3398
/-- `remove_at`: defined when i < len(w); w[i] handed over, and w' holds
w[0..i) and then w[i + 1..len(w)), the elements above index i moving down
one slot by one copy. -/
def winRemoveAt : WindowRow where
  op := .removeAt
  shapes := indexShapes
  admits
    | [w, i] =>
      match winElem w with
      | some e => if winAdmits indexShapes w e && i == Ty.u64 then some e else none
      | none => none
    | _ => none
  domain lay tys vs :=
    match tys, vs with
    | t :: _, [w, i] =>
      match viewOf lay t w, u64Of? i with
      | some (_, v), some k => decide (k < v.len)
      | _, _ => false
    | _, _ => false
  domRel := some <| rLt (.name "i") (tM "w" "len")
  eval lay tys vs :=
    match tys, vs with
    | [t, _], [w, i] => do
      let (L, v) ← viewOf lay t w
      let k ← u64Of? i
      let x ← v.elems[k]?
      let w' ← L.store w { v with elems := v.elems.take k ++ v.elems.drop (k + 1) }
      pure { windows := [w'], result := x }
    | _, _ => none
  facts tys :=
    [rEq (.add (tM "w'" "len") (tK 1)) (tM "w" "len")] ++ keptFacts (firstIsRing tys) [("w", "w'")]

/-- Whether a pair of window types takes a run between them: each of the
shapes, of one element type. -/
def runPair (x y : Ty) : Bool :=
  match winElem x with
  | some e => winAdmits indexShapes x e && winAdmits indexShapes y e
  | none => false

-- spec TABLE.operation 2f41b0c66f3aefd4
-- spec OP-10 45d5a3491381bf4a
/-- `append`: defined when len(src) <= cap(dst) - len(dst); dst' holds dst's
elements and then src's, moved by one copy, and src' holds none, both
boundaries moving. -/
def winAppend : WindowRow where
  op := .append
  shapes := indexShapes
  admits
    | [d, s] => if runPair d s then some .unit else none
    | _ => none
  domain lay tys vs :=
    match tys, vs with
    | [td, ts], [d, s] =>
      match viewOf lay td d, viewOf lay ts s with
      | some (_, vd), some (_, vs') => decide (vs'.len + vd.len ≤ vd.cap)
      | _, _ => false
    | _, _ => false
  domRel := some <| rLe (tM "src" "len") (.sub (tM "dst" "cap") (tM "dst" "len"))
  eval lay tys vs :=
    match tys, vs with
    | [td, ts], [d, s] => do
      let (Ld, vd) ← viewOf lay td d
      let (Ls, vs') ← viewOf lay ts s
      if vs'.len + vd.len ≤ vd.cap then
        let d' ← Ld.store d { vd with elems := vd.elems ++ vs'.elems }
        let s' ← Ls.store s { vs' with elems := [] }
        pure { windows := [d', s'], result := .unit }
      else none
    | _, _ => none
  facts tys :=
    let ringAt := fun (i : Nat) => ((tys[i]?).map isRingTy).getD false
    [rEq (tM "dst'" "len") (.add (tM "dst" "len") (tM "src" "len")), rEq (tM "src'" "len") (tK 0)] ++
      keptFacts (ringAt 0) [("dst", "dst'")] ++ keptFacts (ringAt 1) [("src", "src'")]

-- spec TABLE.operation 77ab120b0c8b5ae2
-- spec OP-10 45d5a3491381bf4a
/-- `split_off`: defined when i <= len(src) and len(src) - i <=
cap(dst) - len(dst); src' holds src[0..i), and dst' holds dst's elements and
then src[i..len(src)), moved by one copy. -/
def winSplitOff : WindowRow where
  op := .splitOff
  shapes := indexShapes
  admits
    | [s, i, d] => if runPair s d && i == Ty.u64 then some .unit else none
    | _ => none
  domain lay tys vs :=
    match tys, vs with
    | [ts, _, td], [s, i, d] =>
      match viewOf lay ts s, u64Of? i, viewOf lay td d with
      | some (_, vs'), some k, some (_, vd) => decide (k ≤ vs'.len) && decide (vs'.len - k + vd.len ≤ vd.cap)
      | _, _, _ => false
    | _, _ => false
  domRel := some <|
    rAnd (rLe (.name "i") (tM "src" "len"))
      (rLe (.sub (tM "src" "len") (.name "i")) (.sub (tM "dst" "cap") (tM "dst" "len")))
  eval lay tys vs :=
    match tys, vs with
    | [ts, _, td], [s, i, d] => do
      let (Ls, vs') ← viewOf lay ts s
      let k ← u64Of? i
      let (Ld, vd) ← viewOf lay td d
      if decide (k ≤ vs'.len) && decide (vs'.len - k + vd.len ≤ vd.cap) then
        let s' ← Ls.store s { vs' with elems := vs'.elems.take k }
        let d' ← Ld.store d { vd with elems := vd.elems ++ vs'.elems.drop k }
        pure { windows := [s', d'], result := .unit }
      else none
    | _, _ => none
  facts tys :=
    let ringAt := fun (i : Nat) => ((tys[i]?).map isRingTy).getD false
    [rEq (tM "src'" "len") (.name "i"),
     rEq (tM "dst'" "len") (.sub (.add (tM "dst" "len") (tM "src" "len")) (.name "i"))] ++
      keptFacts (ringAt 0) [("src", "src'")] ++ keptFacts (ringAt 2) [("dst", "dst'")]

/-- Growth of a cell's window content to capacity c: the same elements in
storage of capacity c, relocated once, with its head at zero. -/
def growTo (lay : Layouts) (t : Ty) (b : Owned) (c : Nat) : Option WinResult := do
  let inner ← boxContent t
  let w ← unbox b
  let (L, v) ← viewOf lay inner w
  if v.cap ≤ c then
    let w' ← L.store w { elems := v.elems, cap := c, head := 0 }
    pure { windows := [rebox w'], result := .unit, allocates := [c] }
  else none

/-- Whether a growth's capacity is at least the content's. -/
def growDomain (lay : Layouts) (tys : List Ty) (vs : List Owned) : Bool :=
  match tys, vs with
  | t :: _, [b, c] =>
    match boxContent t, unbox b, u64Of? c with
    | some inner, some w, some n => ((viewOf lay inner w).map fun (_, v) => decide (v.cap ≤ n)).getD false
    | _, _, _ => false
  | _, _ => false

-- spec TABLE.operation 5dffe7ae269d0fe3
-- spec OP-10 ae89865a1329abcb
/-- `grow`: defined when c >= cap(w), w the cell's content; w' holds w's
elements in storage of capacity c, to which the cell's element storage is
relocated once, possibly in place, its size computed as OP-9 states from the
count it requests. -/
def winGrow : WindowRow where
  op := .grow
  shapes := [.slots]
  boxed := true
  admits
    | [b, c] =>
      match boxContent b with
      | some w => if shapeOf w == some .slots && c == Ty.u64 then some .unit else none
      | none => none
    | _ => none
  domain := growDomain
  domRel := some <| rLe (tM "w" "cap") (.name "c")
  eval lay tys vs :=
    match tys, vs with
    | [t, _], [b, c] => do
      let n ← u64Of? c
      growTo lay t b n
    | _, _ => none
  facts _ := [rEq (tM "w'" "cap") (.name "c"), rEq (tM "w'" "len") (tM "w" "len")]

-- spec TABLE.operation 22f94e867d6c835a
-- spec OP-10 b87374c23e6687c1
/-- `grow_paged`: defined when c >= cap(w); w' holds w's elements in the
pages of capacity c [OP-13], placed as OP-10 states (`pagedGrowth`). -/
def winGrowPaged : WindowRow where
  op := .growPaged
  shapes := [.paged]
  boxed := true
  admits
    | [b, c] =>
      match boxContent b with
      | some w => if shapeOf w == some .paged && c == Ty.u64 then some .unit else none
      | none => none
    | _ => none
  domain := growDomain
  domRel := some <| rLe (tM "w" "cap") (.name "c")
  eval lay tys vs :=
    match tys, vs with
    | [t, _], [b, c] => do
      let n ← u64Of? c
      growTo lay t b n
    | _, _ => none
  facts _ := [rEq (tM "w'" "cap") (.name "c"), rEq (tM "w'" "len") (tM "w" "len")]

-- spec TABLE.operation 6a1e3073b4aa5b1c
-- spec OP-10 4e95274eb5f1b262
/-- `place_front`: defined when len(w) < cap(w); w' holds v and then w's
elements, head(w') being (head(w) + cap(w) - 1) mod cap(w), so that no
element moves and every logical index shifts. -/
def winPlaceFront : WindowRow where
  op := .placeFront
  shapes := ringShapes
  admits
    | [w, e] => if winAdmits ringShapes w e then some .unit else none
    | _ => none
  domain lay tys vs :=
    match tys, vs with
    | t :: _, w :: _ => ((viewOf lay t w).map fun (_, v) => decide (v.len < v.cap)).getD false
    | _, _ => false
  domRel := some <| rLt (tM "w" "len") (tM "w" "cap")
  eval lay tys vs :=
    match tys, vs with
    | [t, _], [w, x] => do
      let (L, v) ← viewOf lay t w
      if v.len < v.cap then
        let w' ← L.store w { v with elems := x :: v.elems, head := (v.head + v.cap - 1) % v.cap }
        pure { windows := [w'], result := .unit }
      else none
    | _, _ => none
  facts _ :=
    [rEq (tM "w'" "len") (.add (tM "w" "len") (tK 1)), rEq (tM "w'" "cap") (tM "w" "cap"),
     rLe (tK 0) (tM "w'" "head"), rLe (tM "w'" "head") (tM "w'" "cap")]

-- spec TABLE.operation 0e027e3c51c0edaa
-- spec OP-10 4e95274eb5f1b262
/-- `take_front`: defined when len(w) >= 1; w[0] handed over, and w' holds
w[1..len(w)), head(w') being (head(w) + 1) mod cap(w), so that no element
moves. -/
def winTakeFront : WindowRow where
  op := .takeFront
  shapes := ringShapes
  admits
    | [w] =>
      match winElem w with
      | some e => if winAdmits ringShapes w e then some e else none
      | none => none
    | _ => none
  domain lay tys vs :=
    match tys, vs with
    | t :: _, w :: _ => ((viewOf lay t w).map fun (_, v) => decide (1 ≤ v.len)).getD false
    | _, _ => false
  domRel := some <| rLe (tK 1) (tM "w" "len")
  eval lay tys vs :=
    match tys, vs with
    | [t], [w] => do
      let (L, v) ← viewOf lay t w
      let x ← v.elems.head?
      let w' ← L.store w { v with elems := v.elems.tail, head := (v.head + 1) % v.cap }
      pure { windows := [w'], result := x }
    | _, _ => none
  facts _ :=
    [rEq (.add (tM "w'" "len") (tK 1)) (tM "w" "len"), rEq (tM "w'" "cap") (tM "w" "cap"),
     rLe (tK 0) (tM "w'" "head"), rLe (tM "w'" "head") (tM "w'" "cap")]

-- spec TABLE.operation 6801deec0fd1ee69
-- spec OP-10 743d9336c2f3f311
/-- `clear`: always defined; each element of w consumed in ascending index
order, each taking its release, and w' holds none and keeps w's storage,
capacity, ring head and pages, allocating nothing. An element whose type's
release is empty takes a release that does no work (`Owned.releaseWork`), so
the walk visits no element of such a type and its cost does not grow with
the length or the capacity. -/
def winClear : WindowRow where
  op := .clear
  shapes := backShapes
  admits
    | [w] =>
      match winElem w with
      | some e => if winAdmits backShapes w e then some .unit else none
      | none => none
    | _ => none
  domain lay tys vs :=
    match tys, vs with
    | t :: _, w :: _ => (viewOf lay t w).isSome
    | _, _ => false
  domRel := none
  eval lay tys vs :=
    match tys, vs with
    | [t], [w] => do
      let (L, v) ← viewOf lay t w
      let w' ← L.store w { v with elems := [] }
      pure { windows := [w'], result := .unit, released := v.elems.filter Owned.releaseWork }
    | _, _ => none
  facts tys := [rEq (tM "w'" "len") (tK 0)] ++ keptFacts (firstIsRing tys) [("w", "w'")]

/-- The arguments `free_empty` admits: a window of const capacity, or a cell
holding a runtime-capacity window or paged storage. A bare `Slots<T>` or
`Ring<T>` stands only as a cell's content [TYPE-9], so it is no argument. -/
def freeEmptyAdmits (t : Ty) : Bool :=
  match shapeOf t with
  | some s => [WinShape.slotsConst, .ringConst].contains s
  | none =>
    match boxContent t with
    | some c => [some WinShape.slots, some .ring, some .paged].contains (shapeOf c)
    | none => false

/-- The window a `free_empty` operand holds: the operand itself, or a box's
content. -/
def freeEmptyView (lay : Layouts) (t : Ty) (w : Owned) : Option View :=
  match shapeOf t with
  | some _ => (viewOf lay t w).map (·.2)
  | none =>
    match boxContent t, unbox w with
    | some c, some x => (viewOf lay c x).map (·.2)
    | _, _ => none

-- spec TABLE.operation 262767e39e38666d
/-- `free_empty`: defined when len(w) == 0, w being a box's content; the
window consumed and its storage released [STOR-3], a box's cell with it. -/
def winFreeEmpty : WindowRow where
  op := .freeEmpty
  shapes := [.slotsConst, .slots, .ringConst, .ring, .paged]
  consumes := true
  admits
    | [w] => if freeEmptyAdmits w then some .unit else none
    | _ => none
  domain lay tys vs :=
    match tys, vs with
    | [t], [w] => ((freeEmptyView lay t w).map fun v => v.len == 0).getD false
    | _, _ => false
  domRel := some <| rEq (tM "w" "len") (tK 0)
  eval lay tys vs :=
    match tys, vs with
    | [t], [w] => do
      let v ← freeEmptyView lay t w
      if v.len == 0 then pure { windows := [], result := .unit } else none
    | _, _ => none
  facts _ := []

/-- The machine's layout of each window type, part L4's (`WindowLayout.machine`),
with a ring's head. -/
def Layouts.machine : Layouts := fun t => (shapeOf t).map fun s => WindowLayout.machine s.isRing

/-! ## Window-selection invalidations (OP-10, REF-2) -/

/-- Whether place `t` lies in the slots of the window whose content is at
place `q`, as every element, range and page reference into the window does
[WIN-1]: under the content's slot part (`Layout.slots`). The window itself, or
a place above it, names the window and is not into it. -/
def intoWindowAt (q t : Place) : Bool :=
  t.root == q.root && (q.path ++ [Layout.slots]).isPrefixOf t.path

-- spec OP-10 4e95274eb5f1b262
-- spec OP-10 727a37d388482cd7
-- spec OP-10 a7dbd24cf201b6ba
-- spec OP-10 8f9f266313f1bfd6
/-- Whether applying a row ends every reference into the window it leaves at
position `k` of its windows (`WinResult.windows`), whatever bound the
reference was formed under: a row at the front, which shifts every logical
index; clearing, after which no placement makes such a reference valid again;
an end take and a removal at an index; and `append`'s source, which gives up
its whole run. An end placement, `append`'s and `split_off`'s destinations and
an insertion keep every reference whose bound held, since none lowers the
length: an element reference whose index is below the length stays below it,
and a range whose end is at most the length stays within it. A split's source
keeps the references whose bound the state after it proves, its result fact
`len = i` included, which is judged where the row is applied (`callKeeps`). Growth ends references by its whole-cell write [REF-2], and
`free_empty` consumes its window, which REF-2's consumption reads. This is the
row applied itself: what the call of a function whose row may remove elements
ends is `callStep`'s. -/
def WinOp.endsRefs : WinOp → Nat → Bool
  | .takeBack, 0 | .removeAt, 0 | .clear, 0 | .placeFront, 0 | .takeFront, 0 => true
  | .append, 1 => true
  | _, _ => false

/-- The window-selection invalidation of applying row `o` to the windows at
places `qs`, in the order of its windows: the places of the references it
ends, which REF-2 reads as an event of its own (`InvEv.other`), with a write,
a consumption and roots leaving scope [REF-2]. The construct that applies the
row records its application [GRAM-13, part L2], and L4's `refValidWith` reads
this predicate from that event through its parameter `opInv`. -/
def WinOp.invalidation (o : WinOp) (qs : List Place) (t : Place) : Bool :=
  (List.range qs.length).any fun k => o.endsRefs k && ((qs[k]?).any fun q => intoWindowAt q t)

/-! ## Paged growth (OP-10, OP-13) -/

-- spec OP-13 5429d0b8e2d02879
/-- The allocated lengths of the pages of paged storage of positive capacity
`cap` and page length `b`: ceil(cap / B) pages, page 0's the least power of
two at least the capacity when the capacity is below B and B otherwise, and
each later page's B. -/
def pageLengths (b cap : Nat) : List Nat :=
  if cap == 0 then []
  else
    let n := (cap + b - 1) / b
    let first := if cap < b then Nat.nextPowerOfTwo cap else b
    first :: List.replicate (n - 1) b

-- spec OP-10 cd17c27cd582aacb
-- spec OP-10 90849bcd2baf31a9
/-- The elements a growth of paged storage of length `len` from capacity
`cap` to `cap'` copies: when page 0 grows while its allocated length is
below B, it is replaced by a larger block and its initialized elements, at
most its allocated length of them, are copied; otherwise no page and no
element moves, and only further pages are allocated. -/
def pagedGrowthCopies (b len cap cap' : Nat) : Nat :=
  match (pageLengths b cap).head?, (pageLengths b cap').head? with
  | some p0, some p0' => if p0 < b && p0 < p0' then min len p0 else 0
  | _, _ => 0

end Kernel
