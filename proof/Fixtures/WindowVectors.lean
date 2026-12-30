import Fixtures.Lowering

/-!
# The window rows against `List` operations (part L5)

The window rows applied to window contents of the machine's layout
(`Layouts.machine`, part L4's), a `Slots<T>` and a `Ring<T>` whose parts are
`len`, `cap` and `head`, then the slot storage; a content built through it is
checked against part L4's own storage values (`OwnFixture.storage`). Each
row's windows after the step, read back through the layout
(`WindowLayout.view`, WIN-1's reading), must hold the elements plain `List`
operations give, at every index and over several heads, and a row outside its
Domain must give no value. Last, the references each row ends
(`WinOp.invalidation`) are checked at element places of a window, of a second
window and of the window itself.
-/

namespace WindowVectors

open Kernel

/-- Fails the build with the first failures when there are any. -/
def expect (what : String) (fails : List String) : IO Unit :=
  unless fails.isEmpty do
    throw <| IO.userError s!"{what}: {fails.length} failures, the first {fails.take 6}"

def elemTy : Ty := .int 32 false
def slotsTy : Ty := Ty.prelude "Slots" [elemTy]
def ringTy : Ty := Ty.prelude "Ring" [elemTy]
def u64t : Ty := .int 64 false

def lay : Layouts := Layouts.machine

def e (k : Nat) : Owned := .int 32 false k

/-- A window content holding the elements `xs` in capacity `cap` from `head`,
stored through the layout into an empty content. -/
def mkOf (t : Ty) (xs : List Owned) (cap head : Nat) : Option Owned := do
  let L ← lay t
  L.store (OwnFixture.storage 0 0 0 []) { elems := xs, cap, head }

/-- A window content holding `xs` in capacity `cap` from `head`. -/
def mk (t : Ty) (xs : List Nat) (cap head : Nat) : Option Owned := mkOf t (xs.map e) cap head

/-- The layout stores what part L4's storage values hold: `len`, `cap`, `head`
(0 for a shape with none), and each element in slot (head + i) mod cap. -/
def layoutFails : List String :=
  [(slotsTy, [1, 2, 3], 4, 0, [some (e 1), some (e 2), some (e 3), none]),
   (slotsTy, [], 2, 0, [none, none]),
   (ringTy, [1, 2, 3], 5, 3, [some (e 3), none, none, some (e 1), some (e 2)]),
   (ringTy, [4, 5], 3, 2, [some (e 5), none, some (e 4)])].filterMap fun (t, xs, cap, head, slots) =>
    if mk t xs cap head == some (OwnFixture.storage xs.length cap head slots) then none
    else some s!"{xs} cap {cap} head {head}"

#eval expect "the machine's layout against part L4's storage" layoutFails

/-- The elements a content holds, read back through the layout. -/
def elemsOf (t : Ty) (w : Owned) : Option (List Owned) := (viewOf lay t w).map (·.2.elems)

def u64 (n : Nat) : Owned := .int 64 false n

/-- The windows a row leaves, read back. -/
def after (row : WindowRow) (tys : List Ty) (vs : List Owned) : Option (List (List Owned) × Owned) :=
  (row.eval lay tys vs).bind fun r => (r.windows.mapM (elemsOf tys.head!)).map (·, r.result)

/-- Windows of the two shapes: elements, capacity and head. -/
def cases : List (Ty × List Nat × Nat × Nat) :=
  [(slotsTy, [], 4, 0), (slotsTy, [1, 2, 3], 4, 0), (slotsTy, [5], 1, 0), (slotsTy, [7, 8, 9, 10], 4, 0),
   (ringTy, [1, 2, 3], 5, 3), (ringTy, [4, 5], 3, 2), (ringTy, [], 2, 1), (ringTy, [6, 7, 8], 3, 1)]

def roundTripFails : List String :=
  cases.filterMap fun (t, xs, cap, head) =>
    match mk t xs cap head with
    | some w => if elemsOf t w == some (xs.map e) then none else some s!"view {xs} {cap} {head}"
    | none => some s!"store {xs} {cap} {head}"

#eval expect "a window stored and read back" roundTripFails

def rowFails : List String :=
  cases.flatMap fun (t, xs, cap, head) =>
    match mk t xs cap head with
    | none => [s!"store {xs}"]
    | some w =>
      let l := xs.map e
      let room := decide (xs.length < cap)
      let checks : List (String × Bool) :=
        [("place_back", after winPlaceBack [t, elemTy] [w, e 99] ==
            (if room then some ([l ++ [e 99]], .unit) else none)),
         ("take_back", after winTakeBack [t] [w] ==
            (l.getLast?.map fun x => ([l.dropLast], x))),
         ("clear", after winClear [t] [w] == some ([[]], .unit))] ++
        ((List.range (xs.length + 2)).flatMap fun i =>
          [(s!"insert_at {i}", after winInsertAt [t, u64t, elemTy] [w, u64 i, e 99] ==
              (if decide (i ≤ xs.length) && room then some ([l.take i ++ [e 99] ++ l.drop i], .unit) else none)),
           (s!"remove_at {i}", after winRemoveAt [t, u64t] [w, u64 i] ==
              (l[i]?.map fun x => ([l.take i ++ l.drop (i + 1)], x)))]) ++
        (if t == ringTy then
          [("place_front", after winPlaceFront [t, elemTy] [w, e 99] ==
              (if room then some ([e 99 :: l], .unit) else none)),
           ("take_front", after winTakeFront [t] [w] == (l.head?.map fun x => ([l.tail], x)))]
         else [])
      checks.filterMap fun (what, ok) => if ok then none else some s!"{what} on {xs} cap {cap} head {head}"

#eval expect "place_back, take_back, clear, insert_at, remove_at, place_front and take_front" rowFails

/-- `append` and `split_off` between two windows of one shape. -/
def pairFails : List String :=
  [(slotsTy, [1, 2], 5, 0, [3, 4], 4, 0), (slotsTy, [1, 2], 3, 0, [3, 4], 4, 0),
   (ringTy, [1, 2], 5, 4, [3, 4, 5], 3, 2)].flatMap fun (t, xs, cx, hx, ys, cy, hy) =>
    match mk t xs cx hx, mk t ys cy hy with
    | some dst, some src =>
      let lx := xs.map e
      let ly := ys.map e
      let app := after winAppend [t, t] [dst, src] ==
        (if decide (ys.length + xs.length ≤ cx) then some ([lx ++ ly, []], .unit) else none)
      let splits := (List.range (ys.length + 2)).filterMap fun i =>
        let ok := after winSplitOff [t, u64t, t] [src, u64 i, dst] ==
          (if decide (i ≤ ys.length) && decide (ys.length - i + xs.length ≤ cx) then
            some ([ly.take i, lx ++ ly.drop i], .unit)
           else none)
        if ok then none else some s!"split_off {i} on {ys} into {xs}"
      (if app then [] else [s!"append {ys} to {xs}"]) ++ splits
    | _, _ => [s!"store {xs} {ys}"]

#eval expect "append and split_off" pairFails

/-- `grow` of a box's `Slots<T>`: the same elements at the new capacity, and
no value below the old one. -/
def growFails : List String :=
  [([1, 2, 3], 3, 5), ([1, 2, 3], 4, 4), ([], 0, 2), ([1, 2], 4, 3)].filterMap fun (xs, cap, c) =>
    match mk slotsTy xs cap 0 with
    | some w =>
      let got := (winGrow.eval lay [Ty.prelude "Box" [slotsTy], u64t] [rebox w, u64 c]).bind fun r =>
        (r.windows.head?.bind unbox).bind fun w' => viewOf lay slotsTy w'
      let ok :=
        if cap ≤ c then got.map (fun (_, v) => (v.elems, v.cap)) == some (xs.map e, c) else got.isNone
      if ok then none else some s!"grow {xs} {cap} to {c}"
    | none => some s!"store {xs}"

#eval expect "grow" growFails

/-- `clear` releases, in ascending index order, the elements whose release
does work, and `free_empty` releases none. -/
def releaseFails : List String :=
  let boxed := fun (k : Nat) => Owned.agg true 0 (.full (e k) .nil)
  let l := [boxed 1, e 2, boxed 3]
  match mkOf slotsTy l 4 0 with
  | some w =>
    let c := winClear.eval lay [slotsTy] [w]
    (if (c.map (·.released)) == some [boxed 1, boxed 3] then [] else ["clear's release order"]) ++
    (match c with
     | some r =>
       match r.windows with
       | [w'] =>
         if (winFreeEmpty.eval lay [slotsTy] [w']).map (·.released) == some [] then []
         else ["free_empty after clear"]
       | _ => ["clear's window"]
     | none => ["clear"]) ++
    (if (winFreeEmpty.eval lay [slotsTy] [w]).isNone then [] else ["free_empty of a nonempty window"])
  | none => ["store"]

#eval expect "clear and free_empty" releaseFails

/-! ## The references a row ends -/

def wPlace : Place := ⟨.binding ([], 0) "w", []⟩
def dPlace : Place := ⟨.binding ([], 0) "d", []⟩

/-- An element place of the window at `q`: its slot `j`. -/
def slotOf (q : Place) (j : Nat) : Place := q.below [Layout.slots, j]

/-- What each row ends whatever the state after it proves, at its windows `w` and, for `append` and `split_off`,
`d`: `w`'s slots or none, `d`'s slots or none, and never a window itself or
its `len` word. `append` takes `[d, w]`, its source second. -/
def invalidationFails : List String :=
  [(WinOp.placeBack, [wPlace], true, false), (.takeBack, [wPlace], false, false),
   (.insertAt, [wPlace], true, false), (.removeAt, [wPlace], false, false),
   (.placeFront, [wPlace], false, false), (.takeFront, [wPlace], false, false),
   (.clear, [wPlace], false, false), (.grow, [wPlace], true, false),
   (.append, [dPlace, wPlace], false, true), (.splitOff, [wPlace, dPlace], true, true)].filterMap
    fun (o, qs, keepsW, keepsD) =>
      let ends := o.invalidation qs
      let ok :=
        [0, 1, 4].all (fun j => ends (slotOf wPlace j) == !keepsW) &&
        (if qs.contains dPlace then [0, 2].all fun j => ends (slotOf dPlace j) == !keepsD else true) &&
        !ends wPlace && !ends dPlace && !ends (wPlace.below [Layout.len])
      if ok then none else some o.spelling

#eval expect "the references each window row ends" invalidationFails

end WindowVectors
