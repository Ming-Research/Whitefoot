import Whitefoot

/-!
# The window rows against `List` operations (part L5)

The window rows applied to window contents of a concrete layout, a `Slots<T>`
and a `Ring<T>` whose header holds `len`, `cap` and, for the ring, `head`,
each followed by its slot storage. Each row's windows after the step, read
back through the layout (`WindowLayout.view`, WIN-1's reading), must hold the
elements plain `List` operations give, at every index and over several
heads, and a row outside its Domain must give no value.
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

/-- `Slots<T>`: len, cap, then the slots. -/
def slotsLayout : WindowLayout := { len := [0], cap := .path [1], head := none, slots := [2] }

/-- `Ring<T>`: len, cap, head, then the slots. -/
def ringLayout : WindowLayout := { len := [0], cap := .path [1], head := some [2], slots := [3] }

def lay : Layouts := fun t =>
  match shapeOf t with
  | some .slots => some slotsLayout
  | some .ring => some ringLayout
  | _ => none

def e (k : Nat) : Owned := .int 32 false k

/-- A window content holding `xs` in capacity `cap` from `head`. -/
def mk (t : Ty) (xs : List Nat) (cap head : Nat) : Option Owned := do
  let L ← lay t
  let blank : Owned :=
    .agg false 0 (Parts.ofList ((List.replicate (L.slots.headD 0) (some (u64V 0))) ++ [some (.agg false 0 .nil)]))
  L.store blank { elems := xs.map e, cap, head }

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
  match slotsLayout.store (.agg false 0 (Parts.ofList [some (u64V 0), some (u64V 0), some (.agg false 0 .nil)]))
      { elems := l, cap := 4, head := 0 } with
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

end WindowVectors
