module

public import Whitefoot.TypeProof.Segments
public import Whitefoot.OpTable
public import Whitefoot.Release

/-! # PRE-1 storage operations

The operation table computes contents in logical order. A supplied
entry also has to read its arguments, install the changed contents at
the selected places and transfer released elements to the machine.
-/

@[expose] public section


namespace Kernel.Prelude

variable {P : Type}

/-- A window of type `t` with no element, of the given capacity [OP-13]. -/
def emptyWindow (t : Ty) (capacity : Nat) : Option Owned :=
  (construct Layouts.machine t (.fullArray []) capacity []).map (·.result)

def lengths : List Place → (List Nat → Row P) → Row P
  | [], k => k []
  | p :: ps, k => .read p fun h =>
    match h with
    | .owned (.int 64 false n) =>
      if 0 ≤ n ∧ n < 2^64 then lengths ps fun ns => k (n.toNat :: ns)
      else .outside "invalid segment length"
    | _ => .outside "expected a segment length"

/-- `array_filled::<T, N>(value: v)`: an array of `N` copies of `v`. -/
def arrayFilled (n : Nat) (v : Owned) : Owned := .fullArray (List.replicate n v)

def constructed (v : Option Owned) : Row P :=
  match v with
  | some x => .finish (.ret [x])
  | none => .outside "invalid storage construction"

/-- Resolve the construction before it runs. Only a concrete const
argument can fix a slot count. The page length uses the actual element
type even though neither the argument nor the result mentions it. A count
that does not evaluate and an element without a layout stop the step and not
the link: only an entry's composition checks an instance, so a function that
no entry reaches can name either [FN-6, MOD-9]. -/
def construction (tc : TypeCells Ty) (name : String) (ts : List Ty) (cs : List CArg)
    (result : Ty) : Option (List Held → Row P) := do
  match name with
  | "box_new" => return fun
    | [.owned x] => constructed (some (rebox x))
    | _ => .outside "expected a box content"
  | "array_filled" | "slots_new" | "ring_new" | "slots_from_array" | "slots_into_array" =>
    let [c] := cs | none
    return fun args =>
      match c with
      | .lit n =>
        if n < 2^64 then
          match name, args with
          | "array_filled", [.owned v] => constructed (some (arrayFilled n v))
          | "slots_new", [] | "ring_new", [] => constructed (emptyWindow result n)
          | "slots_from_array", [.owned v] | "slots_into_array", [.owned v] =>
            -- Both forms have the same representation. Move the full run.
            constructed do
              let content ← (WindowLayout.machine false).view v
              let xs ← intoArray content
              guard (xs.length == n)
              return v
          | _, _ => .outside "invalid fixed storage operands"
        else .outside "a slot count outside u64"
      | _ => .outside "a slot count that does not evaluate"
  | "box_array_filled" => return fun
    | [.owned count, .owned v] =>
      constructed ((u64Of? count).map fun n => rebox (.fullArray (List.replicate n v)))
    | _ => .outside "expected a count and fill value"
  | "box_segments_filled" => return fun
    | [.range _ ps _, .owned v] =>
      lengths ps fun ns => constructed (some (rebox (L3.segmentsMake ns v)))
    | _ => .outside "expected lengths and a fill value"
  | "box_slots_new" | "box_ring_new" | "box_paged_new" =>
    let t ← boxContent result
    return fun
      | [.owned cap] =>
        constructed ((u64Of? cap).bind fun n => (emptyWindow t n).map rebox)
      | _ => .outside "expected a capacity"
  | "paged_page_len" =>
    let [t] := ts | none
    let n := tc.pageSize (Ty.prelude "Paged" [t])
    return fun _ => constructed (if 0 < n then some (u64V n) else none)
  | _ => none

-- spec OP-13 c1ed7db850e6c267
/-- The result of a construction from the values it is given, as the step that
runs it hands it back: a box holds the value as its content, a filled array
holds it at every index, and a conversion holds each element at the index it
was given at. None where the step returns no value for these operands. The
lengths of segments are a range and no value, and a frozen object's content
is no part of its handle, so this gives neither; their steps are
`construction`'s and `objectOp`'s. -/
def constructionResult (tc : TypeCells Ty) (name : String) (ts : List Ty) (cs : List CArg)
    (result : Ty) (args : List Owned) : Option Owned := do
  let row ← construction (P := Unit) tc name ts cs result
  match row (args.map Held.owned) with
  | .finish (.ret [x]) => some x
  | _ => none

/-- The entry descriptor remains available after the row starts moving
values. No subsequent slot computation observes a partly emptied window. -/
structure WindowAt where
  base : Place
  len : Nat
  cap : Nat
  head : Nat

def WindowAt.slot (w : WindowAt) (i : Nat) : Place :=
  w.base.below (Layout.slotPath ((w.head + i) % max w.cap 1))

def WindowAt.resize (w : WindowAt) (n : Nat) : Place × Owned :=
  (w.base.below [Layout.len], u64V n)

def WindowAt.put (w : WindowAt) (i : Nat) (xs : List Owned) : List (Place × Owned) :=
  xs.zipIdx.map fun (v, j) => (w.slot (i + j), v)

/-- Read the words used to select the physical slots of partial rows.
Front operations and growth instead read their declared whole operand. -/
def descriptorPlaces (op : WinOp) (args : List Held) : List Place :=
  match op with
  | .placeFront | .takeFront | .grow | .growPaged | .freeEmpty => []
  | _ => args.flatMap fun
    | .ref p _ => [Layout.len, Layout.cap, Layout.head].map fun i => p.below [i]
    | _ => []

def windowAt (q : Place) (n c h : Nat) : Option WindowAt := do
  guard (n ≤ c && (h == 0 || h < c))
  return ⟨q, n, c, h⟩

/-- Slots leaving the filled part are consumed. Slots being overwritten
are read before the first replacement, so that a shift keeps their old
contents available without ending references to surviving slots. -/
structure WindowEdit where
  inputs : List (Place × Bool)
  finish : List Owned → Option (List (Place × Owned) × Owned)

def WindowAt.suffix (w : WindowAt) (k keep : Nat) : List (Place × Bool) :=
  (List.range (w.len - k)).map fun i => (w.slot (k + i), decide (keep ≤ k + i))

def insertSlots (w : WindowAt) (k : Nat) (v : Owned) : Option WindowEdit := do
  guard (k ≤ w.len && w.len < w.cap)
  return ⟨w.suffix k w.len, fun xs =>
    some (w.put k (v :: xs) ++ [w.resize (w.len + 1)], .unit)⟩

def removeSlot (w : WindowAt) (k : Nat) : Option WindowEdit := do
  guard (k < w.len)
  return ⟨w.suffix k (w.len - 1), fun
    | x :: xs => some (w.put k xs ++ [w.resize (w.len - 1)], x)
    | [] => none⟩

/-- Both transfers first take the old suffix in logical order, then
install it at the destination and publish both new lengths [OP-10]. -/
def transferSuffix (src dst : WindowAt) (k : Nat) : Option WindowEdit := do
  guard (k ≤ src.len && src.len - k ≤ dst.cap - dst.len)
  return ⟨src.suffix k k, fun xs =>
    some (dst.put dst.len xs ++ [src.resize k, dst.resize (dst.len + xs.length)], .unit)⟩

def windowEdit (row : WindowRow) (tys : List Ty) (args : List Held) (words : List Nat) :
    Option WindowEdit := do
  match row.op, args, words with
  | .placeBack, [.ref p _, .owned v], [n,c,h] => insertSlots (← windowAt p n c h) n v
  | .insertAt, [.ref p _, .owned i, .owned v], [n,c,h] => insertSlots (← windowAt p n c h) (← u64Of? i) v
  | .takeBack, [.ref p _], [n,c,h] => removeSlot (← windowAt p n c h) (n - 1)
  | .removeAt, [.ref p _, .owned i], [n,c,h] => removeSlot (← windowAt p n c h) (← u64Of? i)
  | .clear, [.ref p _], [n,c,h] =>
    let w ← windowAt p n c h
    return ⟨w.suffix 0 0, fun _ => some ([w.resize 0], .unit)⟩
  | .append, [.ref d _, .ref s _], [n,c,h,m,b,g] =>
    transferSuffix (← windowAt s m b g) (← windowAt d n c h) 0
  | .splitOff, [.ref s _, .owned i, .ref d _], [m,b,g,n,c,h] =>
    transferSuffix (← windowAt s m b g) (← windowAt d n c h) (← u64Of? i)
  | .placeFront, .ref p _ :: rest, [] | .takeFront, .ref p _ :: rest, []
  | .grow, .ref p _ :: rest, [] | .growPaged, .ref p _ :: rest, [] =>
    let vs ← rest.mapM fun | .owned v => some v | _ => none
    return ⟨[(p, false)], fun xs => do
      let out ← row.eval Layouts.machine tys (xs ++ vs)
      let [v] := out.windows | none
      return ([(p, v)], out.result)⟩
  | _, _, _ => none

def fetchSlots : List (Place × Bool) → (List Owned → Row P) → Row P
  | [], k => k []
  | (q, take) :: qs, k =>
    let go := fun h => match h with
      | Held.owned v => fetchSlots qs fun vs => k (v :: vs)
      | _ => Row.outside "expected an owned window operand"
    if take then .consume q go else .read q go

def clearedOwners (vs : List Owned) : List (String × Owned) :=
  vs.zipIdx.map fun (v, i) => (s!"%cleared{i}", v)

/-- The clear row gives the elements with nonempty releases in logical
order. Stage each as an owner and let pending releases run before return. -/
def clearExit (a : ActId) (walk : Owned → List ObjId) (vs : List Owned) (next : P) :
    Row P :=
  let work := clearedOwners vs
  let ctl := Control.scopeExit (work.map (·.1)) (work.map fun x => (Place.binding a x.1, walk)) next
  work.foldr (fun x rest => Row.write (Place.binding a x.1) (.owned x.2) rest) (.finish ctl)

/-- The suffix executed after the slots have been read: the writes of the
edit in order, then the operation's exit. `vs` are the values of the slots. -/
def windowWrites (tc : TypeCells Ty) (row : WindowRow) (tys : List Ty) (a : ActId)
    (vs : List Owned) (writes : List (Place × Owned)) (result : Owned) (next : P) : Row P :=
  let last := if row.op == .clear then
      match tys.head?.bind winElem with
      | some elem => clearExit a (releaseWalk tc elem) (vs.filter Owned.releaseWork) next
      | none => .outside "missing window element type"
    else Row.finish (.ret [result])
  writes.foldr (fun (q, v) rest => Row.write q (.owned v) rest) last

def window (tc : TypeCells Ty) (row : WindowRow) (tys : List Ty) (a : ActId)
    (args : List Held) (next : P) : Row P :=
  lengths (descriptorPlaces row.op args) fun words =>
    match windowEdit row tys args words with
    | none => .outside "window operation outside its domain"
    | some edit => fetchSlots edit.inputs fun vs =>
      match edit.finish vs with
      | none => .outside "window operation outside its domain"
      | some (writes, result) => windowWrites tc row tys a vs writes result next

/-- Check emptiness before consuming the owning binding `x`. The release
of an empty boxed window includes the box itself. -/
def freeEmpty (tc : TypeCells Ty) (t : Ty) (a : ActId) (x : String) (next : P) : Row P :=
  let q := Place.binding a x
  .read q fun h =>
    match h with
    | .owned v =>
      if (winFreeEmpty.eval Layouts.machine [t] [v]).isSome then
        .finish (.scopeExit [x] [(q, releaseWalk tc t)] next)
      else .outside "free_empty requires an empty window"
    | _ => .outside "free_empty requires an owner"

end Kernel.Prelude
