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
type even though neither the argument nor the result mentions it. -/
def construction (tc : TypeCells Ty) (name : String) (ts : List Ty) (cs : List CArg)
    (result : Ty) : Option (List Held → Row P) := do
  match name with
  | "box_new" => return fun
    | [.owned x] => constructed (some (rebox x))
    | _ => .outside "expected a box content"
  | "array_filled" | "slots_new" | "ring_new" | "slots_from_array" | "slots_into_array" =>
    let [.lit n] := cs | none
    guard (n < 2^64)
    return fun args =>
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
    guard (0 < n)
    return fun _ => constructed (some (u64V n))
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

/-- All operands are fetched before either window of a two-window
operation is written. Keep the window places in operand order. -/
def operands : List Held → (List Owned → List (Place × Owned) → Row P) → Row P
  | [], k => k [] []
  | .owned v :: xs, k => operands xs fun vs ws => k (v :: vs) ws
  | .ref p _ :: xs, k => .read p fun h =>
    match h with
    | .owned v => operands xs fun vs ws => k (v :: vs) ((p, v) :: ws)
    | _ => .outside "expected a window content"
  | .range .. :: _, _ => .outside "a range is not a window"

/-- A placement, insertion, or the receiving side of a transfer keeps
existing element references. Write just its affected slots and length.
Replacing the aggregate would end all those references under REF-2. -/
def extendWindow (q : Place) (before after : Owned) (index : Option Nat)
    (next : Row P) : Row P :=
  match natAt? before [Layout.len], natAt? after [Layout.len], natAt? after [Layout.head],
      natAt? after [Layout.cap] with
  | some old, some len, some head, some cap =>
    let start := index.getD old
    let done := Row.write (q.below [Layout.len]) (.owned (u64V len)) next
    (List.range (len - start)).foldr (fun i rest =>
      let path := Layout.slotPath ((head + start + i) % (max cap 1))
      match after.at? path with
      | some v => .write (q.below path) (.owned v) rest
      | none => .outside "unfilled destination slot") done
  | _, _, _, _ => .outside "missing window descriptor"

/-- The source of a split keeps its element references below the split: take
out just the slots that leave it, then write its length. -/
def shortenWindow (q : Place) (before after : Owned) (next : Row P) : Row P :=
  match natAt? before [Layout.len], natAt? after [Layout.len], natAt? after [Layout.head],
      natAt? after [Layout.cap] with
  | some old, some len, some head, some cap =>
    (List.range (old - len)).foldr (fun i rest =>
      .consume (q.below (Layout.slotPath ((head + len + i) % (max cap 1)))) fun _ => rest)
      (Row.write (q.below [Layout.len]) (.owned (u64V len)) next)
  | _, _, _, _ => .outside "missing window descriptor"

def writeWindows (op : WinOp) (index : Option Nat) : Nat → List (Place × Owned) →
    List Owned → Row P → Row P
  | _, [], [], next => next
  | i, (q, old) :: qs, v :: vs, next =>
    let rest := writeWindows op index (i + 1) qs vs next
    if op.endsRefs i || op == .grow || op == .growPaged then .write q (.owned v) rest
    else if op == .splitOff && i == 0 then shortenWindow q old v rest
    else extendWindow q old v index rest
  | _, _, _, _ => .outside "window result count"

def clearedOwners (vs : List Owned) : List (String × Owned) :=
  vs.zipIdx.map fun (v, i) => (s!"%cleared{i}", v)

/-- The clear row gives the elements with nonempty releases in logical
order. Stage each as an owner and let pending releases run before return. -/
def clearExit (a : ActId) (walk : Owned → List ObjId) (vs : List Owned) (next : P) :
    Row P :=
  let work := clearedOwners vs
  let ctl := Control.scopeExit (work.map (·.1)) (work.map fun x => (Place.binding a x.1, walk)) next
  work.foldr (fun x rest => Row.write (Place.binding a x.1) (.owned x.2) rest) (.finish ctl)

/-- The suffix executed after all operands have been read and the
operation has produced a result. -/
def windowEdits (tc : TypeCells Ty) (row : WindowRow) (tys : List Ty) (a : ActId)
    (vs : List Owned) (ws : List (Place × Owned)) (out : WinResult) (next : P) : Row P :=
  let last := if row.op == .clear then
      match tys.head?.bind winElem with
      | some elem => clearExit a (releaseWalk tc elem) out.released next
      | none => .outside "missing window element type"
    else Row.finish (.ret [out.result])
  let index := if row.op == .insertAt then vs[1]?.bind u64Of? else none
  writeWindows row.op index 0 ws out.windows last

def window (tc : TypeCells Ty) (row : WindowRow) (tys : List Ty) (a : ActId)
    (args : List Held) (next : P) : Row P :=
  operands args fun vs ws =>
    match row.eval Layouts.machine tys vs with
    | none => .outside "window operation outside its domain"
    | some out => windowEdits tc row tys a vs ws out next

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
