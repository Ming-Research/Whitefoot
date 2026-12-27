import Whitefoot.Carried

/-!
# Probes of part L11's carried set

`#guard`s that fail the build when part L11 gives INV-2's carried set
another content, order or meaning than chapter 11 states, in a small setting
of its own. Its declarations transcribe conformance cases:
- `Window`, from `type11-pos-enum-payload-option-argument`, with `Array` in
  place of `Slots`, declares `cursor(w): w.next < w.slots.len` and a second
  relation `bounded(w): w.slots.len <= 8`;
- `Zeroes`, from `type11-pos-range-construction`, declares the range
  invariant `forall zero(k in 0..c.cells.len): c.cells[k] == 0`, whose range
  reads its own store's measure;
- `Node` has the shape of `op11-pos-proved-separated-ancestors`, `item`
  and `next: Option<Box<Node>>`, with its item a `Window`;
- `Holder` holds a `Window` field, and `Twin` holds an `Option<Window>`
  before a `Window` and declares a relation of its own.
No conformance case of the fragment declares a type invariant, so these
probes stand in for the runs.
-/

namespace CarryProbe

open Kernel

/-- The setting's types. -/
inductive T where
  | int (bits : Nat) (signed : Bool)
  | window
  | zeroes
  | holder
  | twin
  | node
  | opt (t : T)
  | box (t : T)
  | arr (t : T)
  deriving DecidableEq, Repr

def u64 : T := .int 64 false

def tVariants : T → Option (List String)
  | .opt _ => some ["None", "Some"]
  | _ => none

def tField : T → String → Option (Nat × T)
  | .window, "slots" => some (0, .arr u64)
  | .window, "next" => some (1, u64)
  | .zeroes, "cells" => some (0, .arr u64)
  | .holder, "first" => some (0, .window)
  | .holder, "count" => some (1, u64)
  | .twin, "b" => some (0, .opt .window)
  | .twin, "a" => some (1, .window)
  | .node, "item" => some (0, .window)
  | .node, "next" => some (1, .opt (.box .node))
  | .box t, "inner" => some (0, t)
  | _, _ => none

def tPayloadField : T → String → String → Option (Nat × T)
  | .opt t, "Some", "value" => some (0, t)
  | _, _, _ => none

def tElement : T → Option T
  | .arr t => some t
  | _ => none

/-- An array's slot map: a subscript below its length selects that part. -/
def tSlot : T → Owned → Int → Option Nat
  | .arr _, w, z => do
    let ps ← w.arraySlots
    guard (0 ≤ z ∧ z.toNat < ps.length)
    return z.toNat
  | _, _, _ => none

def tMeasure : T → String → Owned → Option Int
  | .arr _, "len", w => w.arraySlots.map fun ps => (ps.length : Int)
  | _, _, _ => none

/-- The base setting, whose `Carried` and `carries` the inputs replace. -/
def base : RelSetting where
  Ty := T
  sameTy a b := a == b
  named _ := none
  int := T.int
  isInteger t := match t with | .int _ _ => true | _ => false
  unsigned t := match t with | .int _ false => true | _ => false
  isEquality _ := true
  variants := tVariants
  field := tField
  payloadField := tPayloadField
  accessible _ _ := true
  referent _ := none
  element := tElement
  slot := tSlot
  hasMeasure t m := match t, m with | .arr _, "len" => true | _, _ => false
  measure := tMeasure
  History := Unit
  refValid _ _ := false
  rowType _ _ _ := none
  rowTotal _ _ := false
  rowQuery _ := false
  rowValue _ _ _ _ := none
  constant _ := none
  Carried := Unit
  carries _ := []

def n (x : String) : Term := .name x
def lit (z : Int) : Term := .lit 64 false z

/-- `cursor(w): w.next < w.slots.len`. -/
def cursor : TypeInvariant :=
  .rel "cursor" "w" (.cmp .lt (.field (n "w") "next") (.measure (.field (n "w") "slots") "len"))

/-- `bounded(w): w.slots.len <= 8`. -/
def bounded : TypeInvariant :=
  .rel "bounded" "w" (.cmp .le (.measure (.field (n "w") "slots") "len") (lit 8))

/-- `forall zero(k in 0..c.cells.len): c.cells[k] == 0`. -/
def zero : TypeInvariant :=
  .range "c"
    { name := "zero",
      binders := [{ var := "k", lo := lit 0, hi := .measure (.field (n "c") "cells") "len" }],
      guards := [],
      concl := [.cmp .eq (.index (.field (n "c") "cells") (n "k")) (lit 0)] }

/-- `order(t): t.a.next <= t.a.slots.len`. -/
def order : TypeInvariant :=
  .rel "order" "t"
    (.cmp .le (.field (.field (n "t") "a") "next") (.measure (.field (.field (n "t") "a") "slots") "len"))

def tSteps : T → List (PartStep T)
  | .window => [.field "slots" (.arr u64), .field "next" u64]
  | .zeroes => [.field "cells" (.arr u64)]
  | .holder => [.field "first" .window, .field "count" u64]
  | .twin => [.field "b" (.opt .window), .field "a" .window]
  | .node => [.field "item" .window, .field "next" (.opt (.box .node))]
  | .opt t => [.payload "Some" "value" t]
  | .box t => [.field "inner" t]
  | .arr t => [.index t]
  | .int _ _ => []

def tDeclares : T → List TypeInvariant
  | .window => [cursor, bounded]
  | .zeroes => [zero]
  | .twin => [order]
  | _ => []

/-- The subscripts an array holds a part at. -/
def tPresent : T → Owned → List Int
  | .arr _, w =>
    let ps := w.arraySlots.getD .nil
    ((List.range ps.length).filter fun k => ((ps.get? k).bind id).isSome).map Int.ofNat
  | _, _ => []

def inputs : CarryInputs base where
  steps := tSteps
  declares := tDeclares
  instances :=
    ([u64, .window, .zeroes, .holder, .twin, .node, .opt .window, .opt .zeroes, .opt (.box .node),
      .box .node, .arr u64, .arr .window, .arr .zeroes, .arr (.arr .window), .arr (.arr .zeroes)] :
      List T)
  present := tPresent

/-- The setting L7 reads, with the carried set filled in. -/
abbrev setting : RelSetting := inputs.setting

-- The setting's `carries` is INV-2's carried set by construction.
example : setting.carries = carried base inputs := rfl

/-- Each carried invariant's path, as its steps' places, and its name. -/
def summary (t : T) : List (List Nat × String) :=
  (carried base inputs t).map fun c => (c.places, c.inv.name)

/-! ## The carried set and its order -/

-- A type carries what it declares, in its order, at the empty path.
#guard summary .window == [([], "cursor"), ([], "bounded")]
-- A struct field: `first`, the struct's first step.
#guard summary .holder == [([0], "cursor"), ([0], "bounded")]
-- A payload: `Some.value`.
#guard summary (.opt .window) == [([0], "cursor"), ([0], "bounded")]
-- A shorter path first, though its step comes later in declaration order:
-- `a` (place 1) before `b.Some.value` (places 0, 0); the type's own first.
#guard summary .twin ==
  [([], "order"), ([1], "cursor"), ([1], "bounded"), ([0, 0], "cursor"), ([0, 0], "bounded")]
-- A path stops before a part whose type is already on it: `Node` reaches
-- itself through `next.Some.value.inner`, which carries nothing more.
#guard summary .node == [([0], "cursor"), ([0], "bounded")]
-- An array's elements over subscripts: a relation at one and at two
-- subscripts, a one-binder range invariant at one subscript.
#guard summary (.arr .window) == [([0], "cursor"), ([0], "bounded")]
#guard summary (.arr (.arr .window)) == [([0, 0], "cursor"), ([0, 0], "bounded")]
#guard summary (.arr .zeroes) == [([0], "zero")]
#guard summary (.opt .zeroes) == [([0], "zero")]
-- Its own bound variable and two subscripts number three: not lifted.
#guard summary (.arr (.arr .zeroes)) == []

/-! ## Values and the frame -/

def act0 : ActId := ([], 0)

def u (z : Int) : Owned := .int 64 false z

def arrOf (vs : List Owned) : Owned := .fullArray vs

def arrV (xs : List Int) : Owned := arrOf (xs.map u)

def windowV (slots : List Int) (next : Int) : Owned := .agg false 0 (Parts.ofList [some (arrV slots), some (u next)])

def zeroesV (cells : List Int) : Owned := .agg false 0 (Parts.ofList [some (arrV cells)])

def someV (v : Owned) : Owned := .agg false 1 (Parts.ofList [some v])

def noneV : Owned := .agg false 0 .nil

def good : Owned := windowV [1, 2] 1
def bad : Owned := windowV [1, 2] 5

/-- A frame whose root `x` of type `ty` holds `v`. -/
def frameOf (ty : T) (v : Owned) : RelFrame setting :=
  { entry := {}, now := {}, history := (),
    roots := [{ name := "x", root := .binding act0 "x", held := .owned v, ty := ty }] }

/-- The `k`th invariant `ty` carries decided at one tuple over a root `x`
holding `v`; `false` when `ty` carries no `k`th. -/
def at_ (ty : T) (v : Owned) (k : Nat) (subs : List Int) : Bool :=
  match (carried base inputs ty)[k]? with
  | some c => Lifted.decideAt setting (frameOf ty v) (n "x") c subs
  | none => false

def walk (ty : T) (v : Owned) : Bool :=
  (carried base inputs ty).all fun c => decideWalk setting tPresent (frameOf ty v) (n "x") c

/-! ## The instance at one tuple -/

-- The empty path is the declared invariant itself: false on a bad window,
-- with no definedness condition that could make it hold.
#guard !at_ .window bad 0 []
#guard at_ .window good 0 []
-- An array of windows with one bad element at subscript 2.
def windows : Owned := arrOf [good, good, bad, good]
#guard !at_ (.arr .window) windows 0 [2]
#guard at_ (.arr .window) windows 0 [1]
-- A subscript past the length selects no slot: the instance holds there.
#guard at_ (.arr .window) windows 0 [7]
#guard at_ (.arr .window) windows 0 [-1]
-- `None` holds no `Some`, so the lifted range invariant holds on it, though
-- its range end reads through the payload.
#guard at_ (.opt .zeroes) noneV 0 []
#guard !at_ (.opt .zeroes) (someV (zeroesV [0, 3])) 0 []
#guard at_ (.opt .zeroes) (someV (zeroesV [0, 0])) 0 []
-- An array of `Zeroes`: false at the element that breaks it, true past the
-- length, where its range end is not defined.
def zeroesArr : Owned := arrOf [zeroesV [0], zeroesV [0, 4], zeroesV []]
#guard !at_ (.arr .zeroes) zeroesArr 0 [1]
#guard at_ (.arr .zeroes) zeroesArr 0 [0]
#guard at_ (.arr .zeroes) zeroesArr 0 [3]
-- Two subscripts: the bad window at `[1][0]`.
def grid : Owned := arrOf [arrOf [good], arrOf [bad, good]]
#guard !at_ (.arr (.arr .window)) grid 0 [1, 0]
#guard at_ (.arr (.arr .window)) grid 0 [1, 1]
#guard at_ (.arr (.arr .window)) grid 0 [0, 1]

/-! ## The walk over the parts a value holds -/

#guard walk (.arr .window) (arrOf [good, good, good])
#guard !walk (.arr .window) windows
#guard walk (.arr .zeroes) (arrOf [zeroesV [0], zeroesV [0, 0]])
#guard !walk (.arr .zeroes) zeroesArr
#guard walk (.opt .zeroes) noneV
#guard !walk (.opt .zeroes) (someV (zeroesV [5]))
#guard walk (.arr (.arr .window)) (arrOf [arrOf [good], arrOf [good, good]])
#guard !walk (.arr (.arr .window)) grid
#guard walk .twin (.agg false 0 (Parts.ofList [some noneV, some good]))
#guard !walk .twin (.agg false 0 (Parts.ofList [some (someV bad), some good]))
-- The walk visits the subscripts the value holds, and no others.
#guard (carried base inputs (.arr (.arr .window))).map
    (presentTuples setting tPresent (frameOf (.arr (.arr .window)) grid) (n "x")) ==
  [[[0, 0], [1, 0], [1, 1]], [[0, 0], [1, 0], [1, 1]]]

/-! ## The steps L3's Parts cell gives -/

def l3inv : Inventory :=
  Inventory.of [("Pair", { fields := [{ name := "lo", ty := Ty.u64 }, { name := "hi", ty := Ty.u8 }] })]

def pairTy : Kernel.Ty := .named (.program Kernel.bundleModule "Pair") [] [] []

/-- Each step's kind and name, and its type. -/
def stepText : PartStep Kernel.Ty → String
  | .field f _ => s!"field {f}"
  | .payload v f _ => s!"payload {v}.{f}"
  | .index _ => "index"

def l3Steps (t : Kernel.Ty) : List String := (stepsOf l3inv t).map stepText

def agrees (t : Kernel.Ty) : Bool := (stepsOf l3inv t).map PartStep.ty == ownedStepTys l3inv t

#guard l3Steps (Ty.option Ty.u64) == ["payload Some.value"]
#guard l3Steps (Ty.prelude "Box" [Ty.u64]) == ["field inner"]
#guard l3Steps (Ty.prelude "Array" [Ty.u64]) == ["index"]
-- A segment is one step and its element the next.
#guard l3Steps (Ty.prelude "Segments" [pairTy]) == ["index"]
#guard (stepsOf l3inv (Ty.prelude "Segments" [pairTy])).map PartStep.ty == [Ty.run false pairTy]
#guard (stepsOf l3inv (Ty.run false pairTy)).map PartStep.ty == [pairTy]
-- The run a `&Run<T>` names has the same one step.
#guard (stepsOf l3inv (Ty.run true pairTy)).map PartStep.ty == [pairTy]
-- A map's entry is no step: its subscript takes a key.
#guard l3Steps (Ty.prelude "ConcurrentHashMap" [pairTy]) == []
#guard !(ownedStepTys l3inv (Ty.prelude "ConcurrentHashMap" [pairTy])).isEmpty
#guard l3Steps pairTy == ["field lo", "field hi"]
#guard l3Steps Ty.u64 == []
#guard agrees (Ty.option Ty.u64)
#guard agrees (Ty.prelude "Box" [Ty.u64])
#guard agrees (Ty.prelude "Array" [Ty.u64])
#guard agrees pairTy

end CarryProbe
