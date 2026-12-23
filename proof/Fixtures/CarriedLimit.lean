import Whitefoot.DeclaredInvariants
import Fixtures.Invariants

/-!
# Probes of the limit on carried invariants

`#guard`s over small type graphs written out by hand: what the limit accepts
and refuses, the item, the ways and the paths a refusal reports, and that the
pruned walk lists what `carried` does. The numbers expected are the closed
forms of each graph: a chain of `n` structs with two boxed fields each
carries `2 ^ n` paths over `3 * n` ways, over `2 * n` where the fields hold
the next level itself, and layers of `a`, `b` and `c`
parallel fields carry `a * b * c` paths over `a + b + c`. The file reads
`CarriedLimit` alone and none of its proofs, so a wrong procedure fails here
by itself. `carryLimitRejection` of `DeclaredInvariants` is probed on the
by-value fork.
-/

namespace CarryLimitProbe

open Kernel Kernel.CarryLimit

/-- A setting over any types with an equality, whose fields `field` gives and
whose one integer type is `int`. -/
def baseOf (Ty : Type) [BEq Ty] (int : Ty) (field : Ty → String → Option (Nat × Ty)) :
    RelSetting where
  Ty := Ty
  sameTy a b := a == b
  named _ := none
  int _ _ := int
  isInteger t := t == int
  unsigned t := t == int
  isEquality _ := true
  variants _ := none
  field := field
  payloadField _ _ _ := none
  accessible _ _ := true
  referent _ := none
  element _ := none
  slot _ _ _ := none
  hasMeasure _ _ := false
  measure _ _ _ := none
  History := Unit
  refValid _ _ := false
  rowType _ _ _ := none
  rowTotal _ _ := false
  rowQuery _ := false
  rowValue _ _ _ _ := none
  constant _ := none
  Carried := Unit
  carries _ := []

/-! ## Graphs written by hand -/

def base : RelSetting := baseOf Nat 0 fun _ _ => none

/-- `small(x): x.value < 16`. -/
def small : TypeInvariant :=
  .rel "small" "x" (.cmp .lt (.field (.name "x") "value") (.lit 64 false 16))

/-- A range invariant with `k` bound variables of its own. -/
def ranged (k : Nat) : TypeInvariant :=
  .range "c"
    { name := s!"ranged{k}",
      binders := (List.range k).map fun i =>
        { var := s!"k{i}", lo := .lit 64 false 0, hi := .lit 64 false 1 },
      guards := [], concl := [] }

/-- Type `i` has the steps and invariants of row `i`. -/
abbrev Shape := List (List (PartStep Nat) × List TypeInvariant)

def inputs (s : Shape) : CarryInputs base where
  steps i := ((s[(show Nat from i)]?).map (·.1)).getD []
  declares i := ((s[(show Nat from i)]?).map (·.2)).getD []
  instances := List.range s.length
  present _ _ := []

/-- `n` fields of one type. -/
def like (n t : Nat) : List (PartStep Nat) := (List.range n).map fun i => .field s!"f{i}" t

abbrev Item := List Nat × Nat × Nat

def itemOf (c : Lifted Nat) : Item := (c.places, c.owner, c.rank)

def listed (s : Shape) (t : Nat) : List Item := (carried base (inputs s) t).map itemOf

/-- The pruned walk lists what `carried` does. -/
def same (s : Shape) (t : Nat) : Bool :=
  (carriedC (carryGraph (inputs s) t)).val.map itemOf == listed s t

/-- A refusal's item, its ways, and its paths. -/
def refusal (s : Shape) (t : Nat) : Option (Item × Nat × List Item) :=
  (decideCarryLimit (inputs s) t).val.map fun r => (itemOf r.item, r.ways, r.paths.map itemOf)

def accepts (s : Shape) (t : Nat) : Bool := (refusal s t).isNone

def distinct (l : List Item) : Bool := l.eraseDups.length == l.length

def counters : List Counter :=
  [.typeCompares, .nodesBuilt, .stepsBuilt, .declsBuilt, .waySteps, .searchStates, .searchSteps,
    .blockedChecks, .children, .declsRead, .pathCells, .orderCompares]

/-- Every counter of the decision is within its bound. -/
def bounded (s : Shape) (t : Nat) : Bool :=
  let g := carryGraph (inputs s) t
  let cost := (decideCarryLimit (inputs s) t).cost
  let bound := buildBound g.size g.stepCount g.declCount +
    decideBound g.size g.stepCount g.declCount
  counters.all fun k => cost.get k ≤ bound

/-! ## The boxed fork

Type `2 * k` is the struct of level `k` and `2 * k + 1` the box of it; the
last type is the leaf's integer. -/

def fork (n : Nat) (leaf : List TypeInvariant) : Shape :=
  (List.range (2 * n + 1)).map (fun i =>
    if i == 0 then ([.field "value" (2 * n + 1)], leaf)
    else if i % 2 == 1 then ([.field "inner" (i - 1)], [])
    else ([.field "left" (i - 1), .field "right" (i - 1)], [])) ++ [([], [])]

-- No level: the leaf's own invariant is on the empty path and not counted.
#guard listed (fork 0 [small]) 0 == [([], 0, 0)]
#guard accepts (fork 0 [small]) 0
-- 8 levels: 256 paths over 24 ways, whose allowance is 384.
#guard (listed (fork 8 [small]) 16).length == 256
#guard accepts (fork 8 [small]) 16 && same (fork 8 [small]) 16
-- 9 levels: 512 paths over 27 ways, whose allowance is 432. The refusal names
-- the path that goes left at every struct and shows 433 of the paths.
#guard match refusal (fork 9 [small]) 18 with
  | some (item, ways, paths) =>
    item == (List.replicate 18 0, 0, 0) && ways == 27 && paths.length == 433 && distinct paths &&
      paths.all (listed (fork 9 [small]) 18).contains
  | none => false
-- 40 levels, 2 ^ 40 paths: refused, within the bound.
#guard match refusal (fork 40 [small]) 80 with
  | some (item, ways, paths) =>
    item == (List.replicate 80 0, 0, 0) && ways == 120 && paths.length == 1921
  | none => false
#guard bounded (fork 40 [small]) 80
-- With no invariant 40 levels are accepted and no path is begun.
#guard accepts (fork 40 []) 80
#guard ((decideCarryLimit (inputs (fork 40 [])) (80 : Nat)).cost.children) == 0

/-! ## The by-value fork, and a program's positions

Type `k` is the struct of level `k`, whose two fields hold the level below;
the last type is the leaf's integer. -/

def valueFork (n : Nat) : Shape :=
  (List.range (n + 1)).map (fun i =>
    if i == 0 then ([.field "value" (n + 1)], [small])
    else ([.field "left" (i - 1), .field "right" (i - 1)], [])) ++ [([], [])]

-- 8 levels: 256 paths over 16 ways, the allowance exactly.
#guard (listed (valueFork 8) 8).length == 256
#guard accepts (valueFork 8) 8 && same (valueFork 8) 8
-- 9 levels: 512 paths over 18 ways, whose allowance is 288.
#guard ((refusal (valueFork 9) 9).map fun r => (r.1, r.2.1, r.2.2.length)) ==
  some ((List.replicate 9 0, 0, 0), 18, 289)

/-- What the verdict over positions names: the position, the type there, the
refused item, the ways and the allowance. -/
def verdict (s : Shape) (at_ : List (String × Nat)) : Option (String × Nat × Item × Nat × Nat) :=
  (carryLimitRejection (inputs s) at_).map fun r =>
    (r.position, r.carrying, itemOf r.refusal.item, r.refusal.ways, r.allowance)

-- The first position over the limit is the one named, whichever it is.
#guard verdict (valueFork 9) [("parameter 0", 8), ("result 0", 0)] == none
#guard verdict (valueFork 9) [("parameter 0", 8), ("formation", 9), ("atomic", 9)] ==
  some ("formation", 9, (List.replicate 9 0, 0, 0), 18, 288)

/-! ## Wide types -/

/-- Layers of parallel fields: type `i` has `ns[i]` fields of type `i + 1`,
and the last type declares the invariant. -/
def layers (ns : List Nat) : Shape :=
  ns.zipIdx.map (fun (n, i) => (like n (i + 1), [])) ++ [([], [small])]

-- 300 fields of one type, and of 300 types.
#guard accepts (layers [300]) 0 && (listed (layers [300]) 0).length == 300
#guard accepts (((List.range 300).map (fun i => PartStep.field s!"f{i}" (i + 1)), []) ::
  List.replicate 300 ([], [small])) 0
-- 20 by 20 carries 400 over 40 ways; 20 by 20 by 20 carries 8,000 over 60.
#guard accepts (layers [20, 20]) 0
#guard ((refusal (layers [20, 20, 20]) 0).map fun r => (r.1, r.2.1, r.2.2.length)) ==
  some (([0, 0, 0], 3, 0), 60, 961)
-- 32 by 32 carries 1,024 over 64 ways, the allowance exactly; one field more
-- in the first struct carries 1,056 over 65, whose allowance is 1,040.
#guard accepts (layers [32, 32]) 0
#guard !accepts (layers [33, 32]) 0

/-! ## What a refusal names -/

/-- Two invariants of the last type are over their allowance. The first in
the graph has two bound variables of its own, so it is lifted only along the
three layers; the second is lifted over the one subscript too, a shorter
path. -/
def twoOver : Shape :=
  [(like 8 1 ++ [.index 3], []), (like 8 2, []), (like 8 3, []), ([], [ranged 2, small])]

#guard ((refusal twoOver 0).map fun r => (r.1, r.2.1)) == some (([8], 3, 1), 25)
#guard (listed twoOver 0).find? (·.2.2 == 0) == some ([0, 0, 0], 3, 0)
#guard same twoOver 0

/-- A struct with the fork of `n` levels in one field and in the other a type
apart from it with the invariants `ds`. -/
def beside (n : Nat) (ds : List TypeInvariant) : Shape :=
  fork n [small] ++ [([.field "fork" (2 * n), .field "other" (2 * n + 3)], []), ([], ds)]

-- An unrelated declaration changes nothing.
#guard (refusal (beside 9 []) 20).isSome
#guard refusal (beside 9 []) 20 == refusal (beside 9 [small]) 20
#guard accepts (beside 8 []) 18 && accepts (beside 8 [small]) 18

/-- The fork of 9 levels beside a chain of 10 structs to the same leaf. -/
def detour : Shape :=
  fork 9 [small] ++ [([.field "fork" 18, .field "chain" 21], [])] ++
    (List.range 10).map fun i => ([.field "next" (if i == 9 then 0 else 22 + i)], [])

-- The limit's known weakness: the chain raises the allowance to 624, and the
-- 513 paths are accepted.
#guard (listed detour 20).length == 513
#guard accepts detour 20

/-! ## Cycles -/

/-- A fork of `n` levels whose leaf leads only back to the root, which has
the one declaring part. Whole-graph reachability would keep every path of the
fork; each would have to return to the root. -/
def blockedFork (n : Nat) : Shape :=
  (List.range (2 * n + 1)).map (fun i =>
    if i == 0 then ([.field "back" (2 * n)], [])
    else if i % 2 == 1 then ([.field "inner" (i - 1)], [])
    else ([.field "left" (i - 1), .field "right" (i - 1)] ++
      (if i == 2 * n then [.field "leaf" (2 * n + 1)] else []), [])) ++ [([], [small])]

#guard listed (blockedFork 6) 12 == [([2], 13, 0)]
#guard same (blockedFork 6) 12 && accepts (blockedFork 6) 12
-- The root keeps one step of three, so no path into the fork is begun.
#guard (kidsC (carryGraph (inputs (blockedFork 6)) (12 : Nat)) (rootPrefix Nat)).val.length == 1

/-- Two types in a cycle, each with a way to the declaring type; from the
first, the way through the second and back is stopped. -/
def cycleBlocked : Shape :=
  [([.field "other" 1, .field "leaf" 2], []), ([.field "back" 0, .field "leaf" 2], []),
    ([.field "up" 0], [small])]

#guard listed cycleBlocked 0 == [([1], 2, 0), ([0, 1], 2, 0)]
#guard same cycleBlocked 0 && same cycleBlocked 1 && same cycleBlocked 2

/-- Two siblings lead to one type, which leads on to each of them. A visited
set of the whole walk would lose the second path to it. -/
def shared : Shape :=
  [([.field "a" 1, .field "b" 2], []), ([.field "x" 3], []), ([.field "x" 3], []),
    ([.field "a" 1, .field "b" 2], [small])]

#guard listed shared 0 == [([0, 0], 3, 0), ([1, 0], 3, 0)]
#guard same shared 0

/-! ## Subscripts, payloads and bound variables -/

/-- `k` arrays around a type with one invariant. -/
def arrays (k : Nat) (i : TypeInvariant) : Shape :=
  (List.range k).map (fun j => ([.index (j + 1)], [])) ++ [([], [i])]

-- Path subscripts and own bound variables number at most two.
#guard (List.range 4).all fun k => (List.range 3).all fun b =>
  let s := arrays k (if b == 0 then small else ranged b)
  (listed s 0).length == (if k + b ≤ 2 then 1 else 0) && same s 0

/-- Under two subscripts the outer invariant has one bound variable too many,
and the inner one, a relation, fits. -/
def innerFits : Shape :=
  [([.index 1], []), ([.index 2], []), ([.field "inner" 3], [ranged 1]), ([], [small])]

#guard listed innerFits 0 == [([0, 0, 0], 3, 0)] && same innerFits 0

/-- An enum with two payloads of one type and one of another. -/
def payloads : Shape :=
  [([.payload "A" "value" 1, .payload "B" "value" 1, .payload "B" "more" 2], []),
    ([], [small]), ([.field "x" 1], [])]

#guard listed payloads 0 == [([0], 1, 0), ([1], 1, 0), ([2, 0], 1, 0)] && same payloads 0

-- The setting of `Invariants`, its `Node` cycle among its types.
#guard ([.window, .zeroes, .holder, .twin, .node, .opt .window, .arr .zeroes, .arr (.arr .window),
    .arr (.arr .zeroes)] : List CarryProbe.T).all fun t =>
  ((carriedC (carryGraph CarryProbe.inputs t)).val.map fun c => (c.places, c.inv.name)) ==
      CarryProbe.summary t &&
    (decideCarryLimit CarryProbe.inputs t).val.isNone

/-! ## Repeated types of part L3 -/

def nodeTy : Kernel.Ty := .named (.program Kernel.bundleModule "Node") [] [] []

def nodes : Kernel.Ty := Ty.prelude "Array" [nodeTy]

/-- `struct Node { value: u64; kids: Array<Node>; }`. -/
def l3inv : Inventory :=
  Inventory.of [("Node",
    { fields := [{ name := "value", ty := Ty.u64 }, { name := "kids", ty := nodes }] })]

def l3inputs : CarryInputs (baseOf Kernel.Ty Ty.u64 fun _ _ => none) where
  steps := stepsOf l3inv
  declares t := if (show Kernel.Ty from t) == nodeTy then [small] else []
  instances := [Ty.u64, nodeTy, nodes]
  present _ _ := []

def isNamed : Kernel.Ty → Bool
  | .named .. => true
  | _ => false

-- From the array the path to its element's own array is stopped: the
-- repeated type is the array, and it is nominal.
#guard (stepsOf l3inv nodes).map PartStep.ty == [nodeTy]
#guard (stepsOf l3inv nodeTy).map PartStep.ty == [Ty.u64, nodes]
#guard isNamed nodes && isNamed nodeTy
#guard ((carried _ l3inputs nodes).map Lifted.places) == [[0]]
#guard ((carriedC (carryGraph l3inputs nodes)).val.map Lifted.places) == [[0]]

/-! ## Two paths, two answers -/

def pairField : Nat → String → Option (Nat × Nat)
  | 0, "left" => some (0, 1)
  | 0, "right" => some (1, 1)
  | 1, "value" => some (0, 2)
  | _, _ => none

/-- `Pair` is type 0, with two fields of `Leaf`, type 1, and `u64` is 2. -/
def pairInputs : CarryInputs (baseOf Nat 2 pairField) where
  steps t := match (show Nat from t) with
    | 0 => [.field "left" (1 : Nat), .field "right" (1 : Nat)]
    | 1 => [.field "value" (2 : Nat)]
    | _ => []
  declares t := match (show Nat from t) with
    | 1 => [small]
    | _ => []
  instances := ([0, 1, 2] : List Nat)
  present _ _ := []

def pairOf (left right : Int) : Owned :=
  .agg false 0 (Parts.ofList [some (.agg false 0 (Parts.ofList [some (CarryProbe.u left)])),
    some (.agg false 0 (Parts.ofList [some (CarryProbe.u right)]))])

def pairFrame (v : Owned) : RelFrame pairInputs.setting :=
  { entry := {}, now := {}, history := (),
    roots := [{ name := "x", root := .binding CarryProbe.act0 "x", held := .owned v,
                ty := (0 : Nat) }] }

/-- What the walk answers for each carried invariant of a pair, in order. -/
def pairAnswers (left right : Int) : List Bool :=
  (carried _ pairInputs (0 : Nat)).map fun c =>
    decideWalk pairInputs.setting pairInputs.present (pairFrame (pairOf left right)) (.name "x") c

-- Items of one declaration cannot be answered as one.
#guard pairAnswers 7 15 == [true, true]
#guard pairAnswers 7 31 == [true, false]
#guard pairAnswers 31 7 == [false, true]

end CarryLimitProbe
