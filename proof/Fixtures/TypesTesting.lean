import Whitefoot.Judgments
import Whitefoot.LayoutSearch

/-!
# Tests of part L3 against chapter 6 of the specification and its conformance cases

Each `#guard` states what a sentence of `spec/kernel-spec.md` gives, or
the verdict that the conformance case it names has in
`tests/conformance/manifest.jsonl`, and the build fails where the model gives
another answer. A case is written out as the facts the judgment reads, a
function's places [FN-2] and the inventory's declarations [TYPE-2], which a
program's typing and elaboration give (`Fixtures/Chapter6.lean`). These cases
are not among the probes `lake exe runs` compares.
-/

namespace TypeTesting

open Kernel

def u8 : Ty := .int 8 false
def u64 : Ty := .int 64 false
def i32 : Ty := .int 32 true
def f64 : Ty := .float 64

/-- A program's own nominal type. -/
def prog (n : String) (ts : List Ty := []) (cs : List CArg := [])
    (fs : List FnTy := []) : Ty :=
  .named (.program bundleModule n) ts cs fs

/-- A prelude type written with a constant capacity. -/
def sized (n : String) (t : Ty) (k : Nat) : Ty := Ty.prelude n [t] [.lit k]

def box (t : Ty) : Ty := Ty.prelude "Box" [t]
def cmap (v : Ty) : Ty := Ty.prelude "ConcurrentHashMap" [v]
def readFile : Ty := .named (.host "std::fs::ReadFile") [] [] []

def fld (name : String) (ty : Ty) : Field := { name, ty }

-- TYPE-2 and TYPE-12. Each inline form reads its element's layout
-- even at zero capacity. The runtime forms have fixed ceiling pairs.
-- Check layout alone, independently of where a value may be placed.
#guard
  let s := prog "S"
  let cycle := fun t => decideLayoutCycle (Inventory.of [("S", { fields := [fld "items" t] })]) s
  ["Array", "Slots", "Ring"].all fun name =>
    let inlineTy := sized name s 0
    cycle inlineTy == some [(inlineTy, some "items"), (s, none)] &&
      (cycle (Ty.prelude name [s])).isNone

/-! ## OP-9: the layout ceiling of a nested generic instance -/

/-- `struct D1<T> { f: D2<D2<T>> }` to `struct D9<T> { f: D10<D10<T>> }`, and
`struct D10<T> { f: T }`: well-formed declarations whose instance `D1<u8>`
has finitely many instances below it. -/
def chainDecls : List (String × Decl) :=
  (List.range 10).map fun i =>
    if i + 1 < 10 then
      (s!"D{i + 1}",
        ({ tparams := [.none], fields := [fld "f" (prog s!"D{i + 2}" [prog s!"D{i + 2}" [.param 0]])] } : Decl))
    else (s!"D{i + 1}", ({ tparams := [.none], fields := [fld "f" (.param 0)] } : Decl))

-- OP-9 and TYPE-12's `fields in sequence`: a struct's pair is the sequence
-- rule over its fields' pairs, read at its arguments, so each `Dk<X>` has X's
-- pair and `D1<u8>` has `u8`'s, (1, 1). D10 takes one field step to its
-- argument. Each preceding declaration takes one plus twice the next
-- count, so the path from `D1<u8>` to `u8` has 2^10 - 1 field steps.
#guard layoutOf (Inventory.of chainDecls) (prog "D1" [u8]) == some (1, 1)
-- The properties that follow owned parts reach the same depth.
#guard decideCopy (Inventory.of chainDecls) [] (prog "D1" [u8])
#guard !decideCopy (Inventory.of chainDecls) [] (prog "D1" [box u8])
-- TYPE-9: the argument takes the field place at the bottom of the chain.
#guard !decidePlacement (Inventory.of chainDecls) (prog "D1" [Ty.prelude "Slots" [u8]]) .binding
#guard decidePlacement (Inventory.of chainDecls) (prog "D1" [box (Ty.prelude "Slots" [u8])]) .binding

-- TYPE-2 condition 4. D2 takes 2^9 - 1 steps to its argument, so
-- Root.item starts a return of length 512. The same chain ends at a
-- byte when started at D2<u8>.
private def cycleInventory : Inventory :=
  Inventory.of (("Root", { fields := [fld "item" (prog "D2" [prog "Root"])] }) :: chainDecls.drop 1)

#guard (decideLayoutCycle cycleInventory (prog "Root")).isSome
#guard (decideLayoutCycle cycleInventory (prog "D2" [u8])).isNone

-- Raw inventories can repeat an identity. The second B must not add
-- a dependency back to A when the first B stores itself.
private def shadowInventory (bs : List Ty) : Inventory :=
  let row := fun t => ({ tparams := [.none], fields := [fld "f" t] } : Decl)
  Inventory.of (("A", row (prog "B" [prog "B" [.param 0]])) ::
    bs.map fun t => ("B", row t))

#guard
  let selfB := prog "B" [.param 0]
  let back := prog "A" [u8]
  let start := prog "A" [.param 0]
  let child := prog "B" [selfB]
  [shadowInventory [selfB], shadowInventory [selfB, back]].all fun inv =>
    layoutFieldSteps inv start == [(child, some "f")] &&
    layoutFieldSteps inv selfB == [(selfB, some "f")] &&
    layoutFieldSteps inv child == [(child, some "f")] &&
    layoutCycles inv child 1 [] child == [[(child, some "f")]] &&
    (layoutCycles inv start 2 [] start).isEmpty

-- Moving the returning row first changes the selected declaration.
#guard
  let selfB := prog "B" [.param 0]
  let back := prog "A" [u8]
  layoutFieldSteps (shadowInventory [back, selfB]) (prog "B" [selfB]) == [(back, some "f")]

section
open L3.LayoutSearch

-- The selected B has no route to A. Adding a later row must neither
-- exclude the nested argument nor change the return found below A.
#guard
  let start := prog "A" [.param 0]
  let selfB := prog "B" [.param 0]
  let child := prog "B" [selfB]
  let back := prog "A" [u8]
  let expected := Outcome.found ⟨[⟨start, 0, child⟩], [⟨child, 0, child⟩]⟩
  [shadowInventory [selfB], shadowInventory [selfB, back]].all fun inv =>
    (fieldBlock inv (.program bundleModule "A") (fld "f" child)).isNone &&
    search inv .belowRoot start == expected

#guard
  let selfB := prog "B" [.param 0]
  let back := prog "A" [u8]
  let inv := shadowInventory [back, selfB]
  match edges inv (prog "B" [selfB]) with
  | [.ok e] => e.child == back
  | _ => false

-- B reaches A only through C. A shadowed C cannot supply that arc.
-- In the reversed order the obstruction records the whole path B,C,A.
private def viaC (targets : List Ty) :=
  let row := fun t => ({ tparams := [.none], fields := [fld "f" t] } : Decl)
  Inventory.of ([("A", row (prog "B" [prog "B" [.param 0]])), ("B", row (prog "C" [.param 0]))] ++
    targets.map fun t => ("C", row t))

#guard
  let start := prog "A" [.param 0]
  let back := prog "A" [u8]
  let arg := prog "B" [.param 0]
  let id := DeclId.program bundleModule
  search (viaC [u8, back]) .belowRoot start == .done &&
    search (viaC [back, u8]) .belowRoot start ==
      .blocked ⟨start, 0, ⟨prog "B" [arg], .ty arg, [id "C", id "B"]⟩⟩

-- A parameter inside a const operation makes both a nested type
-- argument and an immediate const argument open. A literal reset folds.
#guard
  let id := DeclId.program bundleModule "R"
  let c := CArg.op "+" (.param 0) (.lit 1)
  let arg := Ty.prelude "Array" [u8] [c]
  let inv := Inventory.of []
  let nested := prog "R" [arg]
  let direct := prog "R" [] [c]
  fieldBlock inv id (fld "f" nested) == some ⟨nested, .ty arg, []⟩ &&
    fieldBlock inv id (fld "f" direct) == some ⟨direct, .const c, []⟩ &&
    (fieldBlock inv id (fld "f" (prog "R" [] [.op "+" (.lit 2) (.lit 1)]))).isNone

-- Reach R through a different owner. The recorded argument is the
-- written one, before substituting the actual capacity of two.
#guard
  let start := prog "Start"
  let child := prog "R" [u8] [.lit 2]
  let first : String × Decl := ("Start", { fields := [fld "next" child] })
  let withR := fun next => Inventory.of
    [first, ("R", { tparams := [.none], cparams := 1, fields := [fld "next" next] })]
  let arg := Ty.prelude "Array" [u8] [.op "+" (.param 0) (.lit 1)]
  let nested := prog "R" [arg] [.param 0]
  let reset := prog "R" [.param 0] [.op "+" (.lit 2) (.lit 1)]
  let closed := prog "R" [u8] [.lit 3]
  let missing := Inventory.of [first]
  (dependencies missing (.program bundleModule "R")).isEmpty &&
    search missing .belowRoot start == .done &&
    search (withR nested) .belowRoot start == .blocked ⟨child, 0, ⟨nested, .ty arg, []⟩⟩ &&
    search (withR reset) .belowRoot start ==
      .found ⟨[⟨start, 0, child⟩, ⟨child, 0, closed⟩], [⟨closed, 0, closed⟩]⟩

end

/-! ## OP-9: the size of segmented storage -/

-- OP-9 computes the size of segmented storage "from the sum of their lengths
-- and their number", and its block "holds one more boundary than the list has
-- lengths and that total of elements" (OP-13's construction of segments). Two
-- segments of five elements hold one more boundary than one segment of ten,
-- so their sizes differ. The block's bytes are the target's (STOR-6); here
-- each boundary and each `u64` element takes eight.
def block8 (lengths total : Nat) : Nat := (lengths + 1) * 8 + total * 8

#guard segmentsSize (2 ^ 40) block8 [5, 5] != segmentsSize (2 ^ 40) block8 [10]
-- Ten `u64` elements alone fill an eighty-byte maximum, so with their
-- boundaries the block is a size the target cannot allocate.
#guard (segmentsSize 80 block8 [10]).exhausts

/-! ## OP-9: ceiling pairs the table of values gives -/

-- `tag then payloads`: two fieldless variants (1, 1), three (4, 4), and a
-- (4, 4) tag then every payload field in sequence.
#guard layoutOf (Inventory.of []) Ty.bool == some (1, 1)
#guard layoutOf (Inventory.of []) (Ty.prelude "DecisionState") == some (4, 4)
#guard layoutOf (Inventory.of []) (Ty.option u64) == some (16, 8)
#guard layoutOf (Inventory.of []) (Ty.prelude "Result" [u8, u64]) == some (16, 8)
-- `elements repeated, then two words`: three `u8` slots, then the length and
-- the window origin.
#guard layoutOf (Inventory.of []) (sized "Ring" u8 3) == some (24, 8)
-- A host opaque struct with fields takes its class's row, `fields in
-- sequence`; a host handle takes appendix B's row, (32, 16).
#guard layoutOf (Inventory.of []) (.named (.host "std::time::Instant") [] [] []) == some (8, 8)
#guard layoutOf (Inventory.of []) readFile == some (32, 16)

/-! ## TYPE-12: Drop `as state` and Release does work -/

#guard !decideDrop (Inventory.of []) [] (Ty.prelude "Shared" [readFile])
#guard !decideDrop (Inventory.of []) [] (Ty.prelude "Shared" [Ty.prelude "Shared" [readFile]])
#guard decideDrop (Inventory.of []) [] (Ty.prelude "Shared" [u8])
#guard !decideCopy (Inventory.of []) [] (Ty.prelude "Shared" [u8])
#guard decideReleaseWorks (Inventory.of []) [] (Ty.prelude "Shared" [u8])
#guard !decideReleaseWorks (Inventory.of []) [] (Ty.option u8)
#guard decideReleaseWorks (Inventory.of []) [] (Ty.option (box u8))
-- `by bound`: work unless the bound grants copy.
#guard !decideReleaseWorks (Inventory.of []) [.copy] (.param 0)
#guard decideReleaseWorks (Inventory.of []) [.drop] (.param 0)

-- CONST-1 and TYPE-12. Both arguments are nonzero, but the field's
-- capacity n - 1 determines whether it can hold a box to release.
private def releaseAt (n : Nat) : Bool :=
  let a := Ty.prelude "Array" [box u8] [.op "-" (.param 0) (.lit 1)]
  let inv := Inventory.of [("Buffer", { cparams := 1, fields := [fld "items" a] })]
  decideReleaseWorks inv [] (prog "Buffer" [] [.lit n])

#guard releaseAt 2
#guard !releaseAt 1

-- Exercise the property table independently of layout. The first field
-- returns to Cycle at a closed argument. After the repeated type, the
-- second field has a box only at 2, even though the root is Cycle<1>.
private def releaseCycle (next : Nat) : Bool :=
  let cycle := fun n => prog "Cycle" [] [.lit n]
  let items := Ty.prelude "Array" [box u8] [.op "-" (.param 0) (.lit 1)]
  let fields := [fld "again" (cycle next), fld "items" items]
  let inv := Inventory.of [("Cycle", { cparams := 1, fields })]
  decideReleaseWorks inv [] (cycle 1)

#guard !releaseCycle 1
#guard releaseCycle 2

-- A zero capacity removes the element from release, but Drop still reads it.
#guard !decideReleaseWorks (Inventory.of []) [] (sized "Array" readFile 0)
#guard !decideDrop (Inventory.of []) [] (sized "Array" readFile 0)

/-! ## TYPE-9 -/

/-- `exchange<T: drop>(target: &T, incoming: &T) -> unit`, whose `T` takes the
exchange place through `swap` in its body. -/
def exchangePlaces : FnPlaces := [(.param 0, .exchangeOperand), (.unit, .result)]

-- type9-pos-generic-map-swap (accept): `ConcurrentHashMap<u8>` is `any but
-- const item`, which admits an operand of an exchange.
#guard (judgeType9 (Inventory.of [])
    (([⟨.reference (cmap u8), .valueParam, .type⟩, ⟨.reference (cmap u8), .valueParam, .type⟩,
        ⟨.value .unit, .result, .type⟩] : List PlaceQuestion) ++
      instQuestions exchangePlaces [cmap u8] [] [] .targ)).accepts
-- type9-neg-generic-runtime-content-swap (reject TYPE-9): `exchange::<Slots<u64>>`.
#guard match judgeType9 (Inventory.of []) (instQuestions exchangePlaces [Ty.prelude "Slots" [u64]] [] [] .targ) with
  | .reject "TYPE-9" .semantic "targ" (.placement t .exchangeOperand [.cellContent]) (some .given) =>
    t == Ty.prelude "Slots" [u64]
  | _ => false
-- type9-neg-segments-move-content and type9-neg-paged-move-content (reject
-- TYPE-9): `let taken = move cell.inner;`.
#guard match judgeType9 (Inventory.of []) [moveQuestion (Ty.prelude "Segments" [u64]) .binding] with
  | .reject "TYPE-9" .semantic "place" (.placement _ .binding [.cellContent]) _ => true
  | _ => false
#guard match judgeType9 (Inventory.of []) [moveQuestion (Ty.prelude "Paged" [u64]) .binding] with
  | .reject "TYPE-9" .semantic "place" (.placement _ .binding [.cellContent]) _ => true
  | _ => false
-- The state of a shared object is a place, which a runtime-capacity shape
-- does not take; behind a cell it does.
#guard !decidePlacement (Inventory.of []) (Ty.prelude "Shared" [Ty.prelude "Array" [u8]]) .binding
#guard decidePlacement (Inventory.of []) (Ty.prelude "Shared" [box (Ty.prelude "Array" [u8])]) .binding

/-! ## MSR-1 -/

-- msr1-neg-range-reference-length-borrow and msr1-neg-segment-length-borrow
-- (reject MSR-1): the length of the run a `&[T]` names, and of a segment, a
-- run of its elements, is declared by no field.
#guard match judgeMsr1Borrow (Inventory.of []) (.run false u8) "len" with
  | .reject "MSR-1" .semantic "place" (.measure "len") (some .given) => true
  | _ => false
-- msr1-neg-range-element-page-count-borrow (reject MSR-1): `&rows^[index].pages.len`.
#guard match judgeMsr1Borrow (Inventory.of []) (Ty.prelude "Paged" [u8]) "pages.len" with
  | .reject "MSR-1" .semantic "place" (.measure "pages.len") _ => true
  | _ => false
-- A key set's `bytes` is a readonly field.
#guard (judgeMsr1Borrow (Inventory.of []) (Ty.prelude "KeySet") "bytes").accepts

/-! ## OP-16 -/

-- op16-pos-generic-int-bound and fn2-pos-eq-bound (run): a parameter bounded
-- by `Int` or `Eq` is an equality type; OP-16 names no other bound.
#guard (eqVerdict (Inventory.of []) [.int] (.param 0)).accepts
#guard (eqVerdict (Inventory.of []) [.eq] (.param 0)).accepts
#guard !decideEq (Inventory.of []) [.float] (.param 0)
#guard !decideEq (Inventory.of []) [.drop] (.param 0)
/-- `struct S<T: Eq> { x: T; }`. -/
def eqBoundDecls : List (String × Decl) := [("S", { tparams := [.eq], fields := [fld "x" (.param 0)] })]

-- A generic struct's instance at an `Eq`-bounded parameter.
#guard decideEq (Inventory.of eqBoundDecls) [.eq] (prog "S" [.param 0])
-- An `Array` of constant capacity is `by parts`, a runtime one `no`.
#guard decideEq (Inventory.of []) [] (sized "Array" u8 4)
#guard !decideEq (Inventory.of []) [] (Ty.prelude "Array" [u8])
#guard decideCopy (Inventory.of []) [] (sized "Array" u8 4)
#guard !decideCopy (Inventory.of []) [] (Ty.prelude "Array" [u8])
#guard decideDrop (Inventory.of []) [] (Ty.prelude "Array" [u8])
-- The repair names the first payload field type that is not an equality type.
#guard match eqVerdict (Inventory.of []) [] (Ty.option f64) with
  | .reject "OP-7" .semantic "operator" _ (some (.eqPart p)) => p == f64
  | _ => false

/-! ## CONST-2 -/

-- const2-pos-string-nested (run): a STRING is a `cvalue` in a struct field and
-- in an array entry.
#guard (judgeConst2 (Inventory.of [("Message", { fields := [fld "code" u8, fld "text" (sized "Array" u8 8)] })])
    { items := [
        { name := "quoted", ty := prog "Message",
          value := .construct (prog "Message") none ["code", "text"] [.num 7 u8, .str "it's \"x\""] },
        { name := "rows", ty := sized "Array" (sized "Array" u8 2) 2,
          value := .list [.str "ab", .str "\\\n"] }] }).accepts

/-- `struct Pair<T: copy> { left: T; right: T; }` and `struct Packet<T: copy,
const n: u64> { tag: u8; values: Array<T, n>; }`. -/
def pairDecls : List (String × Decl) :=
  [("Pair", { tparams := [.copy], fields := [fld "left" (.param 0), fld "right" (.param 0)] }),
    ("Packet",
      { tparams := [.copy], cparams := 1,
        fields := [fld "tag" u8, fld "values" (Ty.prelude "Array" [.param 0] [.param 0])] })]

def pairOf (t : Ty) (a b : Int) : CValue := .construct (prog "Pair" [t]) none ["left", "right"] [.num a t, .num b t]

def packetTy : Ty := prog "Packet" [prog "Pair" [u64]] [.lit 2]

/-- const2-pos-generic-struct-const's consts, the const argument `count`
written as its value. -/
def genericConsts : ConstProgram :=
  { items := [
      { name := "count", ty := u64, value := .num 2 u64 },
      { name := "small", ty := prog "Pair" [u8], value := pairOf u8 5 7 },
      { name := "packet", ty := packetTy,
        value := .construct packetTy none ["tag", "values"] [.num 11 u8, .list [pairOf u64 13 17, pairOf u64 19 23]] }] }

def pairValue (a b : Int) : Owned := .agg false 0 (Parts.ofList [some (Owned.int 64 false a), some (Owned.int 64 false b)])

-- const2-pos-generic-struct-const (run): accepted, and `packet` holds its tag
-- and its two pairs in order, which the case's exit status reads.
#guard (judgeConst2 (Inventory.of pairDecls) genericConsts).accepts
#guard match (evalConsts (Inventory.of pairDecls) [] genericConsts.items).find? (·.1 == "packet") with
  | some (_, _, v) =>
    let slots := Owned.agg false 0 (Parts.ofList [some (pairValue 13 17), some (pairValue 19 23)])
    let values := Owned.agg false 0 (Parts.ofList [some (u64V 2), some (u64V 2), some (u64V 0), some slots])
    eqValue v (.agg false 0 (Parts.ofList [some (Owned.int 8 false 11), some values]))
  | none => false

-- const2-neg-string-for-scalar (reject CONST-2): a STRING is not a scalar's value.
#guard match judgeConst2 (Inventory.of []) { items := [{ name := "letter", ty := u8, value := .str "t" }] } with
  | .reject "CONST-2" .semantic "cvalue" (.constCondition (.noValue (.str "t") _)) (some .given) => true
  | _ => false
-- const2-neg-string-length-mismatch (reject CONST-2): `"usage\n"` is six bytes.
#guard match judgeConst2 (Inventory.of []) { items := [{ name := "usage", ty := sized "Array" u8 5, value := .str "usage\n" }] } with
  | .reject "CONST-2" .semantic "cvalue" (.constCondition (.noValue (.str _) _)) (some (.stringLength 6)) => true
  | _ => false
-- const2-neg-noneligible (reject CONST-2): `const bad: Box<Slots<i32>> = 0_i32;`
-- is refused at the const item for its type.
#guard match judgeConst2 (Inventory.of []) { items := [{ name := "bad", ty := box (Ty.prelude "Slots" [i32]), value := .num 0 i32 }] } with
  | .reject "CONST-2" .semantic "const item" (.constCondition (.typeNotAdmitted "bad" _)) _ => true
  | _ => false
-- An owned part whose Placement excludes a const item, at any depth.
#guard !decideConstAdmitted (Inventory.of []) (Ty.option (box u8))
#guard decideConstAdmitted (Inventory.of []) (Ty.option u8)
-- A const naming a cycle that it is not on is not the first on the cycle.
#guard match judgeConst2 (Inventory.of [])
    { items := [{ name := "x", ty := u8, value := .ident "a" }, { name := "a", ty := u8, value := .ident "b" },
      { name := "b", ty := u8, value := .ident "a" }], resolved := [("x", "a"), ("a", "b"), ("b", "a")] } with
  | .reject "CONST-2" .semantic "const item" (.constCondition (.cycle "a")) _ => true
  | _ => false
#guard match judgeConst2 (Inventory.of [])
    { items := [{ name := "a", ty := u8, value := .ident "a" }], resolved := [("a", "a")] } with
  | .reject "CONST-2" .semantic "const item" (.constCondition (.cycle "a")) _ => true
  | _ => false
-- Consts are visible throughout their module [MOD-3]: a const may name a
-- later one, and takes its value.
#guard (judgeConst2 (Inventory.of [])
    { items := [{ name := "b", ty := u8, value := .ident "a" }, { name := "a", ty := u8, value := .num 4 u8 }],
      resolved := [("b", "a")] }).accepts
#guard match (evalConsts (Inventory.of [])  []
    [{ name := "b", ty := u8, value := .ident "a" }, { name := "a", ty := u8, value := .num 4 u8 }]).find? (·.1 == "b") with
  | some (_, _, v) => eqValue v (.int 8 false 4)
  | none => false

end TypeTesting
