import Whitefoot

/-!
# Tests of part L3 against chapter 6 of the draft and its conformance cases

Each `#guard` states what a sentence of `spec/next/kernel-spec.md` gives, or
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
def prog (n : String) (ts : List Ty := []) (cs : List CArg := []) : Ty := .named (.program bundleModule n) ts cs

/-- A prelude type written with a constant capacity. -/
def sized (n : String) (t : Ty) (k : Nat) : Ty := Ty.prelude n [t] [.lit k]

def box (t : Ty) : Ty := Ty.prelude "Box" [t]
def cmap (v : Ty) : Ty := Ty.prelude "ConcurrentHashMap" [v]
def readFile : Ty := .named (.host "std::fs::ReadFile") [] []

def fld (name : String) (ty : Ty) : Field := { name, ty }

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
-- pair and `D1<u8>` has `u8`'s, (1, 1). Reaching `u8` from `D1<u8>` descends
-- 2^10 fields, each `Dk` doubling its argument's nesting.
#guard layoutOf (Inventory.of chainDecls) (prog "D1" [u8]) == some (1, 1)
-- The properties that follow owned parts reach the same depth.
#guard decideCopy (Inventory.of chainDecls) [] (prog "D1" [u8])
#guard !decideCopy (Inventory.of chainDecls) [] (prog "D1" [box u8])
-- TYPE-9: the argument takes the field place at the bottom of the chain.
#guard !decidePlacement (Inventory.of chainDecls) (prog "D1" [Ty.prelude "Slots" [u8]]) .binding
#guard decidePlacement (Inventory.of chainDecls) (prog "D1" [box (Ty.prelude "Slots" [u8])]) .binding

-- TYPE-2 condition 4. Root holds D5<Root>. Each of D5 through D9
-- doubles the next application, and D10 holds its argument. The 64th
-- field step returns to Root. These declarations use no prelude names.
private def cycleInventory : Inventory :=
  let own : List (String × Decl) :=
    ("Root", { fields := [fld "item" (prog "D5" [prog "Root"])] }) :: chainDecls.drop 4
  ⟨own.map fun (n, d) => (DeclId.program bundleModule n, d)⟩

#guard !(layoutCycles cycleInventory (prog "Root") 64 [] (prog "Root")).isEmpty
#guard (decideLayoutCycle cycleInventory (prog "Root")).isSome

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
#guard layoutOf (Inventory.of []) (.named (.host "std::time::Instant") [] []) == some (8, 8)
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

-- CONST-1 and TYPE-12. At n = 1 the array can hold no box. At n = 2
-- its one box has a cell to release.
private def releaseAt (n : Nat) : Bool :=
  let a := Ty.prelude "Array" [box u8] [.op "-" (.param 0) (.lit 1)]
  let inv := Inventory.of [("Buffer", { cparams := 1, fields := [fld "items" a] })]
  decideReleaseWorks inv [] (prog "Buffer" [] [.lit n])

#guard releaseAt 2
#guard !releaseAt 1

/-! ## TYPE-9 -/

/-- `exchange<T: drop>(target: &T, incoming: &T) -> unit`, whose `T` takes the
exchange place through `swap` in its body. -/
def exchangePlaces : FnPlaces := [(.param 0, .exchangeOperand), (.unit, .result)]

-- type9-pos-generic-map-swap (accept): `ConcurrentHashMap<u8>` is `any but
-- const item`, which admits an operand of an exchange.
#guard (judgeType9 (Inventory.of [])
    (([⟨.reference (cmap u8), .valueParam, .type⟩, ⟨.reference (cmap u8), .valueParam, .type⟩,
        ⟨.value .unit, .result, .type⟩] : List PlaceQuestion) ++
      instQuestions exchangePlaces [cmap u8] [] .targ)).accepts
-- type9-neg-generic-runtime-content-swap (reject TYPE-9): `exchange::<Slots<u64>>`.
#guard match judgeType9 (Inventory.of []) (instQuestions exchangePlaces [Ty.prelude "Slots" [u64]] [] .targ) with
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
    eqValue v (.agg false 0 (Parts.ofList [some (Owned.int 8 false 11),
      some (.agg false 0 (Parts.ofList [some (pairValue 13 17), some (pairValue 19 23)]))]))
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

namespace WalkProbe

-- Exhaustion is inconclusive. Only a completed collection supplies a size.
def collect (step : Ty → List Ty) : Nat → List Ty → List Ty → Option (List Ty)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | k + 1, t :: todo, seen =>
    if seen.contains t then collect step k todo seen
    else collect step k (step t ++ todo) (t :: seen)

def layoutSet (inv : Inventory) (root : Ty) (sample : Nat) : Option (List Ty) :=
  collect (layoutStepTys inv) sample [root] []

#guard (layoutSet cycleInventory (prog "Root") 64).isNone
#guard match layoutSet cycleInventory (prog "Root") 65 with
  | none => false
  | some ts => ts.length == 64 &&
      (layoutCycles cycleInventory (prog "Root") ts.length [] (prog "Root")).head?.map List.length == some 64

#guard
  let t := prog "D1" [u8]
  let inv := Inventory.of chainDecls
  match layoutSet inv t 1024 with
  | none => false
  | some ts => ts.length == 1024 && layoutPair inv ts.length t == some (1, 1)

-- FN-6 permits a closed argument on the self edge. TYPE-2 applies at
-- the reached instance, even when the generic root is never reached again.
def reset (t : Ty) := prog "Reset" [t]
def resetInv (indirect : Bool) : Inventory :=
  let f := if indirect then box (reset u8) else reset u8
  Inventory.of [("Reset", { tparams := [.none], fields := [fld "next" f] })]

def reachedCycle (inv : Inventory) (t : Ty) : Option Bool := do
  let ts ← layoutSet inv t 4
  return ts.any fun u => !(layoutCycles inv u ts.length [] u).isEmpty

#guard reachedCycle (resetInv false) (reset (.param 0)) == some true
#guard reachedCycle (resetInv true) (reset (.param 0)) == some false
#guard (decideLayoutCycle (resetInv false) (reset (.param 0))).isNone
#guard (decideLayoutCycle (resetInv false) (reset u8)).isSome

def byInstances (n : Nat) : Option Bool := do
  let a := Ty.prelude "Array" [box u8] [.op "-" (.param 0) (.lit 1)]
  let inv := Inventory.of [("Buffer", { cparams := 1, fields := [fld "items" a] })]
  let ts ← collect (holdingStepTys inv) 4 [prog "Buffer" [] [.lit n]] []
  return ts.any (releaseAction inv [])

#guard capOf [.lit 1] == capOf [.lit 2]
#guard byInstances 1 == some false && byInstances 2 == some true
-- A condition on the substituted expression distinguishes the same inputs.
#guard [1, 2].map (fun n => ((CArg.op "-" (.param 0) (.lit 1)).subst [.lit n]).isZero) == [true, false]

-- No nominal steps and no parameters do not imply the existence of a pair.
#guard
  let t := Ty.run false u8
  let inv := Inventory.of []
  t.paramsIn.isEmpty && (layoutFieldSteps inv t).isEmpty && (layoutOf inv t).isNone

-- The second declaration's modifier is invisible at this identity.
#guard
  let inv := Inventory.of [("D", {}), ("D", { modifier := .nodrop })]
  let t := prog "D"
  (ownedStepTys inv t).isEmpty && copyLocal inv [] t && dropLocal inv [] t

-- A missing table entry defaults to no failed equality test. The array has
-- a float element, which fails the independent property at the first step.
example : ¬ BoundGrantsCapability := by
  intro grants
  let t := Ty.prelude "Array" [.float 32] [.lit 1]
  have hh := (grants ⟨[]⟩ [] t).2.2 rfl
  have bad := hh (.float 32) (.step _ _ _ (List.Mem.head _) (.refl _))
  change false = true at bad
  contradiction

-- Check the OP-13 construction at boundaries, including a repeated one.
def extent : List Nat → Nat → Option (Nat × Nat)
  | [], _ => none
  | n :: _, 0 => some (0, n)
  | n :: ns, i + 1 => (extent ns i).map fun (a, b) => (n + a, n + b)

theorem bounded (ns : List Nat) (i a b : Nat) (h : extent ns i = some (a,b)) :
    a ≤ b ∧ b ≤ ns.sum := by
  induction ns generalizing i a b with
  | nil => simp [extent] at h
  | cons n ns ih =>
    cases i with
    | zero => simp [extent] at h; obtain ⟨rfl, rfl⟩ := h; simp
    | succ i =>
      cases he : extent ns i with
      | none => simp [extent, he] at h
      | some p =>
        obtain ⟨x, y⟩ := p
        have hx := ih i x y he
        simp [extent, he] at h
        rw [List.sum_cons]
        omega

#guard
  let ns := (segmentsOf [2, 0, 3] .unit).map List.length
  let other := (segmentsOf [1, 1, 3] .unit).map List.length
  ns.length == 3 && ns.sum == 5 &&
    (List.range 4).map (extent ns) == [some (0, 2), some (2, 2), some (2, 5), none] &&
    ns.length == other.length && ns.sum == other.sum && extent ns 1 != extent other 1

-- A declaration with a single const parameter. The field of Inner has
-- a free const index. WellFormed only checks type indices in fields.
def unboundInv : Inventory :=
  Inventory.of
    [("Outer", { cparams := 1, fields := [fld "inner" (prog "Inner")] }),
     ("Inner", { fields := [fld "xs" (Ty.prelude "Slots" [Ty.prelude "Array" [u8] [.param 0]])] })]

#guard
  let top := prog "Outer" [] [.lit 1]
  let inner := prog "Inner"
  let xs := fun k => Ty.prelude "Slots" [Ty.prelude "Array" [u8] [k]]
  placeStepTys unboundInv top == [(inner, .field)] &&
    placeStepTys unboundInv inner == [(xs (.param 0), .field)] &&
    (placeSumAt unboundInv top .binding).refused == some (xs (.lit 1), .field)

-- At the segment interface the extent is computed from the lengths.
-- The descriptor counts element slots. The source measure counts segments.
def readExtent (lengths : Owned → Option (List Nat)) (v : Owned) (i : Nat) : Option (Nat × Nat) := do
  let ns ← lengths v
  let total ← storedLen v
  if ns.sum = total then extent ns i else none

theorem extentClause (lengths : Owned → Option (List Nat)) (v : Owned) (i a b : Nat)
    (h : readExtent lengths v i = some (a,b)) :
    ∃ n, storedLen v = some n ∧ a ≤ b ∧ b ≤ n := by
  cases hn : lengths v with
  | none => simp [readExtent, hn] at h
  | some ns =>
    cases ht : storedLen v with
    | none => simp [readExtent, hn, ht] at h
    | some n =>
      by_cases he : ns.sum = n
      · refine ⟨n, rfl, ?_⟩
        rw [← he]
        exact bounded ns i a b (by simpa [readExtent, hn, ht, he] using h)
      · simp [readExtent, hn, ht, he] at h

-- A declaration-level question. Does a demanded part of the *open*
-- declaration reach the same nominal name? The witnesses below also
-- check the answer on the actual instances, a separate question.
def returnsName (inv : Inventory) (name : String) : Bool :=
  let id := DeclId.program bundleModule name
  let f := { layoutFollow with hitAt := fun _ t => match t with
    | .named d _ _ => d == id
    | _ => false }
  match inv.find? id with
  | none => false
  | some decl =>
    let table := summaries f inv
    (layoutStepTys inv (ownInstance id decl)).any fun t => (sumTy f inv table t).hit

#guard returnsName cycleInventory "Root"
#guard !(returnsName (Inventory.of chainDecls) "D1")
#guard returnsName (resetInv false) "Reset"
#guard !(returnsName (resetInv true) "Reset")
#guard
  let inv := Inventory.of [("Pass", { tparams := [.none], fields := [fld "x" (.param 0)] })]
  let t := prog "Pass" [prog "Pass" [u8]]
  !returnsName inv "Pass" && reachedCycle inv t == some false

end WalkProbe
end TypeTesting
