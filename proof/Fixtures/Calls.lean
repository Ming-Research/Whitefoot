import Whitefoot.Realize
import Fixtures.Examples
import Fixtures.Relations

/-!
# Probes of chapter 9's judgments and of the host call layer

Each `#guard` transcribes a conformance case, named by its id, or a history
of `research/investigations/spec-redesign/SKELETON.md`, or, where no case
states it, the rule sentence it checks, and fails the build when the model
gives another answer. The judgments run over a small fixture
type system, and EFF-5 over part L4's judgment of two places (`judge`), the
fixture resolving each path's names into L4's places over fixture cells of
the type property table and giving the facts the state proves at the call.
The machine probes run
scripts of probe rows (`Examples.lean`), and the history probes read the
histories those runs make.
-/

namespace Probe.Calls

open Kernel

/-! ## Returns of held values -/

/-- A return of one held value, as part L2's rows return it: of the value
it is, or, for a reference, which no return carries [REF-3], not defined
(`whyReturnRef`). -/
def retOne {P : Type} (h : Held) : Row P :=
  match h with
  | .owned v => .finish (.ret [v])
  | _ => .outside whyReturnRef

/-- A return of held values: of the values they are, or, where one is a
reference, not defined (`whyReturnRef`). -/
def retAll {P : Type} (rs : List Held) : Row P :=
  match ownedValues rs with
  | some vs => .finish (.ret vs)
  | none => .outside whyReturnRef

theorem notL6_returnRef : ¬ L6Stuck whyReturnRef := by
  unfold L6Stuck; decide

theorem ownedValues_map (vs : List Owned) : ownedValues (vs.map Held.owned) = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    show (ownedValues (vs.map Held.owned)).map (v :: ·) = some (v :: vs)
    rw [ih]
    rfl

theorem retAll_owned {P : Type} (vs : List Owned) : retAll (P := P) (vs.map Held.owned) = .finish (.ret vs) := by
  unfold retAll
  rw [ownedValues_map]

theorem returnsHeld_one {P : Type} (h : Held) : ReturnsHeld [h] (retOne (P := P) h) := by
  cases h with
  | owned v => exact (rfl : (Row.finish (.ret [v]) : Row P) = .finish (.ret [v]))
  | ref p =>
    exact (⟨whyReturnRef, rfl, notL6_returnRef⟩ :
      ∃ why, (Row.outside whyReturnRef : Row P) = .outside why ∧ ¬ L6Stuck why)
  | range b es =>
    exact (⟨whyReturnRef, rfl, notL6_returnRef⟩ :
      ∃ why, (Row.outside whyReturnRef : Row P) = .outside why ∧ ¬ L6Stuck why)

/-- Every way a return of one held value goes meets `ctl` and `out` where
the return of each value does and the reason a reference is not returned
does. -/
theorem rowEnds_retOne {P : Type} {ctl : Control P → Prop} {out : String → Prop} (h : Held)
    (hc : ∀ v, ctl (.ret [v])) (ho : out whyReturnRef) : RowEnds ctl out (retOne h) := by
  cases h with
  | owned v => exact RowEnds.finish (Control.ret [v]) (hc v)
  | ref p => exact RowEnds.outside whyReturnRef ho
  | range b es => exact RowEnds.outside whyReturnRef ho

/-- A return of one held value makes no shared effect. -/
theorem rowSharesNone_retOne {P : Type} (h : Held) : RowSharesNone (retOne (P := P) h) := by
  cases h with
  | owned v => exact RowSharesNone.finish (Control.ret [v]) trivial
  | ref p => exact RowSharesNone.outside whyReturnRef
  | range b es => exact RowSharesNone.outside whyReturnRef

theorem single_of_length : ∀ rs : List Held, rs.length = 1 → ∃ x, rs = [x]
  | [x], _ => ⟨x, rfl⟩
  | [], h => absurd h (by decide)
  | _ :: _ :: _, h => absurd (Nat.succ.inj h) (Nat.succ_ne_zero _)

theorem returnsHeld_retAll {P : Type} (rs : List Held) : ReturnsHeld rs (retAll (P := P) rs) := by
  unfold ReturnsHeld
  split
  · next vs heq => unfold retAll; rw [heq]
  · next heq => exact ⟨whyReturnRef, by unfold retAll; rw [heq], notL6_returnRef⟩

/-- The fixture's types. `record` is a record that supplies every step but
an unknown descendant, each of which selects another such record, the type of
the probes' reference parameters, whose rows name steps of every kind. The
last six carry invariants (`FTy.invariants`). -/
inductive FTy where
  | u8
  | u64
  | color
  | errA
  | errB
  | result (ok err : FTy)
  | record
  | run
  | mark
  | marks
  | holder
  | headed
  | cursor
  | capped
  deriving DecidableEq, Repr

/-- The invariants the fixture's types carry: `mark` declares
`m.value == 0` of its value `m`; `marks`, a run of `mark`, carries it of each
element, and `holder` of its field `first`; `headed` declares `m.items[0].value == 0`; `cursor` declares
`m.items[m.at].value == 0`; and `capped` declares `m.items[limit].value == 0`,
`limit` a constant. -/
def FTy.invariants : FTy → List (Lifted FTy)
  | .mark => [⟨[], .mark, 0, declared (.name "m")⟩]
  | .marks => [⟨[(0, .index .mark)], .mark, 0, declared (.name "m")⟩]
  | .holder => [⟨[(0, .field "first" .mark)], .mark, 0, declared (.name "m")⟩]
  | .headed => [⟨[], .headed, 0, declared (.index (.field (.name "m") "items") (.lit 64 false 0))⟩]
  | .cursor => [⟨[], .cursor, 0, declared (.index (.field (.name "m") "items") (.field (.name "m") "at"))⟩]
  | .capped => [⟨[], .capped, 0, declared (.index (.field (.name "m") "items") (.name "limit"))⟩]
  | _ => []
where
  /-- The invariant `value == 0` of a part of `m`. -/
  declared (part : Term) : TypeInvariant :=
    .rel "zero" "m" (.cmp .eq (.field part "value") (.lit 64 false 0))

instance : TypeSys FTy where
  rangeReferent t := t matches .run
  intRange t :=
    match t with
    | .u8 => some (0, 255)
    | .u64 => some (0, 18446744073709551615)
    | _ => none
  variants t :=
    match t with
    | .color => some ["Red", "Green", "Blue"]
    | .result _ _ => some ["Ok", "Err"]
    | _ => none
  resultParts t :=
    match t with
    | .result o e => some (o, e)
    | _ => none
  step t s :=
    match t, s with
    | _, .below _ _ => none
    | .record, _ => some .record
    | _, _ => none
  invariantReads t param requirement := t.invariants.flatMap (Lifted.reads ["limit"] param requirement)

/-- A fixture contract clause: the places it reads through reference
parameters. -/
structure Clause where
  reads : List FootRead

instance : ContractReads Clause := ⟨Clause.reads⟩

/-- The fixture's cells of the type property table that OWN-7's judgment
reads: no type is a window or names an object, and every storage's
subscript is injective. -/
def callCells : TypeCells FTy where
  copy _ := true
  dropStatus _ := .allowed
  fields _ := []
  variants _ := []
  elem _ := none
  window _ := false
  subscript _ := ⟨true, false, fun _ _ i => i⟩
  rangeKind _ := none
  pageSize _ := 1
  segmentExtent _ _ _ := none
  segmented _ := false
  handle _ := false
  primitive _ := false
  scalar _ v := v.isInt 64 false
  releaseAction _ := false
  word := .u64
  size _ := none
  noValue _ := false

/-- The names the probes' paths use for fields, variants, measures and
position values, each resolved to its place in this list: distinct names
resolve to distinct fields and distinct captured symbols. -/
def pathNames : List String :=
  ["value", "count", "items", "left", "right", "first", "x", "y", "Some", "None", "length", "a", "b",
    "c", "i", "j", "k", "marker", "len", "lo", "hi", "at", "c^.at", "x.at", "y.at", "0u64",
    "(k + 1u64)", "limit", "(i + 1u64)", "(j + 1u64)"]

/-- A name's place in `pathNames`. -/
def nameIx (n : String) : Nat := (pathNames.findIdx? (· == n)).getD pathNames.length

/-- The captured value a position name stands for: the source occurrence
numbered by its place in `pathNames` [REF-1]. -/
def symIx (n : String) : Sym := .at (nameIx n)

/-- A step as place resolution gives it [REF-1] over the fixture's types:
names read by their place in `pathNames`, and every position stepping from a
`u64` storage. The unknown descendant of a summary is no step of a resolved
place; `locOf` never asks for one. -/
def stepOf : RStep → StepR FTy
  | .field f => .field (nameIx f)
  | .payload v f => .payload (nameIx v) (nameIx f)
  | .measure m => .measure (nameIx m)
  | .part p => .part .u64 p
  | .page k => .page .u64 (symIx k)
  | .index i => .index .u64 (symIx i)
  | .range lo hi => .range .u64 (symIx lo) (symIx hi)
  | .below _ _ => .deref

/-- A path as place resolution gives it [REF-1]: a path whose steps hold no
unknown descendant is the exact path, and one that holds one is the summary
with the steps before it as its known prefix and those after it as its
suffix. -/
def locOf (p : CodePath) : Loc FTy :=
  match p.steps.span (!·.isBelow) with
  | (anchor, .below h x :: suffix) => .cover ⟨p.root, anchor.map stepOf⟩ (h, x) (suffix.map stepOf) false
  | (steps, _) => .path ⟨p.root, steps.map stepOf⟩

/-- What OWN-7's judgment reads at a call whose state proves the pairs of
position values `facts` distinct, in a function whose atomic statements bind
`opened`, each with its state's type: part L4's `judge` over the fixture's cells. -/
def overlapAt (facts : List (String × String)) (opened : List (String × FTy) := []) : OverlapAt FTy where
  tc := callCells
  pr q :=
    match q with
    | .ne a b => facts.any fun (x, y) => symIx x == a && symIx y == b
    | _ => false
  resolve p := some (locOf p)
  opened := opened

/-- A row entry. -/
def ent (cat : Cat) (root : String) (steps : List RStep) : Entry := { cat, root, steps }

/-- A reference parameter and a value parameter. -/
def refP (n : String) (t : FTy := .record) : BoundaryParam FTy := { name := n, mode := .ref, type := t }
def valP (n : String) (t : FTy := .u64) : BoundaryParam FTy := { name := n, mode := .owned, type := t }

/-- A boundary. -/
def bnd (params : List (BoundaryParam FTy)) (row : EffRow) (waits : Bool := false)
    (reqs : List Clause := []) (results : List FTy := []) : Boundary FTy Clause :=
  ⟨params, results, row, waits, reqs, [], false, false⟩

/-- A place of the caller's own storage. -/
def loc (n : String) (steps : List RStep := []) : CodePath := { root := .binding n, steps }

/-- A body of one node that contributes `accs`. -/
def oneNode (accs : List PathAccess) : BodyView FTy :=
  { nodes := [.other], statements := [0], entry := 0, normalExit := 2, returnSink := 1, vertices := 3,
    succ := fun _ => [], contributes := fun i => if i == 0 then accs else [] }

-- EFF-1: eff1-neg-read-subsumed-by-write, a read entry covered by a write of
-- its own path.
#guard eff1Check [refP "p"] [ent .reads "p" [], ent .writes "p" []] == some ⟨0, .covered 1⟩
-- EFF-1: eff1-neg-read-below-read-path.
#guard eff1Check [refP "stats"] [ent .reads "stats" [], ent .reads "stats" [.field "count"]] ==
  some ⟨1, .covered 0⟩
-- EFF-1: eff1-neg-write-below-written-path.
#guard eff1Check [refP "pair"] [ent .writes "pair" [], ent .writes "pair" [.field "first"]] ==
  some ⟨1, .covered 0⟩
-- EFF-1, the rejection line's first two conditions, which no conformance case
-- states: a root that is no reference parameter, and a repeated path.
#guard eff1Check [refP "p"] [ent .reads "q" []] == some ⟨0, .rootNotReference⟩
#guard eff1Check [refP "p"] [ent .reads "p" [.field "x"], ent .reads "p" [.field "x"]] == some ⟨1, .repeated⟩
-- EFF-1, the covering sentence, no conformance case: a read of one field
-- beside a write of another is well formed.
#guard eff1Check [refP "p"] [ent .reads "p" [.field "x"], ent .writes "p" [.field "y"]] == none
-- EFF-1: eff1-neg-wrong-order-row, `writes(y), reads(x)` against the canonical
-- order: the read entry stands after a write entry.
#guard eff1Check [refP "y", refP "x"] [ent .writes "y" [], ent .reads "x" []] == some ⟨1, .notCanonical⟩
-- EFF-1, the order of its conditions, no conformance case: an entry's place in
-- the order is judged before its root and before a repeated path, and every
-- entry's root before any entry's cover.
#guard eff1Check [refP "y"] [ent .writes "y" [], ent .reads "q" []] == some ⟨1, .notCanonical⟩
#guard eff1Check [refP "y"] [ent .reads "y" [], ent .writes "y" [], ent .reads "y" []] == some ⟨2, .notCanonical⟩
#guard eff1Check [refP "p"] [ent .reads "p" [], ent .writes "p" [], ent .writes "q" []] == some ⟨2, .rootNotReference⟩
-- EFF-1, the canonical order, no conformance case: the same entries as
-- `reads(x), writes(y)` are well formed, and reads follow argument order.
#guard eff1Check [refP "y", refP "x"] [ent .reads "x" [], ent .writes "y" []] == none
#guard eff1Check [refP "y", refP "x"] [ent .reads "x" [], ent .reads "y" []] == some ⟨1, .notCanonical⟩
#guard eff1Check [refP "y", refP "x"] [ent .reads "y" [], ent .reads "x" []] == none

/-! ## EFF-1 over part L3's types -/

/-- What the probes below read of part L3's types: each step by `l3Step`
over the prelude's and the host modules' declarations; the decoded range of
`u8`. They read no enum or success-or-failure type of these types. -/
instance l3Types : TypeSys Kernel.Ty where
  rangeReferent t := t matches .run ..
  intRange t := if t == Ty.u8 then some (0, 255) else if t == Ty.u64 then some (0, 18446744073709551615) else none
  variants _ := none
  resultParts _ := none
  step := l3Step (Inventory.of [])
  invariantReads _ _ _ := []

/-- A parameter of part L3's type `t`, a reference unless `mode` says
otherwise. -/
def l3Param (n : String) (t : Kernel.Ty) (mode : PassMode := .ref) : BoundaryParam Kernel.Ty :=
  { name := n, mode, type := t }

/-- `Array<u8, 4>` and `Slots<u8, 4>`. -/
def arrayU8x4 : Kernel.Ty := .named (.prelude "Array") [Ty.u8] [.lit 4] []
def slotsU8x4 : Kernel.Ty := .named (.prelude "Slots") [Ty.u8] [.lit 4] []

-- EFF-1: eff1-neg-absent-array-capacity, `reads(values.cap)` over
-- `Array<u8, 4>`, whose Measures cell names `len` and no capacity [MSR-1];
-- `reads(values.len)` is a path.
#guard eff1Check [l3Param "values" arrayU8x4] [ent .reads "values" [.measure "cap"]] ==
  some ⟨0, .stepNotSupplied 0⟩
#guard eff1Check [l3Param "values" arrayU8x4] [ent .reads "values" [.measure "len"]] == none
-- EFF-1: eff1-neg-absent-slots-head, `reads(values.head)` over
-- `Slots<u8, 4>`, which has `len` and `cap` and no head; `reads(values.cap)`
-- is a path.
#guard eff1Check [l3Param "values" slotsU8x4] [ent .reads "values" [.measure "head"]] ==
  some ⟨0, .stepNotSupplied 0⟩
#guard eff1Check [l3Param "values" slotsU8x4] [ent .reads "values" [.measure "cap"]] == none
-- EFF-1: eff1-neg-source-generic-is-not-a-window-parameter,
-- `writes(window.next)` over a source generic `W`, which supplies no window
-- part.
#guard eff1Check [l3Param "window" (.param 0)] [ent .writes "window" [.part .next]] ==
  some ⟨0, .stepNotSupplied 0⟩
-- EFF-1, the sentence on a range-reference parameter, no
-- conformance case: its run supplies its length measure and a subscript, and
-- no capacity.
#guard eff1Check [l3Param "r" (.run false Ty.u8) .rangeRef] [ent .reads "r" [.measure "cap"]] ==
  some ⟨0, .stepNotSupplied 0⟩
#guard eff1Check [l3Param "r" (.run false Ty.u8) .rangeRef] [ent .reads "r" [.measure "len"]] == none
#guard eff1Check [l3Param "r" (.run false Ty.u8) .rangeRef, l3Param "i" Ty.u64 .owned]
  [ent .reads "r" [.index "i"]] == none

/-! ### The names of positions

Each index, range endpoint and page number is the name of a value parameter of
type `u64` [EFF-1]. -/

/-- EFF-1 of the row `reads(values<steps>)` over `Array<u8, 4>`, or over `t`
with its length read first, with the parameters `i` of type `u64` and `k`. -/
def namedBy (k : BoundaryParam Kernel.Ty) (steps : List RStep) (t : Option Kernel.Ty := none) : Option Eff1Fail :=
  eff1Check [l3Param "values" (t.getD arrayU8x4), l3Param "i" Ty.u64 .owned, k]
    ((if t.isSome then [ent .reads "values" [.measure "len"]] else []) ++ [ent .reads "values" steps])

-- EFF-1: eff1-neg-index-name-i64, -u8 and -by-reference,
-- eff1-neg-range-start-name-i64 and -end-name-i64, and the control
-- eff1-pos-index-and-range-names-u64.
#guard [l3Param "k" (.int 64 true) .owned, l3Param "k" Ty.u8 .owned, l3Param "k" Ty.u64].all fun k =>
  namedBy k [.index "k"] == some ⟨0, .positionNotU64 "k"⟩ &&
    namedBy k [.range "k" "i"] == some ⟨0, .positionNotU64 "k"⟩ &&
    namedBy k [.range "i" "k"] == some ⟨0, .positionNotU64 "k"⟩
#guard [[RStep.index "k"], [.range "k" "i"], [.range "i" "k"]].all fun steps =>
  namedBy (l3Param "k" Ty.u64 .owned) steps == none
-- EFF-1: eff1-neg-page-name-i64, and a page named by a `u64`.
#guard namedBy (l3Param "k" (.int 64 true) .owned) [.page "k"] (some (.named (.prelude "Paged") [Ty.u8] [] [])) ==
  some ⟨1, .positionNotU64 "k"⟩
#guard namedBy (l3Param "k" Ty.u64 .owned) [.page "k"] (some (.named (.prelude "Paged") [Ty.u8] [] [])) == none
-- EFF-1: eff1-neg-index-name-of-a-constant, a name of no parameter. Of two
-- such names the first is reported.
#guard namedBy (l3Param "k" Ty.u64 .owned) [.index "four"] == some ⟨0, .positionNotU64 "four"⟩
#guard namedBy (l3Param "k" Ty.u64 .owned) [.range "one" "two"] == some ⟨0, .positionNotU64 "one"⟩
-- The steps are judged before the names, and the names before the order.
#guard namedBy (l3Param "k" Ty.u8 .owned) [.index "k", .measure "cap"] == some ⟨0, .stepNotSupplied 1⟩
#guard eff1Check [l3Param "values" arrayU8x4, l3Param "k" Ty.u8 .owned]
  [ent .reads "values" [.index "k"], ent .reads "values" []] == some ⟨0, .positionNotU64 "k"⟩
#guard eff1Check [l3Param "values" arrayU8x4, l3Param "v" arrayU8x4, l3Param "k" Ty.u8 .owned]
  [ent .reads "v" [], ent .reads "values" [.index "k"]] == some ⟨1, .positionNotU64 "k"⟩
-- EFF-1: eff1-neg-index-of-a-scalar, eff1-neg-range-of-a-ring and
-- eff1-neg-offset-index-of-a-map: a `u64` name at a step the type does not supply.
#guard eff1Check [l3Param "n" Ty.u64, l3Param "k" Ty.u64 .owned] [ent .reads "n" [.index "k"]] ==
  some ⟨0, .stepNotSupplied 0⟩
#guard eff1Check [l3Param "n" (.named (.prelude "Ring") [Ty.u8] [.lit 4] []), l3Param "k" Ty.u64 .owned]
  [ent .reads "n" [.range "k" "k"]] == some ⟨0, .stepNotSupplied 0⟩
#guard eff1Check [l3Param "m" (.named (.prelude "ConcurrentHashMap") [Ty.u64] [] []), l3Param "k" Ty.u64 .owned]
    [ent .reads "m" [.index "k"]] == some ⟨0, .stepNotSupplied 0⟩
-- EFF-1: eff1-pos-entries-indexed-payload-row-one-object. A `u64` selects one of
-- the entries a key set names, a place of type `Option<V>` [TYPE-12].
#guard eff1Check [l3Param "s" (.named (.prelude "Entries") [Ty.u8] [] []), l3Param "k" Ty.u64 .owned]
    [ent .reads "s" [.measure "len"], ent .reads "s" [.index "k"], ent .writes "s" [.index "k", .payload "Some" "value"]] == none
-- EFF-1: eff2-pos-segment-element-read-exact-row. A `u64` selects a segment, a
-- run, and a second one an element of it.
#guard eff1Check [l3Param "s" (.named (.prelude "Segments") [Ty.u8] [] []), l3Param "k" Ty.u64 .owned]
    [ent .reads "s" [.measure "len"], ent .reads "s" [.index "k", .measure "len"], ent .reads "s" [.index "k", .index "k"]] == none
#guard eff1Check [l3Param "s" (.named (.prelude "Segments") [Ty.u8] [] []), l3Param "k" Ty.u64 .owned]
    [ent .reads "s" [.index "k", .index "k", .index "k"]] == some ⟨0, .stepNotSupplied 2⟩

-- EFF-1: eff1-neg-second-index-name-u32 and eff1-neg-index-name-of-type-parameter.
#guard eff1Check [l3Param "rows" (.named (.prelude "Array") [arrayU8x4] [.lit 4] []), l3Param "i" Ty.u64 .owned,
    l3Param "j" (.int 32 false) .owned] [ent .reads "rows" [.index "i", .index "j"]] == some ⟨0, .positionNotU64 "j"⟩
#guard namedBy (l3Param "k" (.param 0) .owned) [.index "k"] == some ⟨0, .positionNotU64 "k"⟩
-- EFF-1: eff1-neg-index-of-a-box and eff1-neg-index-of-a-type-parameter, whose
-- Subscript cells are `none` [TYPE-12].
#guard [Kernel.Ty.named (.prelude "Box") [arrayU8x4] [] [], .param 0].all fun t =>
  eff1Check [l3Param "n" t, l3Param "k" Ty.u64 .owned] [ent .reads "n" [.index "k"]] == some ⟨0, .stepNotSupplied 0⟩
-- EFF-1: eff1-neg-index-name-before-covered-entry. An entry's own conditions
-- are judged before any entry is covered.
#guard eff1Check [l3Param "v" arrayU8x4, l3Param "w" arrayU8x4, l3Param "i" Ty.u64 .owned, l3Param "k" Ty.u8 .owned]
  [ent .reads "v" [], ent .reads "v" [.index "i"], ent .reads "w" [.index "k"]] == some ⟨2, .positionNotU64 "k"⟩

/-! ### Entries no function performs

A part of a window and a page lie by the window's length, so a row names both,
and a write entry names no measure but a window's length [EFF-1]. No
conformance case states these; the specification's rows are those of
`compiler/src/driver/rule_tests/row_lengths.rs`. -/

/-- `Segments<u8>` and `Paged<u8>`, and a window of windows. -/
def segmentsU8 : Kernel.Ty := .named (.prelude "Segments") [Ty.u8] [] []
def pagedU8 : Kernel.Ty := .named (.prelude "Paged") [Ty.u8] [] []
def ringU8x4 : Kernel.Ty := .named (.prelude "Ring") [Ty.u8] [.lit 4] []
def slotsOfSlots : Kernel.Ty := .named (.prelude "Slots") [slotsU8x4] [.lit 4] []

/-- An entry that writes the page count `pages.len` of the place `steps`. -/
def pageCountOf (cat : Cat) (root : String) (steps : List RStep := []) : Entry :=
  { cat, root, steps := steps ++ [.measure "len"], pageCount := true }

/-- EFF-1 of a row over the reference parameter `w` of type `t` and the value
parameter `i`. -/
def rowOver (t : Kernel.Ty) (row : EffRow) : Option Eff1Fail :=
  eff1Check [l3Param "w" t, l3Param "i" Ty.u64 .owned] row

def windowParts : List RStep := [.part .filled, .part .last, .part .next, .part .free]

-- Condition 9: each part, and a page, without the length, read or written.
#guard windowParts.all fun s => rowOver slotsU8x4 [ent .reads "w" [s]] == some ⟨0, .lengthMissing 0⟩ &&
  rowOver slotsU8x4 [ent .writes "w" [s]] == some ⟨0, .lengthMissing 0⟩
#guard [Cat.reads, .writes].all fun c => rowOver pagedU8 [ent c "w" [.page "i"]] == some ⟨0, .lengthMissing 0⟩
-- Beside the length read, beside the length written, and beside an entry whose
-- path is the window's.
#guard windowParts.all fun s => rowOver slotsU8x4 [ent .reads "w" [.measure "len"], ent .writes "w" [s]] == none
#guard rowOver pagedU8 [ent .reads "w" [.measure "len"], ent .writes "w" [.page "i"]] == none
#guard rowOver slotsU8x4 [ent .writes "w" [.part .filled], ent .writes "w" [.measure "len"]] == none
#guard rowOver slotsU8x4 [ent .reads "w" [], ent .writes "w" [.part .last]] == none
-- The capacity is no length, and the length of another parameter is another
-- window's.
#guard rowOver slotsU8x4 [ent .reads "w" [.measure "cap"], ent .writes "w" [.part .next]] ==
  some ⟨1, .lengthMissing 0⟩
#guard eff1Check [l3Param "w" slotsU8x4, l3Param "v" slotsU8x4]
  [ent .reads "v" [.measure "len"], ent .writes "w" [.part .last]] == some ⟨1, .lengthMissing 0⟩
-- A part inside a part lies by two lengths, and the row names both, or the
-- place that holds the inner window and the outer length.
#guard rowOver slotsOfSlots [ent .writes "w" [.part .last, .part .last], ent .writes "w" [.part .last, .measure "len"]] ==
  some ⟨0, .lengthMissing 0⟩
#guard rowOver slotsOfSlots [ent .writes "w" [.part .last, .part .last], ent .writes "w" [.measure "len"]] ==
  some ⟨0, .lengthMissing 1⟩
#guard rowOver slotsOfSlots [ent .writes "w" [.part .last, .part .last], ent .writes "w" [.part .last, .measure "len"],
  ent .writes "w" [.measure "len"]] == none
-- An element is found by its position, and a run of them by its ends.
#guard rowOver slotsU8x4 [ent .writes "w" [.index "i"]] == none && rowOver slotsU8x4 [ent .reads "w" [.range "i" "i"]] == none

-- Condition 6: a window's length is written, and no other measure.
#guard [slotsU8x4, ringU8x4, pagedU8].all fun t => rowOver t [ent .writes "w" [.measure "len"]] == none
#guard rowOver slotsU8x4 [ent .writes "w" [.measure "cap"]] == some ⟨0, .measureNotWritable⟩
#guard rowOver ringU8x4 [ent .writes "w" [.measure "head"], ent .writes "w" [.measure "len"]] ==
  some ⟨0, .measureNotWritable⟩
#guard [arrayU8x4, segmentsU8].all fun t => rowOver t [ent .writes "w" [.measure "len"]] == some ⟨0, .measureNotWritable⟩
#guard eff1Check [l3Param "r" (.run false Ty.u8) .rangeRef] [ent .writes "r" [.measure "len"]] ==
  some ⟨0, .measureNotWritable⟩
-- The length of a page changes only with its window's.
#guard rowOver pagedU8 [ent .writes "w" [.measure "len"], ent .writes "w" [.page "i", .measure "len"]] ==
  some ⟨1, .measureNotWritable⟩
-- Each of them is read.
#guard rowOver segmentsU8 [ent .reads "w" [.measure "len"]] == none && rowOver slotsU8x4 [ent .reads "w" [.measure "cap"]] == none

-- The page count names the length that bounds a page [OP-15]. It is supplied
-- where pages are, and no entry writes it.
#guard rowOver pagedU8 [pageCountOf .reads "w", ent .writes "w" [.page "i"]] == none
#guard rowOver slotsU8x4 [pageCountOf .reads "w"] == some ⟨0, .stepNotSupplied 0⟩
#guard rowOver pagedU8 [ent .reads "w" [.measure "pages.len"]] == some ⟨0, .stepNotSupplied 0⟩
#guard rowOver pagedU8 [pageCountOf .writes "w"] == some ⟨0, .measureNotWritable⟩
#guard (pageCountOf .reads "w").text == "w.pages.len" && (pageCountOf .reads "w" [.field "kept"]).text == "w.kept.pages.len"
-- It and the length are one path in two spellings, so one repeats the other
-- and a written length covers it.
#guard rowOver pagedU8 [ent .reads "w" [.measure "len"], pageCountOf .reads "w"] == some ⟨1, .repeated⟩
#guard rowOver pagedU8 [pageCountOf .reads "w", ent .writes "w" [.measure "len"]] == some ⟨0, .covered 1⟩

-- The conditions' order: the canonical order before a measure that is not
-- writable, that before a repeated path, and a covered entry before a length
-- that is missing at an earlier one.
#guard rowOver slotsU8x4 [ent .writes "w" [.measure "len"], ent .writes "w" [.measure "cap"]] == some ⟨1, .notCanonical⟩
#guard rowOver arrayU8x4 [ent .writes "w" [.measure "len"], ent .writes "w" [.measure "len"]] ==
  some ⟨0, .measureNotWritable⟩
#guard rowOver slotsU8x4 [ent .reads "w" [.part .last], ent .writes "w" [.index "i"], ent .writes "w" [.index "i"]] ==
  some ⟨2, .repeated⟩
#guard rowOver slotsU8x4 [ent .reads "w" [.part .last], ent .reads "w" [.index "i"], ent .writes "w" [.index "i"]] ==
  some ⟨1, .covered 2⟩

-- EFF-2: eff2-pos-read-exhibited-by-write, one write exhibits writes(p.left)
-- and the covering reads(p).
#guard eff2Check [] (bnd [refP "p"] [ent .reads "p" [], ent .writes "p" [.field "left"]])
  (oneNode [⟨true, ⟨.refParam "p", [.field "left"]⟩⟩]) == none
-- EFF-2: eff2-neg-declared-unexhibited.
#guard eff2Check [] (bnd [refP "p"] [ent .writes "p" []]) (oneNode []) ==
  some (.unexhibited (ent .writes "p" []))
-- EFF-2: eff2-neg-undeclared-exhibited, an append writes target.next.
#guard eff2Check [] (bnd [refP "target"] []) (oneNode [⟨true, ⟨.refParam "target", [.part .next]⟩⟩]) ==
  some (.undeclared ⟨true, ⟨.refParam "target", [.part .next]⟩⟩)
-- EFF-2, the sentence on local storage, no conformance case: an access to the
-- activation's own storage contributes nothing.
#guard eff2Check [] (bnd [refP "p"] []) (oneNode [⟨true, loc "x"⟩]) == none
-- EFF-2, the sentence on dynamic elements, no conformance case: a dynamic
-- element maps to its nearest statically nameable path.
#guard project ["i"] ⟨false, ⟨.refParam "v", [.index "k"]⟩⟩ == some ⟨false, ⟨.refParam "v", []⟩⟩
#guard project ["i"] ⟨false, ⟨.refParam "v", [.index "i"]⟩⟩ == some ⟨false, ⟨.refParam "v", [.index "i"]⟩⟩

/-- `f(values, i, j)` reads element `i` and writes element `j`. -/
def twoIndices : Boundary FTy Clause :=
  bnd [refP "values", valP "i", valP "j"]
    [ent .reads "values" [.index "i"], ent .writes "values" [.index "j"]]

/-- A call of it on the caller's `v` with positions `a` and `b`. -/
def twoIndicesCall : CallSite :=
  { callee := "f", args := [.ref [loc "v"], .byValue false none [] "a", .byValue false none [] "b"] }

-- EFF-5: eff5-neg-one-argument-index-positions, compared and not proved apart.
#guard (eff5Check (overlapAt []) twoIndices twoIndicesCall).isSome
-- EFF-5: the positive side of eff5-neg-one-argument-index-positions, the same
-- call where the state proves the positions apart.
#guard (eff5Check (overlapAt [("a", "b")]) twoIndices twoIndicesCall).isNone

-- EFF-5, the sentence on variant payloads, no conformance case: a read of one
-- variant's payload field and a write of another's are not compared, so no
-- proof is needed.
#guard (eff5Check (overlapAt [])
  (bnd [refP "p"] [ent .reads "p" [.payload "Some" "value"], ent .writes "p" [.payload "None" "x"]])
  { callee := "g", args := [.ref [loc "o"]] }).isNone
-- EFF-5: eff5-pos-one-argument-covering-read, reads(s) and writes(s.count)
-- of one argument are not compared.
#guard (eff5Check (overlapAt []) (bnd [refP "s"] [ent .reads "s" [], ent .writes "s" [.field "count"]])
  { callee := "g", args := [.ref [loc "o"]] }).isNone
-- EFF-5: eff5-pos-index-beside-last-not-compared.
#guard (eff5Check (overlapAt [])
  (bnd [refP "w", valP "i"] [ent .reads "w" [.index "i"], ent .writes "w" [.part .last]])
  { callee := "g", args := [.ref [loc "o"], .byValue false none [] "a"] }).isNone

-- EFF-5 clause 2: eff5-neg-a-move-argument-writes-its-owner-beside-a-read, a
-- by-value move of a place that another argument reads.
#guard (eff5Check (overlapAt []) (bnd [refP "r", valP "x" .u8] [ent .reads "r" []])
  { callee := "g", args := [.ref [loc "v"], .byValue true (some (loc "v")) [] "v"] }).isSome
-- EFF-5 clause 2, its positive side with a copy, no conformance case: a read
-- beside a read is admitted.
#guard (eff5Check (overlapAt []) (bnd [refP "r", valP "x" .u8] [ent .reads "r" []])
  { callee := "g", args := [.ref [loc "v"], .byValue false (some (loc "v")) [] "v"] }).isNone

/-- `h(a, b)` writes `a.value` and requires a fact of `b.value`. -/
def contractAlias : Boundary FTy Clause :=
  bnd [refP "a", refP "b"] [ent .writes "a" [.field "value"]]
    (reqs := [⟨[⟨"b", [.plain (.field "value")]⟩]⟩])

-- EFF-5: eff5-neg-contract-field-alias, the contract read of `b.value` joins
-- the comparison against the write through `a`.
#guard (eff5Check (overlapAt []) contractAlias { callee := "h", args := [.ref [loc "x"], .ref [loc "x"]] }).isSome
-- EFF-5: eff5-pos-contract-field-separate.
#guard (eff5Check (overlapAt []) contractAlias { callee := "h", args := [.ref [loc "x"], .ref [loc "y"]] }).isNone
-- EFF-5: each key set a reference argument depends on is a read the argument
-- supplies: `h(a, b)` writes `b`, and argument 0 selects entries of `m` by a
-- key set.
private def writesSecond (set : CodePath) : Option Eff5Fail :=
  eff5Check (overlapAt []) (bnd [refP "a", refP "b"] [ent .reads "a" [], ent .writes "b" []])
    { callee := "h", args := [.ref [loc "m"], .ref [loc "st"]], selectors := [(0, set)] }
-- eff5-neg-key-set-written-through-another-argument
#guard (writesSecond (loc "st" [.field "ks"])).isSome
-- eff5-pos-key-set-beside-another-argument
#guard (writesSecond (loc "other")).isNone
-- eff5-neg-key-set-inside-a-written-entry: the argument's own write is
-- compared too, since an entry of `m` may hold the set.
private def writesOwn (set : CodePath) : Option Eff5Fail :=
  eff5Check (overlapAt []) (bnd [refP "a"] [ent .writes "a" []])
    { callee := "h", args := [.ref [loc "m"]], selectors := [(0, set)] }
#guard (writesOwn (loc "m" [.index "i", .field "ks"])).isSome
#guard (writesOwn (loc "ks")).isNone
-- A read through another argument leaves the set as it is.
#guard (eff5Check (overlapAt []) (bnd [refP "a", refP "b"] [ent .reads "a" [], ent .reads "b" []])
  { callee := "h", args := [.ref [loc "m"], .ref [loc "ks"]], selectors := [(0, loc "ks")] }).isNone
-- EFF-5: eff5-neg-contract-bound-index-alias, a clause-bound position widens
-- to its run.
#guard keepOrWiden [.plain (.field "items"),
    .position (.index "k") ⟨[.name "k"], true, false, false⟩] == [.field "items"]
-- EFF-5: eff5-pos-contract-requires-field-position-kept.
#guard keepOrWiden [.plain (.field "items"),
    .position (.index "i") ⟨[.name "c"], false, true, false⟩] == [.field "items", .index "c"]

/-! ### Two places of different roots, judged by the caller's row and contract

At a call, `callCheck` asks OWN-7 over the state with the enclosing
function's answer to whether two places of different roots are apart
(`OverlapAt.withRow`, `rowApart`), so these probes judge each call by
`callCheck` with the caller's boundary. -/

/-- A reference parameter of a holder of `marker` and `items`. -/
def holderRead (param : String) : FootRead :=
  ⟨param, [.plain (.field "items"), .plain (.measure "len")]⟩

/-- `helper(frame, other)` of eff5-pos-contract-measure-separate: it writes
`frame.marker` and `other.items`, requires `frame^.items.len >= 1` and
`other^.items.len >= 1`, and ensures `frame^.items.len >= 1`. -/
def measureHelper : Boundary FTy Clause :=
  { bnd [refP "frame", refP "other"] [ent .writes "frame" [.field "marker"], ent .writes "other" [.field "items"]]
      (reqs := [⟨[holderRead "frame"]⟩, ⟨[holderRead "other"]⟩]) with
    ensures := [⟨[holderRead "frame"]⟩] }

/-- `caller(first, second)`: it writes `first.marker` and `second.items`, and
requires `first^.items.len >= 1` and `second^.items.len >= 1`. -/
def measureCaller : Boundary FTy Clause :=
  bnd [refP "first", refP "second"] [ent .writes "first" [.field "marker"], ent .writes "second" [.field "items"]]
    (reqs := [⟨[holderRead "first"]⟩, ⟨[holderRead "second"]⟩])

/-- A reference parameter of the enclosing function as an argument. -/
def par (n : String) : CallArg := .ref [{ root := .refParam n, steps := [] }]

/-- A program of the callees the probes call, by name. -/
def calleesOf (fs : List (String × Boundary FTy Clause)) : Prog FTy Clause :=
  fs.map fun (n, b) => { name := n, boundary := b, body := none }

-- EFF-5: eff5-pos-contract-measure-separate, `helper(frame: first, other:
-- second)`. Its compared pair `first.items.len`, a footprint read, against
-- `second.items`, a write, is apart only by `caller`'s own requirement on
-- `first^.items.len` (`selfFootprint`): no entry of `caller`'s row covers it.
#guard (callCheck (calleesOf [("helper", measureHelper)]) measureCaller (overlapAt []) 0
  { callee := "helper", args := [par "first", par "second"] }).isNone
-- Its control, no conformance case: `first` passed to both parameters of a
-- helper that writes `frame.items` and `other.items`, one root and one path.
#guard (callCheck (calleesOf [("helper",
    bnd [refP "frame", refP "other"] [ent .writes "frame" [.field "items"], ent .writes "other" [.field "items"]])])
  measureCaller (overlapAt []) 0 { callee := "helper", args := [par "first", par "first"] }).isSome
-- FN-4, EFF-5 and STATE-6: `act(p, q)` writes `p.left` and `q` and ensures a
-- fact of `p^.right`. `outer(p, q)` has the same row and passes both on: its
-- callers compare `p.right` with `q` only where a clause of `outer` reads it.
def actRight (param : String) : FootRead := ⟨param, [.plain (.field "right")]⟩
def actB : Boundary FTy Clause :=
  { bnd [refP "p", refP "q"] [ent .writes "p" [.field "left"], ent .writes "q" []] with ensures := [⟨[actRight "p"]⟩] }
def outerB (r e : Bool) : Boundary FTy Clause :=
  { bnd [refP "p", refP "q"] [ent .writes "p" [.field "left"], ent .writes "q" []]
      (reqs := if r then [⟨[actRight "p"]⟩] else []) with
    ensures := if e then [⟨[actRight "p"]⟩] else [] }
def outerCall (r e : Bool) : Option (L6Fail FTy) :=
  callCheck (calleesOf [("act", actB)]) (outerB r e) (overlapAt []) 0
    { callee := "act", args := [par "p", par "q"] }
#guard (outerCall false false).isSome
#guard (outerCall true false).isNone
#guard (outerCall false true).isNone
-- EFF-5 clause 1 and STATE-6, no conformance case: two reference parameters
-- whose entries in the enclosing row are both reads may be one referent, so a
-- helper that writes through one beside a read of the other is refused.
#guard (callCheck (calleesOf [("helper", bnd [refP "x", refP "y"] [ent .reads "y" [], ent .writes "x" []])])
  (bnd [refP "a", refP "b"] [ent .reads "a" [], ent .reads "b" []]) (overlapAt []) 0
  { callee := "helper", args := [par "a", par "b"] }).isSome
-- `RowApartSound`'s base, at the entry node (`entry_apart`): each
-- cover covers itself, OWN-7's judgment finding its resolution one place with
-- itself, so `rowApart` holds of the bare paths of a `writes` entry and of a
-- read at another parameter.
example : rowApart (bnd [refP "a", refP "b"] [ent .reads "b" [], ent .writes "a" []]) (overlapAt [])
    ⟨.refParam "a", []⟩ ⟨.refParam "b", []⟩ = true := by decide
-- OWN-7, SHARE-2 and WAIT-1: a reference parameter beside the state a
-- statement of the function opens is apart in either order with no entry of
-- the row, and two states of one type, which may be one object's, are not.
example : (rowApart (bnd [refP "a"] []) (overlapAt [] [("s", .record), ("t", .record)])
      ⟨.refParam "a", []⟩ ⟨.state "s", []⟩ &&
    rowApart (bnd [refP "a"] []) (overlapAt [] [("s", .record), ("t", .record)])
      ⟨.state "s", []⟩ ⟨.refParam "a", []⟩ &&
    !rowApart (bnd [refP "a"] []) (overlapAt [] [("s", .record), ("t", .record)])
      ⟨.state "s", []⟩ ⟨.state "t", []⟩) = true := by decide
-- SHARE-1 and SHARE-2: two states of different types are apart in either order,
-- since an object keeps the type it was created with; not where one is a state
-- the function does not open, or a path has a referent step.
example : (rowApart (bnd [] []) (overlapAt [] [("s", .record), ("t", .u64)]) ⟨.state "s", []⟩ ⟨.state "t", []⟩ &&
    rowApart (bnd [] []) (overlapAt [] [("s", .record), ("t", .u64)]) ⟨.state "t", []⟩ ⟨.state "s", []⟩ &&
    !rowApart (bnd [] []) (overlapAt [] [("s", .record)]) ⟨.state "s", []⟩ ⟨.state "t", []⟩ &&
    !rowApart (bnd [] []) (overlapAt [] [("s", .record), ("t", .u64)]) ⟨.state "s", [.deref]⟩ ⟨.state "t", []⟩ &&
    !rowApart (bnd [] []) (overlapAt [] [("s", .record), ("t", .u64)]) ⟨.state "s", []⟩ ⟨.state "t", [.deref]⟩) =
  true := by decide
-- Even inconsistent type entries cannot separate a state root from itself.
example : rowApart (bnd [] []) (overlapAt [] [("s", .record), ("s", .u64)])
    ⟨.state "s", []⟩ ⟨.state "s", []⟩ = false := by decide
-- SHARE-1: a state root no statement of the function opens is not apart from
-- a reference parameter, in either order: `helper(p: state)`, called inside a
-- block, may hold in `p` the state its caller opened.
example : (rowApart (bnd [refP "p"] []) (overlapAt []) ⟨.refParam "p", []⟩ ⟨.state "p", []⟩ ||
    rowApart (bnd [refP "p"] []) (overlapAt []) ⟨.state "p", []⟩ ⟨.refParam "p", []⟩ ||
    rowApart (bnd [refP "p"] []) (overlapAt [] [("s", .record)]) ⟨.refParam "p", []⟩ ⟨.state "h", []⟩) = false := by decide
-- Nor is a name that is no reference parameter of the function, a value
-- parameter's included, or a path with a referent step on either side.
example : (rowApart (bnd [refP "a", valP "v"] []) (overlapAt [] [("s", .record)]) ⟨.refParam "b", []⟩ ⟨.state "s", []⟩ ||
    rowApart (bnd [refP "a", valP "v"] []) (overlapAt [] [("s", .record)]) ⟨.refParam "v", []⟩ ⟨.state "s", []⟩ ||
    rowApart (bnd [refP "a"] []) (overlapAt [] [("s", .record)]) ⟨.refParam "a", [.deref]⟩ ⟨.state "s", []⟩ ||
    rowApart (bnd [refP "a"] []) (overlapAt [] [("s", .record)]) ⟨.refParam "a", []⟩ ⟨.state "s", [.deref]⟩) = false := by decide
-- EFF-5 clause 1 and CONST-2, no conformance case: a
-- reference parameter the enclosing row writes beside a named constant, which
-- no call passes to a written parameter, is apart from it.
#guard (callCheck (calleesOf [("helper", bnd [refP "x", refP "y"] [ent .reads "y" [], ent .writes "x" []])])
  (bnd [refP "p"] [ent .writes "p" []]) (overlapAt []) 0
  { callee := "helper", args := [par "p", .ref [{ root := .constant "K", steps := [] }]] }).isNone
-- EFF-5 clause 1 and OWN-7, no conformance case: no parameter names a state the
-- function opens, so a write through one beside a read of the state is
-- admitted, with no entry of the row; the state beside itself is refused, and
-- so is the parameter beside a state the function does not open.
#guard (callCheck (calleesOf [("helper", bnd [refP "x", refP "y"] [ent .reads "y" [], ent .writes "x" []])])
  (bnd [refP "p"] []) (overlapAt [] [("h", .record)]) 0
  { callee := "helper", args := [par "p", .ref [{ root := .state "h", steps := [] }]] }).isNone
#guard (callCheck (calleesOf [("helper", bnd [refP "x", refP "y"] [ent .reads "y" [], ent .writes "x" []])])
  (bnd [refP "p"] []) (overlapAt [] [("h", .record)]) 0
  { callee := "helper", args := [.ref [{ root := .state "h", steps := [] }],
    .ref [{ root := .state "h", steps := [] }]] }).isSome
#guard (callCheck (calleesOf [("helper", bnd [refP "x", refP "y"] [ent .reads "y" [], ent .writes "x" []])])
  (bnd [refP "p"] []) (overlapAt []) 0
  { callee := "helper", args := [par "p", .ref [{ root := .state "h", steps := [] }]] }).isSome

-- EFF-5 and SHARE-2, no conformance case: a statement's target passed to a
-- parameter the callee writes beside a cancellation state passed to one it
-- reads is admitted where their types differ, and refused where they do not.
def withCancellation (beside : FTy) : Option (L6Fail FTy) :=
  callCheck (calleesOf [("helper", bnd [refP "x", refP "y"] [ent .reads "y" [], ent .writes "x" []])])
    (bnd [] []) (overlapAt [] [("v", .record), ("c", beside)]) 0
    { callee := "helper", args := [.ref [{ root := .state "v", steps := [] }],
      .ref [{ root := .state "c", steps := [] }]] }
#guard (withCancellation .u64).isNone
#guard (withCancellation .record).isSome

/-- A body whose one node is a call. -/
def callBody (site : CallSite) : BodyView FTy :=
  { nodes := [.call site 0], statements := [0], entry := 0, normalExit := 2, returnSink := 1, vertices := 3,
    succ := fun _ => [], contributes := fun _ => [] }

-- EFF-2, EFF-5 and DIAG-1: `outer(p, q)` passes both parameters to a callee
-- that writes `q`, which `outer`'s row does not state. The call also fails
-- EFF-5, and the function is rejected at EFF-2, defined first, as the write
-- of `q`: eff2-neg-written-argument-missing-from-the-row (`copy_to`) and
-- eff2-neg-written-argument-missing-beside-a-contract-read (`act`). With both
-- writes in its row and no clause, `outer` is rejected at EFF-5.
def copyToB : Boundary FTy Clause :=
  bnd [refP "p", refP "q"] [ent .reads "p" [.field "left"], ent .writes "q" []]
def outerCheck (callee : String) (outer : Boundary FTy Clause) : Option (L6Fail FTy) :=
  fnCheck (calleesOf [("copy_to", copyToB), ("act", actB)]) (fun _ => overlapAt [])
    { name := "outer", boundary := outer, body := some (callBody { callee, args := [par "p", par "q"] }) }
def undeclaredWrite (param : String) : Option (L6Fail FTy) → Bool
  | some (.eff2 (.undeclared a)) => a == ⟨true, { root := .refParam param, steps := [] }⟩
  | _ => false
#guard undeclaredWrite "q" (outerCheck "copy_to" (bnd [refP "p", refP "q"] [ent .reads "p" [.field "left"]]))
#guard undeclaredWrite "q" (outerCheck "act" (bnd [refP "p", refP "q"] [ent .writes "p" [.field "left"]]))
#guard match outerCheck "act" (outerB false false) with | some (.eff5 0 _) => true | _ => false

/-- `main` calls `g(a: &K)`, `K` a named constant, `g`'s row being `row`. -/
def constProg (row : EffRow) : Prog FTy Clause :=
  [ { name := "main", boundary := bnd [] [],
      body := some (callBody { callee := "g", args := [.ref [{ root := .constant "K", steps := [] }]] }) },
    { name := "g", boundary := bnd [refP "a"] row, body := none } ]

-- CONST-2, `RowApartSound`'s premise `ConstArgsUnwritten`:
-- a call passing a named constant to a parameter its callee's row writes is
-- found, and one passing it to a parameter the row only reads is not.
#guard !constArgsUnwritten (constProg [ent .writes "a" []])
#guard constArgsUnwritten (constProg [ent .reads "a" []])

/-! ### Part L7's clauses as contract reads, and the place context L6 gives -/

/-- A contract block with nothing of its own to substitute. -/
def emptyBlock : ContractBlock := { defines := [], requires := [], ensures := [] }

/-- `b.items[i]`, a read of the relation language. -/
def itemAt (i : Term) : Term := .index (.field (.name "b") "items") i

-- MSR-3 and REL-4. The two mapped versions of an unchanged selection
-- have distinct roots. Each selection reads its own subscript.
#guard
  let i := Term.name "i"
  let initial := Term.index (.field (.name "before") "items") i
  (Rel.paired (itemAt i) initial).wholeReads.map termKey ==
    ["b.items[i]", "i", "before.items[i]", "i"]

/-- `requires b.items[i] == 0`, `i` a by-value parameter. -/
def relReq : RelClause :=
  RelClause.ofRequires emptyBlock ["i"] (.rel (.cmp .eq (itemAt (.name "i")) (.lit 64 false 0)))

/-- `requires forall k in 0..i: b.items[k] == 0`. -/
def relAll : RelClause :=
  RelClause.ofRequires emptyBlock ["i"]
    (.range { name := "all", binders := [{ var := "k", lo := .lit 64 false 0, hi := .name "i" }],
              guards := [], concl := [.cmp .eq (itemAt (.name "k")) (.lit 64 false 0)] })

/-- `ensures b.items[r] == 0`, `r` the result binder. -/
def relEns : RelClause :=
  RelClause.ofEnsures emptyBlock ["i"] ["r"]
    { route := none, body := .rel (.cmp .eq (itemAt (.name "r")) (.lit 64 false 0)) }

/-- `h(a, b, i)` writes `a.items` and has the contract clauses given. -/
def relCallee (reqs ens : List RelClause) : Boundary FTy RelClause :=
  ⟨[refP "a" .u8, refP "b" .u8, valP "i"], [.u64], [ent .writes "a" [.field "items"]], false, reqs, ens,
    false, false⟩

/-- `h(x, y, k)`. -/
def relArgs (a b : String) : List CallArg := [.ref [loc a], .ref [loc b], .byValue false none [] "k"]

-- EFF-5, the sentence on contract reads [REL-1]: the read `b.items[i]` of
-- a requirement is a footprint read through `b`, its position kept and
-- standing for the value `k` the call supplies for `i`.
#guard relReq.reads ==
  [⟨"b", [.plain (.field "items"), .position (.index "i") ⟨[.name "i"], false, true, true⟩]⟩, ⟨"i", []⟩]
#guard (footprint (relCallee [relReq] []) (relArgs "x" "y")).map (·.access.path) ==
  [loc "y" [.field "items", .index "k"]]
-- EFF-5: eff5-neg-contract-field-alias and eff5-pos-contract-field-separate
-- over the relation language's clause.
#guard (eff5Check (overlapAt []) (relCallee [relReq] []) { callee := "h", args := relArgs "x" "x" }).isSome
#guard (eff5Check (overlapAt []) (relCallee [relReq] []) { callee := "h", args := relArgs "x" "y" }).isNone
-- EFF-5: eff5-neg-contract-bound-index-alias, a range clause's bound
-- variable widens its position to the whole run.
#guard (footprint (relCallee [relAll] []) (relArgs "x" "y")).map (·.access.path) ==
  [loc "y" [.field "items"]]
-- EFF-5, the sentence on the result: a position that reads the result
-- widens.
#guard (footprint (relCallee [] [relEns]) (relArgs "x" "y")).map (·.access.path) ==
  [loc "y" [.field "items"]]

/-- `requires c^.items[c^.at].value == 0`: a position whose value is read
through the reference parameter `c`. -/
def relOwnIndex : RelClause :=
  RelClause.ofRequires emptyBlock []
    (.rel (.cmp .eq
      (.field (.index (.field (.deref (.name "c")) "items") (.field (.deref (.name "c")) "at")) "value")
      (.lit 64 false 0)))

/-- `h(c: &x, other: &x.items[j])`, where `h` requires `relOwnIndex` and
writes `other.value`, at a caller that has proved the pairs `facts`
distinct. `held` are the paths of the first argument. -/
def ownIndexCall (facts : List (String × String)) (held : List CodePath := [loc "x"]) : Option Eff5Fail :=
  eff5Check (overlapAt facts)
    (⟨[refP "c", refP "other"], [], [ent .writes "other" [.field "value"]], false, [relOwnIndex], [], false, false⟩ :
      Boundary FTy RelClause)
    { callee := "h", args := [.ref held, .ref [loc "x" [.field "items", .index "j"]]] }

-- EFF-5: a kept position stands for its value at the call. The callee's
-- `c^.at` is the caller's `x.at`, whatever the caller calls `c`.
#guard (ownIndexCall []).isSome
#guard (ownIndexCall [("j", "c^.at"), ("c^.at", "j")]).isSome
#guard (ownIndexCall [("j", "x.at"), ("x.at", "j")]).isNone
-- An argument of two paths reads each at that path's own value.
#guard (ownIndexCall [("j", "x.at"), ("x.at", "j")] [loc "y", loc "x"]).isNone
#guard (ownIndexCall [("j", "y.at"), ("y.at", "j")] [loc "y", loc "x"]).isSome

/-- `ensures b.items[i + 1] == 0`, whose position is formed by arithmetic
from a by-value parameter and a literal. -/
def relNext : RelClause :=
  RelClause.ofEnsures emptyBlock ["i"] ["r"]
    { route := none, body := .rel (.cmp .eq (itemAt (.add (.name "i") (.lit 64 false 1))) (.lit 64 false 0)) }

-- The names inside a kept position's arithmetic take the call's values too.
#guard (footprint (relCallee [] [relNext]) (relArgs "x" "y")).map (·.access.path) ==
  [loc "y" [.field "items", .index "(k + 1u64)"]]

/-! ### The invariants a parameter's type carries [EFF-5, INV-2, REL-3] -/

/-- A callee with no written contract that writes `value` through its second
parameter. -/
def besideInvariant (first second : FTy) (writes : EffRow := [ent .writes "other" [.field "value"]])
    (supplied : Bool := false) (results : List FTy := []) : Boundary FTy Clause :=
  { bnd [refP "part" first, refP "other" second] writes (results := results) with supplied }

/-- EFF-5's judgment of a call of it with one path for each argument, at a
caller that has proved the pairs `facts` distinct. -/
def besideCall (callee : Boundary FTy Clause) (first second : CodePath) (facts : List (String × String) := []) :
    Bool :=
  (eff5Check (overlapAt facts) callee { callee := "helper", args := [.ref [first], .ref [second]] }).isNone

-- `helper(part: &w^[0_u64..2_u64], other: &w^[1_u64])`: each element of
-- `part` carries an invariant that reads its `value`. The bound position
-- widens, so the call is refused, and accepted for an element of another
-- array or a `part` whose elements carry none.
#guard !besideCall (besideInvariant .marks .mark) (loc "x" [.range "a" "b"]) (loc "x" [.index "c"])
#guard besideCall (besideInvariant .marks .mark) (loc "x" [.range "a" "b"]) (loc "y" [.index "c"])
#guard besideCall (besideInvariant .record .mark) (loc "x" [.range "a" "b"]) (loc "x" [.index "c"])
-- The invariant a parameter's own type declares, which reads `value` alone.
#guard !besideCall (besideInvariant .mark .mark) (loc "x") (loc "x")
#guard besideCall (besideInvariant .mark .record [ent .writes "other" [.field "count"]]) (loc "x") (loc "x")
-- The invariant of a part of the referent reads `first.value`, and nothing
-- of another part.
#guard !besideCall (besideInvariant .holder .mark) (loc "x") (loc "x" [.field "first"])
#guard besideCall (besideInvariant .holder .mark) (loc "x") (loc "x" [.field "left"])
-- What a result's type carries is read through no reference parameter.
#guard besideCall (besideInvariant .record .record (results := [.mark])) (loc "x") (loc "x")
#guard (footprint (besideInvariant .record .record (results := [.mark, .marks])) [par "a", par "b"]).isEmpty

-- A literal position is kept, so an element at another position is apart.
#guard !besideCall (besideInvariant .headed .mark) (loc "x") (loc "x" [.field "items", .index "j"])
#guard besideCall (besideInvariant .headed .mark) (loc "x") (loc "x" [.field "items", .index "j"])
  [("0u64", "j"), ("j", "0u64")]
-- A position that reads a field, `items[at].value`, is kept as a
-- requirement's. Where the callee writes the parameter its return leaves
-- another `at`, and the postcondition's position widens, unless the build
-- supplies the callee and it gives no such postcondition.
private def cursorWrites : EffRow := [ent .writes "part" [.field "at"], ent .writes "other" [.field "value"]]
#guard besideCall (besideInvariant .cursor .mark) (loc "x") (loc "x" [.field "items", .index "j"])
  [("x.at", "j"), ("j", "x.at")]
#guard !besideCall (besideInvariant .cursor .mark) (loc "x") (loc "x" [.field "items", .index "j"])
#guard !besideCall (besideInvariant .cursor .mark cursorWrites) (loc "x") (loc "x" [.field "items", .index "j"])
  [("x.at", "j"), ("j", "x.at")]
#guard besideCall (besideInvariant .cursor .mark cursorWrites (supplied := true)) (loc "x")
  (loc "x" [.field "items", .index "j"]) [("x.at", "j"), ("j", "x.at")]

-- What the reads of a carried invariant are: the element's subscript is a
-- bound variable, and the field's a value read through the parameter.
#guard FTy.marks.invariants.flatMap (Lifted.reads [] "part" true) ==
  [⟨"part", [.position (.index "#0") ⟨[.name "#0"], true, true, false⟩, .plain (.field "value")]⟩]
#guard FTy.cursor.invariants.flatMap (Lifted.reads [] "part" false) ==
  [⟨"part", [.plain (.field "items"),
      .position (.index "part^.at") ⟨[.field (.deref (.name "part")) "at"], false, false, false⟩,
      .plain (.field "value")]⟩,
    ⟨"part", [.plain (.field "at")]⟩]

/-- `helper(part: &capped, limit, other)`, which writes `other.value` and
names its second parameter as the type of `part` names a constant. -/
def besideConstant (mode : PassMode) : Boundary FTy Clause :=
  bnd [refP "part" .capped, { name := "limit", mode, type := .record }, refP "other"]
    [ent .writes "other" [.field "value"]]

-- The constant is the declaring type's, so a call replaces it by no argument.
-- The value `k` passed for `limit` is not the invariant's position: `j` apart
-- from `k` alone leaves the call refused, and `j` apart from the constant
-- lets it pass.
#guard (footprint (besideConstant .owned) [.ref [loc "x"], .byValue false none [] "k", .ref [loc "y"]]).map
    (·.access.path) ==
  [loc "x" [.field "items", .index "limit", .field "value"]]
private def constantCall (facts : List (String × String)) : Bool :=
  (eff5Check (overlapAt facts) (besideConstant .owned)
    { callee := "helper",
      args := [.ref [loc "x"], .byValue false none [] "k", .ref [loc "x" [.field "items", .index "j"]]] }).isNone
#guard !constantCall [("j", "k"), ("k", "j")]
#guard constantCall [("j", "limit"), ("limit", "j")]
-- A reference parameter of that name is not read through either, nor is the
-- carrying parameter itself where it has the constant's name.
#guard (footprint (besideConstant .ref) [par "a", par "b", par "c"]).map (·.arg) == [0]
#guard (footprint (bnd [refP "limit" .capped] []) [.ref [loc "x"]]).map (·.access.path) ==
  [loc "x" [.field "items", .index "limit", .field "value"]]

/-- `outer(part, other)`, which writes `other.value`, names `part` in neither
its row nor a contract, and passes both on to `helper`. -/
def outer : Boundary FTy Clause := besideInvariant .marks .mark

-- STATE-6 and FN-4: `outer`'s callers compared what `part`'s type invariant
-- reads with `other.value`, so `helper`'s own reads are apart from its write.
#guard (callCheck (calleesOf [("helper", outer)]) outer (overlapAt []) 0
  { callee := "helper", args := [par "part", par "other"] }).isNone
#guard (callCheck (calleesOf [("helper", outer)]) outer (overlapAt []) 0
  { callee := "helper", args := [par "other", par "other"] }).isSome
-- An `outer` whose `part` carries no invariant gives its callers nothing to
-- compare there.
#guard (callCheck (calleesOf [("helper", outer)]) (besideInvariant .record .mark) (overlapAt []) 0
  { callee := "helper", args := [par "part", par "other"] }).isSome
-- `outer`'s row alone does not hold the two apart, so it is outside
-- `RowAloneSeparates`.
#guard rowApart outer (overlapAt []) ⟨.refParam "part", [.index .u64 (symIx "i"), .field (nameIx "value")]⟩
  ⟨.refParam "other", [.field (nameIx "value")]⟩
#guard !coversApart outer.rowCovers outer (overlapAt [])
  ⟨.refParam "part", [.index .u64 (symIx "i"), .field (nameIx "value")]⟩
  ⟨.refParam "other", [.field (nameIx "value")]⟩

/-- `requires b.len <= 4`. -/
def relLen : RelClause :=
  RelClause.ofRequires emptyBlock ["i"] (.rel (.cmp .le (.measure (.deref (.name "b")) "len") (.lit 64 false 4)))
/-- `relCallee` with `b` of parameter mode `m`. -/
def lengthCallee (m : PassMode) : Boundary FTy RelClause :=
  { relCallee [relLen] [] with params := [refP "a" .u8, { refP "b" (if m == .rangeRef then .run else .u8) with mode := m }, valP "i"] }

-- EFF-5: eff5-pos-captured-length-needs-no-name. The length of a
-- range reference was captured where the reference was formed, so its read
-- joins no comparison; the length of the storage itself does.
#guard (footprint (lengthCallee .rangeRef) (relArgs "x" "y")).isEmpty
#guard (footprint (lengthCallee .ref) (relArgs "x" "y")).map (·.access.path) == [loc "y" [.measure "len"]]

/-- The fixture types in part L7's probe setting. -/
def relTy : FTy → RelProbe.setting.Ty
  | .u8 => RelProbe.T.int 8 false
  | _ => RelProbe.u64

/-- The place context L6 gives `h`'s contract, its result bound as `r`. -/
def relCtx : PlaceCtx RelProbe.setting := (relCallee [relReq] []).toPlaceCtx RelProbe.setting relTy ["r"]

-- MSR-3 and REL-3: the place context of `h` has its parameters with their
-- types, `a` as the one parameter whose row writes the referent, and its
-- result binder, which a postcondition's reads may begin at and a
-- requirement's may not.
#guard relCtx.params.map (·.1) == ["a", "b", "i"]
#guard (relCtx.params.map (·.2) : List RelProbe.T) ==
  [RelProbe.T.int 8 false, RelProbe.T.int 8 false, RelProbe.u64]
#guard relCtx.written == ["a"]
#guard relCtx.results.map (·.1) == ["r"]
#guard relCtx.beginsRead .requirement [] "b"
#guard !relCtx.beginsRead .requirement [] "r"
#guard relCtx.beginsRead .postcondition [] "r"

/-- A boundary for FN-10's probes: `walk(r, n)`, `r` a reference. -/
def walker : Boundary FTy Clause := bnd [refP "r", valP "n"] []

/-- Tail facts that meet every condition. -/
def goodTail : TailFacts :=
  { soleReturn := true, directSelf := true, liveOwned := [("n", true)], liveRefs := [],
    nonemptyRelease := [] }

def selfCall (r : CodePath) : CallSite := { callee := "walk", args := [.ref [r], .byValue false none [] "m"] }

-- FN-10: fn10-pos-self-transfer.
#guard fn10Check walker (selfCall ⟨.refParam "r", []⟩) goodTail == none
-- FN-10: fn10-neg-not-return.
#guard fn10Check walker (selfCall ⟨.refParam "r", []⟩) { goodTail with soleReturn := false } ==
  some .notSoleSelfReturn
-- FN-10: fn10-neg-other-callee.
#guard fn10Check walker (selfCall ⟨.refParam "r", []⟩) { goodTail with directSelf := false } ==
  some .notSoleSelfReturn
-- FN-10: fn10-neg-local-reference.
#guard fn10Check walker (selfCall (loc "buf")) goodTail == some (.argumentRooted 0)
-- FN-10 condition 2 also applies to the key sets an argument depends on.
private def withSelector (root : SRoot) :=
  fn10Check (bnd [refP "m", refP "ks", refP "es"] [])
    { callee := "walk", args := [.ref [⟨.refParam "m", []⟩], .ref [⟨.refParam "ks", []⟩],
        .ref [⟨.refParam "m", []⟩]],
      selectors := [(2, ⟨.refParam "ks", []⟩), (2, ⟨root, []⟩)] }
    goodTail

#guard withSelector (.binding "local") == some (.argumentRooted 2)
#guard withSelector (.refParam "ks") == none
#guard withSelector (.refParam "unknown") == some (.argumentRooted 2)
-- FN-10: fn10-neg-pending-release, a live reference to an owner whose
-- release is nonempty.
#guard fn10Check walker (selfCall ⟨.refParam "r", []⟩)
  { goodTail with liveRefs := [("view", ["box"])], nonemptyRelease := ["box"] } ==
  some (.ownerRelease "box")

-- WAIT-1: wait1-neg-waiting-call-in-plain-function.
#guard wait1Check (bnd [] []) (bnd [] [] (waits := true)) { callee := "close", args := [] } ==
  some ⟨"close"⟩
-- WAIT-1: wait1-pos-waiting-chain-to-entry.
#guard wait1Check (bnd [] [] (waits := true)) (bnd [] [] (waits := true))
  { callee := "close", args := [] } == none

/-- Every value of `u8` as a labeled arm. -/
def allU8 : List (List Label) := (List.range 256).map fun (k : Nat) => [Label.int k]

-- ERR-2: err2-pos-integer-full-u8-run.
#guard err2Check FTy.u8 allU8 false == none
-- ERR-2: err2-neg-integer-missing-else.
#guard err2Check FTy.u8 [[.int 0]] false == some ⟨.unselectedInt 1⟩
-- ERR-2: err2-neg-integer-complete-with-else.
#guard err2Check FTy.u8 allU8 true == some ⟨.uselessElse⟩
-- ERR-2: err2-neg-missing-variant.
#guard err2Check FTy.color [[.variant "Red"], [.variant "Green"]] false ==
  some ⟨.unselectedVariants ["Blue"]⟩
-- ERR-2: err2-pos-exhaustive-match.
#guard err2Check FTy.color [[.variant "Red"], [.variant "Green"], [.variant "Blue"]] false == none
-- ERR-2, no conformance case: a value two arms select.
#guard err2Check FTy.u8 [[.int 3], [.int 3]] true == some ⟨.twice (.int 3)⟩
-- ERR-2, the sentence on 64-bit types, no conformance case: the values are
-- counted, never listed.
#guard err2Check FTy.u64 [[.int 0]] true == none
#guard err2Check FTy.u64 [[.int 0]] false == some ⟨.unselectedInt 1⟩

-- ERR-3: err3-pos-propagate.
#guard (err3Check (bnd [] [] (results := [.result .u8 .errA])) .owned (.result .u8 .errA)).isNone
-- ERR-3: err3-neg-error-type-mismatch.
#guard (err3Check (bnd [] [] (results := [.result .u8 .errB])) .owned (.result .u8 .errA)).isSome
-- ERR-3, no conformance case: a forwarded operand through a reference.
#guard (err3Check (bnd [] [] (results := [.result .u8 .errA])) .ref (.result .u8 .errA)).isSome

/-- A waiting host call, then a return of its outcome. -/
def waitsThenSteps : Script := ⟨[[
  fun a => .finish (.host "read" [] true (v a "got") [] (0, 1)),
  fun a => .read (v a "got") fun x =>
    match x with
    | .owned (.int _ _ c) => .finish (.ret [statusOwned c])
    | _ => .outside "not a u8" ]]⟩

def readGives9 : Env := { inputs := { hostOutcome := fun _ _ => .owned (u8 9) } }

/-- The machine after the context's host call. -/
def afterCall : Option (Machine Pt) :=
  stepAt waitsThenSteps readGives9 (Machine.start waitsThenSteps) (.strand [])

-- HOST-2, SKELETON S3's waiting call: before the host produces the outcome
-- the context waits legally, and after it the context steps.
#guard (match afterCall with
  | some m =>
    (match stepStrand waitsThenSteps readGives9 m [] with
     | .stop (.waits .host) => true
     | _ => false)
  | none => false)
#guard (match afterCall.bind (fun m => stepAt waitsThenSteps readGives9 m (.host [])) with
  | some m => (stepAt waitsThenSteps readGives9 m (.strand [])).isSome
  | none => false)
#guard exitOf (run waitsThenSteps readGives9) == some 9

/-- A function that counts `n` down by self-tail transfers and returns 7;
the root calls it with 3. -/
def tailLoop : Script := ⟨[
  [ fun a => .finish (.call (1, 0) [("n", .owned (u8 3))] [v a "r"] (0, 1)),
    fun a => .read (v a "r") fun x =>
      match x with
      | .owned (.int _ _ c) => .finish (.ret [statusOwned c])
      | _ => .outside "not a u8" ],
  [ fun a => .read (v a "n") fun x =>
      match x with
      | .owned (.int _ _ k) =>
        if k == 0 then .finish (.ret [u8 7])
        else .finish (.tail (1, 0) [("n", .owned (u8 (k - 1)))] [])
      | _ => .outside "not a u8" ]
]⟩

/-- The same count by ordinary calls whose results are returned at once. -/
def callLoop : Script := ⟨[
  [ fun a => .finish (.call (1, 0) [("n", .owned (u8 3))] [v a "r"] (0, 1)),
    fun a => .read (v a "r") fun x =>
      match x with
      | .owned (.int _ _ c) => .finish (.ret [statusOwned c])
      | _ => .outside "not a u8" ],
  [ fun a => .read (v a "n") fun x =>
      match x with
      | .owned (.int _ _ k) =>
        if k == 0 then .finish (.ret [u8 7])
        else .finish (.call (1, 0) [("n", .owned (u8 (k - 1)))] [v a "r"] (1, 1))
      | _ => .outside "not a u8",
    fun a => .consume (v a "r") retOne ]
]⟩

/-- The root strand's frame counts along the interpreter's run. -/
def framesAlong (c : Script) (env : Env) : Nat → Machine Pt → List Nat
  | 0, _ => []
  | k + 1, m =>
    match m.strand? [] with
    | some st =>
      st.frames.length :: (match pick c env m with
        | some m' => framesAlong c env k m'
        | none => [])
    | none => []

-- FN-10: fn10-pos-self-transfer, the transfer keeps the stack: the strand
-- never has more than its two frames, while the same count by calls grows.
#guard exitOf (run tailLoop) == some 7
#guard (framesAlong tailLoop {} 60 (Machine.start tailLoop)).all (· ≤ 2)
#guard exitOf (run callLoop) == some 7
#guard (framesAlong callLoop {} 60 (Machine.start callLoop)).any (· > 2)

/-- S3: the root context's host call writes `out` through its argument and
resumes; context `[0]` makes a host call that stays outstanding; then the
root calls `exit_now(1)` and ends the execution. -/
def s3 : Script := ⟨[
  [ fun a => .finish (.host "write" [] true (v a "n") [v a "out"] (0, 1)),
    fun _ => .finish (.start (1, 0) [] none (0, 2)),
    fun _ => .finish (.endExecution "exit_now" [u8 1] (status 1)) ],
  [ fun a => .finish (.host "read" [] true (v a "got") [] (1, 1)),
    fun _ => .finish (.ret []) ]
]⟩

/-- The order of host effects of S3, and what the write call writes. -/
def s3Env : Env :=
  { inputs := { hostOrder := [[], [], [], [0], [], []],
                hostOutcome := fun _ _ => .owned (u8 4),
                hostWrites := fun s k => if s == [] && k == 0 then [.owned (u8 5)] else [] } }

/-- The machine a run ends with. -/
def machineOf : Outcome Pt → Machine Pt
  | .ended _ m => m
  | .stopped _ m => m
  | .outOfFuel m => m

-- SKELETON S3: the produced write stays in the place the call names, the
-- status is the end's, and no event follows the end: `[0]`'s outstanding
-- call is never resumed. The produced outcome's event carries the value it
-- writes.
#guard exitOf (run s3 s3Env) == some 1
#guard (machineOf (run s3 s3Env)).store.get? (v ([], 0) "out") == some (.owned (u8 5))
#guard history (traceOf (run s3 s3Env)) ==
  [ Event.mk [] (.hostCall "write" [] 0) [] false, Event.mk [] (.hostProduce 0 (.owned (u8 4)) [.owned (u8 5)]) [] true,
    Event.mk [] (.hostResume 0) [] false, Event.mk [0] (.hostCall "read" [] 0) [0] false,
    Event.mk [] (.hostCall "exit_now" [u8 1] 1) [] false, Event.mk [] .ended [] false ]
#guard wellFormedFrom [] [] [] false (history (traceOf (run s3 s3Env)))

/-- The events of a list that write S3's `out`. -/
def writesOfOut (es : List Event) : List Event :=
  es.filter fun e =>
    match e.kind with
    | .access a => a.writes && a.place == v ([], 0) "out"
    | _ => false

-- HOST-3: the write the host's production makes through the call's argument
-- is made by the host's step: its source is the host producing for the root
-- context, and the root context's own events (`strandEvents`) hold no write
-- of `out`, so a production adds no event of a strand's own [HOST-2].
#guard (writesOfOut (traceOf (run s3 s3Env)).toList).map (·.source) == [.host []]
#guard writesOfOut (strandEvents (traceOf (run s3 s3Env)) []) == []

/-- The outcome a history produced for each call of `fn`, in order. -/
def outcomesOf (fn : String) (h : List Event) : List Held :=
  let calls := h.filterMap fun e =>
    match e.kind with
    | .hostCall f _ k => if f == fn then some (e.strand, k) else none
    | _ => none
  h.filterMap fun e =>
    match e.kind with
    | .hostProduce k v _ => if calls.contains (e.strand, k) then some v else none
    | _ => none

/-- The integers of a list of outcomes. -/
def ints (vs : List Held) : List Int :=
  vs.filterMap fun
    | .owned (.int _ _ i) => some i
    | _ => none

/-- Whether a list of integers never decreases. -/
def nondecreasing : List Int → Bool
  | a :: rest@(b :: _) => decide (a ≤ b) && nondecreasing rest
  | _ => true

/-- An example of what `std::time` permits: the monotonic clock's readings
never decrease, and a reading after `sleep_until(d)` produced `Ok` is not
below `d` (H1). The readings are the outcomes of `now`, and `sleep_until`'s
deadline is its argument. -/
def clockOk (h : List Event) : Bool :=
  let readings := ints (outcomesOf "now" h)
  let deadlines := h.filterMap fun e =>
    match e.kind with
    | .hostCall f [.int _ _ d] _ => if f == "sleep_until" then some d else none
    | _ => none
  nondecreasing readings && deadlines.all fun d => readings.all fun t => decide (d ≤ t)

/-- The example as a `HostPermits`. -/
def clockPermits : HostPermits := fun h => clockOk h = true

/-- Two readings of the clock. -/
def twoReadings : Script := ⟨[[
  fun a => .finish (.host "now" [] true (v a "t0") [] (0, 1)),
  fun a => .finish (.host "now" [] true (v a "t1") [] (0, 2)),
  fun _ => .finish (.ret [statusOwned 0]) ]]⟩

def readings (first second : Int) : Env :=
  { inputs := { hostOutcome := fun _ k => .owned (.int 64 false (if k == 0 then first else second)) } }

-- SKELETON H1's clock, appendix B's `std::time`: a clock that never goes back
-- is permitted; one that does is not.
#guard clockOk (history (traceOf (run twoReadings (readings 3 5))))
#guard !clockOk (history (traceOf (run twoReadings (readings 5 3))))

/-- H1: `sleep_until(10)` produces `Ok`, then `now` reads 4. -/
def sleepThenNow : Script := ⟨[[
  fun a => .finish (.host "sleep_until" [.int 64 false 10] true (v a "s") [] (0, 1)),
  fun a => .finish (.host "now" [] true (v a "t") [] (0, 2)),
  fun _ => .finish (.ret [statusOwned 0]) ]]⟩

-- SKELETON H1, forbidden: a reading below a deadline already reached.
#guard !clockOk (history (traceOf (run sleepThenNow (readings 0 4))))
#guard clockOk (history (traceOf (run sleepThenNow (readings 0 12))))

-- SKELETON H2, forbidden: after `read#1` produced its bytes, a cancellation
-- produces a second outcome. The machine's history has one outcome per call,
-- since the cancellation is an input that produces nothing once an outcome
-- is produced, and the hand-written H2 is not well formed.
#guard wellFormedFrom [] [] [] false (history (traceOf (run waitsThenSteps readGives9)))
#guard !wellFormedFrom [] [] [] false
  [ Event.mk [0] (.hostCall "read" [] 0) [0] false, Event.mk [0] (.hostProduce 0 (.owned (u8 9)) []) [0] true,
    Event.mk [0] (.hostProduce 0 (.owned (u8 0)) []) [0] true, Event.mk [0] (.hostResume 0) [0] false ]

/-- A context's waiting `read`, then the root context's waiting `cancel`:
the context writes what it read through its reference into the root's
`out`, and the root returns it after the join. -/
def cancelAfterOutcome : Script := ⟨[
  [ fun a => .write (v a "out") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.start (1, 0) [("r", .ref (v a "out"))] none (0, 2)),
    fun a => .finish (.host "cancel" [] true (v a "c") [] (0, 3)),
    fun _ => .finish (.join (0, 4)),
    fun a => .read (v a "out") fun x =>
      match x with
      | .owned (.int _ _ c) => .finish (.ret [statusOwned c])
      | _ => .outside "not a u8" ],
  [ fun a => .finish (.host "read" [] true (v a "got") [] (1, 1)),
    fun a => .read (v a "got") fun g => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .write p g (.finish (.goto (1, 2)))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

/-- The host produces the read's outcome, 9, before the root calls `cancel`,
whose own outcome is 0; the context resumes with the read's outcome last. -/
def cancelLate : Env :=
  { inputs := { hostOrder := [[0], [0], [], [], [], [0], []],
                hostOutcome := fun s _ => .owned (u8 (if s == [0] then 9 else 0)) } }

-- SKELETON H2, the permitted side: a cancellation after an outcome is
-- produced changes nothing. The context resumes with the produced 9 after
-- the cancel call and its outcome, and the read has one produced outcome.
#guard exitOf (run cancelAfterOutcome cancelLate) == some 9
#guard history (traceOf (run cancelAfterOutcome cancelLate)) ==
  [ Event.mk [0] (.hostCall "read" [] 0) [0] false, Event.mk [0] (.hostProduce 0 (.owned (u8 9)) []) [0] true,
    Event.mk [] (.hostCall "cancel" [] 0) [] false, Event.mk [] (.hostProduce 0 (.owned (u8 0)) []) [] true,
    Event.mk [] (.hostResume 0) [] false, Event.mk [0] (.hostResume 0) [0] false, Event.mk [] .ended [] false ]
#guard outcomesOf "read" (history (traceOf (run cancelAfterOutcome cancelLate))) == [.owned (u8 9)]
#guard wellFormedFrom [] [] [] false (history (traceOf (run cancelAfterOutcome cancelLate)))

/-- What `exit_now` permits: a history whose context end follows a call of
`exit_now` by the same context, and which ends there. -/
def exitNowEnds (h : List Event) : Bool :=
  match h.reverse with
  | e :: c :: _ =>
    e.kind == .ended && c.strand == e.strand &&
      (match c.kind with
       | .hostCall f _ _ => f == "exit_now"
       | _ => false)
  | _ => false

-- SKELETON S3: `exit_now` ends the execution with its context end event.
#guard exitNowEnds (history (traceOf (run s3 s3Env)))

/-- SKELETON H3: the host terminates the execution where no host call is
outstanding. -/
def terminatesAtOnce : Env := { inputs := { termination := some (0, status 2) } }

-- SKELETON H3, allowed: the execution ends with the host's status, and the
-- history is the termination alone.
#guard exitOf (run waitsThenSteps terminatesAtOnce) == some 2
#guard history (traceOf (run waitsThenSteps terminatesAtOnce)) == [Event.mk [] (.hostTermination (status 2)) [] true]
#guard wellFormedFrom [] [] [] false (history (traceOf (run waitsThenSteps terminatesAtOnce)))
-- HOST-2 and EXEC-7: the termination takes the first place of the order of
-- host effects, so the root's host call, which would take that place, is no
-- step the inputs allow, and the host's termination is.
#guard (stepAt waitsThenSteps terminatesAtOnce (Machine.start waitsThenSteps) (.strand [])).isNone
#guard (stepAt waitsThenSteps terminatesAtOnce (Machine.start waitsThenSteps) .terminate).isSome

/-- The root context starts context `[0]`, and each makes a waiting host
call whose outcome is outstanding. -/
def twoWaiting : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)),
    fun a => .finish (.host "read" [] true (v a "a") [] (0, 2)),
    fun _ => .finish (.join (0, 3)),
    fun _ => .finish (.ret []) ],
  [ fun a => .finish (.host "read" [] true (v a "b") [] (1, 1)),
    fun _ => .finish (.ret []) ]
]⟩

/-- The two calls take the first two places of the order of host effects,
and `[0]`'s outcome the third. -/
def producesSecond : Env := { inputs := { hostOrder := [[], [0], [0], []] } }

/-- The machine once both calls are outstanding. -/
def bothWaiting : Option (Machine Pt) :=
  [StepSource.strand [], StepSource.strand [], StepSource.strand [0]].foldlM
    (fun m a => stepAt twoWaiting producesSecond m a) (Machine.start twoWaiting)

-- HOST-2 and EXEC-7: the order of host effects decides which outstanding
-- call's outcome the host produces next: `[0]`'s, not the root's. With every
-- order open the host may produce either.
#guard (bothWaiting.bind fun m => stepAt twoWaiting producesSecond m (.host [0])).isSome
#guard (bothWaiting.bind fun m => stepAt twoWaiting producesSecond m (.host [])).isNone
#guard (bothWaiting.bind fun m => stepAt twoWaiting producesSecond.unordered m (.host [])).isSome

end Probe.Calls
