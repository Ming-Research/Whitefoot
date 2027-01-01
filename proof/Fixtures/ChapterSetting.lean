import Whitefoot.ChapterSettingLaws

/-!
# The chapters' setting at values written out

`StateLaws` holds of a setting that answers "none" to every question of a
type's parts, so the laws alone do not show that `chapterSetting` reads the
values a program has. Here the answers for one value of each kind of type are
written by hand from TYPE-12, WIN-1, WIN-2, REF-4 and OP-13, and the same value
with one thing wrong is refused.
-/

namespace ChapterSettingCases

open Kernel

/-- `struct Pair { head: Array<u8, 2>, tail: u16 }`,
`enum Shape { Dot, Rect(width: u8, height: u8) }` and an enum of no variant. -/
def own : List (String × Decl) :=
  [("Pair", { fields := [{ name := "head", ty := Ty.prelude "Array" [Ty.u8] [.lit 2] },
      { name := "tail", ty := .int 16 false }] }),
    ("Shape", { kind := .enum, variants := [{ name := "Dot" },
      { name := "Rect", fields := [{ name := "width", ty := Ty.u8 }, { name := "height", ty := Ty.u8 }] }] }),
    ("Never", { kind := .enum })]

def input : ChapterInput where
  symbolicLayout _ := (1024, 1)
  inv := Inventory.of own
  order := {}
  consts x := if x == "limit" then some (.owned Ty.u64, some 9) else none
  rowPaths _ _ := []
  rowWrites _ := []
  rowOp _ := none
  constructed _ _ := none
  rowRefs _ := []
  component f := [f]
  Carried := Unit
  carries _ := []
  carriedClause _ := ("w", .rel (.cmp .eq (.lit 8 false 0) (.lit 8 false 0)))
  accessible _ _ := true
  partDepth := 2

def σ : StateSetting := input.chapterSetting

/-- The premises of the laws hold of this program. -/
theorem input_lawful : input.Lawful := by
  have every : input.inv.decls.all (fun (_, d) => decide ((d.variants.map (·.name)).Nodup ∧
      (d.fields.map (·.name)).Nodup ∧ (∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup) ∧
      (d.kind = .struct → d.variants = []))) = true := by decide +kernel
  have found (id : DeclId) (d : Decl) (h : input.inv.find? id = some d) : (d.variants.map (·.name)).Nodup ∧
      (d.fields.map (·.name)).Nodup ∧ (∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup) ∧
      (d.kind = .struct → d.variants = []) := by
    obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.1 h
    subst eq
    exact of_decide_eq_true (List.all_eq_true.1 every e (List.mem_of_find?_eq_some he))
  refine ⟨⟨own.map fun (n, d) => (bundleModule, n, d), rfl⟩, fun id d h => (found id d h).1,
    fun id d h => ⟨(found id d h).2.1, (found id d h).2.2.1⟩, fun x h => ?_,
    (fun _ op _ _ _ _ _ _ _ _ _ h => nomatch (show (none : Option String) = some op from h)),
    (fun _ op _ _ _ _ _ _ _ _ _ h => nomatch (show (none : Option String) = some op from h)),
    fun id d h => (found id d h).2.2.2⟩
  by_cases name : x = "limit"
  · subst name
    decide +kernel
  · simp [input, name] at h

def ownTy (n : String) : Ty := .named (.program bundleModule n) [] [] []
def byte (n : Int) : Owned := .int 8 false n
def full (ns : List Int) : List (Option Owned) := ns.map fun n => some (byte n)

/-- A storage value of the machine's layout, `slots` its slots. -/
def storage (len cap head : Int) (slots : List (Option Owned)) : Owned :=
  .agg false 0 (Parts.ofList [some (.int 64 false len), some (.int 64 false cap), some (.int 64 false head),
    some (.agg false 0 (Parts.ofList slots))])

def noIdx : String → Option Int := fun _ => none
def at_ (z : Int) : String → Option Int := fun _ => some z

def typed (t : Ty) (w : Owned) : Bool := σ.typed w (.owned t)
def slots (t : Ty) (w : Owned) (zs : List Int) : List (Option Nat) := zs.map (σ.slot (.owned t) w)
def measures (t : Ty) (w : Owned) : List (Option Int) :=
  ["len", "cap", "head", "pages.len", "bytes"].map fun m => σ.measure (.owned t) m w
def rows (t : Ty) (w : Owned) (sel : SRowSelection) (idx : String → Option Int := noIdx) : Option (List Nat) :=
  σ.rowSlots (.owned t) w sel idx

/-- Each offset below the length selects a slot that holds a value
(`slot_inside`, `part_present`), and none from there on (`slot_outside`). -/
def inside (t : Ty) (w : Owned) : Bool :=
  match σ.measure (.owned t) "len" w with
  | some n => (List.range (n.toNat + 2)).all fun k =>
      ((σ.slot (.owned t) w k).any fun i => (w.at? (σ.toRelSetting.slotPath (.owned t) i)).isSome) == decide (k < n.toNat)
  | none => false

/-! ## An array of constant length -/

def arrayT : Ty := Ty.prelude "Array" [Ty.u8] [.lit 3]
def array : Owned := storage 3 3 0 (full [5, 6, 7])

#guard typed arrayT array && inside arrayT array
-- Its length is the type's in every value, so no word of it moves a slot
-- (`slot_admitted`).
#guard [array, storage 1 3 0 (full [5, 6, 7]), .agg false 0 .nil].all fun w => slots arrayT w [2, 3] == [some 2, none]
#guard slots arrayT array [-1, 0, 2, 3] == [none, some 0, some 2, none]
#guard measures arrayT array == [some 3, none, none, none, none]
#guard rows arrayT array .all == some [0, 1, 2]
-- The type gives the length, also where a value that is none of its type
-- stores another.
#guard fixedLen σ (.owned arrayT) (.name "x") matches some (.lit 64 false 3)
#guard !typed arrayT (storage 2 2 0 (full [5, 6]))
#guard σ.measure (.owned arrayT) "len" (storage 7 7 0 (full [5, 6, 7])) == some 3
#guard slots arrayT (storage 7 7 0 (full [5, 6, 7])) [0, 3] == [some 0, none]
-- An element out of its range, of another width, or missing.
#guard !typed arrayT (storage 3 3 0 (full [5, 256, 7]))
#guard !typed arrayT (storage 3 3 0 [some (byte 5), some (.int 16 false 6), some (byte 7)])
#guard !typed arrayT (storage 3 3 0 [some (byte 5), none, some (byte 7)])

/-! ## A window of vacant room -/

def slotsT : Ty := Ty.prelude "Slots" [Ty.u8]
def window : Owned := storage 2 4 0 (full [5, 6] ++ [none, none])

#guard typed slotsT window && inside slotsT window
#guard slots slotsT window [0, 1, 2] == [some 0, some 1, none]
#guard measures slotsT window == [some 2, some 4, none, none, none]
#guard [SRowSelection.window "next", .window "last", .window "filled", .window "free", .all].map (rows slotsT window) ==
  [some [2], some [1], some [0, 1], some [2, 3], some [0, 1]]
#guard rows slotsT (storage 4 4 0 (full [5, 6, 7, 8])) (.window "next") == some []
#guard !typed slotsT (storage 2 4 0 (full [5, 6, 7] ++ [none]))
#guard !typed slotsT (storage 2 3 0 (full [5, 6] ++ [none, none]))
-- With a constant capacity, another capacity is no value's.
#guard typed (Ty.prelude "Slots" [Ty.u8] [.lit 4]) window && !typed (Ty.prelude "Slots" [Ty.u8] [.lit 5]) window
#guard σ.measure (.owned (Ty.prelude "Slots" [Ty.u8] [.lit 1])) "len" window == some 1

/-! ## A circular window that wraps -/

def ringT : Ty := Ty.prelude "Ring" [Ty.u8]
def ring : Owned := storage 3 4 2 [some (byte 7), none, some (byte 5), some (byte 6)]

#guard typed ringT ring && inside ringT ring
#guard slots ringT ring [0, 1, 2, 3] == [some 2, some 3, some 0, none]
#guard measures ringT ring == [some 3, some 4, some 2, none, none]
#guard [SRowSelection.window "next", .window "last", .all].map (rows ringT ring) == [some [1], some [0], some [2, 3, 0]]
-- Words that say it holds five elements in four slots give it no last one, for
-- that would be the slot of the first.
#guard rows ringT (storage 5 4 0 (full [5, 6, 7, 8])) (.window "last") == none
#guard !typed ringT (storage 5 4 0 (full [5, 6, 7, 8]))
#guard σ.slot (.owned ringT) (storage 5 4 0 (full [5, 6, 7, 8])) 0 == some 0
#guard !typed ringT (storage 3 4 1 [some (byte 7), none, some (byte 5), some (byte 6)])
-- A head past the capacity, though the elements lie where it would put them.
#guard !typed ringT (storage 3 4 6 [some (byte 7), none, some (byte 5), some (byte 6)])

/-! ## Segments, some of them empty -/

def segmentsT : Ty := Ty.prelude "Segments" [Ty.u8]
def segments : Owned := L3.segmentsMake [2, 0, 1] (byte 7)
def hollow : Owned := L3.segmentsMake [0, 0, 0] (byte 7)

#guard typed segmentsT segments && typed segmentsT hollow
#guard measures segmentsT segments == [some 3, none, none, none, none]
#guard [0, 1, 2, 3].map (fun k => rows segmentsT segments (.segment "i") (at_ k)) ==
  [some [0, 1], some [], some [2], some []]
#guard rows segmentsT segments .all == some [0, 1, 2]

/-- A run of segments of the machine's layout, `bounds` its boundaries. -/
def run (len cap head : Int) (elements bounds : List (Option Owned)) : Owned :=
  .agg false 0 (Parts.ofList [some (.int 64 false len), some (.int 64 false cap), some (.int 64 false head),
    some (.agg false 0 (Parts.ofList elements)), some (.agg false 0 (Parts.ofList bounds))])
def words (ns : List Int) : List (Option Owned) := ns.map fun n => some (.int 64 false n)

#guard run 3 3 0 (full [7, 7, 7]) (words [0, 2, 2, 3]) == segments
#guard typed segmentsT (run 3 3 0 (full [5, 6, 7]) (words [0, 2, 2, 3]))
-- The count tells of a segment only whether there is one at the position, and
-- the boundaries where it lies (`segment_admitted`).
#guard [2, 3, 4].map (fun n => rows segmentsT (run n 3 0 (full [5, 6, 7]) (words [0, 2, 2, 3])) (.segment "i") (at_ 2)) ==
  [some [], some [2], some [2]]
-- Boundaries that do not add up to the elements.
#guard rows segmentsT (run 1 1 0 (full [7]) (words [0, 2])) (.segment "i") (at_ 0) == some []
#guard !typed segmentsT (run 1 1 0 (full [7]) (words [0, 2]))
-- Boundaries that go back, do not start at zero, are of another width, are
-- none, or are not one more than the segments.
#guard [words [0, 2, 1, 3], words [1, 2, 2, 3], [0, 2, 2, 3].map fun n => some (.int 32 false n), [],
    words [0, 2, 3], words [0, 2, 2, 3, 3]].all fun bounds => !typed segmentsT (run 3 3 0 (full [5, 6, 7]) bounds)
#guard !typed segmentsT (run 2 3 0 (full [5, 6, 7]) (words [0, 2, 2, 3]))
-- An element out of its range, or missing.
#guard !typed segmentsT (run 3 3 0 (full [5, 256, 7]) (words [0, 2, 2, 3]))
#guard !typed segmentsT (run 3 3 0 [some (byte 5), none, some (byte 7)] (words [0, 2, 2, 3]))
-- Only a circular window has a head.
#guard !typed segmentsT (run 3 3 1 (full [5, 6, 7]) (words [0, 2, 2, 3]))
#guard !typed arrayT (storage 3 3 1 (full [5, 6, 7])) && !typed slotsT (storage 2 4 1 (full [5, 6] ++ [none, none]))

/-- An offset below the length of a run of segments selects a segment and no
slot, so the law `slot_inside` is of the types whose subscript selects one
element. -/
theorem segments_have_no_slot :
    σ.typed hollow (.owned segmentsT) = true ∧ (σ.element (.owned segmentsT)).isSome = true ∧
      σ.measure (.owned segmentsT) "len" hollow = some 3 ∧ (σ.slot (.owned segmentsT) hollow 1).isSome = false ∧
      σ.selectsElement (.owned segmentsT) = false := by
  decide +kernel

#guard [arrayT, slotsT, ringT].all fun t => σ.selectsElement (.owned t)

/-! ## Pages -/

/-- An element of 1024 bytes, four of which fill a page [OP-13]. -/
def pagedT : Ty := Ty.prelude "Paged" [Ty.prelude "Array" [Ty.u64] [.lit 128]]
def paged : Owned := storage 5 8 0 []

#guard measures pagedT paged == [some 5, some 8, none, some 2, none]
#guard [0, 1, 2, -1].map (fun k => rows pagedT paged (.page "i") (at_ k)) ==
  [some [0, 1, 2, 3], some [4], some [], none]
#guard rows slotsT window (.page "i") (at_ 0) == none

def symbolicPaged : Ty := Ty.prelude "Paged" [Ty.prelude "Array" [Ty.u8] [.param 0]]
def symbolicWindow (n : Nat) := storage n n 0 (List.replicate n (some array))

def pageCases (i : ChapterInput) (five : Nat) : Bool :=
  [0, 1, 5].all (fun n =>
    let w := symbolicWindow n
    i.typed w (.owned symbolicPaged) &&
      i.measureNat (.owned symbolicPaged) "pages.len" w == some (if n == 5 then five else n)) &&
  i.measureNat (.owned pagedT) "pages.len" paged == some 2 &&
  [0, 1, 2].map (fun k => i.chapterSetting.rowSlots (.owned pagedT) paged (.page "i") (at_ k)) ==
    [some [0, 1, 2, 3], some [4], some []]

#guard input.cells.pageSize symbolicPaged == 0
#guard typed symbolicPaged (symbolicWindow 5)
#guard pageCases { input with symbolicLayout := fun _ => (1024, 1) } 2
#guard pageCases { input with symbolicLayout := fun _ => (2048, 1) } 3

/-! ## What a state derives of two measures of one value

The bounds of [TYPE-12, STATE-2] relate measures of the same value. -/

def measureOf (m : String) : Term := .measure (.name "w") m
def number (z : Int) : Term := .lit 64 false z
/-- The entry of a function of `w` and `i` that requires `r`. -/
def entered (t : Ty) (r : Rel) : State σ :=
  stateAtEntry σ
    { fn := "f", params := [("w", .owned t, false), ("i", .owned Ty.u64, false)], ctx := {},
      contract := { params := ["w", "i"], result := "result", requires := [.rel r], ensures := [] } }
def derived (st : State σ) (r : Rel) : Bool :=
  st.WellFormed && ObligationProblem.derives st (.holds .localInvariant 0 (.rel r) none)

def below (t : Ty) : State σ := entered t (.cmp .lt (.name "i") (measureOf "len"))
def nonempty : State σ := entered pagedT (.cmp .le (number 1) (measureOf "len"))

#guard derived (below slotsT) (.cmp .lt (.name "i") (measureOf "len"))
#guard derived (below (Ty.prelude "Slots" [Ty.u8] [.lit 4])) (.cmp .lt (.name "i") (measureOf "cap"))
#guard derived (below slotsT) (.cmp .lt (.name "i") (measureOf "cap"))
#guard derived (below pagedT) (.cmp .lt (.name "i") (measureOf "cap"))
#guard derived (entered ringT (.cmp .lt (.name "i") (measureOf "head"))) (.cmp .lt (.name "i") (measureOf "cap"))
def belowCap : State σ := entered slotsT (.cmp .lt (.name "i") (measureOf "cap"))
#guard derived belowCap (.cmp .lt (.name "i") (measureOf "cap")) &&
  !derived belowCap (.cmp .lt (.name "i") (measureOf "len"))
#guard derived nonempty (.cmp .le (number 0) (measureOf "pages.len"))
#guard derived nonempty (.cmp .le (number 1) (measureOf "pages.len"))
#guard derived nonempty (.cmp .le (measureOf "pages.len") (measureOf "len"))
#guard derived (entered pagedT (.cmp .eq (measureOf "len") (number 0))) (.cmp .eq (measureOf "pages.len") (number 0))

/-! ## A struct and an enum -/

def pairT : Ty := ownTy "Pair"
def pair : Owned := .agg false 0 (Parts.ofList [some (storage 2 2 0 (full [5, 6])), some (.int 16 false 300)])

#guard typed pairT pair
#guard σ.field (.owned pairT) "tail" matches some (1, .owned (.int 16 false))
#guard (σ.field (.owned pairT) "len").isNone && (σ.field (.owned arrayT) "len").isNone
#guard (σ.partSteps (.owned pairT)).map (·.1) == [.field "head", .field "tail"]
#guard !typed pairT (.agg true 0 (Parts.ofList [some (storage 2 2 0 (full [5, 6])), some (.int 16 false 300)]))
#guard !typed pairT (.agg false 1 (Parts.ofList [some (storage 2 2 0 (full [5, 6])), some (.int 16 false 300)]))
#guard !typed pairT (.agg false 0 (Parts.ofList [some (storage 2 2 0 (full [5, 256])), some (.int 16 false 300)]))
#guard !typed pairT (.agg false 0 (Parts.ofList [some (storage 2 2 0 (full [5, 6])), none]))

def shapeT : Ty := ownTy "Shape"
def shape : Owned := .agg false 1 (Parts.ofList (full [3, 4]))

#guard typed shapeT shape && typed shapeT (.agg false 0 .nil)
#guard σ.variants (.owned shapeT) == some ["Dot", "Rect"] && σ.variants (.owned pairT) == none
#guard σ.payloadField (.owned shapeT) "Rect" "height" matches some (1, .owned (.int 8 false))
#guard (σ.payloadField (.owned shapeT) "Dot" "height").isNone
#guard !typed shapeT (.agg false 2 .nil) && !typed shapeT (.agg false 0 (Parts.ofList (full [3, 4])))
#guard !typed (ownTy "Never") (.agg false 0 .nil)
#guard σ.variants σ.truth == some ["False", "True"] && σ.typed (Owned.bool true) σ.truth
#guard typed (Ty.prelude "Box" [slotsT]) (.agg true 0 (Parts.ofList [some window]))
#guard !typed (Ty.prelude "Box" [slotsT]) (.agg false 0 (Parts.ofList [some window]))

/-! ## A key set -/

def keys : Owned := Prelude.KeySet.owned { capacity := 4, bytes := 64, keys := [[], [1, 2]] }

#guard typed keySetTy keys && measures keySetTy keys == [some 2, none, none, none, some 64]
#guard ["len", "bytes"].all fun m => σ.measure (.owned keySetTy) m keys == Prelude.KeySet.measure keys m

/-! ## The cells over modes judge a scalar as the type's cells do -/

#guard fitsTy input.cells.overModes (.owned Ty.u8) (byte 5) && !fitsTy input.cells.overModes (.owned Ty.u8) (byte 256)
#guard !fitsTy input.cells.overModes (.owned Ty.u8) (.int 16 false 5)
#guard !fitsTy input.cells.overModes (.ref (.one Ty.u8)) (byte 5)

/-! ## Two values that hold the same variants and integers (`equal_values`) -/

/-- Without its premise that the type is an equality type the law fails at a
float: `1.0` is no value equal to itself there. -/
theorem float_not_equal :
    σ.typed (.float 32 0x3F800000) (.owned (.float 32)) = true ∧ σ.isEquality (.owned (.float 32)) = false ∧
      eqValue (.float 32 0x3F800000) (.float 32 0x3F800000) = false := by
  decide +kernel

-- A NaN has one encoding.
#guard typed (.float 32) (.float 32 0x7FC00000) && !typed (.float 32) (.float 32 0x7FC00001)

/-- Without its premise that no part has elements it fails at two arrays, whose
elements no step into a field reaches. -/
theorem array_not_equal :
    σ.typed array (.owned arrayT) = true ∧ σ.typed (storage 3 3 0 (full [5, 6, 8])) (.owned arrayT) = true ∧
      σ.isEquality (.owned arrayT) = true ∧ (σ.element (.owned arrayT)).isSome = true ∧
      (σ.partSteps (.owned arrayT)).isEmpty = true ∧ eqValue array (storage 3 3 0 (full [5, 6, 8])) = false := by
  decide +kernel

/-! ## A constant -/

#guard σ.constBounds "limit" == some (9, 9) && σ.constBounds "other" == none

end ChapterSettingCases

namespace ChapterSettingCases.Measured
open Kernel ObligationProblem

def bad := storage 2 1 0 (full [5])
def place (x : String) : Place := ⟨.binding ([], 0) x, []⟩
def p := place "p"
def obj := place "obj"
def arrival : ArrivalAt σ :=
  let s : Store := { roots := [(p.root, .ref obj), (obj.root, .owned window)] }
  { store := s, entry := s, history := [⟨p.root, [obj], ⟨none, []⟩, true⟩], took := fun _ => none,
    place := fun x => some (if x == "p^" then obj else place x) }
def vals (w : Owned) : SValuation :=
  ⟨fun x => some (if x == "cur" then w else window), fun _ => none, fun _ => none, arrival.place⟩
def byRef (m : String) := Term.measure (.deref (.name "p")) m
def sig : EntrySig σ :=
  { fn := "g", params := [("p", .ref (.one slotsT), true)], ctx := {},
    contract := { params := ["p"], result := "result", requires := [.rel (.cmp .le (number 1) (byRef "len"))], ensures := [] } }
def current :=
  ((entryRoots σ sig).addNode "cur" (.ver .base) (.owned slotsT)).setRoot "p^" "cur"
def reused := current.readMeasured "old" "p^" [] "len"
def covered (s : State σ) (w : Owned) :=
  (checkCovers σ s arrival (vals w) fun _ => "").problems.isEmpty
def step : Act σ := .measureAt "k" "p^" [] "len"

-- A symbolic version can agree on the observed word alone.
#guard reused.WellFormed && step.formedIn reused && formalValid reused arrival "p^" &&
  reused.measureKnown "p^" [] "len" && !reused.measureKnown "p^" [] "cap" && covered reused bad
#guard (reused.perform step).canon (reused.measuredName "k") == "old"
#guard covered (reused.perform step) window && !covered (reused.perform step) bad
#guard (plainMeasures (reused.perform step).facts).contains ("old", "cap")
#guard (plainMeasures (current.perform step).facts).contains (current.measuredName "k", "cap")

-- An explicit extent reads the selected window's length at formation.
def formed := current.formRef "r" "p^" [] (.ref (.one slotsT)) (some (number 2))
#guard (plainMeasures formed.facts).contains (formed.canon (current.formationTarget "r"), "cap")

-- A page-count fact alone must enqueue the two other words on the same node.
def pageReads :=
  let st := ({} : State σ).addNode "w" (.val .own) (.owned pagedT)
  (st.addFact "pages" [] (.rel (.paired (measureOf "pages.len") (measureOf "pages.len"))) .call).readMeasures
#guard (pageReads.measureValue? "w" "pages.len").isSome
#guard (pageReads.measureValue? "w" "len").isSome && (pageReads.measureValue? "w" "cap").isSome

def raw := ({} : State σ).addNode "w" (.val .own) (.owned slotsT)
def goal := Rel.cmp .le (measureOf "len") (measureOf "cap")
def seen := [Rel.paired (measureOf "len") (measureOf "len"), Rel.paired (measureOf "cap") (measureOf "cap")]
def contradictory :=
  (raw.addFact "a" [] (.rel (.cmp .eq (measureOf "len") (number 2))) .call).addFact "b" []
    (.rel (.cmp .eq (measureOf "cap") (number 1))) .call

#guard !typed slotsT bad && raw.WellFormed && contradictory.WellFormed
#guard !derivesValues raw [] (seen.map Stated.rel) (.rel goal) [] ["w"]
#guard derivesValues raw ["w"] (seen.map Stated.rel) (.rel goal)
#guard !derivesValues contradictory [] [] (.rel (.cmp .eq (number 0) (number 1))) [] ["w"]

def pages := entryRoots σ
  { fn := "pages", params := [("p", .ref (.one pagedT), true), ("q", .ref (.one pagedT), true)], ctx := {},
    contract := { params := ["p", "q"], result := "result", requires := [], ensures := [] } }
def pageBound (x : String) := Stated.rel (.cmp .le (byRef "pages.len") (.measure (.deref (.name x)) "cap"))
#guard pages.WellFormed && !derivesHeld pages [] (pageBound "q")
#guard derivesHeld pages [] (pageBound "p")

def scopedBound (entry : Bool) (x : String) : Stated :=
  let base := fun y => Term.deref (if entry then .entry (.name y) else .name y)
  .range {
    name := "pages", binders := [], guards := [.cmp .eq (number 0) (number 0)],
    concl := [.cmp .le (.measure (base "p") "pages.len") (.measure (base x) "cap")] }

def scopedReads (entry : Bool) :=
  let g := scopedBound entry "p"
  let us := g.readUses
  let hs := heldIn pages us (fun _ _ _ => false) [] g
  let base := Term.deref (if entry then .entry (.name "p") else .name "p")
  let reads := hs.flatMap Stated.readUses
  reads.all (sourced pages us) && reads.any (fun u => u.term.beq (.measure base "len")) &&
    !reads.any (fun u => u.term.beq base)

#guard scopedReads false && scopedReads true
#guard derivesHeld pages [] (scopedBound false "p") && !derivesHeld pages [] (scopedBound false "q")
#guard derivesHeld pages [] (scopedBound true "p") && !derivesHeld pages [] (scopedBound true "q")

-- Exercise the walk directly with duplicate seeds. The index's page count
-- is discovered only when the outer page relation repeats its base.
def indexedWork : Bool :=
  let outer := Term.index (.deref (.name "a")) (byRef "pages.len")
  let todo := [(outer, "pages.len"), (outer, "pages.len")]
  let base := fun _ : Term => some (MT.owned pagedT)
  let n := measureWork σ base todo
  match measureClosure (heldMeasureVisit σ base) n [] todo with
  | .error _ => false
  | .ok visits =>
    let reached := fun t => ["pages.len", "len", "cap"].all fun m =>
      visits.any fun item => item.1.1.beq t && item.1.2 == m
    decide (todo.length + (visits.flatMap fun item => item.2.next).length ≤ n) &&
      visits.length == 6 && reached outer && reached (.deref (.name "p"))

#guard indexedWork

-- A missing version must be requested. Revisiting the same read does not
-- duplicate its relations. A made-only base does not enqueue capacity.
def walk (typedNames : List String) : Bool :=
  let env : Env σ := { st := raw, typed := typedNames, made := ["w"] }
  let todo := [ (Term.name "w", "len"), (Term.name "w", "len") ]
  let tr := fun e => allMeasures e { needs := true } todo
  match tr env, tr (settle tr 64 env) with
  | .error (.ver _), .ok visits =>
    visits.map (fun v => v.1.2) == (if typedNames.isEmpty then ["len"] else ["len", "cap"])
  | _, _ => false

#guard walk [] && walk ["w"]
#guard (neededMeasures [Term.index (.name "w") (number 0)]).map Prod.snd == ["len"]

-- The joined version reads only the chosen input. Repeat the read through
-- the same reference so the second source has to be the first one's node.
def joinedRead (links : Bool) (choice : Nat) (inactive : Option Owned) : Bool :=
  let cfg : StateSetting := { σ with measureLink := if links then σ.measureLink else fun _ _ => .none }
  let start : State cfg := { joins := [([], "J", [0, 1])] }
  let left := start.addNode "left" (.ver .base) (.owned slotsT)
  let both := left.addNode "right" (.ver .base) (.owned slotsT)
  let joined := (both.addNode "now" (.ver (.joined "J" ["left", "right"])) (.owned slotsT)).setRoot "w" "now"
  let ref := joined.formRef "r" "w" [] (.ref (.one slotsT)) none
  let once := ref.perform (.measureThrough "one" "r" [] "len")
  let twice := once.perform (.measureThrough "two" "r" [] "len")
  let selected := if choice == 0 then "left" else "right"
  let v : SValuation := {
    base := fun x => if x == selected then some window else inactive,
    own := fun _ => none, took := fun _ => some choice, place := fun x => some (place x) }
  let src := ref.measuredName "one"
  let memo := evalAll cfg v twice
  twice.WellFormed && twice.canon (once.measuredName "two") == src &&
    contentValue memo src == some window && contentValue memo (twice.canon "two") == some (.int 64 false 2) &&
    (plainMeasures twice.facts).contains (src, "cap") == links

#guard [0, 1].all fun choice => [none, some (byte 7)].all fun inactive =>
  joinedRead false choice inactive && joinedRead true choice inactive

end ChapterSettingCases.Measured

namespace ChapterSettingCases.PageImplications
open Kernel ObligationProblem

-- TYPE-12 gives both directions of emptiness. OP-13's physical page
-- length supplies no exact page count to the derivation at length five.
def counted (n : Int) := entered pagedT (.cmp .eq (measureOf "pages.len") (number n))
#guard derived (counted 0) (.cmp .eq (measureOf "len") (number 0))
#guard derived (counted 1) (.cmp .le (number 1) (measureOf "len"))
#guard (counted 1).WellFormed && !derived (counted 1) (.cmp .eq (measureOf "len") (number 1))
#guard !derived (entered pagedT (.cmp .eq (measureOf "len") (number 5)))
  (.cmp .eq (measureOf "pages.len") (number 2))

-- REL-4 requires the tag of this exact referent for its payload.
def choiceInput := { input with inv := Inventory.of [
  ("Choice", { kind := .enum, variants := [{ name := "Empty" },
    { name := "Full", fields := [{ name := "items", ty := pagedT }] }] })] }
def choices := entryRoots choiceInput.chapterSetting
  { fn := "choices", params := ["p", "q"].map (fun x => (x, .ref (.one (ownTy "Choice")), true)),
    ctx := {}, contract := { params := ["p", "q"], result := "result", requires := [], ensures := [] } }
def tag (x : String) := Stated.rel (.isV (.deref (.name x)) false "Full")
def items := Term.payload (.deref (.name "p")) "Full" "items"
def bound := Stated.rel (.cmp .le (.measure items "pages.len") (.measure items "cap"))
#guard choices.WellFormed && derivesHeld choices [tag "p"] bound
#guard !derivesHeld choices [tag "q"] bound && !derivesHeld choices [] bound

end ChapterSettingCases.PageImplications
