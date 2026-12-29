import Whitefoot.StateProof.MeasureInputs
import Whitefoot.ObligationProblem.HeldProof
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
  inv := Inventory.of own
  order := {}
  consts x := if x == "limit" then some (.owned Ty.u64, some 9) else none
  rowPaths _ _ := []
  rowWrites _ := []
  rowOp _ := none
  rowStored _ _ := none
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
      (d.fields.map (·.name)).Nodup ∧ ∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup)) = true := by decide +kernel
  have found (id : DeclId) (d : Decl) (h : input.inv.find? id = some d) : (d.variants.map (·.name)).Nodup ∧
      (d.fields.map (·.name)).Nodup ∧ ∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup := by
    obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.1 h
    subst eq
    exact of_decide_eq_true (List.all_eq_true.1 every e (List.mem_of_find?_eq_some he))
  refine ⟨⟨own.map fun (n, d) => (bundleModule, n, d), rfl⟩, fun id d h => (found id d h).1,
    fun id d h => (found id d h).2, fun x h => ?_,
    (fun _ op _ _ _ _ _ _ _ _ _ h => nomatch (show (none : Option String) = some op from h)),
    (fun _ op _ _ _ _ _ _ _ _ _ h => nomatch (show (none : Option String) = some op from h))⟩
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

namespace ChapterSettingCases.Probe
open Kernel ObligationProblem

/-- Only the change under test, for Slots with runtime capacity. -/
def setting (cross : Bool) : StateSetting :=
  { σ with measureFacts := fun ty m x y =>
      if cross && m == "len" && σ.hasMeasure ty "cap" then [.cmp .le y (.measure x "cap")]
      else σ.measureFacts ty m x y }

def bad := storage 2 1 0 (full [5])
def goal := Rel.cmp .le (measureOf "len") (measureOf "cap")
def seen := [Rel.paired (measureOf "len") (measureOf "len"), Rel.paired (measureOf "cap") (measureOf "cap")]
def raw (cross : Bool) : State (setting cross) :=
  ({} : State (setting cross)).addNode "w" (.val .own) (.owned slotsT)
def value (w : Owned) : SValuation := ⟨fun _ => none, fun _ => some (.owned w), fun _ => none, fun _ => none⟩
def checkRaw (cross : Bool) (w : Owned) :=
  let s := raw cross
  let f := frameOf (setting cross) s (evalAll (setting cross) (value w) s) {} {} []
  (s.WellFormed, seen.map (evalRel (setting cross).toRelSetting f), evalRel (setting cross).toRelSetting f goal,
    derivesValues s [] (seen.map Stated.rel) (.rel goal) [] ["w"],
    derivesValues s ["w"] (seen.map Stated.rel) (.rel goal))
#guard !typed slotsT bad && typed slotsT window
#guard checkRaw false bad == (true, [some true, some true], some false, false, false)
#guard checkRaw true bad == (true, [some true, some true], some false, true, true)
#guard checkRaw true window == (true, [some true, some true], some true, true, true)

def place (x : String) : Place := ⟨.binding ([], 0) x, []⟩
def p := place "p"
def obj := place "obj"
def arrival (cross : Bool) : ArrivalAt (setting cross) :=
  let s : Store := {roots := [(p.root, .ref obj), (obj.root, .owned window)]}
  {store := s, entry := s, history := [⟨p.root, [obj], ⟨none, []⟩, true⟩], took := fun _ => none,
   place := fun x => some (if x == "p^" then obj else place x)}
def vals (w : Owned) : SValuation :=
  ⟨fun x => some (if x == "cur" then w else window), fun _ => none, fun _ => none, (arrival false).place⟩
def byRef (m : String) := Term.measure (.deref (.name "p")) m
def sig (cross : Bool) : EntrySig (setting cross) :=
  {fn := "g", params := [("p", .ref (.one slotsT), true)], ctx := {},
   contract := {params := ["p"], result := "result", requires := [.rel (.cmp .le (number 1) (byRef "len"))], ensures := []}}
def base (cross : Bool) :=
  let s := entryRoots (setting cross) (sig cross)
  let t := (s.addNode "cur" (.ver .base) (.owned slotsT)).setRoot "p^" "cur"
  t.readMeasured "old" "p^" [] "len"
def covered (cross : Bool) (s : State (setting cross)) (w : Owned) :=
  (checkCovers (setting cross) s (arrival cross) (vals w) fun _ => "").problems.isEmpty
def trial (cross : Bool) (w : Owned) :=
  let s := base cross
  let act : Act (setting cross) := .measureAt "k" "p^" [] "len"
  let t := s.perform act
  let memo := evalAll (setting cross) (vals w) t
  (s.WellFormed, act.formedIn s, s.measureKnown "p^" [] "len", s.measureKnown "p^" [] "cap",
    formalValid s (arrival cross) "p^", covered cross s w, t.canon (s.measuredName "k"),
    (t.nodes.filter fun n => !s.has n.name).map fun n => (n.name, (contentIn memo n.name).any fun h =>
      typedHeld (setting cross) h n.ty), covered cross t w, plainMeasures t.facts)
#eval (throw (IO.userError (reprStr (trial false bad))) : IO Unit)
#eval (throw (IO.userError (reprStr (trial true bad))) : IO Unit)
#eval (throw (IO.userError (reprStr (trial true window))) : IO Unit)

def formalGoal := Rel.cmp .le (byRef "len") (byRef "cap")
def formalTest (cross : Bool) :=
  let s := base cross
  let hs := [Stated.rel formalGoal]
  let ps := [Stated.rel (.cmp .lt (number 0) (byRef "len"))]
  let g := Stated.rel (.cmp .lt (number 0) (byRef "cap"))
  (derivesHeld s ps g, derivesStated s hs ps g, derivesHeld s [] (.rel formalGoal))
#eval (throw (IO.userError (reprStr (formalTest false))) : IO Unit)
#eval (throw (IO.userError (reprStr (formalTest true))) : IO Unit)
end ChapterSettingCases.Probe

namespace ChapterSettingCases.Probe
open Kernel ObligationProblem
def sourceTest :=
  let s := base false
  let ps := [Stated.rel (.cmp .lt (number 0) (byRef "len"))]
  let g := Stated.rel (.cmp .lt (number 0) (byRef "cap"))
  let us := (ps ++ [g]).flatMap Stated.readUses
  let before := heldIn s us (fun hs ks => asks s us ps (hs ++ ks)) [] (.rel (.cmp .lt (number 0) (byRef "len")))
  let hs := (ps ++ [g]).foldl (heldIn s us fun hs ks => asks s us ps (hs ++ ks)) []
  let t := Term.deref (.name "p")
  ((heldType s us (asks s us ps) [] [] t).isSome,
    derivesFrom s us ps hs g, derivesFrom s us ps (hs ++ [.rel formalGoal]) g,
    derivesFrom s us ps (before ++ [.rel formalGoal]) (.rel formalGoal))
#eval (throw (IO.userError (reprStr sourceTest)) : IO Unit)
def noLayout := Ty.prelude "Paged" [Ty.prelude "Array" [Ty.u8] [.param 0]]
def one := storage 1 1 0 [some array]
#eval (throw (IO.userError (reprStr (typed noLayout one, input.cells.pageSize noLayout, measures noLayout one))) : IO Unit)

def only (cross fact : Bool) :=
  let s := raw cross
  let len := measureOf "len"
  let cap := measureOf "cap"
  let a := Rel.cmp .eq len (number 2)
  let b := Rel.cmp .eq cap (number 1)
  let c := Rel.cmp .eq (number 0) (number 1)
  let withFacts := (s.addFact "a" [] (.rel a) .call).addFact "b" [] (.rel b) .call
  if fact then (withFacts.WellFormed, derivesValues withFacts [] [] (.rel c) [] ["w"])
  else (s.WellFormed, derivesValues s [] [] (.rel (.truth2 .bor (.cmp .ne len (number 2)) goal)) [] ["w"])
#eval (throw (IO.userError (reprStr ([false,true].map fun b => (only b true, only b false)))) : IO Unit)
end ChapterSettingCases.Probe

namespace Kernel.StateProof
theorem probeOld {σ : StateSetting} {st : State σ} {v : SValuation} {x ver : String} {path : SPath}
    {ty : σ.Ty} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (read : Bounds.ReadsAt st ver path (st.canon x)) (type : st.tyOf ver = some ty)
    (base : ∀ u, contentValue (evalAll σ v st) ver = some u → σ.typed u ty = true)
    {w : Owned} (held : contentIn (evalAll σ v st) (st.canon x) = some (.owned w)) :
    ValueTyped st v x := by
  obtain ⟨_, ⟨⟨n, mem, name, rfl, _⟩, _⟩, fits⟩ := reads_at_typed laws wf read type base held
  exact ValueActs.named_typed wf mem name (by rw [name]; exact held) fits
end Kernel.StateProof

namespace Kernel.ObligationProblem
theorem probeHeld {σ : StateSetting} {st : State σ} {f : RelFrame σ.toRelSetting} {v : SValuation}
    {us : List ReadUse} (laws : StateLaws σ) (hm : ModelsUnder σ st f v) (hsrc : FrameSources σ st v f us)
    {ask : List Stated → Stated → Bool} (hask : AskSound f ask) {bs : List Binder} {gs : List Rel}
    (hbs : ReadMapProof.eachTuple σ.toRelSetting (fun _ => True) f bs) (t : Term) (ty : σ.Ty)
    (ht : heldType st us ask bs gs t = some ty) :
    InScope f bs gs fun g => ∃ w, σ.typed w ty = true ∧ ∀ m z, σ.measure ty m w = some z →
      evalVal σ.toRelSetting g (.measure t m) = some (.int z) := by
  refine (heldType_held laws hm hsrc hask hbs t ty ht).mono fun g hg => ?_
  obtain ⟨_, s, q, e, w, hr, ho, fit⟩ := hg
  refine ⟨w, fit, fun m z hz => ?_⟩
  have same : (Cursor.place s q).measure σ.toRelSetting ty m = some z := by
    show (Cursor.place s q).value?.bind (σ.measure ty m) = some z
    rw [StateProof.Frozen.place_value, ho]
    exact hz
  simp only [evalVal, hr, same, Option.map_some]
end Kernel.ObligationProblem

namespace ChapterSettingCases.Probe
open Kernel ObligationProblem
def fromGoal (cross typedBase : Bool) :=
  let s := raw cross
  let E := envOf s (if typedBase then ["w"] else []) ["w"] [] [] false (.rel goal)
  match measureFactsTr E [(.name "w", "len")] with
  | .ok xs => some xs.length
  | .error _ => none
#eval (throw (IO.userError (reprStr ([false,true].map fun c => (fromGoal c false, fromGoal c true)))) : IO Unit)
end ChapterSettingCases.Probe

namespace Kernel.ObligationProblem
open StateProof
theorem probeTr {σ : StateSetting} {E : Env σ} {C : Ctx} {f : RelFrame σ.toRelSetting} {I : Der.Interp}
    {r : Res σ} {t : Term} {n : Nat} {p : List Der.Step} {ty : σ.Ty}
    (laws : StateLaws σ) (R : Reading E C f I) (tr : termTr E C t = .ok r)
    (sh : r.shape = .at n p ty) (typed : r.typed = true)
    {m : String} (has : HasMeasure f (t,m)) :
    ∃ w, σ.typed w ty = true ∧ ∀ k z, σ.measure ty k w = some z →
      evalVal σ.toRelSetting f (.measure t k) = some (.int z) := by
  obtain ⟨z, hz⟩ := has
  dsimp only at hz
  rw [rel_evalVal_measure] at hz
  obtain ⟨⟨c, ty', e⟩, hrd⟩ := read_of_measure hz
  rw [hrd] at hz
  obtain ⟨plain, rfl, val⟩ := ((termTr_den laws R t r tr).part sh).read _ _ _ hrd
  obtain ⟨z', measured, _⟩ := rel_map_some (show (c.measure σ.toRelSetting ty' m).map Val.int = some (.int z) from hz)
  have eq : ∀ k, c.measure σ.toRelSetting ty' k = c.value?.bind (σ.measure ty' k) := by
    rcases plain with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro k <;> rfl
  rw [eq] at measured
  obtain ⟨w, hw, _⟩ := rel_bind_some measured
  exact ⟨w, (val w hw).2.2 typed, fun k j hj => by simp only [evalVal, hrd, eq, hw, Option.bind_some, hj, Option.map_some]⟩
end Kernel.ObligationProblem
