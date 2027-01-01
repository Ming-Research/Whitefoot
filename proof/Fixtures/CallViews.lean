import Whitefoot.DescribeProof.WaysKept.Slots
import Whitefoot.StateProof.CallWrites
import Whitefoot.StateProof.Entry
import Fixtures.StateCounterexamples
import Fixtures.CallsTesting
import Fixtures.DeclaredPlaces
import Fixtures.WindowLaws

/-!
# One call as chapter 9 and as the states judge it

EFF-5 is judged of a call on chapter 9's view of the callee
(`eff5Check`). The arrival at the callee's entry asks the same of the store,
on the symbolic code's view (`comparedApart`). Each section has a call that
both judge, and what makes the two answers agree or differ.
-/

namespace CallViews

open Kernel

/-! ## A view that leaves out a write

`shift` reads through `a` and writes through `b`, and a call passes one place
for both. Chapter 9 refuses the call on the row the source writes. A view of
the function without its write accepts it, and the places the callee reads and
writes are one. -/
namespace DroppedWrite

open Probe.Calls

def text : String := DeclaredPlaces.program
  "fn shift(a: &u64, b: &u64) -> made: u64 reads(a), writes(b) {\n  set b^ = a^;\n  return 1_u64;\n}\n\n" []

/-- Whether the places `shift`'s row names are apart at an entry that passes
the bindings `x` and `y`; none where the source does not read. -/
def apart (x y : String) : Option Bool :=
  (DeclaredPlaces.treeOf text).bind fun tree =>
    let σ := Fixture.sourceStateSettingOf (Fixture.typeDeclsOf tree)
    let sp := DeclaredPlaces.declaredParams tree none
    ((readSource tree).fn? "shift").bind fun f => (sp.entry f).map fun sig =>
      comparedApart σ sig (StateProbe.storeOf [("one", StateProbe.o 1), ("two", StateProbe.o 2)])
        ((sig.params.zip [x, y]).map fun (p, at_) =>
          { name := p.1, root := RelProbe.rootOf p.1, held := .ref (StateProbe.pl at_), ty := p.2.1 })

/-- `shift`'s boundary in chapter 9's view, with this row. -/
def shift (row : EffRow) : Boundary FTy Clause := bnd [refP "a" .u64, refP "b" .u64] row

def written : EffRow := [ent .reads "a" [], ent .writes "b" []]

def call (x y : String) : CallSite := { callee := "shift", args := [.ref [loc x], .ref [loc y]] }

#guard apart "one" "two" == some true
#guard (eff5Check (overlapAt []) (shift written) (call "one" "two")).isNone
#guard apart "one" "one" == some false
#guard (eff5Check (overlapAt []) (shift written) (call "one" "one")).isSome
-- Without the write the check accepts, and the states' view refuses still.
#guard (eff5Check (overlapAt []) (shift [ent .reads "a" []]) (call "one" "one")).isNone

end DroppedWrite

/-! ## A length beside an element

`grow` reads an element through `a` and adds one through `b`: its row is
`reads(a[i]), writes(b.next), writes(b.len)`. A call passes one window for
both, and the state proves `i < w.len`. A measure overlaps no slot [WIN-2], and
the new element's slot is no other's, so both accept. In the store the
lookup of element `i` reads the word the length is in, which takes no part in
the comparison of the arguments (`ComparedPart.compatible`) nor, but for
whether it admits `i`, in that of a call's writes (`protectedApart`).

The two agree to refuse once the row also reads `a.len`, as the row of a
function does that proves the bound from the length. -/
namespace LengthBesideElement

open Probe.Calls RelProbe StateProbe StateCounter

def next : RowRegion := { path := [], selection := .window "next" }
def last : RowRegion := { path := [], selection := .window "last" }
def filled : RowRegion := { path := [], selection := .window "filled" }
def first : RowRegion := { path := [], selection := .window "first" }
def len : RowRegion := { path := [], selection := .measure "len" }
def element : RowRegion := { path := [.index "i"] }

/-- The slots of a window part, `n` being the length. -/
def partSlots (n : Nat) : String → Option (List Nat)
  | "next" => some [n + 1]
  | "last" => if n = 0 then none else some [n]
  | "filled" => some ((List.range n).map (· + 1))
  | "first" => some [1]
  | _ => none

/-- Windows whose word 0 is the length, the slots after it. `grow` reads
through `a` what `shown` lists. `place_back` is the prelude's operation table
row, whose `next` is the one slot; `resize` writes the length alone, and
`put_first` element 0. -/
def windows (shown : List RowRegion) : StateSetting :=
  { IndexSupport.layout with
    rowPaths := fun fn x => if fn == "grow" && x == "a" then shown else []
    rowOp := fun fn => if fn == "place_back" then some fn else none
    rowWrites := fun fn => match fn with
      | "grow" => [("b", next), ("b", len)]
      | "place_back" => [("window", next), ("window", len)]
      | "resize" => [("window", len)]
      | "put_first" => [("window", first)]
      | _ => []
    rowSlots := fun ty w sel idx => match sel with
      | .window p => (IndexSupport.lengthWord w).bind fun n => partSlots n.toNat p
      | sel => WriteGaps.everySlot IndexSupport.layout.toRelSetting ty w sel idx }

def window : T := T.arr u64

/-- What `grow` reads through `a`: an element, and the length where `reads`
says so. -/
def shows (reads : Bool) : List RowRegion := element :: if reads then [len] else []

def sig (shown : List RowRegion) : EntrySig (windows shown) :=
  { fn := "grow", params := [("a", T.ref window, true), ("b", T.ref window, true), ("i", u64, false)],
    ctx := { params := [("a", T.ref window), ("b", T.ref window), ("i", u64)] },
    contract := { params := ["a", "b", "i"], result := "out", requires := [], ensures := [] } }

/-- `grow` entered with the position `i` of a window of one element, and room
for another. -/
def entered (shown : List RowRegion) (i : Int := 0) : ArrivalAt (windows shown) :=
  let s := storeOf [("w", .owned (projV [1, 3, 7])), ("a", .ref (pl "w")), ("b", .ref (pl "w")), ("i", o i)]
  { store := s, entry := s, history := ([] : List Root), took := fun _ => none,
    place := fun r => some (pl (if r == "a^" || r == "b^" then "w" else r)) }

/-- Whether the places `grow`'s row names are apart at the entry. -/
def apart (reads : Bool) : Bool :=
  comparedApart (windows (shows reads)) (sig (shows reads)) (entered (shows reads)).entry
    (entryFrame _ (sig (shows reads)) (entered (shows reads))).roots

/-- `grow`'s boundary in chapter 9's view, and the call. -/
def grow (reads : Bool) : Boundary FTy Clause :=
  bnd [refP "a", refP "b", valP "i"] ([ent .reads "a" [.index "i"]] ++
    (if reads then [ent .reads "a" [.measure "len"]] else []) ++
    [ent .writes "b" [.part .next], ent .writes "b" [.measure "len"]])

def call : CallSite :=
  { callee := "grow", args := [.ref [loc "w"], .ref [loc "w"], .byValue false none [] "i"] }

/-- OWN-7's judgment at the call, with the length a word before the slots,
where the state proves `i < w.len` or does not. -/
def judged (below : Bool) : OverlapAt FTy :=
  { overlapAt [] with
    pr := fun q => match q with
      | .ltLen k base => below && k == symIx "i" && base == ⟨.binding "w", []⟩
      | _ => false
    resolve := fun p => some (.path ⟨p.root, p.steps.map fun s => match s with
      | .measure "len" => .measure Layout.len
      | s => stepOf s⟩) }

#guard (eff5Check (judged true) (grow false) call).isNone
#guard (eff5Check (judged false) (grow false) call).isSome
#guard (eff5Check (judged true) (grow true) call).isSome
#guard !apart true
#guard apart false

/-! In `grow`, `place_back(window: &b, ..)` writes both places in one row, and
both are apart from what `a` protects: of the length the lookup of `a[i]` takes
only that it admits `i`. -/

def body (shown : List RowRegion) : State (windows shown) := entryRoots (windows shown) (sig shown)

/-- A call of `callee` with the parameter `through` of `grow`. -/
def calling (shown : List RowRegion) (callee : String) (through : String := "b") : CallInfo (windows shown) :=
  { callee, values := [], refs := [("window", "&" ++ through)], ctx := { params := [("window", T.ref window)] },
    contract := { params := ["window"], result := "out", requires := [], ensures := [] },
    result := "ret", resultTy := u64, site := "call" }

def values (shown : List RowRegion) (i : Int := 0) : SValuation :=
  { base := fun x => some (if x == entryVerName "i" then u i else projV [1, 3, 7]), own := fun _ => none,
    place := (entered shown).place, took := fun _ => none }

/-- The arrival at which the window holds `xs`. -/
def holding (shown : List RowRegion) (i : Int) (xs : List Int) : ArrivalAt (windows shown) :=
  { entered shown i with store := (entered shown i).store.setRoot (rootOf "w") (some (.owned (projV xs))) }

def places (shown : List RowRegion) (i : Int) (callee : String) (through : String := "b") : List (String × Place) :=
  callPlaces (windows shown) (body shown) (calling shown callee through) (values shown i) (entered shown i).store

/-- Each place the call writes, with whether it is apart from what the other
parameters of `grow` read before the call and after it, where the window holds
`xs`. -/
def written (shown : List RowRegion) (i : Int) (callee : String) (xs : List Int) : List (Place × Bool × Bool) :=
  (places shown i callee).map fun (r, p) =>
    (p, placeApart (body shown) (entered shown i) r p (atCall := true),
      placeApart (body shown) (holding shown i xs) r p (atCall := true))

/-- Whether each element is found after the call as it was before. -/
def found (shown : List RowRegion) (i : Int) (callee : String) (xs : List Int) (through : String := "b") : Bool :=
  lookupsKept (body shown) (entered shown i) (holding shown i xs) (places shown i callee through)

def slot (k : Nat) : Place := (pl "w").below [k]

#guard (body [element]).WellFormed && WriteGaps.coveredBy (body [element]) (entered [element]) (values [element])
#guard written [element] 0 "place_back" [2, 3, 9] == [(slot 2, true, true), (slot 0, true, true)] &&
  found [element] 0 "place_back" [2, 3, 9]
-- A row that reads `a.len` compares the word whole.
#guard written [element, len] 0 "place_back" [2, 3, 9] == [(slot 2, true, true), (slot 0, false, false)]
-- The element's own slot is not passed over.
#guard written [element] 0 "put_first" [1, 9, 7] == [(slot 1, false, false)]

/-! Of `a[1]`, which nothing shows to lie below the length, `resize` brings the
element into view. The word it writes is apart, and only `lookupsKept` refuses
the call. An element that is out of range on both sides is accepted. -/

#guard written [element] 1 "resize" [2, 3, 7] == [(slot 0, true, true)] && !found [element] 1 "resize" [2, 3, 7]
#guard found [element] 5 "resize" [2, 3, 7]
-- A length the call writes through `a` itself is what `a`'s version has after it.
#guard found [element] 1 "resize" [2, 3, 7] (through := "a")

/-! `a.last` and `a.filled` name their slots by the length, so a growth is still
refused beside them. -/

#guard written [last] 0 "resize" [2, 3, 7] == [(slot 0, false, false)]
#guard written [filled] 0 "resize" [2, 3, 7] == [(slot 0, false, false)]

/-! Shortening the window changes which old slot `last` reads. The
version and store already differ at the first slot. Compare the same
physical writes with two labels for that slot. These lists test the
observation predicate alone, without a call deriving either list. -/
section

private def shorterLast (writer : String) : Bool × Bool :=
  let shown := [last, len]
  let st := body shown
  let v : SValuation := { values shown with
    base := fun x => some (if x == entryVerName "i" then u 0 else projV [2, 3, 7]) }
  let entry := (holding shown 0 [2, 3, 7]).store
  let a := { holding shown 0 [2, 9, 7] with entry }
  let b := { holding shown 0 [1, 9, 7] with entry }
  -- Keep both roots under comparison whichever one writes the first slot.
  let ws := [("a^", slot 0), ("b^", slot 2), (writer, slot 1)]
  let seen := fun (s : Store) =>
    ((last.parts (windows shown) (fun _ => none) window (captureContents s (.ref (pl "w"))) false).filter
      fun x => !x.support).map fun x => x.path
  (seen a.store == [[2]] && seen b.store == [[1]] && WriteGaps.coveredBy st a v &&
    ws.all (ancestorsKept ws a.store b.store) && lookupsKept st a b ws,
    shownAlike (windows shown) st v a b ws)

#guard shorterLast "a^" == (true, true)
#guard shorterLast "b^" == (true, false)

end

/-! No write of the function's own reaches a measure [TYPE-2], and the
comparison of one still refuses the word. -/

#guard !placeApart (body [element]) (entered [element]) "b^" (slot 0)

/-! After the growth through `b` the version of `a`'s referent has the length
before it. A second call, which writes `a[0]` through `a`, shows nothing on
which the two differ. -/

#guard shownAlike (windows [element]) (body [element]) (values [element]) (holding [element] 0 [2, 3, 9])
  (holding [element] 0 [2, 4, 9]) (places [element] 0 "put_first" "a")
-- Where the version has another number of parts than the store, it does.
#guard !shownAlike (windows [element]) (body [element]) (values [element]) (holding [element] 0 [2, 3])
  (holding [element] 0 [2, 4]) (places [element] 0 "put_first" "a")

-- Equal observations of element 0 alone do not give the shape above
-- that element. This compares two values, without a machine execution.
#guard
  let view := fun (w : Owned) => element.parts (windows [element]) (fun _ => some 0) window (some w) false
  let a := projV [1, 3, 7]
  let b := projV [1, 3]
  decide (view a = view b) && (view a).any fun p =>
    p.path == [1] && !p.support && !partAlike (some a) (some b) p

/-! ### A shorter length

A length that took `a[1]` from view is a change `WaysKept.LengthChange` admits
only where the element was consumed since the reference was bound. -/

/-- The caller's binding, which holds a reference to the element. -/
def way : Root := .binding ([], 0) "way"

/-- A history whose second event takes the element out of the slot. -/
def removed : History :=
  let took : Event := { strand := [], kind := .access { kind := .consume, place := slot 2 }, origin := [] }
  #[took, took]

theorem length_followed : WaysKept.LengthChange (windows [element]) removed 0 way (.ref (slot 2)) (slot 2) window
    (projV [2, 3, 9]) (projV [1, 3, 9]) 1 :=
  .inr ⟨2, 1, rfl, rfl, by decide, fun _ => ⟨1, _, by decide, rfl, rfl⟩⟩

theorem length_lost : ¬ WaysKept.LengthChange (windows [element]) #[] 0 way (.ref (slot 2)) (slot 2) window
    (projV [2, 3, 9]) (projV [1, 3, 9]) 1 := by
  rintro (same | ⟨_, n, _, after, _, lost⟩)
  · have eq : (some 2 : Option Int) = some 1 :=
      congrArg (fun x : Option Owned => match x with | some (.int _ _ z) => some z | _ => none) (same [0] rfl)
    exact absurd eq (by decide)
  · have eq : (some 1 : Option Int) = some n := after
    cases eq
    obtain ⟨j, e, _, there, _⟩ := lost (by decide)
    simp at there

/-! ### The length of a selection of a map's entries

A reference to it selects its target only while the map's table holds every
number at its own index, which `BodyReturn.Lengths` asks of the store after the
call. A table with an entry of its own no longer selects it. -/

/-- A map whose table of numbers is as given. -/
def tabled (table : Sparse) : Owned :=
  .agg false 0 (.full .unit (.full (.int 64 false 4) (.full .unit
    (.full (.keyed (.nil false)) (.full (.keyed table) .nil)))))

#guard (EntriesWord.mk (pl "w") 2 []).inMap (tabled (.nil true))
#guard !(EntriesWord.mk (pl "w") 2 []).inMap (tabled (.cell 1 .nil (.nil true)))
#guard !(EntriesWord.mk (pl "w") 2 []).inMap (tabled (.nil false))

/-- A hole elsewhere leaves the selected scalar unchanged. -/
private def selectedAtTwo (table : Sparse) : Bool :=
  let map := pl "w"
  let w := EntriesWord.mk map 2 []
  let value := tabled table
  value.at? [Layout.lengths, 2] == some w.value

#guard selectedAtTwo (.nil true)
#guard selectedAtTwo (.cell 1 .nil (.nil true))

/-! ### A clause's read beside the growth

A clause that reads `a^[z]` reads the same before the growth and after it, but
not where its element changed or lies in another slot. -/

def clause (z : Int) : ReadUse :=
  { scope := [], root := "a", term := .index (.deref (.name "a")) (.lit 64 false z), selection := some false }

/-- The postcondition reads a[1]. Compare the window while the index
is out of bounds, then check the old pair against the newly visible
slot. In both cases a has a listed write. These are local comparisons,
without a claim that the two versions arose in an execution. -/
private def admittedSlot (through : String) (oldSlot : Int) : Bool × Bool :=
  let st := body []
  let st := { st with known := st.known.map fun (r, d) =>
    (r, if r == "a^" then { d with postconditions := [clause 1] } else d) }
  let a := entered []
  let b := holding [] 0 [2, 3, 7]
  let old := projV [1, 3, oldSlot]
  let v : SValuation := { values [] with
    base := fun x => if x == entryVerName "a^" then some old else (values []).base x }
  let ws := places [] 0 "resize" through ++
    (if through == "a" then [] else places [] 0 "put_first" "a")
  (windowAlike (windows []) st a a ws "a^" (pl "w") old (projV [1, 3, 7]),
    shownAlike (windows []) st v a b ws)

#guard admittedSlot "a" 7 == (true, true)
#guard admittedSlot "b" 7 == (true, true)
#guard admittedSlot "a" 9 == (true, false)
#guard admittedSlot "b" 9 == (true, false)

/-! A local operation-table control. The first operand loses its
last slot. The supplied function chooses that slot's new contents
from the second operand, whose length alone is observed. This tests
the comparison predicates, without assuming that a supplied function
with this behavior meets all execution premises. -/
namespace HiddenSlot

private def setting : StateSetting :=
  { windows [] with
    rowOp := fun fn => if fn == "shorten" then some fn else none
    rowWrites := fun fn => if fn == "outer" || fn == "shorten" then
      [("a", last), ("a", len), ("b", len)] else (windows []).rowWrites fn
    rowRefs := fun _ => [("a", 0), ("b", 1)]
    rowStored := fun op os => do
      guard (op == "shorten")
      let [(_, firstWindow), (_, second)] := os | none
      guard (firstWindow == projV [2, 3, 4] && (second == projV [2, 3, 7] || second == projV [2, 3, 9]))
      let some (.int _ _ z) := second.at? [2] | none
      return ([projV [1, 3, z], second], u 0) }

-- Check the frame separately at each list of operands.
#guard [7, 9].all fun z =>
  let os := [(window, projV [2, 3, 4]), (window, projV [2, 3, z])]
  WindowLaws.keeps setting "shorten" os && WindowLaws.changesListed setting "shorten" os

private def outer : EntrySig setting :=
  { fn := "outer", params := [("a", T.ref window, true), ("b", T.ref window, true)],
    ctx := { params := [("a", T.ref window), ("b", T.ref window)] },
    contract := { params := ["a", "b"], result := "out", requires := [], ensures := [] } }

private def inner : CallInfo setting :=
  { callee := "shorten", values := [], refs := [("a", "&a"), ("b", "&b")],
    ctx := outer.ctx, contract := outer.contract, result := "ret", resultTy := u64, site := "shorten" }

private def resize : CallInfo setting :=
  { callee := "resize", values := [], refs := [("window", "&a")],
    ctx := { params := [("window", T.ref window)] },
    contract := { params := ["window"], result := "out", requires := [], ensures := [] },
    result := "ret2", resultTy := u64, site := "resize" }

private def comparedWindows (z : Int) : Bool × Bool × Bool :=
  let st := entryRoots setting outer
  let s := storeOf [("x", .owned (projV [2, 3, 4])), ("y", .owned (projV [2, 3, 7])),
    ("a", .ref (pl "x")), ("b", .ref (pl "y"))]
  let a : ArrivalAt setting :=
    { store := s, entry := s, history := ([] : List Root), took := fun _ => none,
      place := fun r => some (pl (if r == "a^" then "x" else if r == "b^" then "y" else r)) }
  let b := { a with store := s.setRoot (rootOf "x") (some (.owned (projV [1, 3, 7]))) }
  let v : SValuation :=
    { base := fun x => some (if x == entryVerName "b^" then projV [2, 3, z] else projV [2, 3, 4]),
      own := fun _ => none, place := a.place, took := a.took }
  let params := (entryFrame setting outer a).roots
  let call := tableCall st inner "shorten"
  let memo := evalAll setting v st
  let atVersion := call.gives setting v memo st.tyOf
  let result : RootEntry setting.toRelSetting := ⟨"out", rootOf "out", o 0, u64⟩
  let written := callWritten setting st inner
  let valued := callValued setting st inner
  let supplied := v.supply (StateProof.CallWrites.newInputs st written (rootContent st b))
  let version := (valued.rootVer "a^").bind (contentValue (evalAll setting supplied valued))
  let grown := { b with store := b.store.setRoot (rootOf "x") (some (.owned (projV [2, 3, 7]))) }
  let changes := callPlaces setting valued resize supplied b.store
  (rowExecuted setting inner.callee params result s b.store && rowAgrees setting st inner v a b params &&
    decide (version = some (projV [1, 3, z])) && changes == [("a^", (pl "x").below [0])] &&
    decide (atVersion = some ([projV [1, 3, z], projV [2, 3, z]], u 0)),
    decide (atVersion.bind (fun pair => pair.1.head?) =
      (storeGives setting "shorten" s params).bind (fun pair => pair.1.head?)),
    shownAlike setting valued supplied b grown changes)

-- The last slot becomes visible again after writing only the length.
#guard comparedWindows 7 == (true, true, true)
#guard comparedWindows 9 == (true, false, false)

end HiddenSlot

def frame : RelFrame (windows [element]).toRelSetting :=
  entryFrame (windows [element]) (sig [element]) (entered [element])

theorem clause_kept : (clause 0).sameObservation (windows [element]) window frame (projV [1, 3, 7]) (projV [2, 3, 9])
    false :=
  And.intro (by decide +kernel) (by decide +kernel)

theorem clause_changed : ¬ (clause 0).sameObservation (windows [element]) window frame (projV [1, 3, 7])
    (projV [2, 4, 9]) false :=
  fun h => absurd (And.right (show _ ∧ _ from h)) (by decide +kernel)

theorem clause_found : ¬ (clause 1).sameObservation (windows [element]) window frame (projV [1, 3, 7])
    (projV [2, 3, 7]) false :=
  fun h => absurd (And.right (show _ ∧ _ from h)) (by decide +kernel)

/-! ### The laws of the length

The windows above give a subscript its slot by the length's guard alone, as
`StateLaws.measure_path` and `StateLaws.slot_admitted` ask of a layout. -/

theorem windows_measure_path (shown : List RowRegion) (ty : (windows shown).Ty) (m : String) (a b : Owned) :
    (windows shown).measurePath ty a m = (windows shown).measurePath ty b m := rfl

theorem windows_slot (shown : List RowRegion) (ty : (windows shown).Ty) (a : Owned) (z : Int) :
    (windows shown).slot ty a z = if lengthAdmits (a.at? [0]) z then some (z.toNat + 1) else none := by
  have e : (windows shown).slot ty a z = (IndexSupport.lengthWord a).bind fun k =>
      (guard (0 ≤ z ∧ z < k) : Option Unit).bind fun _ => some (z.toNat + 1) := rfl
  rw [e]
  unfold IndexSupport.lengthWord lengthAdmits
  cases a.at? [0] with
  | none => rfl
  | some x =>
    cases x with
    | int _ _ n => by_cases h : 0 ≤ z ∧ z < n <;> simp [guard, h]
    | _ => rfl

theorem windows_slot_admitted (shown : List RowRegion) (ty : (windows shown).Ty) (a b : Owned) (z : Int)
    (h : ∀ p, (windows shown).measurePath ty a "len" = some p → lengthAdmits (a.at? p) z = lengthAdmits (b.at? p) z) :
    SameLayout (windows shown) ty a b (.slot z) := by
  refine ⟨rfl, ?_⟩
  show (windows shown).slot ty a z = (windows shown).slot ty b z
  rw [windows_slot, windows_slot, h [0] rfl]

end LengthBesideElement

/-! ## A length beside a segment

`rows` reads a segment through `a`, and a call writes the count of segments
through `b`. In the store the segment's slots are told by the boundaries, and
the count says only whether the segment is there, which is all that its lookup
takes of the word (`lookupOf`). -/
namespace LengthBesideSegment

open RelProbe StateProbe StateCounter

def segment : RowRegion := { path := [], selection := .segment "i" }

/-- The integer a word holds. -/
def number : Option Owned → Option Int
  | some (.int _ _ z) => some z
  | _ => none

/-- Where segment `z` begins and ends among the elements, by the ends of the
first and the second. -/
def bounds (first second : Option Owned) (z : Int) : Option (Int × Int) :=
  if z = 0 then (number first).map (0, ·)
  else if z = 1 then (number first).bind fun lo => (number second).map (lo, ·)
  else none

/-- The slots of segment `z`: word 0 counts the segments, words 1 and 2 are the
ends of the two there may be, and the elements lie after them. -/
def segmentSlots (w : Owned) (z : Int) : Option (List Nat) :=
  if lengthAdmits (w.at? [0]) z then
    (bounds (w.at? [1]) (w.at? [2]) z).map fun (lo, hi) => (List.range' lo.toNat (hi - lo).toNat).map (· + 3)
  else none

def segments : StateSetting :=
  { IndexSupport.layout with
    rowPaths := fun _ x => if x == "a" then [segment] else []
    rowWrites := fun _ => []
    layoutSupport := fun _ _ _ => [[1], [2]]
    rowSlots := fun _ w sel idx => match sel with
      | .segment x => (idx x).bind (segmentSlots w)
      | _ => none }

def storage : T := T.arr u64

def sig : EntrySig segments :=
  { fn := "rows", params := [("a", T.ref storage, true), ("b", T.ref storage, true), ("i", u64, false)],
    ctx := { params := [("a", T.ref storage), ("b", T.ref storage), ("i", u64)] },
    contract := { params := ["a", "b", "i"], result := "out", requires := [], ensures := [] } }

/-- `rows` entered at the segment `i` of two, of one element and of two. -/
def entered (i : Int) : ArrivalAt segments :=
  let s := storeOf [("w", .owned (projV [2, 1, 3, 5, 6, 7])), ("a", .ref (pl "w")), ("b", .ref (pl "w")), ("i", o i)]
  { store := s, entry := s, history := ([] : List Root), took := fun _ => none,
    place := fun r => some (pl (if r == "a^" || r == "b^" then "w" else r)) }

/-- The arrival at which the storage counts `n` segments. -/
def counting (i n : Int) : ArrivalAt segments :=
  { entered i with store := (entered i).store.setRoot (rootOf "w") (some (.owned (projV [n, 1, 3, 5, 6, 7]))) }

def body : State segments := entryRoots segments sig

/-- Whether a call's write of word `k` through `b` is apart from the segment `a`
shows. -/
def apart (i : Int) (k : Nat) : Bool := placeApart body (entered i) "b^" ((pl "w").below [k]) (atCall := true)

/-- Whether the segment is found where it was after a call that leaves `n`. -/
def found (i n : Int) : Bool := lookupsKept body (entered i) (counting i n) [("b^", (pl "w").below [0])]

/-! These two test the definitions. No accepted program has such a call: EFF-1
admits no write of the count of a run of segments, whose storage has no `cap`
of its own [OP-13]. -/

-- The count is apart from the segment, and the boundaries and its elements are not.
#guard apart 1 0 && !apart 1 1 && !apart 1 2 && !apart 1 4 && apart 1 3
-- A count that leaves the segment out changes what the lookup finds.
#guard !found 1 1 && found 0 1
-- A position below neither count finds no segment before or after.
#guard found 5 1

/-- These segments meet `StateLaws.segment_admitted`: the count bears on a
segment's slots only by whether it admits the position. -/
theorem segments_admitted (ty : segments.Ty) (a b : Owned) (z : Int)
    (count : ∀ p, segments.measurePath ty a "len" = some p → lengthAdmits (a.at? p) z = lengthAdmits (b.at? p) z)
    (words : ∀ p ∈ layoutPaths segments ty a (.segment z), segments.measurePath ty a "len" ≠ some p →
      a.at? p = b.at? p) :
    SameLayout segments ty a b (.segment z) := by
  have first : a.at? [1] = b.at? [1] :=
    words [1] (List.mem_cons_of_mem _ List.mem_cons_self) fun e =>
      absurd (show some ([0] : Path) = some [1] from e) (by decide)
  have second : a.at? [2] = b.at? [2] :=
    words [2] (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) fun e =>
      absurd (show some ([0] : Path) = some [2] from e) (by decide)
  refine ⟨rfl, fun x idx hx => ?_⟩
  show (idx x).bind (segmentSlots a) = (idx x).bind (segmentSlots b)
  rw [hx]
  show segmentSlots a z = segmentSlots b z
  unfold segmentSlots
  rw [count [0] rfl, first, second]

end LengthBesideSegment

/-! ## A step's own write beside a lookup

`put` has the row `reads(a[i]), writes(b[j])` and is entered with one window of
two elements for both, `i` being 0 and `j` 1. The lookup through `a` reads the
length, which the row does not declare. The step `set b^[j] = ..` is apart from
that word all the same (`word_away`, `StateProof/AwayMidRow.lean`). Here the
comparison of the arguments still speaks of what `a` shows (`stillCompared`),
before the write and after it. After an element of the window is taken it does not
(`Fixtures/OwnWrites.lean`), so no proof can rest on it. -/
namespace OwnWriteBesideLookup

open StateProbe RelProbe StateCounter

/-- What the comparison of the arguments at entry (`comparisonParts`) still
says where a step writes under the declared place `q` of the parameter
`writer`: the place lies under one the comparison had as written, and each
part the observations of the parameter `d` show now, but for the words of
lookups, is one it compared. -/
def stillCompared {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (parts : List ComparedPart) (writer : String)
    (q : Place) (d : FormalReads) (ty : σ.Ty) (h : Held) : Bool :=
  parts.any (fun e => e.argument == writer && e.writes && !e.descriptor && !e.support && e.place.covers q) &&
    (observed st d (a.inputs d) a.entry ty (captureContents a.store h)).all fun part => part.descriptor ||
      (physicalObservation h part).all fun z =>
        parts.any fun e => e.argument == d.parameter && !e.descriptor && e.place == z && e.support == part.support

def slot (x : String) : RowRegion := { path := [.index x] }

def windows : StateSetting :=
  { IndexSupport.layout with
    rowPaths := fun _ x => if x == "a" then [slot "i"] else []
    rowWrites := fun _ => [("b", slot "j")]
    rowSlots := WriteGaps.everySlot IndexSupport.layout.toRelSetting }

def window : T := T.arr u64

def sig : EntrySig windows :=
  { fn := "put", params := [("a", T.ref window, true), ("b", T.ref window, true), ("i", u64, false), ("j", u64, false)],
    ctx := { params := [("a", T.ref window), ("b", T.ref window), ("i", u64), ("j", u64)] },
    contract := { params := ["a", "b", "i", "j"], result := "out", requires := [], ensures := [] } }

/-- `put` entered with these positions. -/
def entered (i j : Int) : ArrivalAt windows :=
  let s := storeOf [("w", .owned (projV [2, 3, 7])), ("a", .ref (pl "w")), ("b", .ref (pl "w")), ("i", o i), ("j", o j)]
  { store := s, entry := s, history := ([] : List Root), took := fun _ => none,
    place := fun r => some (pl (if r == "a^" || r == "b^" then "w" else r)) }

/-- The arrival after the write of `b[1]`. -/
def after : ArrivalAt windows :=
  { entered 0 1 with store := (entered 0 1).store.setRoot (rootOf "w") (some (.owned (projV [2, 3, 9]))) }

def body : State windows := entryRoots windows sig

/-- Whether the arguments are apart at entry, and whether the comparison still
speaks at the arrival `a` of a write at `q`. -/
def compared (i j : Int) (a : ArrivalAt windows) (q : Place) : Option (Bool × Bool) := do
  let parts ← comparisonParts windows sig (entered i j).entry (entryFrame windows sig (entered i j)).roots
  let d ← body.formal? "a^"
  let ty ← (body.rootVer "a^").bind body.tyOf
  let h ← a.capture d
  return (ComparedPart.separated parts, stillCompared body a parts "b" q d ty h)

def written : Place := (pl "w").below [2]

#guard compared 0 1 (entered 0 1) written == some (true, true)
#guard compared 0 1 after written == some (true, true)
#guard attributedWrite body (entered 0 1) "b^" written true && placeApart body (entered 0 1) "b^" written
-- One position for both: the comparison refuses the call.
#guard (compared 1 1 (entered 1 1) written).map (·.1) == some false
-- The word of the length lies in no place the row writes.
#guard (compared 0 1 (entered 0 1) ((pl "w").below [0])).map (·.2) == some false

end OwnWriteBesideLookup

end CallViews
