import Fixtures.EntryReturnInstances
import Fixtures.GrownFactsTesting
import Whitefoot.ConcurrencyProof.StorePut

/-!
# A call whose body appends or removes more than once (WIN-2, EFF-5, STATE-3)

One entry `writes(w.last)` covers every slot the callee's successive removals
reach [WIN-2, EFF-2], and one entry `writes(w.next)` every slot its successive
appends do. At a call that runs a body the state reads the one as every filled
slot and the other as every free slot (`RowRegion.reached`); a call of an
operation table row takes or fills the one slot the part names. What the
state read before is in
`research/investigations/spec-redesign/S5-PREMISES/1993.md`.

- `Refilled`: `refill` takes both elements of a window and appends two others.
  The obligation of the conformance case
  `range2-neg-call-last-covers-successive-removals-in-order` is not derived
  after the call. An append, and a removal by the table row, keep the first
  element.
- `Appended`: `extend` appends twice. A store with the call's places taken from
  the one `extend` ended in is all `ReturnsKeepStore` asks for: it holds the
  caller's content outside them (`CallReturned`) and reads as the callee left
  it (`BodyKept.settled`). With the one slot `next` names at the call no store
  does.
- `Returns`: what `CallReturned` asks of the store, and the cover of the state
  after the writes, for calls that append twice, take twice and append three
  times, and take twice; and which caller's row covers such a call.
- `Vacated`: a call writes a part of an element and takes the element. Above
  the part only a value in no other written place keeps its shape
  (`ancestorsKept`), and the version takes what the element became
  (`takeShared`), in either order of the entries.
-/

namespace SuccessiveRowsTesting

open Kernel RelProbe StateProbe
open DerivedObligations (le)
open DerivedObligationsTesting (eq all derived)
open GrownFactsTesting (windows list)
open StateCounter.CallValues (slots)
open EntryReturnInstances (sameStore sameStore_eq takenFrom takenFrom_apart)
open StatementInstances (any_some)

def part (w : String) : String × RowRegion := ("w", { path := [], selection := .window w })
def length : String × RowRegion := ("w", { path := [], selection := .measure "len" })

/-- Windows as the machine lays them out, and the rows of functions of the
source, beside those of the operation table. `rewrite` writes every filled slot, `drain` removes and
`resize` declares the length alone. -/
def calls : StateSetting :=
  { windows false with
    typed := StateCounter.CallValues.tables.typed
    rowWrites := fun f => match f with
      | "refill" => [part "last", length, part "next"]
      | "extend" => [length, part "next"]
      | "rewrite" => [part "filled", length]
      | "drain" => [part "last", length]
      | "resize" => [length]
      | _ => (windows false).rowWrites f }

/-- The call `f(w: &v)`. -/
def info (f : String) (post : List Rel) : CallInfo calls :=
  { callee := f, values := [], refs := [("w", "rv")], result := "got", resultTy := u64, site := "call"
    ctx := { params := [("w", T.ref list)], written := ["w"] }
    contract := { params := ["w"], result := "result", requires := []
                  ensures := post.map fun p => { route := none, body := .rel p } } }

/-! ## The first element after two removals -/

namespace Refilled

def before : State calls :=
  (stateAtEntry calls
    { fn := "probe", ctx := {}, params := [("v", list, false)]
      contract := { params := ["v"], result := "result", ensures := []
                    requires := [.rel (eq (len (n "v")) (lit 2)),
                      all "a" (len (n "v")) (le (.index (n "v") (n "a")) (lit 7))] } }).applyAll
    [.form "rv" "v" [] (T.ref list) none]
def after (f : String) : State calls := callContinuation calls before (info f [eq (len (deref "w")) (lit 2)])
def small (i : Int) : Stated := .rel (le (.index (n "v") (lit i)) (lit 7))

#guard derived before (small 0) && derived before (small 1)
#guard derived (after "refill") (.rel (eq (len (n "v")) (lit 2)))
#guard !derived (after "refill") (small 1)
#guard !derived (after "rewrite") (small 0)
-- The callee replaced this element too.
#guard (after "refill").WellFormed && !derived (after "refill") (small 0)
-- An append leaves the filled slots, however often the callee appends.
#guard derived (after "extend") (small 0) && derived (after "extend") (small 1)
-- The table row takes the last element alone.
#guard derived (callContinuation calls before (info "take_back"
  [eq (.add (len (deref "w")) (lit 1)) (.entry (len (deref "w")))])) (small 0)

end Refilled

/-! ## The store after two appends -/

namespace Appended

def st : State calls :=
  (stateAtEntry calls
    { fn := "probe", ctx := {}, params := [("v", list, false)]
      contract := { params := ["v"], result := "result", ensures := [], requires := [] } }).applyAll
    [.form "rv" "v" [] (T.ref list) none]
def call : CallInfo calls := info "extend" []
def after : State calls := callContinuation calls st call
def stored (es : List Int) : Store := storeOf [("v", .owned (slots es 4))]
def a1 : ArrivalAt calls :=
  { store := stored [7], entry := stored [7], history := [], took := fun _ => none, place := fun x => some (pl x) }
def v : SValuation :=
  { base := fun _ => some (slots [7] 4), own := fun _ => some (.owned (slots [7, 8, 9] 4)), took := fun _ => none
    place := a1.place }
def places : List (String × Place) := callPlaces calls st call v a1.store
def slot (k : Nat) : Place := (pl "v").below [Layout.slots, k]

#guard st.WellFormed
#guard after.WellFormed
#guard call.formedIn st
#guard places == [("v", (pl "v").below [Layout.len]), ("v", slot 1), ("v", slot 2), ("v", slot 3)]
/-- The places with `next` read as the one slot it names at the call. -/
def single : List (String × Place) := [("v", (pl "v").below [Layout.len]), ("v", slot 1)]
def a2 : ArrivalAt calls := { a1 with store := stored [7, 8, 9] }

theorem reads_window (a : ArrivalAt calls) (same : a.place = a1.place) : pl "v" ∈ coverPlaces calls after v a := by
  have at1 : pl "v" ∈ coverPlaces calls after v a1 := by decide +kernel
  unfold coverPlaces at at1 ⊢
  rwa [same]

theorem taken : takenFrom a2.store (places.map (·.2)) a1.store = some a2.store := by
  have h : ((takenFrom a2.store (places.map (·.2)) a1.store).any fun s => sameStore s a2.store) = true := by
    decide +kernel
  obtain ⟨s, e, h⟩ := any_some h
  rw [e, sameStore_eq h]

/-- The store `extend` ended in, with the caller's content at every place apart
from the written ones, reads as `extend` left it. -/
theorem store_kept : (∀ p, (∀ w ∈ places, ¬ w.2.overlaps p) → a2.store.get? p = a1.store.get? p) ∧
    Untouched calls after v a2 { a2 with store := stored [7, 8, 9] } := by
  refine ⟨fun p apart => takenFrom_apart taken fun q hq => ?_, by decide +kernel, fun _ _ _ _ => rfl⟩
  obtain ⟨w, hw, e⟩ := List.mem_map.mp hq
  exact e ▸ apart w hw

/-- With the one slot alone, no arrival after the call keeps every place apart
from the written ones and reads as the store in which `extend` ended does. -/
theorem no_store (a2 : ArrivalAt calls) (same : a2.place = a1.place)
    (outside : ∀ p, (∀ w ∈ single, ¬ w.2.overlaps p) → a2.store.get? p = a1.store.get? p)
    (settled : Untouched calls after v a2 { a2 with store := stored [7, 8, 9] }) : False := by
  have whole := sameHeld_eq (List.all_eq_true.mp settled.1 _ (reads_window a2 same))
  have kept : a2.store.get? (slot 2) = a1.store.get? (slot 2) := outside _ (by decide +kernel)
  have below := StorePut.get?_append a2.store (pl "v") [Layout.slots, 2]
  rw [whole, ← StorePut.get?_append] at below
  have differ : sameHeld ((stored [7, 8, 9]).get? (slot 2)) (a1.store.get? (slot 2)) = false := by decide +kernel
  have eq : (stored [7, 8, 9]).get? (slot 2) = a1.store.get? (slot 2) := below.symm.trans kept
  rw [eq] at differ
  exact absurd differ (by decide +kernel)

end Appended

/-! ## The store after a call, clause by clause -/

/-- Every path to a part of a value, to a depth. -/
def paths : Nat → Owned → List Path
  | 0, _ => [[]]
  | n + 1, w => [] :: w.partNumbers.flatMap fun i =>
    [i] :: ((w.at? [i]).toList.flatMap fun x => (paths n x).map (i :: ·))

/-- Whether a store after a call holds what it held at each place apart from
the written ones: the places of `x`'s content before and after it. -/
def framed (x : String) (old post : Owned) (written : List Place) (s t : Store) : Bool :=
  ((paths 5 old ++ paths 5 post).map (pl x).below).all fun p =>
    written.any (·.overlaps p) || sameHeld (t.get? p) (s.get? p)

namespace Returns

open StateCounter.CallWriteGaps (returned)

/-- A caller that names the window by a parameter and declares the row of
`f`. -/
def within (f : String) : State calls :=
  stateAtEntry calls
    { fn := f, ctx := { params := [("w", T.ref list)], written := ["w"] }, params := [("w", T.ref list, true)]
      contract := { params := ["w"], result := "result", ensures := [], requires := [] } }
def storage (es : List Int) : Store := storeOf [("v", .owned (slots es 4)), ("w", .ref (pl "v"))]
/-- The arrival at a call, whose root `w^` is the window `v`. -/
def at_ (entry es : List Int) : ArrivalAt calls :=
  { store := storage es, entry := storage entry, history := [rootOf "w"], took := fun _ => none
    place := fun x => some (pl (if x == "w^" then "v" else x)) }
def valuation (old post : List Int) : SValuation :=
  { base := fun _ => some (slots old 4)
    own := fun x => if x.startsWith "call write" then some (.owned (slots post 4)) else none
    took := fun _ => none, place := (at_ old old).place }
/-- The call from a function that owns the window, and from one it is a
parameter of. -/
def own (f : String) : CallInfo calls := info f []
def passed (f : String) : CallInfo calls := { info f [] with refs := [("w", "&w")] }

/-- What does not hold of a call that found the elements `old` and left
`post`: the clauses of `CallReturned` on the arrival after it, but for the
places it does not write, which are apart; or that the state after its writes
covers the arrival. -/
def failing (st : State calls) (i : CallInfo calls) (old post : List Int) : List String :=
  let (v, a, a') := (valuation old post, at_ old old, at_ old post)
  let written := (callPlaces calls st i v a.store).map (·.2)
  let params := [{ name := "w", root := rootOf "w", held := .ref (pl "v"), ty := T.ref list }]
  [("places", !written.isEmpty), ("returned", returned st i v a a'),
    ("outside", framed "v" (slots old 4) (slots post 4) written a.store a'.store),
    ("compared", callCompared calls st i v a.store params),
    ("covers", StateCounter.WriteGaps.coveredBy (callWritten calls st i) a' v)].filterMap fun (what, holds) =>
      if holds then none else some what

/-- Calls by the elements before and after them, with what fails: nothing where
the callee appends twice, takes two and appends three, or takes two. The
others change what their function does not declare: an element where it
appends, a free slot where it removes, and the slots where it writes the
length alone. -/
def cases : List (String × List Int × List Int × List String) :=
  [("extend", [7], [7, 8, 9], []), ("refill", [7, 8], [9, 9, 9], []), ("drain", [7, 8], [], []),
    ("extend", [7], [6, 8, 9], ["outside", "covers"]), ("drain", [7], [7, 8], ["outside", "covers"]),
    ("resize", [7], [7, 8, 9], ["outside", "covers"]), ("resize", [7, 8], [], ["outside", "covers"])]

#eval show IO Unit from do
  for (f, old, post, want) in cases do
    let found := failing Appended.st (own f) old post
    unless found == want do throw (IO.userError s!"{f} of {old} to {post}, of a window of the caller's: {found}")
  -- In a function that declares the same row of its own parameter.
  for (f, old, post, want) in cases.filter (·.2.2.2.isEmpty) do
    let found := failing (within f) (passed f) old post
    unless found == want do throw (IO.userError s!"{f} of {old} to {post}, of a parameter: {found}")

/-- Whether the caller's row covers each place a call of `f` writes. -/
def attributed (caller f : String) (old : List Int) : List Bool :=
  let (st, a) := (within caller, at_ old old)
  (callPlaces calls st (passed f) (valuation old old) a.store).map fun (r, p) => attributedWrite st a r p

-- The length and the three free slots, and the two filled slots and the length.
#guard attributed "extend" "extend" [7] == [true, true, true, true]
#guard attributed "drain" "drain" [7, 8] == [true, true, true]
#guard attributed "resize" "extend" [7] == [true, false, false, false]
#guard attributed "resize" "drain" [7, 8] == [false, false, true]
-- The function's own write reaches the slot its part names and no other.
#guard let (st, a) := (within "extend", at_ [7] [7])
  [1, 2].map (fun k => attributedWrite st a "w^" (Appended.slot k) true) == [true, false]

end Returns

/-! ## A written part of an element that the call takes

The row `writes(p.last), writes(p.len), writes(p[i][j])`, whose entries one
argument supplies, so that EFF-5 compares none of them. The window holds one
element. The callee writes part `j` of it and then takes it. -/

namespace Vacated

open StateCounter
open StateCounter.CallWriteGaps (layout arrival values caller params placesOf returned)
open StateCounter.CallWriteGaps.Within (last inner ty old)

def len : String × RowRegion := ("p", { path := [], selection := .measure "len" })
def rows : List (String × RowRegion) := [last, len, inner]
/-- The window without its element, the shape of the window itself being
`tag`. -/
def gone (tag : Nat := 0) : Owned := .agg false tag (Parts.ofList [some (u 0), none])
def st (rows : List (String × RowRegion)) : State (layout rows) := caller rows old ty 0 1
def info (rows : List (String × RowRegion)) : CallInfo (layout rows) := StateCounter.CallWriteGaps.info rows ty
def a {rows : List (String × RowRegion)} : ArrivalAt (layout rows) := arrival old
def a' {rows : List (String × RowRegion)} (post : Owned) : ArrivalAt (layout rows) :=
  StateCounter.CallWriteGaps.after old post
def written (rows : List (String × RowRegion)) : List (String × Place) :=
  callPlaces (layout rows) (st rows) (info rows) values (a (rows := rows)).store
def meets (rows : List (String × RowRegion)) (post : Owned) : Bool :=
  returned (st rows) (info rows) values a (a' post) &&
    framed "xs" old post ((written rows).map (·.2)) (a (rows := rows)).store (a' (rows := rows) post).store &&
    callCompared (layout rows) (st rows) (info rows) values (a (rows := rows)).store (params ty 0 1)
def covers (rows : List (String × RowRegion)) (post : Owned) : Bool :=
  WriteGaps.coveredBy (callWritten (layout rows) (st rows) (info rows)) (a' post)
    (values.supply ((List.range 3).map fun k => (s!"call write {k}#0", some (.owned post))))

#guard written rows == [("xs", (pl "xs").below [1]), ("xs", (pl "xs").below [0]), ("xs", (pl "xs").below [1, 2])]
-- The callee takes the element, or leaves it.
#guard [rows, rows.reverse].all fun rows => [gone, CallWriteGaps.Within.post].all fun post =>
  meets rows post && covers rows post
-- The window lies in no written place, so its shape stays.
#guard [rows, rows.reverse].all fun rows => !meets rows (gone 1)
#guard (written rows).all fun w =>
  ancestorsKept (written rows) (a (rows := rows)).store (a' (rows := rows) gone).store w &&
    !ancestorsKept (written rows) (a (rows := rows)).store (a' (rows := rows) (gone 1)).store w
-- Where the row does not write the element, the call has to leave it.
#guard !meets [len, inner] gone

end Vacated

end SuccessiveRowsTesting
