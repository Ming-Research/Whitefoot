import Fixtures.GrownFactsTesting
import Whitefoot.ConcurrencyProof.StorePut

/-!
# A call whose body appends or removes more than once (WIN-2, EFF-5, STATE-3)

One entry `writes(w.last)` covers every slot the callee's successive removals
reach [WIN-2, EFF-2], and one entry `writes(w.next)` every slot its successive
appends do. The state reads each as the one slot the part is at the call. This
fixture records what follows from that (#1993):

- `Refilled`: `refill` takes both elements of a window and appends two others.
  The obligation of the conformance case
  `range2-neg-call-last-covers-successive-removals-in-order` is derived after
  the call, though the first element was replaced.
- `Appended`: `grow` appends twice. The store after the call that
  `ReturnsKeepStore` asks for does not exist: it holds the caller's old content
  in the second slot (`CallReturned`), and what the callee left there
  (`BodyKept.settled`).
- `Vacated`: a call writes a part of an element and takes the element. The
  values above the part cannot keep their shape, as `CallReturned` asks, and
  the version after the call has no content.
-/

namespace SuccessiveRowsTesting

open Kernel RelProbe StateProbe
open DerivedObligations (le)
open DerivedObligationsTesting (eq all derived)
open GrownFactsTesting (windows list)
open StateCounter.CallValues (slots)

def part (w : String) : String × RowRegion := ("w", { path := [], selection := .window w })
def length : String × RowRegion := ("w", { path := [], selection := .measure "len" })

/-- Windows, and the rows of three functions of the source. `rewrite` writes
every filled slot. -/
def calls : StateSetting :=
  { windows false with
    rowWrites := fun f => match f with
      | "refill" => [part "last", length, part "next"]
      | "grow" => [length, part "next"]
      | "rewrite" => [part "filled", length]
      | _ => [] }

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
                    requires := [.rel (eq (len (n "v")) (lit 2)), all "a" (len (n "v")) (le (.index (n "v") (n "a")) (lit 7))] } }).applyAll
    [.form "rv" "v" [] (T.ref list) none]
def after (f : String) : State calls := callContinuation calls before (info f [eq (len (deref "w")) (lit 2)])
def small (i : Int) : Stated := .rel (le (.index (n "v") (lit i)) (lit 7))

#guard derived before (small 0) && derived before (small 1)
#guard derived (after "refill") (.rel (eq (len (n "v")) (lit 2)))
#guard !derived (after "refill") (small 1)
#guard !derived (after "rewrite") (small 0)
-- Wrong: the callee replaced this element too.
#guard derived (after "refill") (small 0)

end Refilled

/-! ## The store after two appends -/

namespace Appended

def st : State calls :=
  (stateAtEntry calls
    { fn := "probe", ctx := {}, params := [("v", list, false)]
      contract := { params := ["v"], result := "result", ensures := [], requires := [] } }).applyAll
    [.form "rv" "v" [] (T.ref list) none]
def call : CallInfo calls := info "grow" []
def after : State calls := callContinuation calls st call
def stored (es : List Int) : Store := storeOf [("v", .owned (slots es 4))]
def a1 : ArrivalAt calls :=
  { store := stored [7], entry := stored [7], history := [], took := fun _ => none, place := fun x => some (pl x) }
def v : SValuation :=
  { base := fun _ => some (slots [7] 4), own := fun _ => some (.owned (slots [7, 8, 9] 4)), took := fun _ => none, place := a1.place }
def places : List (String × Place) := callPlaces calls st call v a1.store
def slot (k : Nat) : Place := (pl "v").below [Layout.slots, k]

#guard st.WellFormed
#guard after.WellFormed
#guard call.formedIn st
#guard places == [("v", (pl "v").below [Layout.len]), ("v", slot 1)]

theorem reads_window (a : ArrivalAt calls) (same : a.place = a1.place) : pl "v" ∈ coverPlaces calls after v a := by
  have at1 : pl "v" ∈ coverPlaces calls after v a1 := by decide +kernel
  unfold coverPlaces at at1 ⊢
  rwa [same]

/-- No arrival after the call keeps every place apart from the call's written
ones and reads as the store in which `grow` ended does. -/
theorem no_store (a2 : ArrivalAt calls) (same : a2.place = a1.place)
    (outside : ∀ p, (∀ w ∈ places, ¬ w.2.overlaps p) → a2.store.get? p = a1.store.get? p)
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
def gone : Owned := .agg false 0 (Parts.ofList [some (u 0), none])
def st : State (layout rows) := caller rows old ty 0 1
def info : CallInfo (layout rows) := StateCounter.CallWriteGaps.info rows ty
def a : ArrivalAt (layout rows) := arrival old
def a' (post : Owned) : ArrivalAt (layout rows) := StateCounter.CallWriteGaps.after old post
def covers (post : Owned) : Bool :=
  WriteGaps.coveredBy (callWritten (layout rows) st info) (a' post)
    (values.supply ((List.range 3).map fun k => (s!"call write {k}#0", some (.owned post))))
def places : List Place := (placesOf st info values a).flatMap (·.getD [])

#guard callCompared (layout rows) st info values a.store (params ty 0 1)
#guard places == [(pl "xs").below [1], (pl "xs").below [0], (pl "xs").below [1, 2]]
-- With the element still there both hold.
#guard returned st info values a (a' StateCounter.CallWriteGaps.Within.post) && covers StateCounter.CallWriteGaps.Within.post
-- Wrong: a lawful end of the callee meets neither.
#guard !returned st info values a (a' gone)
#guard !covers gone

/-- `ancestorsKept` of the values that lie in no written place. -/
def keptBeside (s t : Store) (q : Place) : Bool :=
  (List.range q.path.length).all fun i =>
    let p : Place := ⟨q.root, q.path.take i⟩
    places.any (·.covers p) ||
      match s.get? p, t.get? p with
      | some (.owned (.agg h tag ps)), some (.owned (.agg k tag' qs)) => h == k && tag == tag' && ps.length == qs.length
      | _, _ => false
def overlaid (order : List Place) (post : Owned) : Owned := (order.map (·.path)).foldl (takeFrom post) old

-- What the correction makes of it, in either order of the places.
#guard places.all fun q => keptBeside a.store (a' gone).store q
#guard !places.all fun q => ancestorsKept a.store (a' gone).store q
#guard overlaid places gone == gone && overlaid places.reverse gone == gone
-- A shape that changes in no written place is still refused.
#guard !keptBeside a.store (storeOf [("xs", .owned (.agg false 1 (Parts.ofList [some (u 0), none])))]) ((pl "xs").below [0])

end Vacated

end SuccessiveRowsTesting
