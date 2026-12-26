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

end SuccessiveRowsTesting
