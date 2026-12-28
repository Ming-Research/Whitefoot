import Fixtures.UnobservedReferent

/-!
# An earlier content that is no value of the referent's type

`v` refers to a window of two slots and the function observes its element `i`, which is
the first. The loop appends an element: before it the window's length does not admit
the position, and after it the length does. The header lists the length and the slots,
and the later content is the earlier one with those taken from the later.

`UnwrittenKept` also speaks of every content `o0` that agrees with the earlier arrival's
where the listed places are taken from that arrival. A sequence without the window's
slots is one: no element is observed of it, nor of the earlier content. The slots of the
later content cannot be put into it, so it does not agree with the later arrival's, and
the two arrivals do not meet `UnwrittenKept` (`appendNotKept`). A content with the slots
does agree. No program is run here.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace EarlierContents

def ty : T := T.arr T.pair

def windowOf (len : Int) (slots : List (Option Owned)) : Owned :=
  .agg false 0 (Parts.ofList [some (u len), some (u 2), some (u 0), some (.agg false 0 (Parts.ofList slots))])

def empty : Owned := windowOf 0 [none, none]
def appended : Owned := windowOf 1 [some (pairV 1 2 3), none]
/-- The words of an empty window, without the sequence of its slots. -/
def slotless : Owned := .agg false 0 (Parts.ofList [some (u 0), some (u 2), some (u 0)])

/-- The state at entry of a function that observes `v[i]`. -/
def entering : Cx :=
  let st := stateAtEntry cx (sigOf [("v", T.ref ty, true), ("i", u64, false)])
  { st with known := st.known.map fun (r, d) => (r, { d with reads := [{ path := [.index "i"] }] }) }

def pats : List ChangedPlace := [{ path := [], word := some "len" }, { path := [.index "*"] }]
def h : HeaderInfo := { name := "L", writes := pats.map fun c => ("v^", c) }

def at_ (w : Owned) : ArrivalAt cx :=
  { store := storeOf [("obj", .owned w), ("v", .ref (pl "obj")), ("i", .owned (u 0))]
    entry := storeOf [("obj", .owned empty), ("v", .ref (pl "obj")), ("i", .owned (u 0))]
    history := ([] : List Root), took := fun _ => none
    place := fun r => some (pl (if r == "v^" then "obj" else r)) }

def before : ArrivalAt cx := at_ empty
def after : ArrivalAt cx := at_ appended

def over (o o' : Owned) : Owned := headerOverlay cx false o o' ty pats

/-- What the state observes of a content of the referent. -/
def seen (d : FormalReads) (w : Owned) : List (List ObservedPart) :=
  observedEach entering d (before.inputs d) before.entry ty (some w)

/-- Whether `o0` agrees with a content where the listed places are taken from it. -/
def agrees (o0 o : Owned) : Bool :=
  (entering.formal? "v^").any fun d => decide (seen d (over o0 o) = seen d o)

#guard entering.WellFormed && !h.replacesBinding "v^" && !(entering.projectionOf "v^").isSome
-- The element is observed: a content with another one is seen as another.
#guard (entering.formal? "v^").any fun d =>
  decide (seen d appended ≠ seen d (windowOf 1 [some (pairV 7 2 3), none]))
-- The later content is the earlier one with the listed places taken from it.
#guard over empty appended == appended
-- The content without slots agrees with the earlier arrival's and not with the later's.
#guard agrees slotless empty && !agrees slotless appended
-- Contents with the slots agree with both, whatever the slots hold and however many.
#guard [empty, appended, windowOf 0 [some (pairV 7 8 9), none], windowOf 0 [], windowOf 2 [none]].all fun o0 =>
  agrees o0 empty && agrees o0 appended

/-! ## The definition on the two arrivals -/

theorem formal : ∃ d, entering.formal? "v^" = some d := Option.isSome_iff_exists.1 (by decide +kernel)
theorem type_v : entering.tyOf (entryVerName "v^") = some ty :=
  UnobservedReferent.typed_of (by decide +kernel)

/-- An iteration that appends one element does not meet `UnwrittenKept`. -/
theorem appendNotKept : ¬ UnwrittenKept cx entering h before after := by
  intro kept
  unfold UnwrittenKept at kept
  have mem : ("v^", entryVerName "v^") ∈ entering.roots := by decide +kernel
  have clause := kept.2.2.2 _ mem (pl "obj") (by decide +kernel)
  obtain ⟨d, known⟩ := formal
  dsimp only at clause
  rw [known] at clause
  obtain ⟨ref, rty, captured, typed, _, _, every⟩ := clause
  have capture : before.capture d = some (.ref (pl "obj")) := by
    have found : (entering.formal? "v^").all (fun d => decide (before.capture d = some (.ref (pl "obj")))) = true := by
      decide +kernel
    rw [known] at found
    exact of_decide_eq_true found
  obtain rfl := Option.some.inj (capture.symm.trans captured)
  obtain rfl := Option.some.inj (type_v.symm.trans typed)
  have listed : (h.writes.filter (·.1 == "v^")).map (·.2) = pats := by decide +kernel
  have whole : (entering.projectionOf "v^").isSome = false := by decide +kernel
  have early : (entering.formal? "v^").all (fun d => decide (seen d (over slotless empty) = seen d empty)) = true := by
    decide +kernel
  have late : (entering.formal? "v^").all (fun d => decide (seen d (over slotless appended) ≠ seen d appended)) = true := by
    decide +kernel
  rw [known] at early late
  have result := every empty appended slotless (by decide +kernel) (by decide +kernel)
  rw [listed, whole] at result
  exact of_decide_eq_true late (result (of_decide_eq_true early))

end EarlierContents

end StateCounter
