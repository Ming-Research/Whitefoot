import Whitefoot.OpProof.Values
import Whitefoot.OpProof.WindowFacts

/-!
# Statements of part L5 as first written, and as restated

`CornerHullExact`, `IntervalSound`, `WindowRowFactsSound`,
`AccumulationIdentityBool`, `AccumulationIdentityLaws` and
`ResultsInResultType` as part L5 first wrote them did not hold: each of the
five sections gives an instance at which every hypothesis of the first form
holds and its conclusion does not. The statements in
`Whitefoot/OpStatements.lean` are restated: `CornerHullExact`,
`IntervalSound` and `WindowRowFactsSound` carry the premises their rules
state, and each of their sections shows that its counterexample fails a new
premise and gives an instance at which every premise of the restated
statement holds, so the premises do not make the statement empty. The two
accumulation statements now speak of a program's inventory (`Inventory.of`),
which their counterexample is not; their section gives a family at such an
inventory, and `Whitefoot/OpProof/Accumulate.lean` proves both.
`ResultsInResultType` speaks of a program's inventory too; its section gives
the same operation at one, where its value is typed, and
`Whitefoot/OpProof/Values.lean` proves it.
`research/investigations/spec-redesign/LEAN-L5.md`, "Two statements
restated" and "Fixes to the shared statements", records them.
-/

namespace OpCounter

open Kernel

/-! ## CornerHullExact: its monotonicity premise held of every expression

As first written, `MonotoneOnParts` asked of each single pair of operand
lists that one of the two values be at most the other, which the order of
the integers gives always. So the premise excluded no expression, and an
expression whose least value lies inside an interval, such as -(a * a) on
[-1, 1], has a corner hull that misses it. OP-17's expression is monotone in
each operand while the others are fixed: in one direction over all of a part. -/

/-- `MonotoneOnParts` as first written. -/
def MonotoneOnPartsAsFirstWritten (g : List Int → Int) (parts : List (List Itv)) : Prop :=
  ∀ (k : Nat) (xs ys : List Int), InParts parts xs → InParts parts ys →
    (∀ j, j ≠ k → xs[j]? = ys[j]?) →
    ∀ (x y : Int), xs[k]? = some x → ys[k]? = some y → x ≤ y →
      (g xs ≤ g ys ∨ g ys ≤ g xs)

/-- `CornerHullExact` as first written. -/
def CornerHullExactAsFirstWritten : Prop :=
  ∀ (g : List Int → Int) (parts : List (List Itv)) (h : Itv),
    MonotoneOnPartsAsFirstWritten g parts → cornerHull g parts = some h →
      (∀ xs, InParts parts xs → h.mem (g xs) = true) ∧
      (∃ xs, InParts parts xs ∧ g xs = h.lo) ∧ (∃ xs, InParts parts xs ∧ g xs = h.hi)

theorem monotoneOnPartsAsFirstWritten_any (g : List Int → Int) (parts : List (List Itv)) :
    MonotoneOnPartsAsFirstWritten g parts := by
  intro _ _ _ _ _ _ _ _ _ _ _
  exact Int.le_total _ _

/-- -(a * a). -/
def negSquare (xs : List Int) : Int := -(arg xs 0 * arg xs 0)

theorem negSquare_hull : cornerHull negSquare [[⟨-1, 1⟩]] = some ⟨-1, -1⟩ := by
  decide +kernel

theorem zero_inParts : InParts [[⟨-1, 1⟩]] [0] := by
  refine ⟨rfl, ?_⟩
  intro p hp
  have hz : List.zip [(0 : Int)] [[(⟨-1, 1⟩ : Itv)]] = [(0, [⟨-1, 1⟩])] := rfl
  rw [hz, List.mem_singleton] at hp
  subst hp
  exact ⟨⟨-1, 1⟩, List.mem_singleton_self _, by decide⟩

theorem cornerHullExactAsFirstWritten_fails : ¬ CornerHullExactAsFirstWritten := by
  intro h
  have hm := (h negSquare [[⟨-1, 1⟩]] ⟨-1, -1⟩ (monotoneOnPartsAsFirstWritten_any _ _) negSquare_hull).1 [0]
    zero_inParts
  exact absurd hm (by decide +kernel)

/-- -(a * a) is not monotone on [-1, 1] as OP-17 means it: it rises from -1
to 0 and falls from 0 to 1. -/
theorem negSquare_not_monotone : ¬ MonotoneOnParts negSquare [[⟨-1, 1⟩]] := by
  intro h
  rcases h 0 [⟨-1, 1⟩] ⟨-1, 1⟩ [0] rfl (List.mem_singleton_self _) zero_inParts with hup | hdown
  · exact absurd (hup 0 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  · exact absurd (hdown (-1) 0 (by decide) (by decide) (by decide)) (by decide +kernel)

/-- a + b. -/
def sum2 (xs : List Int) : Int := arg xs 0 + arg xs 1

def sumParts : List (List Itv) := [[⟨0, 3⟩], [⟨1, 2⟩]]

/-- a + b on [0, 3] and [1, 2] meets every premise of `CornerHullExact`. -/
theorem sum2_premises :
    MonotoneOnParts sum2 sumParts ∧ (∀ p ∈ sumParts, ∀ i ∈ p, i.lo ≤ i.hi) ∧
      cornerHull sum2 sumParts = some ⟨1, 5⟩ :=
  ⟨monotoneOnParts_add sumParts, by decide, by decide +kernel⟩

/-! ## IntervalSound: a refutation that refuted every literal added

As first written, the premises tied `refutes` to the facts only through
monotonicity and through the two literals just outside the type's range. A
`refutes` that refutes every list but the facts themselves met them all;
then the search ended at the range's ends while the literal one past them was
refuted too, so the interval's ends were not the greatest and least the
statement asks for. The range is among the facts [STATE-2], so at a point
whose facts are not contradictory a bound at the range's ends is not
refuted, which the restated statement takes as premises. -/

/-- `IntervalSound` as first written. -/
def IntervalSoundAsFirstWritten : Prop :=
  ∀ (refutes : List Rel → Bool) (facts : List Rel) (v : Term) (t : IntTy) (i : Itv),
    (∀ c c', c ≤ c' → refutes (facts ++ [rLe v (tK (c' - 1))]) = true →
      refutes (facts ++ [rLe v (tK (c - 1))]) = true) →
    (∀ c c', c ≤ c' → refutes (facts ++ [rLe (tK (c + 1)) v]) = true →
      refutes (facts ++ [rLe (tK (c' + 1)) v]) = true) →
    refutes (facts ++ [rLe v (tK (t.lo - 1))]) = true → refutes (facts ++ [rLe (tK (t.hi + 1)) v]) = true →
    intervalOf refutes facts v t = some i → IsIntervalLo refutes facts v i.lo ∧ IsIntervalHi refutes facts v i.hi

/-- Refutes every nonempty list. -/
def refutesNonempty (l : List Rel) : Bool := !l.isEmpty

theorem nonempty_interval : intervalOf refutesNonempty [] tR .u8 = some ⟨255, 0⟩ := by
  decide +kernel

theorem intervalSoundAsFirstWritten_fails : ¬ IntervalSoundAsFirstWritten := by
  intro h
  have hs := h refutesNonempty [] tR .u8 ⟨255, 0⟩ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) rfl rfl
    nonempty_interval
  have h2 := hs.1.2 256 (by decide)
  exact absurd h2 (by decide +kernel)

/-- The counterexample refutes a bound at the range's end, which the restated
statement's premise does not admit. -/
theorem refutesNonempty_refutes_end : refutesNonempty ([] ++ [rLe tR (tK IntTy.u8.hi)]) = true := by
  decide +kernel

/-- Refutes a list that bounds r below 3 or above 10, as at a point whose
facts give r the interval [3, 10]. -/
def refutesOutside (l : List Rel) : Bool :=
  l.any fun
    | .cmp .le (.name _) (.lit _ _ c) => decide (c < 3)
    | .cmp .le (.lit _ _ c) (.name _) => decide (10 < c)
    | _ => false

theorem refutesOutside_upper (z : Int) : refutesOutside ([] ++ [rLe tR (tK z)]) = decide (z < 3) := by
  simp [refutesOutside, rLe, tR, tK]

theorem refutesOutside_lower (z : Int) : refutesOutside ([] ++ [rLe (tK z) tR]) = decide (10 < z) := by
  simp [refutesOutside, rLe, tR, tK]

/-- `refutesOutside` at u8 meets every premise of `IntervalSound`. -/
theorem refutesOutside_premises :
    (∀ c c', c ≤ c' → refutesOutside ([] ++ [rLe tR (tK (c' - 1))]) = true →
      refutesOutside ([] ++ [rLe tR (tK (c - 1))]) = true) ∧
    (∀ c c', c ≤ c' → refutesOutside ([] ++ [rLe (tK (c + 1)) tR]) = true →
      refutesOutside ([] ++ [rLe (tK (c' + 1)) tR]) = true) ∧
    refutesOutside ([] ++ [rLe tR (tK (IntTy.u8.lo - 1))]) = true ∧
    refutesOutside ([] ++ [rLe (tK (IntTy.u8.hi + 1)) tR]) = true ∧
    refutesOutside ([] ++ [rLe tR (tK IntTy.u8.hi)]) = false ∧
    refutesOutside ([] ++ [rLe (tK IntTy.u8.lo) tR]) = false ∧
    intervalOf refutesOutside [] tR .u8 = some ⟨3, 10⟩ := by
  refine ⟨fun c c' hc h => ?_, fun c c' hc h => ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [refutesOutside_upper] at h ⊢
    simp only [decide_eq_true_eq] at h ⊢
    omega
  · rw [refutesOutside_lower] at h ⊢
    simp only [decide_eq_true_eq] at h ⊢
    omega

/-- There the interval found is the one OP-18 defines, [3, 10]. -/
theorem refutesOutside_interval :
    IsIntervalLo refutesOutside [] tR 3 ∧ IsIntervalHi refutesOutside [] tR 10 := by
  refine ⟨⟨by decide +kernel, fun c hc => ?_⟩, ⟨by decide +kernel, fun c hc => ?_⟩⟩
  · rw [refutesOutside_upper]
    simp only [decide_eq_false_iff_not]
    omega
  · rw [refutesOutside_lower]
    simp only [decide_eq_false_iff_not]
    omega

/-! ## WindowRowFactsSound: a row applied where it is not admitted, and a
layout that does not read back what it stores

As first written, `WindowRowFactsSound` asked of an application only that the
row give a value, and of the layout only that it give a head exactly to a
ring. A row's `eval` does not read its Operand types cell, so `place_front`
gives a value at a `Slots` window, which has no head, and its fact
`0 <= head(w')` has no value. Asked only of an application its row admits, it
still did not hold: a layout that keeps the length and the capacity in one
word stores a window it cannot read back, so after `take_back` `len(w')` has
no value. The statement now takes the application admitted by its row's
Operand types cell and a layout that reads back each window it stores
(`Layouts.ReadsBack`), as the machine's layout does. -/

/-- The empty inventory. -/
def winInv : Inventory := Inventory.of []

def winSlotsTy : Ty := Ty.prelude "Slots" [.int 32 false]

theorem winSlotsTy_shape : shapeOf winSlotsTy = some .slots := by
  first
  | decide +kernel
  | rfl

theorem machine_slots : Layouts.machine winSlotsTy = some (WindowLayout.machine false) := by
  show (shapeOf winSlotsTy).map (fun s => WindowLayout.machine s.isRing) = _
  rw [winSlotsTy_shape]
  all_goals rfl

theorem machine_false_head : (WindowLayout.machine false).head = none := by
  first
  | rfl
  | (simp [WindowLayout.machine]; done)

/-- A content in the machine's layout: `len`, `cap` and `head`, then the
slots. -/
def winContent (len cap head : Nat) (slots : List (Option Owned)) : Owned :=
  .agg false 0 (.full (u64V len) (.full (u64V cap) (.full (u64V head)
    (.full (.agg false 0 (Parts.ofList slots)) .nil))))

/-! At capacity zero a ring's head is zero: a head of 5 is above the capacity,
which TYPE-12 gives as its bound in every state. -/
#guard ((WindowLayout.machine true).view (winContent 0 0 0 [])).isSome
#guard ((WindowLayout.machine true).view (winContent 0 0 5 [])).isNone

/-- What the machine's layout stores in a content of four parts whose last is
an aggregate. -/
theorem machine_store_content (ring : Bool) (a b c : Owned) (heap : Bool) (tag : Nat) (ss : Parts)
    (v : View) :
    (WindowLayout.machine ring).store (.agg false 0 (.full a (.full b (.full c (.full (.agg heap tag ss) .nil))))) v =
      some (.agg false 0 (.full (u64V v.len) (.full (u64V v.cap)
        (.full (if ring then u64V v.head else c) (.full (.agg heap tag (Parts.ofList v.slots)) .nil))))) := by
  cases ring <;>
    simp [WinFacts.store_split, WinFacts.capSet, WinFacts.headSet, WinFacts.slotsSet, WindowLayout.machine,
      Layout.len, Layout.cap, Layout.head, Layout.slots, WinFacts.setAt_single, Parts.set?, Owned.at?, Parts.get?]

/-- `place_front` stores the view it computes and gives the unit. -/
theorem placeFront_eval_of {lay : Layouts} {t e : Ty} {w x w' : Owned} {L : WindowLayout} {v : View}
    (hv : viewOf lay t w = some (L, v)) (hlt : v.len < v.cap)
    (hs : L.store w { v with elems := x :: v.elems, head := (v.head + v.cap - 1) % v.cap } = some w') :
    winPlaceFront.eval lay [t, e] [w, x] = some { windows := [w'], result := .unit } := by
  simp only [winPlaceFront, Option.bind_eq_bind]
  refine WinFacts.bind_of hv ?_
  try dsimp only
  first
  | (simp only [hlt, ↓reduceIte]; exact WinFacts.bind_of hs rfl)
  | (rw [ite_eq_left hlt]; exact WinFacts.bind_of hs rfl)
  | (simp [hlt, hs]; done)

/-- `place_back` stores the view it computes and gives the unit. -/
theorem placeBack_eval_of {lay : Layouts} {t e : Ty} {w x w' : Owned} {L : WindowLayout} {v : View}
    (hv : viewOf lay t w = some (L, v)) (hlt : v.len < v.cap)
    (hs : L.store w { v with elems := v.elems ++ [x] } = some w') :
    winPlaceBack.eval lay [t, e] [w, x] = some { windows := [w'], result := .unit } := by
  simp only [winPlaceBack, Option.bind_eq_bind]
  refine WinFacts.bind_of hv ?_
  try dsimp only
  first
  | (simp only [hlt, ↓reduceIte]; exact WinFacts.bind_of hs rfl)
  | (rw [ite_eq_left hlt]; exact WinFacts.bind_of hs rfl)
  | (simp [hlt, hs]; done)

/-- `take_back` stores the view it computes and hands over the last element. -/
theorem takeBack_eval_of {lay : Layouts} {t : Ty} {w x w' : Owned} {L : WindowLayout} {v : View}
    (hv : viewOf lay t w = some (L, v)) (hx : v.elems.getLast? = some x)
    (hs : L.store w { v with elems := v.elems.dropLast } = some w') :
    winTakeBack.eval lay [t] [w] = some { windows := [w'], result := x } := by
  simp only [winTakeBack, Option.bind_eq_bind]
  refine WinFacts.bind_of hv ?_
  try dsimp only
  refine WinFacts.bind_of hx ?_
  exact WinFacts.bind_of hs rfl

/-- A `Slots` window of length 1 and capacity 2. -/
def frontW : Owned := winContent 1 2 0 [some (.int 32 false 5), none]

/-- The window of 5 and then 7 at capacity 2, its head word 0. -/
def twoContent : Owned := winContent 2 2 0 [some (.int 32 false 5), some (.int 32 false 7)]

theorem frontW_view :
    viewOf Layouts.machine winSlotsTy frontW = some (WindowLayout.machine false, ⟨[.int 32 false 5], 2, 0⟩) := by
  decide +kernel

/-- `place_front` stores 7 then 5 from head 1, which a `Slots` window's
layout keeps nowhere. -/
theorem front_store :
    (WindowLayout.machine false).store frontW ⟨[.int 32 false 7, .int 32 false 5], 2, 1⟩ = some twoContent := by
  rw [frontW, winContent, machine_store_content]
  decide +kernel

/-- `place_front` of 7 at the `Slots` window gives a value, though its
Operand types cell admits only a ring. -/
theorem front_eval : winPlaceFront.eval Layouts.machine [winSlotsTy, .int 32 false] [frontW, .int 32 false 7] =
    some { windows := [twoContent], result := .unit } :=
  placeFront_eval_of frontW_view (by decide) front_store

/-- There `0 <= head(w')` has no value: a `Slots` window has no head. -/
theorem front_head_none :
    evalRel (factSetting winInv [] .canonical Layouts.machine)
      (factFrame winInv [] .canonical Layouts.machine
        (winEnv winPlaceFront [winSlotsTy, .int 32 false] [frontW, .int 32 false 7]
          { windows := [twoContent], result := .unit }))
      (rLe (tK 0) (tM "w'" "head")) = none := by
  have henv := WinFacts.env_wv winPlaceFront winSlotsTy (.int 32 false) frontW (.int 32 false 7) twoContent
    { windows := [twoContent], result := .unit } rfl rfl winSlotsTy_shape rfl
  have lw' : List.lookup "w'" (winEnv winPlaceFront [winSlotsTy, .int 32 false] [frontW, .int 32 false 7]
      { windows := [twoContent], result := .unit }) = some (twoContent, winSlotsTy) := by
    rw [henv, WinFacts.lookup_ne (x := "w'") (y := "w") _ _ (by first | decide | simp),
      WinFacts.lookup_ne (x := "w'") (y := "v") _ _ (by first | decide | simp), WinFacts.lookup_self]
  have hv := WinFacts.evalVal_tM_none (inv := winInv) (ctx := []) (n := NanRule.canonical) lw' machine_slots
    (WinFacts.measure_head_none machine_false_head)
  exact WinFacts.evalRel_cmp_none_right hv

/-- `WindowRowFactsSound` as first written. -/
def WindowRowFactsSoundAsFirstWritten : Prop :=
  ∀ (inv : Inventory) (lay : Layouts) (row : WindowRow) (tys : List Ty) (vs : List Owned) (res : WinResult),
    Layouts.HeadsFollowShapes lay → row ∈ windowRows → row.eval lay tys vs = some res →
      ∀ r ∈ row.facts tys, relHolds inv [] NanRule.canonical lay (winEnv row tys vs res) r

theorem windowRowFactsSoundAsFirstWritten_fails : ¬ WindowRowFactsSoundAsFirstWritten := by
  intro h
  have hr := h winInv Layouts.machine winPlaceFront [winSlotsTy, .int 32 false] [frontW, .int 32 false 7] _
    machine_headsFollowShapes (by simp [windowRows]) front_eval (rLe (tK 0) (tM "w'" "head"))
    (by first | (simp [winPlaceFront]; done) | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  unfold relHolds at hr
  rw [front_head_none] at hr
  exact absurd hr (by simp)

/-- `place_front`'s Operand types cell admits only a ring, so the restated
statement does not speak of this application. -/
theorem front_not_admitted : (winPlaceFront.admits [winSlotsTy, .int 32 false]).isSome = false := by
  first
  | decide +kernel
  | (simp [winPlaceFront, winAdmits, winSlotsTy_shape, winElem, winSlotsTy, Ty.prelude, ringShapes]; done)

/-- `WindowRowFactsSound` with the application admitted by its row's Operand
types cell, and nothing asked of reading back. -/
def WindowRowFactsSoundAdmitted : Prop :=
  ∀ (inv : Inventory) (lay : Layouts) (row : WindowRow) (tys : List Ty) (vs : List Owned) (res : WinResult),
    Layouts.HeadsFollowShapes lay → row ∈ windowRows → (row.admits tys).isSome = true →
      row.eval lay tys vs = some res →
        ∀ r ∈ row.facts tys, relHolds inv [] NanRule.canonical lay (winEnv row tys vs res) r

/-- A layout whose length and capacity are one word. -/
def oneWord : WindowLayout := { len := [0], cap := .path [0], head := none, slots := [3] }

/-- The machine's layout for a ring, `oneWord` for every other window. -/
def oneWordLays : Layouts := fun t =>
  (shapeOf t).map fun s => if s.isRing then WindowLayout.machine true else oneWord

theorem oneWordLays_headsFollowShapes : Layouts.HeadsFollowShapes oneWordLays := by
  intro t L h
  cases hs : shapeOf t with
  | none => simp [oneWordLays, hs] at h
  | some s =>
    simp [oneWordLays, hs] at h
    subst h
    cases s <;> simp [WindowLayout.machine, oneWord, isRingTy, hs, WinShape.isRing]

theorem oneWord_slots : oneWordLays winSlotsTy = some oneWord := by
  show (shapeOf winSlotsTy).map (fun s => if s.isRing then WindowLayout.machine true else oneWord) = _
  rw [winSlotsTy_shape]
  all_goals rfl

/-- What `oneWord` stores in a content of four parts whose last is an
aggregate: the capacity, written after the length, over it. -/
theorem oneWord_store (a b c : Owned) (heap : Bool) (tag : Nat) (ss : Parts) (v : View) :
    oneWord.store (.agg false 0 (.full a (.full b (.full c (.full (.agg heap tag ss) .nil))))) v =
      some (.agg false 0 (.full (u64V v.cap) (.full b (.full c (.full (.agg heap tag (Parts.ofList v.slots))
        .nil))))) := by
  simp [WinFacts.store_split, WinFacts.capSet, WinFacts.headSet, WinFacts.slotsSet, oneWord,
    WinFacts.setAt_single, Parts.set?, Owned.at?, Parts.get?]

/-- A full `Slots` window of one element. -/
def fullW : Owned := winContent 1 1 0 [some (.int 32 false 5)]

/-- What `take_back` leaves of it through `oneWord`. -/
def emptiedW : Owned := winContent 1 1 0 [none]

theorem fullW_view : viewOf oneWordLays winSlotsTy fullW = some (oneWord, ⟨[.int 32 false 5], 1, 0⟩) := by
  decide +kernel

theorem full_store : oneWord.store fullW ⟨[], 1, 0⟩ = some emptiedW := by
  rw [fullW, winContent, oneWord_store]
  decide +kernel

theorem emptiedW_view : oneWord.view emptiedW = none := by
  decide +kernel

theorem full_admitted : (winTakeBack.admits [winSlotsTy]).isSome = true := by
  first
  | decide +kernel
  | decide
  | rfl
  | (simp [winTakeBack, winAdmits, winSlotsTy_shape, winElem, winSlotsTy, Ty.prelude, backShapes, Ty.beq]; done)

theorem full_eval :
    winTakeBack.eval oneWordLays [winSlotsTy] [fullW] = some { windows := [emptiedW], result := .int 32 false 5 } :=
  takeBack_eval_of fullW_view rfl full_store

/-- There `len(w') + 1 == len(w)` has no value: `oneWord` reads no window
from what it stored. -/
theorem full_len_none :
    evalRel (factSetting winInv [] .canonical oneWordLays)
      (factFrame winInv [] .canonical oneWordLays
        (winEnv winTakeBack [winSlotsTy] [fullW] { windows := [emptiedW], result := .int 32 false 5 }))
      (rEq (.add (tM "w'" "len") (tK 1)) (tM "w" "len")) = none := by
  have henv := WinFacts.env_w winTakeBack winSlotsTy fullW emptiedW
    { windows := [emptiedW], result := .int 32 false 5 } rfl rfl winSlotsTy_shape rfl
  have lw' : List.lookup "w'" (winEnv winTakeBack [winSlotsTy] [fullW]
      { windows := [emptiedW], result := .int 32 false 5 }) = some (emptiedW, winSlotsTy) := by
    rw [henv, WinFacts.lookup_ne (x := "w'") (y := "w") _ _ (by first | decide | simp), WinFacts.lookup_self]
  have hv := WinFacts.evalVal_tM_none (inv := winInv) (ctx := []) (n := NanRule.canonical) lw' oneWord_slots
    (WinFacts.measure_none_of_view emptiedW_view "len")
  exact WinFacts.evalRel_cmp_none_left (WinFacts.evalVal_add_none_left hv)

theorem windowRowFactsSoundAdmitted_fails : ¬ WindowRowFactsSoundAdmitted := by
  intro h
  have hr := h winInv oneWordLays winTakeBack [winSlotsTy] [fullW] _ oneWordLays_headsFollowShapes
    (by simp [windowRows]) full_admitted full_eval (rEq (.add (tM "w'" "len") (tK 1)) (tM "w" "len"))
    (by first | (simp [winTakeBack]; done) | exact List.mem_append_left _ (List.mem_singleton_self _))
  unfold relHolds at hr
  rw [full_len_none] at hr
  exact absurd hr (by simp)

/-- `oneWord` does not read back the window `take_back` stores, so the
restated statement does not speak of this layout. -/
theorem oneWordLays_not_readsBack : ¬ Layouts.ReadsBack oneWordLays := by
  intro h
  have hv := h winSlotsTy oneWord fullW emptiedW ⟨[.int 32 false 5], 1, 0⟩ ⟨[], 1, 0⟩
    (WinFacts.viewOf_some fullW_view).1 (WinFacts.viewOf_some fullW_view).2 (by decide) (by decide)
    (fun _ => rfl) full_store
  rw [emptiedW_view] at hv
  exact absurd hv (by simp)

theorem back_store :
    (WindowLayout.machine false).store frontW ⟨[.int 32 false 5, .int 32 false 7], 2, 0⟩ = some twoContent := by
  rw [frontW, winContent, machine_store_content]
  decide +kernel

theorem back_eval : winPlaceBack.eval Layouts.machine [winSlotsTy, .int 32 false] [frontW, .int 32 false 7] =
    some { windows := [twoContent], result := .unit } :=
  placeBack_eval_of frontW_view (by decide) back_store

theorem back_admitted : (winPlaceBack.admits [winSlotsTy, .int 32 false]).isSome = true := by
  first
  | decide +kernel
  | decide
  | rfl
  | (simp [winPlaceBack, winAdmits, winSlotsTy_shape, winElem, winSlotsTy, Ty.prelude, backShapes, Ty.beq]; done)

/-- `place_back` of 7 at the same window meets every premise of the restated
statement: the machine's layout gives a head exactly to a ring and reads back
each window it stores, and the row admits the application. -/
theorem back_premises :
    Layouts.HeadsFollowShapes Layouts.machine ∧ Layouts.ReadsBack Layouts.machine ∧
      winPlaceBack ∈ windowRows ∧ (winPlaceBack.admits [winSlotsTy, .int 32 false]).isSome = true ∧
      winPlaceBack.eval Layouts.machine [winSlotsTy, .int 32 false] [frontW, .int 32 false 7] =
        some { windows := [twoContent], result := .unit } :=
  ⟨machine_headsFollowShapes, machine_readsBack, by simp [windowRows], back_admitted, back_eval⟩

/-- There the restated statement gives every fact. -/
theorem back_facts :
    ∀ r ∈ winPlaceBack.facts [winSlotsTy, .int 32 false],
      relHolds winInv [] NanRule.canonical Layouts.machine
        (winEnv winPlaceBack [winSlotsTy, .int 32 false] [frontW, .int 32 false 7]
          { windows := [twoContent], result := .unit }) r :=
  windowRowFactsSound winInv Layouts.machine winPlaceBack _ _ _ machine_headsFollowShapes machine_readsBack
    (by simp [windowRows]) back_admitted back_eval

-- Evaluating the length fact there agrees with `back_facts`.
#guard evalRel (factSetting winInv [] .canonical Layouts.machine)
    (factFrame winInv [] .canonical Layouts.machine
      (winEnv winPlaceBack [winSlotsTy, .int 32 false] [frontW, .int 32 false 7]
        { windows := [twoContent], result := .unit }))
    (rEq (tM "w'" "len") (.add (tM "w" "len") (tK 1))) == some true

/-! ## The accumulation identity of `band`: no value of `Bool` at every inventory

`AccumulationIdentityBool` and `AccumulationIdentityLaws` as first written
quantify over every inventory, and `IdentityLaws` asks that the identity be a
value of the cell's type. A value of the prelude's `Bool` has that type only
where the inventory declares `Bool` (`HasType.enum_`), while `band`'s row
admits `Bool` operands at every inventory (`admitsBool`). At the inventory
that declares nothing, no value has type `Bool`, so `band`'s identity `true`
is not one, though `Family.ofRow` gives `band` a family there. -/

/-- `AccumulationIdentityBool` as first written. -/
def AccumulationIdentityBoolAsFirstWritten : Prop :=
  ∀ inv, ∀ o ∈ [Op.band, .bor, .bxor], IdentityLaws inv o Ty.bool

/-- `AccumulationIdentityLaws` as first written. -/
def AccumulationIdentityLawsAsFirstWritten : Prop :=
  ∀ inv o t fam, Family.ofRow inv o t = some fam → IdentityLaws inv o t

/-- The inventory that declares nothing. -/
def emptyInv : Inventory := ⟨[]⟩

/-- At the inventory that declares nothing, `Bool` takes the struct row. -/
theorem emptyInv_bool_row : rowOf emptyInv Ty.bool = Rows.struct_ := by
  first | rfl | simp [rowOf, namedRow, emptyInv, Inventory.find?, Ty.bool, Ty.prelude]

/-- At the inventory that declares nothing, no value has type `Bool`. -/
theorem emptyInv_no_bool {t : Ty} {v : Owned} (h : HasType emptyInv t v) : t ≠ Ty.bool := by
  intro ht
  have hr := emptyInv_bool_row
  rw [← ht] at hr
  cases h with
  | int => simp [Ty.bool, Ty.prelude] at ht
  | float => simp [Ty.bool, Ty.prelude] at ht
  | unit => simp [Ty.bool, Ty.prelude] at ht
  | struct_ _ _ _ _ _ _ hf _ _ => simp [emptyInv, Inventory.find?] at hf
  | fieldless _ _ _ _ hp _ => rw [hr] at hp; simp [Rows.struct_] at hp
  | enum_ _ _ _ _ _ _ _ _ hf _ _ _ => simp [emptyInv, Inventory.find?] at hf
  | array => simp [Ty.bool, Ty.prelude] at ht
  | box => simp [Ty.bool, Ty.prelude] at ht
  | handle _ _ hrel => rw [hr] at hrel; simp [Rows.struct_] at hrel

/-- `band` has a family at the inventory that declares nothing. -/
theorem emptyInv_band_family : (Family.ofRow emptyInv .band Ty.bool).isSome = true := by
  decide +kernel

theorem accumulationIdentityBoolAsFirstWritten_fails : ¬ AccumulationIdentityBoolAsFirstWritten := by
  intro h
  obtain ⟨e, _, _, he, _⟩ := h emptyInv .band (by simp)
  exact emptyInv_no_bool he rfl

theorem accumulationIdentityLawsAsFirstWritten_fails : ¬ AccumulationIdentityLawsAsFirstWritten := by
  intro h
  obtain ⟨fam, hf⟩ := Option.isSome_iff_exists.mp emptyInv_band_family
  obtain ⟨e, _, _, he, _⟩ := h emptyInv .band Ty.bool fam hf
  exact emptyInv_no_bool he rfl

/-- At a program's inventory, `band` has a family too, so the restated
`AccumulationIdentityLaws`, which speaks only of such inventories, is not
empty there. -/
theorem programInv_band_family : (Family.ofRow (Inventory.of []) .band Ty.bool).isSome = true := by
  decide +kernel

/-! ## ResultsInResultType: a `Bool` has no type where the inventory lacks it

`ResultsInResultType` as first written quantified over every inventory. The
rows that give a `Bool` or a `Result` admit their operand types at any
inventory, while a value of a prelude enum has a type only where the
inventory holds the prelude's declaration (`HasType.enum_`). So `<` on two
`u8` operands at the inventory that declares nothing gives `True()`, which has
no type there. At a program's inventory (`Inventory.of`), which the statement
now speaks of, the same `<` is selected, its operands are typed and its value
is typed. -/

/-- `ResultsInResultType` as first written. -/
def ResultsInResultTypeAsFirstWritten : Prop :=
  ∀ (inv : Inventory) (o : Op) (targs tys : List Ty) (row : ScalarRow) (rt : Ty) (n : NanRule)
    (vs : List Owned) (v : Owned),
    o.select? inv [] targs tys = some (row, rt) → OperandsTyped inv tys vs →
      row.eval n o targs vs = some v → HasType inv rt v

/-- `<` on two `u8` selects `rowOrder` with the Result type `Bool` at every
inventory: its Operand types cell does not read the inventory. -/
theorem lt_u8_selects (inv : Inventory) :
    Op.lt.select? inv [] [] [Ty.u8, Ty.u8] = some (rowOrder, Ty.bool) := by
  unfold Op.select?
  rw [show Op.rows .lt = [rowOrder] from rfl]
  rfl

theorem lt_u8_operands (inv : Inventory) :
    OperandsTyped inv [Ty.u8, Ty.u8] [.int 8 false 0, .int 8 false 1] := by
  refine ⟨rfl, ?_⟩
  intro p hp
  have hz : List.zip [Ty.u8, Ty.u8] [Owned.int 8 false 0, .int 8 false 1] =
      [(Ty.u8, .int 8 false 0), (Ty.u8, .int 8 false 1)] := rfl
  rw [hz] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact HasType.int 8 false 0 (by decide)
  · exact HasType.int 8 false 1 (by decide)

theorem lt_u8_eval :
    rowOrder.eval NanRule.canonical .lt [] [.int 8 false 0, .int 8 false 1] = some (Owned.bool true) :=
  rfl

theorem resultsInResultTypeAsFirstWritten_fails : ¬ ResultsInResultTypeAsFirstWritten := fun h =>
  emptyInv_no_bool
    (h emptyInv .lt [] [Ty.u8, Ty.u8] rowOrder Ty.bool NanRule.canonical
      [.int 8 false 0, .int 8 false 1] (Owned.bool true) (lt_u8_selects _) (lt_u8_operands _) lt_u8_eval)
    rfl

/-- At a program's inventory every premise of the restated statement holds
of the same `<`, and its value `True()` is a value of `Bool`. -/
theorem lt_u8_typed_at_program :
    Op.lt.select? (Inventory.of []) [] [] [Ty.u8, Ty.u8] = some (rowOrder, Ty.bool) ∧
      OperandsTyped (Inventory.of []) [Ty.u8, Ty.u8] [.int 8 false 0, .int 8 false 1] ∧
      rowOrder.eval NanRule.canonical .lt [] [.int 8 false 0, .int 8 false 1] = some (Owned.bool true) ∧
      HasType (Inventory.of []) Ty.bool (Owned.bool true) :=
  ⟨lt_u8_selects _, lt_u8_operands _, lt_u8_eval, Values.hasType_bool [] true⟩

end OpCounter
