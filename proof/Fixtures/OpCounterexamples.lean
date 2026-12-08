import Whitefoot.OpProof.Common

/-!
# Two statements of part L5 as first written, and as restated

`CornerHullExact` and `IntervalSound` as part L5 first wrote them did not
hold: each section gives an instance at which every hypothesis of the first
form holds and its conclusion does not. The statements in
`Whitefoot/OpStatements.lean` now carry the premises OP-17 and OP-18 state;
each section shows that its counterexample fails a new premise, and gives an
instance at which every premise of the restated statement holds, so the
premises do not make the statement empty.
`research/investigations/spec-redesign/LEAN-L5.md`, "Two statements
restated", records both.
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
`0 <= head(w')` has no value. And a layout that keeps the length and the
capacity in one word stores a window it cannot read back, so after
`take_back`, an application its row admits, `len(w')` has no value. -/

/-- The empty inventory. -/
def winInv : Inventory := Inventory.of []

def winSlotsTy : Ty := Ty.prelude "Slots" [.int 32 false]

/-- A content in the machine's layout: `len`, `cap` and `head`, then the
slots. -/
def winContent (len cap head : Nat) (slots : List (Option Owned)) : Owned :=
  .agg false 0 (.full (u64V len) (.full (u64V cap) (.full (u64V head)
    (.full (.agg false 0 (Parts.ofList slots)) .nil))))

theorem machine_headsFollowShapes : Layouts.HeadsFollowShapes Layouts.machine := by
  intro t L h
  cases hs : shapeOf t with
  | none => simp [Layouts.machine, hs] at h
  | some s =>
    simp [Layouts.machine, hs] at h
    subst h
    cases s <;> simp [WindowLayout.machine, isRingTy, hs, WinShape.isRing]

/-- `place_front` at a `Slots` window of length 1 and capacity 2. -/
def frontVs : List Owned := [winContent 1 2 0 [some (.int 32 false 5), none], .int 32 false 7]

#guard (winPlaceFront.admits [winSlotsTy, .int 32 false]).isNone
#guard ((winPlaceFront.eval Layouts.machine [winSlotsTy, .int 32 false] frontVs).map fun res =>
    evalRel (factSetting winInv [] .canonical Layouts.machine)
      (factFrame winInv [] .canonical Layouts.machine (winEnv winPlaceFront [winSlotsTy, .int 32 false] frontVs res))
      (rLe (tK 0) (tM "w'" "head"))) == some none

-- diagnostics: which part of a window row the kernel reduces
example : "Slots" = "Slots" := by decide +kernel
example : shapeOf winSlotsTy = some .slots := by decide +kernel
example : shapeOf winSlotsTy = some .slots := by simp [shapeOf, winSlotsTy, Ty.prelude]
example : ((-3 : Int) ≤ 0) := by decide +kernel
example : (List.range 3).length = 3 := by decide +kernel
example : (natAt? (winContent 1 2 0 []) [0]) = some 1 := by decide +kernel
example : (Owned.setAt (winContent 1 2 0 []) [0] (some (u64V 2))).isSome = true := by decide +kernel
example : ((WindowLayout.machine false).view (winContent 1 2 0 [some (.int 32 false 5), none])).isSome = true := by
  decide +kernel
example : (viewOf Layouts.machine winSlotsTy (winContent 1 2 0 [some (.int 32 false 5), none])).isSome = true := by
  decide +kernel

theorem windowRowFactsSoundAsFirstWritten_fails : ¬ WindowRowFactsSound := by
  intro h
  have hs : (winPlaceFront.eval Layouts.machine [winSlotsTy, .int 32 false] frontVs).isSome = true := by
    decide +kernel
  have hf := h winInv Layouts.machine winPlaceFront [winSlotsTy, .int 32 false] frontVs _
    machine_headsFollowShapes (by simp [windowRows]) (Option.some_get hs).symm (rLe (tK 0) (tM "w'" "head"))
    (by simp [winPlaceFront])
  unfold relHolds at hf
  exact absurd hf (by decide +kernel)

/-- `WindowRowFactsSound` with the application admitted by its row's Operand
types cell. -/
def WindowRowFactsSoundAdmitted : Prop :=
  ∀ (inv : Inventory) (lay : Layouts) (row : WindowRow) (tys : List Ty) (vs : List Owned) (res : WinResult),
    Layouts.HeadsFollowShapes lay → row ∈ windowRows → (row.admits tys).isSome →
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

/-- A full `Slots` window of one element, read through `oneWord`. -/
def fullVs : List Owned := [winContent 1 1 0 [some (.int 32 false 5)]]

#guard (viewOf oneWordLays winSlotsTy (winContent 1 1 0 [some (.int 32 false 5)])).isSome
#guard ((winTakeBack.eval oneWordLays [winSlotsTy] fullVs).map fun res =>
    evalRel (factSetting winInv [] .canonical oneWordLays)
      (factFrame winInv [] .canonical oneWordLays (winEnv winTakeBack [winSlotsTy] fullVs res))
      (rEq (.add (tM "w'" "len") (tK 1)) (tM "w" "len"))) == some none

theorem windowRowFactsSoundAdmitted_fails : ¬ WindowRowFactsSoundAdmitted := by
  intro h
  have hs : (winTakeBack.eval oneWordLays [winSlotsTy] fullVs).isSome = true := by decide +kernel
  have ha : (winTakeBack.admits [winSlotsTy]).isSome = true := by decide +kernel
  have hf := h winInv oneWordLays winTakeBack [winSlotsTy] fullVs _
    oneWordLays_headsFollowShapes (by simp [windowRows]) ha (Option.some_get hs).symm
    (rEq (.add (tM "w'" "len") (tK 1)) (tM "w" "len")) (by simp [winTakeBack])
  unfold relHolds at hf
  exact absurd hf (by decide +kernel)

end OpCounter
