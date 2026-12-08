import Whitefoot

/-!
# Instances the statements of part L5 do not hold of as first written

Each section gives an instance at which every hypothesis of one statement of
`Whitefoot/OpStatements.lean`, as part L5 first wrote it, holds and its
conclusion does not, so that statement is refuted.
-/

namespace OpCounter

open Kernel

/-! ## CornerHullExact: its monotonicity premise holds of every expression

`MonotoneOnParts` asks, of each single pair of operand lists, that one of the
two values be at most the other, which the order of the integers gives
always. So the premise excludes no expression, and an expression whose least
value lies inside an interval, such as -(a * a) on [-1, 1], has a corner hull
that misses it. -/

theorem monotoneOnParts_any (g : List Int → Int) (parts : List (List Itv)) :
    MonotoneOnParts g parts := by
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

theorem cornerHullExact_fails : ¬ CornerHullExact := by
  intro h
  have hm := (h negSquare [[⟨-1, 1⟩]] ⟨-1, -1⟩ (monotoneOnParts_any _ _) negSquare_hull).1 [0] zero_inParts
  exact absurd hm (by decide +kernel)

/-! ## IntervalSound: a refutation that refutes every literal added

The statement's premises tie `refutes` to the facts only through monotonicity
and through the two literals just outside the type's range. A `refutes` that
refutes every list but the facts themselves meets them all, and then the
search ends at the range's ends while the literal one past them is refuted
too, so the interval's ends are not the greatest and least the statement
asks for. -/

/-- Refutes every nonempty list. -/
def refutesNonempty (l : List Rel) : Bool := !l.isEmpty

theorem nonempty_interval : intervalOf refutesNonempty [] tR .u8 = some ⟨255, 0⟩ := by
  decide +kernel

theorem intervalSound_fails : ¬ IntervalSound := by
  intro h
  have hs := h refutesNonempty [] tR .u8 ⟨255, 0⟩ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) rfl rfl
    nonempty_interval
  have h2 := hs.1.2 256 (by decide)
  exact absurd h2 (by decide +kernel)

end OpCounter
