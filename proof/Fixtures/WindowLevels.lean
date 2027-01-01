import Whitefoot.DescribeProof.Returns.WindowLevels

/-! # Controls for a complete level on the way through a retained slot

These are model values. The deliberately mixed descriptor and the
changed linear origin test the comparison independently of typing.
-/

namespace WindowLevelChecks

open Kernel Kernel.DescribeProof.Returns

private def nested (n : Nat) : Owned := .agg false 0 (.full (u64V n) .nil)
private def slots (a b : Owned) : Parts := .full a (.full b .nil)
private def pair (len head x y : Nat) : Owned :=
  windowNode len 2 head (slots (nested x) (nested y))

private def old := pair 1 0 7 8
private def actual := pair 2 1 9 10
private def mixed := pair 2 0 7 10
private def retained := pair 2 1 7 10
private def wrong := pair 2 1 11 8
private def path : Path := [Layout.slots, 0, 0]

private def perWord (a b c : Owned) : Bool :=
  [Layout.len, Layout.cap, Layout.head].all fun j =>
    decide (c.at? [j] = a.at? [j]) || decide (c.at? [j] = b.at? [j])

#guard perWord old actual retained
#guard writesAlike retained actual path
#guard perWord old actual mixed
#guard writesAlike (pair 2 1 7 10) (pair 2 0 7 10) path
#guard writesAlike wrong actual path

/-- A full descriptor comparison fixes both length and head even
when the layout does not use the stored head. -/
private theorem words {l h a b m g c d : Nat}
    (level : LevelFrom (pair l h a b) (pair m g c d) [] Layout.slots [0, 0]) :
    l = m ∧ h = g := by
  obtain ⟨_, _, _, _, _, left, right, _, _, integers⟩ := level
  change some (pair l h a b) = _ at left
  change some (pair m g c d) = _ at right
  unfold pair windowNode at left right
  cases left
  cases right
  have len : some (u64V m) = some (u64V l) :=
    (integers (by decide) 0 (by change 0 < 4; decide) 64 false l).mp rfl
  have head : some (u64V g) = some (u64V h) :=
    (integers (by decide) 2 (by change 2 < 4; decide) 64 false h).mp rfl
  simp [u64V] at len head
  omega

theorem mixed_rejected :
    ¬ (LevelFrom mixed old [] Layout.slots [0, 0] ∨
       LevelFrom mixed actual [] Layout.slots [0, 0]) := by
  rintro (left | right)
  · exact absurd (words left).1 (by decide)
  · exact absurd (words right).2 (by decide)

theorem changed_origin :
    ¬ LevelFrom retained mixed [] Layout.slots [0, 0] := by
  intro level
  exact absurd (words level).2 (by decide)

private def before := windowNode 1 2 1 (.vacant (.full (nested 8) .nil))

/-- A retained element and a newly written element can have different
origins. The old hidden value at slot 1 is kept. -/
private def combined := pair 2 1 9 8

theorem two_origins : PartialOutputs before actual combined := by
  refine ⟨1, 2, 2, 1, .vacant (.full (nested 8) .nil),
    slots (nested 9) (nested 10), slots (nested 9) (nested 8),
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i bound
    match i with
    | 0 => exact .inl rfl
    | 1 => exact .inr rfl
    | _ + 2 => omega
  · intro _ _ _ _ _ j bound bits signed value
    match j with
    | 0 => exact Iff.rfl
    | 1 => constructor <;> intro eq <;> cases eq
    | _ + 2 => omega

private theorem above_second {w : Owned} {ps xs : Parts} {n : Nat}
    (node : w = .agg false 0 ps) (count : ps.length = 4)
    (array : w.at? [Layout.slots] = some (.agg false 0 xs)) (size : xs.length = 2)
    (element : w.at? [Layout.slots, 1] = some (nested n)) :
    AbovePath w [Layout.slots, 1, 0] := by
  intro pre k tail cut
  match pre with
  | [] =>
    cases cut
    exact ⟨false, 0, ps, by rw [node]; rfl, by rw [count]; decide⟩
  | [_] =>
    cases cut
    exact ⟨false, 0, xs, array, by rw [size]; decide⟩
  | [_, _] =>
    cases cut
    exact ⟨false, 0, .full (u64V n) .nil, element, by change 0 < 1; decide⟩
  | _ :: _ :: _ :: _ =>
    have sizeEq := congrArg List.length cut
    simp only [List.length_append, List.length_cons, List.length_nil] at sizeEq
    omega

theorem retained_path : AbovePath combined [Layout.slots, 1, 0] := by
  apply two_origins.above
  · exact above_second (n := 8) rfl rfl rfl rfl rfl
  · exact above_second (n := 10) rfl rfl rfl rfl rfl

theorem wrong_slot : ¬ PartialOutputs before actual wrong := by
  intro outputs
  obtain ⟨_, _, cap, _, _, _, _, _, eq, _, _, _, _, origins, _⟩ := outputs
  have capacity : some (u64V 2) = some (u64V cap) :=
    congrArg (fun w => w.at? [Layout.cap]) eq
  simp [u64V] at capacity
  rcases origins 0 (by omega) with same | kept
  · exact absurd same (by decide +kernel)
  · exact absurd kept (by decide +kernel)

/-- At the last index the integer elements themselves may differ.
With another step, an integer sibling would have to agree. -/
private def integers (n : Nat) := windowNode 2 2 0 (slots (nested 1) (u64V n))

theorem final_index : LevelFrom (integers 3) (integers 4) [Layout.slots] 1 [] := by
  exact ⟨false, false, 0, slots (nested 1) (u64V 3), slots (nested 1) (u64V 4),
    rfl, rfl, by decide, rfl, fun h => (h rfl).elim⟩

theorem nested_index : ¬ LevelFrom (integers 3) (integers 4) [Layout.slots] 0 [0] := by
  rintro ⟨_, _, _, _, _, left, right, _, _, agree⟩
  change some (Owned.agg false 0 (slots (nested 1) (u64V 3))) = _ at left
  change some (Owned.agg false 0 (slots (nested 1) (u64V 4))) = _ at right
  cases left
  cases right
  have eq : some (u64V 4) = some (u64V 3) :=
    (agree (by decide) 1 (by decide) 64 false 3).mp rfl
  exact absurd eq (by decide +kernel)

end WindowLevelChecks
