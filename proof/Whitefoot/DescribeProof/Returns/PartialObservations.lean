import Whitefoot.DescribeProof.Returns.WindowObservations
import Whitefoot.DescribeProof.Returns.WindowOutputs
import Whitefoot.StateProof.ValuesFor

/-! # Observations below a partially written window -/

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites

private theorem below_child {x y : Option Owned} {part : ObservedPart} {i : Nat} {tail : Path}
    (path : part.path = i :: tail) (shape : shapeAt x [] = shapeAt y [])
    (child : partAlike (x.bind (·.at? [i])) (y.bind (·.at? [i])) {part with path := tail} = true) :
    partAlike x y part = true := by
  have reads := alike_of_partAlike child
  apply part_alike
  refine ⟨?_, ?_, ?_⟩
  · intro q pre proper
    cases q with
    | nil => exact shape
    | cons j q =>
      obtain ⟨rest, eq⟩ := pre
      rw [path, List.cons_append, List.cons.injEq] at eq
      obtain ⟨sameIndex, eq⟩ := eq
      subst i
      have sub := reads.1 q ⟨rest, eq⟩ (by
        intro lookup same
        apply proper lookup
        rw [path]
        exact congrArg (List.cons _) same)
      unfold shapeAt
      rw [show j :: q = [j] ++ q from rfl, at_append, at_append]
      exact sub
  · intro none value
    rw [path, show i :: tail = [i] ++ tail from rfl, at_append, at_append]
    exact reads.2.1 none value
  · intro z mark lookup
    rw [path, show i :: tail = [i] ++ tail from rfl, at_append, at_append]
    exact reads.2.2 z mark lookup

private theorem aggregate_read {x y : Parts} {part : ObservedPart}
    (size : x.length = y.length) (path : part.path = [])
    (whole : part.lookup = none → part.prefixOnly = false → x = y) :
    partAlike (some (.agg false 0 x)) (some (.agg false 0 y)) part = true := by
  apply part_alike
  refine ⟨?_, ?_, ?_⟩
  · intro q pre _
    rw [path] at pre
    rw [List.prefix_nil.mp pre]
    change some (some (false, 0, x.length)) = some (some (false, 0, y.length))
    rw [size]
  · intro none value
    rw [whole none value]
  · intro z mark lookup
    rw [path]
    rfl

private theorem past_slot (ps : Parts) (i : Nat) (far : ps.length ≤ i) :
    (Owned.agg false 0 ps).at? [i] = none := by
  simp only [Owned.at?, PointValues.parts_beyond ps i far]

/-- A whole read of either aggregate needs all its slots. A read below
one slot only needs its suffix comparison when the two outputs differ
there and the version kept its old slot. -/
theorem PartialOutputs.observed {old actual out : Owned} {part : ObservedPart}
    (outputs : PartialOutputs old actual out)
    (whole : part.path = [] ∨ part.path = [Layout.slots] →
      part.lookup = none → part.prefixOnly = false → out = actual)
    (kept : ∀ i tail, part.path = Layout.slots :: i :: tail →
      out.at? [Layout.slots, i] ≠ actual.at? [Layout.slots, i] →
      out.at? [Layout.slots, i] = old.at? [Layout.slots, i] →
      partAlike (old.at? [Layout.slots, i]) (actual.at? [Layout.slots, i])
        {part with path := tail} = true) :
    partAlike (some out) (some actual) part = true := by
  obtain ⟨len, next, cap, head, xs, ys, zs, rfl, rfl, rfl, _, sy, sz, origins⟩ := outputs
  by_cases same : zs = ys
  · subst zs
    exact identical_part _ _
  have partialRead : part.path = [] ∨ part.path = [Layout.slots] →
      part.lookup = none → part.prefixOnly = false → False := by
    intro h none value
    have eq := whole h none value
    have slots : Owned.agg false 0 zs = .agg false 0 ys :=
      Option.some.inj (congrArg (fun w : Owned => w.at? [Layout.slots]) eq)
    cases slots
    exact same rfl
  cases path : part.path with
  | nil => exact aggregate_read rfl path fun n v => (partialRead (.inl path) n v).elim
  | cons j rest =>
    refine below_child path ?_ ?_
    · rfl
    by_cases slot : j = Layout.slots
    · subst j
      change partAlike (some (.agg false 0 zs)) (some (.agg false 0 ys)) _ = true
      have size := sz.trans sy.symm
      cases rest with
      | nil => exact aggregate_read size rfl fun n v => (partialRead (.inr path) n v).elim
      | cons i tail =>
        refine below_child (i := i) (tail := tail) rfl ?_ ?_
        · change some (some (false, 0, zs.length)) = some (some (false, 0, ys.length))
          rw [size]
        · change partAlike ((Owned.agg false 0 zs).at? [i]) ((Owned.agg false 0 ys).at? [i])
            {part with path := tail} = true
          by_cases eq : (Owned.agg false 0 zs).at? [i] = (Owned.agg false 0 ys).at? [i]
          · rw [eq]
            exact identical_part _ _
          by_cases inside : i < cap
          · exact kept i tail path eq ((origins i inside).resolve_left eq)
          · exact (eq ((past_slot zs i (by omega)).trans (past_slot ys i (by omega)).symm)).elim
    · have eq : (windowNode next cap head zs).at? [j] = (windowNode next cap head ys).at? [j] := by
        match j with
        | 0 | 1 | 2 => rfl
        | 3 => exact (slot rfl).elim
        | _ + 4 => rfl
      change partAlike ((windowNode next cap head zs).at? [j])
        ((windowNode next cap head ys).at? [j]) {part with path := rest} = true
      rw [eq]
      exact identical_part _ _

end Kernel.DescribeProof.Returns
