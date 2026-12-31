module

public import Whitefoot.DescribeProof.Returns.WindowObservations
public import Whitefoot.DescribeProof.Returns.WindowOutputs
public import Whitefoot.StateProof.ValuesFor

/-! # Observations below a partially written window -/

@[expose] public section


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
  obtain ⟨len, next, cap, head, xs, ys, zs, rfl, rfl, rfl, _, sy, sz, origins, _⟩ := outputs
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
          · have retained := (origins i inside).resolve_left eq
            have read := kept i tail path eq retained
            rw [← retained] at read
            exact read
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

/-- The caller's observations needed only for a retained prefix. -/
def RetainedReads {σ : StateSetting} (st : State σ) (a a' : ArrivalAt σ)
    (root : String) (p : Place) (old actual out : Owned) : Prop :=
  (st.formal? root = none → out = actual) ∧
  (out ≠ actual → ∀ d h ty, st.formal? root = some d → a.capture d = some h →
      (st.rootVer root).bind st.tyOf = some ty →
      ∀ part ∈ Kernel.observed st d (a.inputs d) a.entry ty (captureContents a'.store h),
      ∀ z, physicalObservation h part = some z →
      (p.covers z ≠ true → z.covers p = true → part.prefixOnly = true) ∧
      (p.covers z = true →
        let q := z.path.drop p.path.length
        ((q = [] ∨ q = [Layout.slots]) → part.lookup = none → part.prefixOnly = true) ∧
        ∀ i tail, q = Layout.slots :: i :: tail →
          out.at? [Layout.slots, i] ≠ actual.at? [Layout.slots, i] →
          out.at? [Layout.slots, i] = old.at? [Layout.slots, i] →
          partAlike (old.at? [Layout.slots, i]) (actual.at? [Layout.slots, i])
            {part with path := tail} = true))

/-- If the two outputs differ, only a formal can hide the difference.
For each physical observation distinguish a read above the window,
a whole aggregate read, and a read below a retained slot. -/
theorem PartialOutputs.window_alike {σ : StateSetting} {st : State σ} {a a' : ArrivalAt σ}
    {written : List (String × Place)} {root : String} {p : Place} {old actual out : Owned}
    (outputs : PartialOutputs old actual out) (ready : WindowRoot st a written root)
    (observations : RetainedReads st a a' root p old actual out) :
    windowAlike σ st a a' written root p out actual = true := by
  obtain ⟨ordinary, reads⟩ := observations
  have shapes : out.shape.isSome = true ∧ out.shape = actual.shape := by
    obtain ⟨_, _, _, _, _, _, _, _, rfl, rfl, _⟩ := outputs
    exact ⟨rfl, rfl⟩
  by_cases same : out = actual
  · subst actual
    exact ready.identical a' p shapes.1
  unfold windowAlike
  rw [ready.listed, shapes.1, shapes.2, beq_self_eq_true]
  simp only [Bool.true_and]
  cases formal : st.formal? root with
  | none => exact (same (ordinary formal)).elim
  | some d =>
    obtain ⟨h, ty, capture, typed⟩ := ready.formal d formal
    simp only [capture, typed]
    apply List.all_eq_true.mpr
    intro part member
    rw [Option.all_eq_true]
    intro z found
    obtain ⟨above, inside⟩ := reads same d h ty formal capture typed part member z found
    split
    · rename_i covered
      obtain ⟨aggregate, slots⟩ := inside covered
      apply outputs.observed
      · intro path none full
        exact (Bool.noConfusion ((aggregate path none).symm.trans full))
      · exact slots
    · rename_i outside
      cases covers : z.covers p with
      | false => rfl
      | true => simp [above outside covers]

end Kernel.DescribeProof.Returns
