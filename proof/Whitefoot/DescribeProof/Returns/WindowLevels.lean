module

public import Whitefoot.DescribeProof.Returns.WindowOutputs

/-! # Paths through the old version, the stored window and the new version -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

/-- Each proper prefix is an aggregate with room for the next index.
The final part itself can be vacant. -/
def AbovePath (w : Owned) (path : Path) : Prop :=
  ∀ pre k tail, path = pre ++ k :: tail →
    ∃ heap tag ps, w.at? pre = some (.agg heap tag ps) ∧ k < ps.length

/-- Choose one origin for this entire level, including every integer
when there is a further step. -/
def LevelFrom (out source : Owned) (pre : Path) (k : Nat) (tail : Path) : Prop :=
  ∃ h g tag xs ys, out.at? pre = some (.agg h tag xs) ∧
    source.at? pre = some (.agg g tag ys) ∧ k < xs.length ∧ xs.length = ys.length ∧
    (tail ≠ [] → ∀ j, j < xs.length → ∀ bits signed value,
      (Owned.agg h tag xs).at? [j] = some (.int bits signed value) ↔
      (Owned.agg g tag ys).at? [j] = some (.int bits signed value))

variable {old actual out : Owned} {path pre tail : Path} {k : Nat}

private theorem level_of_same {source : Owned} (above : AbovePath source path)
    (cut : path = pre ++ k :: tail) (same : out.at? pre = source.at? pre) :
    LevelFrom out source pre k tail := by
  obtain ⟨heap, tag, ps, atPre, bound⟩ := above pre k tail cut
  exact ⟨heap, heap, tag, ps, ps, same.trans atPre, atPre, bound, rfl,
    fun _ _ _ _ _ _ => Iff.rfl⟩

private theorem slot_bound {len cap head : Nat} {xs : Parts}
    (above : AbovePath (windowNode len cap head xs) path)
    (cut : path = [Layout.slots] ++ k :: tail) : k < xs.length := by
  obtain ⟨_, _, _, here, bound⟩ := above _ _ _ cut
  change some (Owned.agg false 0 xs) = _ at here
  cases here
  exact bound

private theorem node_level {len cap head : Nat} {xs ys : Parts}
    (bound : k < 4) : LevelFrom (windowNode len cap head xs) (windowNode len cap head ys) [] k tail := by
  unfold windowNode
  refine ⟨false, false, 0, _, _, rfl, rfl, bound, rfl, ?_⟩
  intro _ j inside bits signed value
  change j < 4 at inside
  match j with
  | 0 | 1 | 2 => exact Iff.rfl
  | 3 => constructor <;> intro eq <;> cases eq
  | _ + 4 => omega

/-- At the top use the complete descriptor of the actual output.
Below the slots use one subtree throughout. At the array itself a
further step exposes an aggregate in the old input, so the integer
comparison from the two typed inputs applies. -/
theorem PartialOutputs.level (outputs : PartialOutputs old actual out)
    (before : AbovePath old path) (after : AbovePath actual path)
    (cut : path = pre ++ k :: tail) :
    LevelFrom out old pre k tail ∨ LevelFrom out actual pre k tail := by
  obtain ⟨len, next, cap, head, xs, ys, zs, rfl, rfl, rfl, sx, sy, sz, origins, integers⟩ := outputs
  cases pre with
  | nil =>
    obtain ⟨_, _, _, here, bound⟩ := after _ _ _ cut
    change some (windowNode next cap head ys) = _ at here
    unfold windowNode at here
    cases here
    exact .inr (node_level bound)
  | cons j rest =>
    by_cases slots : j = Layout.slots
    · subst j
      cases rest with
      | nil =>
        have bound := slot_bound before cut
        right
        refine ⟨false, false, 0, zs, ys, rfl, rfl, by omega, sz.trans sy.symm, ?_⟩
        intro deep i inside bits signed value
        cases tail with
        | nil => exact (deep rfl).elim
        | cons h more =>
          obtain ⟨hp, tag, ps, element, _⟩ := before [Layout.slots, k] h more cut
          exact integers k hp tag ps element i (by omega) bits signed value
      | cons i more =>
        have bound := slot_bound (k := i) (tail := more ++ k :: tail) before cut
        rcases origins i (by omega) with same | kept
        · right
          apply level_of_same after cut
          rw [show Layout.slots :: i :: more = [Layout.slots, i] ++ more from rfl,
            rel_at?_append, rel_at?_append, same]
        · left
          apply level_of_same before cut
          rw [show Layout.slots :: i :: more = [Layout.slots, i] ++ more from rfl,
            rel_at?_append, rel_at?_append, kept]
    · right
      apply level_of_same after cut
      match j with
      | 0 | 1 | 2 => rfl
      | 3 => exact (slots rfl).elim
      | _ + 4 => rfl

theorem PartialOutputs.above (outputs : PartialOutputs old actual out)
    (before : AbovePath old path) (after : AbovePath actual path) : AbovePath out path := by
  intro pre k tail cut
  rcases outputs.level before after cut with h | h
  all_goals
    obtain ⟨heap, _, tag, ps, _, atPre, _, bound, _⟩ := h
    exact ⟨heap, tag, ps, atPre, bound⟩

end Kernel.DescribeProof.Returns
