module

public import Whitefoot.Rows
public import Whitefoot.SyntaxProof.DeliveryBasics

/-!
# The statement positions of a body are all of them

`bodyPositions` lists every position at which a body has a statement, and
`positionsUnder` every one at or below a position: a statement of a block is
a smaller tree than the statement that holds the block, so the fuel of each
list, a count of nodes, is enough for any tree.
-/

@[expose] public section


namespace Kernel

open DeliveryProof

private theorem value_size {s v : Tree} (h : valueForm? s = some v) : size v ≤ size s := by
  unfold valueForm? at h
  split at h
  · have mem := List.mem_of_find?_eq_some h
    cases s with
    | leaf _ => cases mem
    | node p kids =>
      have := size_le_sizeL (show v ∈ kids from mem)
      rw [size_node]
      omega
  · cases h

private theorem kid_size {s k : Tree} (h : k ∈ s.kids) : size k < size s := by
  cases s with
  | leaf _ => cases h
  | node p kids =>
    have := size_le_sizeL (show k ∈ kids from h)
    rw [size_node]
    omega

private theorem stmt_size (s : Tree) : size s.stmt ≤ size s := by
  unfold Tree.stmt
  split
  · exact Nat.le_of_lt (kid_size List.mem_cons_self)
  · exact Nat.le_refl _

private theorem firstBraced_size {n x : Tree} (h : x ∈ (bracedBlocks n.kids).headD []) : size x < size n := by
  cases e : bracedBlocks n.kids with
  | nil =>
    rw [e] at h
    exact absurd h (by simp)
  | cons b bs =>
    rw [e] at h
    exact kid_size (mem_bracedBlocks (show b ∈ bracedBlocks n.kids by rw [e]; exact List.mem_cons_self) h)

private theorem form_size {s x : Tree} {b : List Tree} (hb : b ∈ formBlocks s) (hx : x ∈ b) : size x < size s := by
  unfold formBlocks at hb
  dsimp only at hb
  repeat' split at hb
  all_goals first
    | (cases hb; done)
    | exact kid_size (mem_bracedBlocks hb hx)
    | (rcases List.mem_append.mp hb with hb | hb
       · exact kid_size (mem_bracedBlocks hb hx)
       · obtain rfl := List.mem_singleton.mp hb
         obtain rfl := List.mem_singleton.mp hx
         exact kid_size (List.mem_of_find?_eq_some (by assumption)))
    | (obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
       exact Nat.lt_trans (firstBraced_size hx) (kid_size (List.mem_filter.mp ha).1))
    | (obtain rfl := List.mem_singleton.mp hb
       exact firstBraced_size hx)

/-- A statement of a block is a smaller tree than the one that holds the
block. -/
theorem blocksOf_size {s x : Tree} {b : List Tree} (hb : b ∈ blocksOf s) (hx : x ∈ b) : x.size < s.size := by
  unfold blocksOf at hb
  dsimp only at hb
  split at hb
  · exact Nat.lt_of_lt_of_le (form_size hb hx) (Nat.le_trans (value_size (by assumption)) (stmt_size s))
  · exact Nat.lt_of_lt_of_le (form_size hb hx) (stmt_size s)

private theorem indexed_mem {α : Type} {xs : List α} {i : Nat} {x : α} (h : xs[i]? = some x) :
    (i, x) ∈ (List.range xs.length).zip xs := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have bound : i < ((List.range xs.length).zip xs).length := by simpa
  have mem := List.getElem_mem bound
  simpa [List.getElem_zip] using mem

/-- With fuel for each statement of the block, `positionsIn` lists every
position below it. -/
theorem mem_positionsIn : ∀ (fuel : Nat) (ss : List Tree) (b pos : SPos) {s : Tree},
    (∀ x ∈ ss, x.size ≤ fuel) → stmtAt ss pos = some s → b ++ pos ∈ positionsIn fuel ss b
  | _, _, _, [], _, _, found => by simp [stmtAt] at found
  | 0, ss, _, i :: tail, _, enough, found => by
    exfalso
    have none : ss = [] := by
      cases ss with
      | nil => rfl
      | cons x _ => exact absurd (enough x List.mem_cons_self) (Nat.not_le.mpr (size_pos x))
    subst none
    cases tail <;> simp [stmtAt] at found
  | fuel + 1, ss, b, [i], s, _, found => by
    have get : ss[i]? = some s := found
    simp only [positionsIn]
    exact List.mem_flatMap.mpr ⟨(i, s), indexed_mem get, List.mem_cons_self⟩
  | fuel + 1, ss, b, i :: k :: rest, s, enough, found => by
    simp only [positionsIn]
    cases hs : ss[i]? with
    | none => simp [stmtAt, hs] at found
    | some outer =>
      cases hb : (blocksOf outer)[k]? with
      | none => simp [stmtAt, hs, hb] at found
      | some block =>
        simp only [stmtAt, hs, hb] at found
        have fits : ∀ x ∈ block, x.size ≤ fuel := fun x hx => by
          have := blocksOf_size (List.mem_of_getElem? hb) hx
          have := enough outer (List.mem_of_getElem? hs)
          omega
        have inside := mem_positionsIn fuel block ((b ++ [i]) ++ [k]) rest fits found
        refine List.mem_flatMap.mpr ⟨(i, outer), indexed_mem hs, List.mem_cons_of_mem _ ?_⟩
        exact List.mem_flatMap.mpr ⟨(k, block), indexed_mem hb, by simpa [List.append_assoc] using inside⟩

/-- Each position at which a body has a statement is listed. -/
theorem mem_bodyPositions {body : List Tree} {pos : SPos} {s : Tree} (found : stmtAt body pos = some s) :
    pos ∈ bodyPositions body :=
  mem_positionsIn _ body [] pos (fun _ hx => size_le_sizeL hx) found

theorem mem_bodyPositions_of_info {f : SourceFn} {pos : SPos} {pi : PosInfo} (h : posInfo f pos = some pi) :
    pos ∈ bodyPositions f.body := by
  unfold posInfo at h
  obtain ⟨s, found, _⟩ := Option.map_eq_some_iff.mp h
  exact mem_bodyPositions found

/-- The position itself is the first listed under it. -/
theorem mem_positionsUnder_self {body : List Tree} {q : SPos} {s : Tree} (at' : stmtAt body q = some s) :
    q ∈ positionsUnder body q := by
  simp only [positionsUnder, at']
  exact List.mem_cons_self

/-- Each position inside a block of the statement at `q` at which the block
has a statement is listed under `q`. -/
theorem mem_positionsUnder {body : List Tree} {q rest : SPos} {k : Nat} {s t : Tree} {block : List Tree}
    (at' : stmtAt body q = some s) (hb : (blocksOf s)[k]? = some block) (found : stmtAt block rest = some t) :
    q ++ k :: rest ∈ positionsUnder body q := by
  simp only [positionsUnder, at']
  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(k, block), indexed_mem hb, ?_⟩)
  have inside := mem_positionsIn s.size block (q ++ [k]) rest
    (fun x hx => Nat.le_of_lt (blocksOf_size (List.mem_of_getElem? hb) hx)) found
  simpa [List.append_assoc] using inside

end Kernel
