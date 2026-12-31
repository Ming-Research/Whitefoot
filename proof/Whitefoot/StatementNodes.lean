module

public import Whitefoot.Rows
public import Whitefoot.SyntaxProof.DeliveryBasics

/-!
# What passes from a statement to the statements it holds

A property of trees that a node passes to each of its children (`Down`) holds
of the statement a node wraps, of each statement of its blocks, and so of the
statement at every position of a body where it holds of the body's own
(`down_stmt`, `down_blocks`, `down_stmtAt`).
-/

@[expose] public section


namespace Kernel.StatementNodes

/-- A property that holds of a node's children where it holds of the node. -/
def Down (C : Tree → Prop) : Prop := ∀ n k, C n → k ∈ n.kids → C k

variable {C : Tree → Prop} (down : Down C)
include down

theorem down_stmt {n : Tree} (h : C n) : C n.stmt := by
  unfold Tree.stmt
  split
  · exact down _ _ h List.mem_cons_self
  · exact h

theorem down_value {s v : Tree} (h : C s) (e : valueForm? s = some v) : C v := by
  unfold valueForm? at e
  split at e
  · exact down _ _ h (List.mem_of_find?_eq_some e)
  · cases e

theorem down_braced {n x : Tree} {b : List Tree} (h : C n) (hb : b ∈ bracedBlocks n.kids) (hx : x ∈ b) : C x :=
  down _ _ h (DeliveryProof.mem_bracedBlocks hb hx)

theorem down_first {n x : Tree} (h : C n) (hx : x ∈ (bracedBlocks n.kids).headD []) : C x := by
  cases e : bracedBlocks n.kids with
  | nil =>
    rw [e] at hx
    cases hx
  | cons b bs =>
    rw [e] at hx
    exact down_braced down h (by rw [e]; exact List.mem_cons_self) hx

theorem down_form {s : Tree} (h : C s) : ∀ b ∈ formBlocks s, ∀ x ∈ b, C x := by
  intro b hb x hx
  unfold formBlocks at hb
  dsimp only at hb
  repeat' split at hb
  all_goals first
    | (cases hb; done)
    | exact down_braced down h hb hx
    | (rcases List.mem_append.mp hb with hb | hb
       · exact down_braced down h hb hx
       · obtain rfl := List.mem_singleton.mp hb
         obtain rfl := List.mem_singleton.mp hx
         exact down _ _ h (List.mem_of_find?_eq_some (by assumption)))
    | (obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
       exact down_first down (down _ _ h (List.mem_filter.mp ha).1) hx)
    | (obtain rfl := List.mem_singleton.mp hb
       exact down_first down h hx)

theorem down_blocks {s : Tree} (h : C s) : ∀ b ∈ blocksOf s, ∀ x ∈ b, C x := by
  intro b hb
  unfold blocksOf at hb
  dsimp only at hb
  split at hb
  · exact down_form down (down_value down (down_stmt down h) (by assumption)) b hb
  · exact down_form down (down_stmt down h) b hb

theorem down_stmtAt : ∀ {pos : SPos} {ss : List Tree} {s : Tree}, (∀ x ∈ ss, C x) → stmtAt ss pos = some s → C s
  | [], _, _, _, h => by simp [stmtAt] at h
  | [i], _, _, all, h => by
    simp only [stmtAt] at h
    exact all _ (List.mem_of_getElem? h)
  | i :: k :: rest, _, _, all, h => by
    simp only [stmtAt] at h
    split at h
    · next x hx =>
      split at h
      · next b hb =>
        exact down_stmtAt (down_blocks down (all x (List.mem_of_getElem? hx)) b (List.mem_of_getElem? hb)) h
      · cases h
    · cases h

end Kernel.StatementNodes
