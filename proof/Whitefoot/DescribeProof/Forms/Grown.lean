module

public import Whitefoot.DescribeProof.Forms.Params
public import Whitefoot.SyntaxProof.DeliveryBasics

/-!
# A statement of a source is one the grammar derives (part L8, #2025)

A function of a source read truly is derived by its production, and so is each
node below it: a statement at a position of the body (`grown_at`), its value
form and its blocks.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

/-- A tree that, where it is a node, is one its production derives. -/
def Grown (n : Tree) : Prop := ∀ p ks, n = .node p ks → Shapes (.ref p) [.node p ks]

namespace Grown

theorem kid {n k : Tree} (h : Grown n) (mem : k ∈ n.kids) : Grown k := by
  obtain ⟨p, ks, rfl, mem⟩ := kid_of_kids mem
  rintro q cs rfl
  exact shapes_kid (h p ks rfl) mem

theorem stmt {n : Tree} (h : Grown n) : Grown n.stmt := by
  unfold Tree.stmt
  split
  · exact h.kid List.mem_cons_self
  · exact h

theorem value {s v : Tree} (h : Grown s) (e : valueForm? s = some v) : Grown v := by
  unfold valueForm? at e
  split at e
  · exact h.kid (List.mem_of_find?_eq_some e)
  · cases e

theorem braced {n x : Tree} {b : List Tree} (h : Grown n) (hb : b ∈ bracedBlocks n.kids) (hx : x ∈ b) : Grown x :=
  h.kid (DeliveryProof.mem_bracedBlocks hb hx)

theorem firstBraced {n x : Tree} (h : Grown n) (hx : x ∈ (bracedBlocks n.kids).headD []) : Grown x := by
  cases e : bracedBlocks n.kids with
  | nil =>
    rw [e] at hx
    exact absurd hx List.not_mem_nil
  | cons b bs =>
    rw [e] at hx
    exact h.braced (by rw [e]; exact List.mem_cons_self) hx

theorem form {s : Tree} (h : Grown s) : ∀ b ∈ formBlocks s, ∀ x ∈ b, Grown x := by
  intro b hb x hx
  unfold formBlocks at hb
  dsimp only at hb
  repeat' split at hb
  all_goals first
    | (cases hb; done)
    | exact h.braced hb hx
    | (rcases List.mem_append.mp hb with hb | hb
       · exact h.braced hb hx
       · obtain rfl := List.mem_singleton.mp hb
         obtain rfl := List.mem_singleton.mp hx
         exact h.kid (List.mem_of_find?_eq_some (by assumption)))
    | (obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
       exact firstBraced (h.kid (List.mem_filter.mp ha).1) hx)
    | (obtain rfl := List.mem_singleton.mp hb
       exact h.firstBraced hx)

theorem blocks {s : Tree} (h : Grown s) : ∀ b ∈ blocksOf s, ∀ x ∈ b, Grown x := by
  intro b hb
  unfold blocksOf at hb
  dsimp only at hb
  split at hb
  · exact (h.stmt.value (by assumption)).form b hb
  · exact h.stmt.form b hb

theorem stmtAt : ∀ {pos : SPos} {ss : List Tree} {s : Tree}, (∀ x ∈ ss, Grown x) →
    Kernel.stmtAt ss pos = some s → Grown s
  | [], _, _, _, h => by simp [Kernel.stmtAt] at h
  | [i], _, _, all, h => by
    simp only [Kernel.stmtAt] at h
    exact all _ (List.mem_of_getElem? h)
  | i :: k :: rest, _, _, all, h => by
    simp only [Kernel.stmtAt] at h
    split at h
    · rename_i x hx
      split at h
      · rename_i b hb
        exact stmtAt (blocks (all x (List.mem_of_getElem? hx)) b (List.mem_of_getElem? hb)) h
      · cases h
    · cases h

end Grown

/-- A statement of a function of a source read truly is one the grammar
derives. -/
theorem grown_at {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns)
    {pos : SPos} {s : Tree} (stands : stmtAt f.body pos = some s) : Grown s.stmt := by
  obtain ⟨dks, rfl, readable⟩ := fn_derived reads hf
  have whole : Grown (.node "fn_decl" dks) := by
    rintro p ks eq
    cases eq
    exact readable.shapes
  exact (Grown.stmtAt (fun x mem => whole.firstBraced (List.mem_filter.1 mem).1) stands).stmt

end FormsProof

end Kernel
