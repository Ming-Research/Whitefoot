module

public import Whitefoot.FormedRows.Syntax

/-!
# Shapes of executable operands

The rows split on the children of a node. Keep just those children and the
literal check, so that a saved operand can use the same description as one
read from the derivation.
-/

@[expose] public section


namespace Kernel.FormedRows

open DeliveryProof ReadRecords Ebnf

mutual
inductive AtomShape : Tree → Prop
  | literal (t : Tok) (word : Word t .literal) (ok : ∀ why, literalValue t = .error why → stuckOwner why ≠ some .form) :
      AtomShape (.node "atom" [.leaf t])
  | read {p} : PlaceShape p → AtomShape (.node "atom" [p])
  | move (t : Tok) {p} : PlaceShape p → AtomShape (.node "atom" [.leaf t, p])
  | borrow (t : Tok) (amp : t.text = "&") {p} : PlaceShape p → AtomShape (.node "atom" [.node "borrow_expr" [.leaf t, p]])

inductive PlaceShape : Tree → Prop
  | base (x : Tok) (ss : List Tree) (steps : ∀ s ∈ ss, StepShape s) :
      PlaceShape (.node "place" (.node "pbase" [.leaf x] :: ss))

inductive StepShape : Tree → Prop
  | field (a b : Tok) : StepShape (.node "psuffix" [.leaf a, .leaf b])
  | payload (a b c d : Tok) : StepShape (.node "psuffix" [.leaf a, .leaf b, .leaf c, .leaf d])
  | deref (t : Tok) : StepShape (.node "psuffix" [.leaf t])
  | index (l r : Tok) {a} : AtomShape a → StepShape (.node "psuffix" [.leaf l, a, .leaf r])
  | range (l dots r : Tok) {a b} : AtomShape a → AtomShape b →
      StepShape (.node "psuffix" [.leaf l, a, .node "range_tail" [.leaf dots, b], .leaf r])
end

theorem AtomShape.node {a} (h : AtomShape a) : ∃ ks, a = .node "atom" ks := by
  cases h <;> exact ⟨_, rfl⟩

theorem Checked.child {q r : String} {ks js : List Tree} (h : Checked (.node q ks))
    (mem : Tree.node r js ∈ ks) (live : active q = true := by decide)
    (name : r ∉ ["", "stmt", "if_stmt", "value_if"] := by decide) : Checked (.node r js) :=
  h.kid live mem (fun eq => name (List.mem_cons.mpr (.inl eq)))
    (.inl (fun hx => name (List.mem_cons_of_mem _ hx)))

private theorem atom_shape {ks : List Tree} (h : Checked (.node "atom" ks))
    (place : ∀ p, Checked (.node "place" p) → (Tree.node "place" p).size < (Tree.node "atom" ks).size →
      PlaceShape (.node "place" p)) : AtomShape (.node "atom" ks) := by
  have rhs : Shapes (.alt [.term .literal, .seq [k "move", r "place"], r "place", r "borrow_expr"]) ks :=
    h.good.rhs (q := "atom") rfl (by decide +kernel)
  obtain ⟨e, mem, shape⟩ := inv_alt rhs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · obtain ⟨t, rfl, sat⟩ := inv_term shape
    exact .literal t ⟨h.good.leaf List.mem_cons_self, sat⟩ (fun _ => h.literal)
  · obtain ⟨t, rest, rfl, _, restShape⟩ := seq_term shape
    obtain ⟨p, tail, rfl, done⟩ := seq_ref restShape
    obtain rfl := inv_seqNil done
    exact .move t (place p (h.child (by simp)) (by simp [Tree.size, Tree.sizeList]; omega))
  · obtain ⟨_, p, rfl, _, _⟩ := inv_ref shape
    exact .read (place p (h.child List.mem_cons_self) (by simp [Tree.size, Tree.sizeList]))
  · obtain ⟨_, bs, rfl, _, _⟩ := inv_ref shape
    have borrow := h.child (r := "borrow_expr") (js := bs) List.mem_cons_self
    have body : Shapes (.seq [k "&", r "place"]) bs :=
      borrow.good.rhs (q := "borrow_expr") rfl (by decide +kernel)
    obtain ⟨t, rest, rfl, amp, restShape⟩ := seq_term body
    obtain ⟨p, tail, rfl, done⟩ := seq_ref restShape
    obtain rfl := inv_seqNil done
    exact .borrow t (eq_of_beq amp) (place p (borrow.child (by simp)) (by simp [Tree.size, Tree.sizeList]; omega))

private theorem place_shape {ks : List Tree} (h : Checked (.node "place" ks))
    (step : ∀ s, Checked (.node "psuffix" s) → (Tree.node "psuffix" s).size < (Tree.node "place" ks).size →
      StepShape (.node "psuffix" s)) : PlaceShape (.node "place" ks) := by
  have rhs : Shapes (.seq [r "pbase", .star (r "psuffix")]) ks :=
    h.good.rhs (q := "place") rfl (by decide +kernel)
  obtain ⟨bs, ss, rfl, rest⟩ := seq_ref rhs
  obtain ⟨steps, tail, rfl, star, done⟩ := inv_seqCons rest
  obtain rfl := inv_seqNil done
  rw [List.append_nil] at h step ⊢
  obtain ⟨x, rfl⟩ := (h.child (r := "pbase") (js := bs) List.mem_cons_self).base
  refine .base x steps fun s mem => ?_
  obtain ⟨ks, rfl⟩ := star_nodes star s mem
  have child := List.mem_cons_of_mem (Tree.node "pbase" [.leaf x]) mem
  exact step ks (h.child child) (ReadRecords.kid_size (n := .node "place" _) child)

private theorem step_shape {ks : List Tree} (h : Checked (.node "psuffix" ks))
    (atom : ∀ a, Checked (.node "atom" a) → (Tree.node "atom" a).size < (Tree.node "psuffix" ks).size →
      AtomShape (.node "atom" a)) : StepShape (.node "psuffix" ks) := by
  have rhs : Shapes (.alt [.seq [k ".", .term .ident], .seq [k ".", .term .typeid, k ".", .term .ident],
      .seq [k "[", r "atom", .opt (r "range_tail"), k "]"], k "^"]) ks :=
    h.good.rhs (q := "psuffix") rfl (by decide +kernel)
  obtain ⟨e, mem, shape⟩ := inv_alt rhs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · obtain ⟨a, _, rfl, _, s⟩ := seq_term shape
    obtain ⟨b, _, rfl, _, s⟩ := seq_term s
    obtain rfl := inv_seqNil s
    exact .field a b
  · obtain ⟨a, _, rfl, _, s⟩ := seq_term shape
    obtain ⟨b, _, rfl, _, s⟩ := seq_term s
    obtain ⟨c, _, rfl, _, s⟩ := seq_term s
    obtain ⟨d, _, rfl, _, s⟩ := seq_term s
    obtain rfl := inv_seqNil s
    exact .payload a b c d
  · obtain ⟨l, _, rfl, _, s⟩ := seq_term shape
    obtain ⟨a, _, rfl, optional⟩ := seq_ref s
    have lo := atom a (h.child (by simp)) (ReadRecords.kid_size (n := .node "psuffix" _) (by simp [Tree.kids]))
    rcases seq_opt optional with close | ⟨ts, _, rfl, tail, close⟩
    · obtain ⟨u, _, rfl, _, done⟩ := seq_term close
      obtain rfl := inv_seqNil done
      exact .index l u lo
    · obtain ⟨_, rest, rfl, _, _⟩ := inv_ref tail
      obtain ⟨u, _, rfl, _, done⟩ := seq_term close
      obtain rfl := inv_seqNil done
      have upper := h.child (r := "range_tail") (js := rest) (by simp)
      have body : Shapes (.seq [k "..", r "atom"]) rest :=
        upper.good.rhs (q := "range_tail") rfl (by decide +kernel)
      obtain ⟨dots, _, rfl, _, ss⟩ := seq_term body
      obtain ⟨b, _, rfl, done⟩ := seq_ref ss
      obtain rfl := inv_seqNil done
      exact .range l dots u lo (atom b (upper.child (by simp)) (by simp [Tree.size, Tree.sizeList]; omega))
  · obtain ⟨t, rfl, _⟩ := inv_term shape
    exact .deref t

private theorem shapes : ∀ fuel : Nat,
    (∀ ks, Checked (.node "atom" ks) → (Tree.node "atom" ks).size ≤ fuel → AtomShape (.node "atom" ks)) ∧
    (∀ ks, Checked (.node "place" ks) → (Tree.node "place" ks).size ≤ fuel → PlaceShape (.node "place" ks)) ∧
    (∀ ks, Checked (.node "psuffix" ks) → (Tree.node "psuffix" ks).size ≤ fuel → StepShape (.node "psuffix" ks))
  | 0 => by
    refine ⟨?_, ?_, ?_⟩ <;> intro ks h le <;> simp [Tree.size] at le
  | fuel + 1 => by
    obtain ⟨atom, place, step⟩ := shapes fuel
    exact ⟨fun _ h le => atom_shape h fun _ c lt => place _ c (by omega),
      fun _ h le => place_shape h fun _ c lt => step _ c (by omega),
      fun _ h le => step_shape h fun _ c lt => atom _ c (by omega)⟩

theorem Checked.atom {ks} (h : Checked (.node "atom" ks)) : AtomShape (.node "atom" ks) :=
  (shapes _).1 _ h (Nat.le_refl _)

theorem Checked.place {ks} (h : Checked (.node "place" ks)) : PlaceShape (.node "place" ks) :=
  (shapes _).2.1 _ h (Nat.le_refl _)

end Kernel.FormedRows
