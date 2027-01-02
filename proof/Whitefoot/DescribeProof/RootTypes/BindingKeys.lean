module

import all Init.Data.ToString.Extra
public import Whitefoot.DescribeProof.RootTypes.Restored
public import Whitefoot.TypeProof.BoundaryDecode

/-!
# The identity of a saved operand (#2458)

A rewritten expression still names operands in local order. Its scope
resolves those names to the keys used by the saving row. The keys distinguish
both the item of the return list and the position of the statement.
-/

@[expose] public section

namespace Kernel.DescribeProof.RootTypes

open L3 (digits_toList)

/-! ## A key and its position -/

theorem list_chars : ∀ (l : List Nat) (s : String), ∀ c ∈ (l.foldl (fun l r => l ++ ", " ++ toString r) s).toList,
    c ∈ s.toList ∨ c = ',' ∨ c = ' ' ∨ c.isDigit = true
  | [], _, _, h => .inl h
  | x :: l, s, c, h => by
    rcases list_chars l _ c h with h | h
    · rw [String.toList_append, String.toList_append, List.mem_append, List.mem_append,
        show ", ".toList = [',', ' '] by decide] at h
      rcases h with (h | h) | h
      · exact .inl h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (digits_toList x c h)))
    · exact .inr h

/-- Only punctuation and decimal digits occur in a printed position. -/
theorem position_chars (pos : SPos) (z : Char) (h : z ∈ (toString pos).toList) :
    z = '[' ∨ z = ']' ∨ z = ',' ∨ z = ' ' ∨ z.isDigit = true := by
  change z ∈ (List.toString pos).toList at h
  match pos with
  | [] =>
    rw [show List.toString ([] : SPos) = "[]" from rfl, show "[]".toList = ['[', ']'] by decide] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact h.imp_right Or.inl
  | x :: rest =>
    have all : ∀ c ∈ (List.toString (x :: rest)).toList, c = '[' ∨ c = ']' ∨ c = ',' ∨ c = ' ' ∨ c.isDigit = true := by
      have first : ∀ c ∈ ("[" ++ toString x).toList, c = '[' ∨ c.isDigit = true := by
        intro c hc
        rw [String.toList_append, List.mem_append, show "[".toList = ['['] by decide, List.mem_singleton] at hc
        exact hc.imp_right (digits_toList x c)
      intro c hc
      cases rest with
      | nil =>
        rw [show List.toString [x] = "[" ++ toString x ++ "]" from rfl, String.toList_append, List.mem_append,
          show "]".toList = [']'] by decide, List.mem_singleton] at hc
        rcases hc with hc | hc
        · rcases first c hc with h | h
          · exact .inl h
          · exact .inr (.inr (.inr (.inr h)))
        · exact .inr (.inl hc)
      | cons y rest =>
        have shape : (List.toString (x :: y :: rest)).toList =
            (List.foldl (fun l r => l ++ ", " ++ toString r) ("[" ++ toString x) (y :: rest)).toList ++ [']'] := by
          simp only [List.toString, String.toList_push]
        rw [shape, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | hc
        · rcases list_chars (y :: rest) _ c hc with h | h | h | h
          · rcases first c h with h | h
            · exact .inl h
            · exact .inr (.inr (.inr (.inr h)))
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr (.inl h)))
          · exact .inr (.inr (.inr (.inr h)))
        · exact .inr (.inl hc)
    exact all z h

/-- A position's text has no `@`. -/
theorem position_free (pos : SPos) : '@' ∉ (toString pos).toList := by
  intro h
  rcases position_chars pos '@' h with h | h | h | h | h <;> exact absurd h (by decide)

/-- Where a character is in neither rest, what stands before its last place is
the same. -/
theorem split_last {α : Type} {c : α} : ∀ {a b r s : List α}, c ∉ r → c ∉ s → a ++ c :: r = b ++ c :: s → a = b
  | [], [], _, _, _, _, _ => rfl
  | [], y :: b, r, s, hr, _, h => by
    have h : c :: r = y :: (b ++ c :: s) := h
    refine absurd ?_ hr
    rw [(List.cons.inj h).2]
    exact List.mem_append_right _ List.mem_cons_self
  | x :: a, [], r, s, _, hs, h => by
    have h : x :: (a ++ c :: r) = c :: s := h
    refine absurd ?_ hs
    rw [← (List.cons.inj h).2]
    exact List.mem_append_right _ List.mem_cons_self
  | x :: a, y :: b, r, s, hr, hs, h => by
    have h : x :: (a ++ c :: r) = y :: (b ++ c :: s) := h
    rw [(List.cons.inj h).1, split_last hr hs (List.cons.inj h).2]

theorem binder_chars (x : String) (pos : SPos) :
    (binderName x pos).toList = x.toList ++ '@' :: (toString pos).toList := by
  rw [binderName, String.toList_append, String.toList_append, show "@".toList = ['@'] by decide, List.append_assoc]
  rfl

/-- A binding's key gives back its name. -/
theorem binder_name {x y : String} {p q : SPos} (h : binderName x p = binderName y q) : x = y := by
  have h := congrArg String.toList h
  rw [binder_chars, binder_chars] at h
  exact String.toList_injective (split_last (position_free p) (position_free q) h)

/-- Digits before text that begins with none are split from it in one way. -/
theorem digits_split : ∀ {a b s t : List Char}, (∀ c ∈ a, c.isDigit = true) → (∀ c ∈ b, c.isDigit = true) →
    (∀ c ∈ s.head?, c.isDigit = false) → (∀ c ∈ t.head?, c.isDigit = false) → a ++ s = b ++ t → a = b ∧ s = t
  | [], [], _, _, _, _, _, _, h => ⟨rfl, h⟩
  | [], y :: b, s, t, _, hb, hs, _, h => by
    have h : s = y :: (b ++ t) := h
    have no := hs y (by rw [h]; rfl)
    rw [hb y List.mem_cons_self] at no
    cases no
  | x :: a, [], s, t, ha, _, _, ht, h => by
    have h : x :: (a ++ s) = t := h
    have no := ht x (by rw [← h]; rfl)
    rw [ha x List.mem_cons_self] at no
    cases no
  | x :: a, y :: b, s, t, ha, hb, hs, ht, h => by
    have h : x :: (a ++ s) = y :: (b ++ t) := h
    obtain ⟨one, two⟩ := digits_split (fun c hc => ha c (List.mem_cons_of_mem _ hc))
      (fun c hc => hb c (List.mem_cons_of_mem _ hc)) hs ht (List.cons.inj h).2
    exact ⟨by rw [(List.cons.inj h).1, one], two⟩

/-- The text of the numbers after a position's first. -/
def laterText (l : SPos) : List Char := l.flatMap fun y => ',' :: ' ' :: (toString y).toList

theorem later_text : ∀ (l : SPos) (s : String),
    (l.foldl (fun l r => l ++ ", " ++ toString r) s).toList = s.toList ++ laterText l
  | [], s => by simp [laterText]
  | x :: l, s => by
    rw [List.foldl_cons, later_text l, String.toList_append, String.toList_append,
      show ", ".toList = [',', ' '] by decide]
    simp [laterText]

theorem later_head (l : SPos) : ∀ c ∈ (laterText l ++ [']']).head?, c.isDigit = false := by
  intro c hc
  cases l with
  | nil =>
    obtain rfl := Option.some.inj hc
    decide
  | cons y l =>
    obtain rfl := Option.some.inj hc
    decide

theorem number_text {x y : Nat} {s t : List Char} (hs : ∀ c ∈ s.head?, c.isDigit = false)
    (ht : ∀ c ∈ t.head?, c.isDigit = false) (h : (toString x).toList ++ s = (toString y).toList ++ t) :
    x = y ∧ s = t := by
  obtain ⟨one, two⟩ := digits_split (digits_toList x) (digits_toList y) hs ht h
  exact ⟨Nat.repr_inj.mp (String.toList_injective one), two⟩

theorem later_injective : ∀ {l l' : SPos}, laterText l ++ [']'] = laterText l' ++ [']'] → l = l'
  | [], [], _ => rfl
  | [], y :: l', h => by
    have h : [']'] = ',' :: ' ' :: _ := h
    exact absurd (List.cons.inj h).1 (by decide)
  | x :: l, [], h => by
    have h : ',' :: ' ' :: _ = [']'] := h
    exact absurd (List.cons.inj h).1 (by decide)
  | x :: l, y :: l', h => by
    have shape : ∀ (z : Nat) (k : SPos), laterText (z :: k) ++ [']'] =
        ',' :: ' ' :: ((toString z).toList ++ (laterText k ++ [']'])) := fun z k => by
      simp [laterText]
    rw [shape, shape] at h
    obtain ⟨same, rest⟩ := number_text (later_head l) (later_head l') (List.cons.inj (List.cons.inj h).2).2
    rw [same, later_injective rest]

/-- A position's text gives back the position. -/
theorem position_text {p q : SPos} (h : toString p = toString q) : p = q := by
  have shape : ∀ (x : Nat) (l : SPos),
      (toString (x :: l : SPos)).toList = '[' :: ((toString x).toList ++ (laterText l ++ [']'])) := by
    intro x l
    show (List.toString (x :: l)).toList = _
    cases l with
    | nil =>
      rw [show List.toString [x] = "[" ++ toString x ++ "]" from rfl, String.toList_append, String.toList_append,
        show "[".toList = ['['] by decide, show "]".toList = [']'] by decide]
      simp [laterText]
    | cons y l =>
      rw [show (List.toString (x :: y :: l)).toList =
        (List.foldl (fun l r => l ++ ", " ++ toString r) ("[" ++ toString x) (y :: l)).toList ++ [']'] by
          simp only [List.toString, String.toList_push], later_text, String.toList_append,
        show "[".toList = ['['] by decide]
      simp
  have none_ : (toString ([] : SPos)).toList = ['[', ']'] := by
    rw [show toString ([] : SPos) = "[]" from rfl]
    decide
  have bracket : ∀ (x : Nat) (s : List Char), (toString x).toList ++ s ≠ [']'] := by
    intro x s eq
    cases digits : (toString x).toList with
    | nil =>
      have : toString x = "" := String.toList_injective digits
      exact Nat.repr_ne_empty this
    | cons c rest =>
      rw [digits] at eq
      have one : c = ']' := (List.cons.inj eq).1
      have is := digits_toList x c (by rw [digits]; exact List.mem_cons_self)
      rw [one] at is
      exact absurd is (by decide)
  have h := congrArg String.toList h
  match p, q with
  | [], [] => rfl
  | [], y :: q =>
    rw [none_, shape] at h
    exact absurd (List.cons.inj h).2.symm (bracket y _)
  | x :: p, [] =>
    rw [none_, shape] at h
    exact absurd (List.cons.inj h).2 (bracket x _)
  | x :: p, y :: q =>
    rw [shape, shape] at h
    obtain ⟨same, rest⟩ := number_text (later_head p) (later_head q) (List.cons.inj h).2
    rw [same, later_injective rest]

/-- A binding's key gives back its position. -/
theorem binder_position {x y : String} {p q : SPos} (h : binderName x p = binderName y q) : p = q := by
  have name := binder_name h
  subst name
  have h := congrArg String.toList h
  rw [binder_chars, binder_chars] at h
  exact position_text (String.toList_injective (List.cons.inj (List.append_cancel_left h)).2)

/-- A saved result operand determines its source statement, result ordinal
and local operand number. -/
theorem listed_binding_injective {i j k l : Nat} {p q : SPos}
    (h : binderName (listedKey i s!"#held{k}") p = binderName (listedKey j s!"#held{l}") q) :
    p = q ∧ i = j ∧ k = l := by
  have key := binder_name h
  unfold listedKey at key
  exact ⟨binder_position h, (List.cons.inj (binder_position key)).1, held_number (binder_name key)⟩

/-- The operand saved at k and the local name used by the rewritten
expression resolve to the same binding. -/
theorem listed_binding_lookup (item : ListedItem) (pos : SPos) (m : PartMove)
    (numbered : Numbered m.held) {k : Nat} {x : String × Tree} (atK : m.held[k]? = some x) :
    (item.saving m).held[k]? = some (listedKey item.index x.1, x.2) ∧
    (item.names pos m).lookup x.1 = some (binderName (listedKey item.index x.1) pos) := by
  constructor
  · simp only [ListedItem.saving, PartMove.saved, List.getElem?_map, atK, Option.map_some]
  · apply lookup_first (i := k) (x := (x.1, binderName (listedKey item.index x.1) pos))
    · simp only [ListedItem.names, List.getElem?_map, atK, Option.map_some]
    · intro j y lt hy eq
      simp only [ListedItem.names, List.getElem?_map] at hy
      cases hj : m.held[j]? with
      | none => simp [hj] at hy
      | some z =>
        rw [hj] at hy
        cases hy
        change z.1 = x.1 at eq
        rw [numbered j z hj, numbered k x atK] at eq
        exact Nat.ne_of_lt lt (held_number eq)

/-- The exit takes exactly the prefix added by the rewrite, in reverse
declaration order, even when the same statement binds a new result. -/
theorem savedOperandEnds_prefix {info : PosLookup} {f : SourceFn} {pos : SPos} {pi : PosInfo}
    (found : info f pos = some pi) (saved : List (String × String)) :
    savedOperandEnds info f pos (saved ++ pi.scope) = (saved.map Prod.snd).reverse := by
  simp only [savedOperandEnds, found, List.length_append, Nat.add_sub_cancel, List.take_left]

end Kernel.DescribeProof.RootTypes
