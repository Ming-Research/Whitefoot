module

import all Init.Data.ToString.Extra
public import Whitefoot.DescribeProof.RootTypes.Roots
public import Whitefoot.StateProof.CallReads

/-!
# A binding's name gives back its position (part L8, #2124)

Two bindings of one name declared at different positions are different roots
(`binder_position`): a position's text reads back as the position.
-/

@[expose] public section


namespace Kernel.DescribeProof.Scope

open _root_.Kernel.StateProof.CallReads (digits_sep digits_of digits_inj)

/-- The text of a position after its first index. -/
def tail (l : List Nat) : List Char := l.flatMap fun r => ',' :: ' ' :: (toString r).toList

private theorem fold_chars : ∀ (l : List Nat) (s : String),
    (l.foldl (fun l r => l ++ ", " ++ toString r) s).toList = s.toList ++ tail l
  | [], s => by simp [tail]
  | x :: l, s => by
    show (l.foldl _ (s ++ ", " ++ toString x)).toList = _
    rw [fold_chars l, String.toList_append, String.toList_append, show ", ".toList = [',', ' '] by decide]
    simp [tail]

private theorem position_chars (x : Nat) (rest : List Nat) :
    (toString (x :: rest : SPos)).toList = '[' :: ((toString x).toList ++ (tail rest ++ [']'])) := by
  show (List.toString (x :: rest)).toList = _
  have open_ : "[".toList = ['['] := by decide
  cases rest with
  | nil =>
    rw [show List.toString [x] = "[" ++ toString x ++ "]" from rfl, String.toList_append, String.toList_append, open_,
      show "]".toList = [']'] by decide]
    simp [tail]
  | cons y rest =>
    have shape : (List.toString (x :: y :: rest)).toList =
        ((y :: rest).foldl (fun l r => l ++ ", " ++ toString r) ("[" ++ toString x)).toList ++ [']'] := by
      simp only [List.toString, String.toList_push]
    rw [shape, fold_chars, String.toList_append, open_]
    simp

private theorem tail_head (l : List Nat) : ∃ c r, tail l ++ [']'] = c :: r ∧ c.isDigit = false := by
  cases l with
  | nil => exact ⟨']', [], rfl, by decide⟩
  | cons x l => exact ⟨',', ' ' :: ((toString x).toList ++ (tail l ++ [']'])), by simp [tail], by decide⟩

private theorem numbers_same {x y : Nat} {l l' : List Nat}
    (h : (toString x).toList ++ (tail l ++ [']']) = (toString y).toList ++ (tail l' ++ [']'])) :
    x = y ∧ tail l ++ [']'] = tail l' ++ [']'] := by
  obtain ⟨c, r, eq, no⟩ := tail_head l
  obtain ⟨d, r', eq', no'⟩ := tail_head l'
  rw [eq, eq'] at h ⊢
  obtain ⟨same, rest⟩ := digits_sep _ _ (digits_of x) (digits_of y) no no' h
  exact ⟨digits_inj same, by rw [rest.1, rest.2]⟩

private theorem tail_same : ∀ (l l' : List Nat), tail l ++ [']'] = tail l' ++ [']'] → l = l'
  | [], [], _ => rfl
  | [], x :: l', h => by simp [tail] at h
  | x :: l, [], h => by simp [tail] at h
  | x :: l, y :: l', h => by
    have h : (toString x).toList ++ (tail l ++ [']']) = (toString y).toList ++ (tail l' ++ [']']) := by
      have shape : ∀ (n : Nat) (t : List Nat), tail (n :: t) ++ [']'] =
          ',' :: ' ' :: ((toString n).toList ++ (tail t ++ [']'])) := fun n t => by simp [tail]
      rw [shape, shape] at h
      exact (List.cons.inj (List.cons.inj h).2).2
    obtain ⟨rfl, rest⟩ := numbers_same h
    rw [tail_same l l' rest]

/-- Two bindings of one root stand at one position. -/
theorem binder_position {x y : String} {p q : SPos} (hp : p ≠ []) (hq : q ≠ []) (h : binderName x p = binderName y q) :
    p = q := by
  have name := RootTypes.binder_name h
  subst name
  have h := congrArg String.toList h
  rw [RootTypes.binder_chars, RootTypes.binder_chars] at h
  have h := (List.cons.inj (List.append_cancel_left h)).2
  cases p with
  | nil => exact absurd rfl hp
  | cons a p =>
    cases q with
    | nil => exact absurd rfl hq
    | cons b q =>
      rw [position_chars, position_chars] at h
      obtain ⟨rfl, rest⟩ := numbers_same (List.cons.inj h).2
      rw [tail_same p q rest]

end Kernel.DescribeProof.Scope
