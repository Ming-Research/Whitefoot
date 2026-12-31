module

import all Init.Data.ToString.Extra
public import Whitefoot.Rows

/-!
# Names that begin with a program point

The source names what an edge makes by the edge's point, whose position prints
as a list, so the name begins with a bracket (`Pointed`). The names a step
chooses for itself begin with a word (`Worded`), so none of them is such a name.
-/

@[expose] public section


namespace Kernel
namespace StateProof

/-- A name that begins with no program point. -/
def Worded (x : String) : Prop := ∃ c cs, x.toList = c :: cs ∧ c ≠ '['

/-- A name that begins with a program point. -/
def Pointed (x : String) : Prop := ∃ cs, x.toList = '[' :: cs

theorem Pointed.not_worded {x : String} (h : Pointed x) : ¬ Worded x := by
  obtain ⟨cs, h⟩ := h
  rintro ⟨c, ds, h', no⟩
  rw [h] at h'
  exact no (List.cons.inj h').1.symm

theorem Pointed.append {x : String} (h : Pointed x) (y : String) : Pointed (x ++ y) := by
  obtain ⟨cs, h⟩ := h
  exact ⟨cs ++ y.toList, by rw [String.toList_append, h]; rfl⟩

theorem Worded.append {x : String} (h : Worded x) (y : String) : Worded (x ++ y) := by
  obtain ⟨c, cs, h, no⟩ := h
  exact ⟨c, cs ++ y.toList, by rw [String.toList_append, h]; rfl, no⟩

private theorem pointed_fold : ∀ (l : List Nat) (acc : String), Pointed acc →
    Pointed (l.foldl (fun l r => l ++ ", " ++ toString r) acc)
  | [], _, h => h
  | x :: l, _, h => pointed_fold l _ ((h.append ", ").append (toString x))

/-- A position prints as a list. -/
theorem pointed_position (pos : SPos) : Pointed (toString pos) := by
  have opened : Pointed "[" := ⟨[], by decide⟩
  show Pointed (List.toString pos)
  match pos with
  | [] =>
    rw [show List.toString ([] : SPos) = "[]" from rfl]
    exact ⟨[']'], by decide⟩
  | [x] =>
    rw [show List.toString [x] = "[" ++ toString x ++ "]" from rfl]
    exact (opened.append _).append _
  | x :: y :: rest =>
    obtain ⟨cs, eq⟩ := pointed_fold (y :: rest) ("[" ++ toString x) (opened.append _)
    refine ⟨cs ++ [']'], ?_⟩
    rw [show (List.toString (x :: y :: rest)).toList =
      (List.foldl (fun l r => l ++ ", " ++ toString r) ("[" ++ toString x) (y :: rest)).toList ++ [']'] by
        simp only [List.toString, String.toList_push], eq]
    rfl

/-- A name made at a point begins with it. -/
theorem pointed_name (pos : SPos) (phase : Nat) (tag : String) : Pointed s!"{pos}.{phase} {tag}" :=
  ((((pointed_position pos).append ".").append (toString phase)).append " ").append tag

end StateProof
end Kernel
