module

import all Init.Data.ToString.Extra
public import Whitefoot.Rows
public import Whitefoot.StateSources

/-!
# Names that begin with a program point

The source names what an edge makes by the edge's point, whose position prints
as a list, so the name begins with a bracket (`Pointed`). The names a step
chooses for itself begin with a word (`Worded`), so none of them is such a name.

The certificate of a quotient binds a variable of its own. A name with a
character that variable's name does not have is another (`Unlike`), and so is
every longer one.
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

/-! ## Names unlike the variable a quotient's certificate binds -/

/-- A name with a character the name of a quotient's bound variable lacks. -/
def Unlike (x : String) : Prop := ∃ c ∈ x.toList, c ∉ "%quotient bound".toList

theorem Unlike.ne {x : String} (h : Unlike x) : x ≠ "%quotient bound" := by
  rintro rfl
  obtain ⟨_, here, no⟩ := h
  exact no here

theorem Unlike.append {x : String} (h : Unlike x) (y : String) : Unlike (x ++ y) := by
  obtain ⟨c, here, no⟩ := h
  exact ⟨c, by rw [String.toList_append]; exact List.mem_append_left _ here, no⟩

theorem Unlike.after {x : String} (h : Unlike x) (y : String) : Unlike (y ++ x) := by
  obtain ⟨c, here, no⟩ := h
  exact ⟨c, by rw [String.toList_append]; exact List.mem_append_right _ here, no⟩

theorem Pointed.unlike {x : String} (h : Pointed x) : Unlike x := by
  obtain ⟨cs, eq⟩ := h
  exact ⟨'[', by rw [eq]; exact List.mem_cons_self, by decide⟩

/-- `P` holds of each name an act gives something it makes. -/
def ActNames {σ : StateSetting} (P : String → Prop) : Act σ → Prop
  | .lit n .. | .read n .. | .readThrough n .. | .row n .. | .construct n .. | .measureThrough n ..
  | .measureAt n .. | .lengthOf n .. | .constant n .. | .own n .. | .form n .. | .refPart n .. => P n
  | .formRange n len .. | .slice n len .. | .entries n len .. => P n ∧ P len
  | .declare _ _ _ ver | .write _ _ _ ver | .through _ _ _ ver | .atomic _ ver _ _ => P ver
  | .branch .. | .arm .. | .binder .. | .leave .. => True

end StateProof
end Kernel
