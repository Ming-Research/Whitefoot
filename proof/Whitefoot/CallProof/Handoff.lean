import Whitefoot.CallProof.Reasons

/-!
# The value an evaluation hands to its continuation

`Evaluates` is said for each continuation apart. `uniform` takes the row an
evaluation makes with one continuation apart into an evaluation that makes the
same row with it and steps alike with every other, so that where the row is
stuck in the continuation, the value it was handed is the one the evaluation
gives any continuation in that execution.
-/

namespace Kernel
namespace CallProof

variable {α P : Type}

theorem uniform {ok : α → Prop} {k : α → Row P} {O : String → Prop} {row : Row P} (h : ReachesWith ok k O row) :
    ∃ ev : (α → Row P) → Row P, ev k = row ∧ (∀ j, ReachesWith ok j O (ev j)) ∧
      ∀ (r : StrandReach) (s : Store) (acc : List RowEvent) (why : String), execRow r row s acc = .stuck why →
        (O why ∨ ¬ L6Stuck why) ∨ ∃ a s' acc', ok a ∧ execRow r (k a) s' acc' = .stuck why ∧
          ∀ j, execRow r (ev j) s acc = execRow r (j a) s' acc' := by
  induction h with
  | here a good =>
    exact ⟨fun j => j a, rfl, fun j => .here a good, fun r s acc why e => .inr ⟨a, s, acc, good, e, fun _ => rfl⟩⟩
  | read p g _ ih =>
    refine ⟨fun j => .read p fun x => (ih x).choose j, congrArg (Row.read p) (funext fun x => (ih x).choose_spec.1),
      fun j => .read p _ fun x => (ih x).choose_spec.2.1 j, fun r s acc why e => ?_⟩
    simp only [execRow] at e
    split at e
    · rename_i x defined found
      rcases (ih x).choose_spec.2.2 r _ _ why e with own | ⟨a, s', acc', good, stuck, same⟩
      · exact .inl own
      · exact .inr ⟨a, s', acc', good, stuck, fun j => by
          simp only [execRow, defined, found]
          exact same j⟩
    · refine .inl (.inr ?_)
      cases e
      unfold L6Stuck
      decide
  | @consume p mark g _ ih =>
    refine ⟨fun j => .consume p (fun x => (ih x).choose j) mark,
      congrArg (fun g => Row.consume p g mark) (funext fun x => (ih x).choose_spec.1),
      fun j => .consume p _ fun x => (ih x).choose_spec.2.1 j, fun r s acc why e => ?_⟩
    simp only [execRow] at e
    split at e
    · rename_i x s₁ defined found put
      rcases (ih x).choose_spec.2.2 r _ _ why e with own | ⟨a, s', acc', good, stuck, same⟩
      · exact .inl own
      · exact .inr ⟨a, s', acc', good, stuck, fun j => by
          simp only [execRow, defined, found, put]
          exact same j⟩
    · refine .inl (.inr ?_)
      cases e
      unfold L6Stuck
      decide
  | write p v n _ ih =>
    obtain ⟨ev, same, reaches, exec⟩ := ih
    refine ⟨fun j => .write p v (ev j), congrArg (Row.write p v) same, fun j => .write p v _ (reaches j),
      fun r s acc why e => ?_⟩
    simp only [execRow] at e
    split at e
    · rename_i s₁ defined put
      rcases exec r _ _ why e with own | ⟨a, s', acc', good, stuck, same⟩
      · exact .inl own
      · exact .inr ⟨a, s', acc', good, stuck, fun j => by
          simp only [execRow, defined, put]
          exact same j⟩
    · refine .inl (.inr ?_)
      cases e
      unfold L6Stuck
      decide
  | claim p u g _ ih =>
    refine ⟨fun j => .claim p u fun x => (ih x).choose j,
      congrArg (Row.claim p u) (funext fun x => (ih x).choose_spec.1),
      fun j => .claim p u _ fun x => (ih x).choose_spec.2.1 j, fun r s acc why e => ?_⟩
    simp only [execRow] at e
    split at e
    · rename_i x defined found
      split at e
      · rename_i kept
        rcases (ih x).choose_spec.2.2 r _ _ why e with own | ⟨a, s', acc', good, stuck, same⟩
        · exact .inl own
        · exact .inr ⟨a, s', acc', good, stuck, fun j => by
            simp only [execRow, defined, found, kept]
            exact same j⟩
      · rename_i y new
        split at e
        · rename_i s₁ put
          rcases (ih x).choose_spec.2.2 r _ _ why e with own | ⟨a, s', acc', good, stuck, same⟩
          · exact .inl own
          · exact .inr ⟨a, s', acc', good, stuck, fun j => by
              simp only [execRow, defined, found, new, put]
              exact same j⟩
        · refine .inl (.inr ?_)
          cases e
          unfold L6Stuck
          decide
    · refine .inl (.inr ?_)
      cases e
      unfold L6Stuck
      decide
  | outside w bad =>
    refine ⟨fun _ => .outside w, rfl, fun _ => .outside w bad, fun r s acc why e => .inl (.inl ?_)⟩
    have e : (RowResult.stuck w : RowResult P) = .stuck why := e
    cases e
    exact bad

end CallProof
end Kernel
