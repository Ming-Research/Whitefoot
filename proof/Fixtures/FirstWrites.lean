import Whitefoot.CallProof.FirstWrites

/-!
# What a completed row cannot show of a refused write

`CallProof.FirstWrites` reads the formal behind a write of a constant or a
frozen value from the attempt. Here is why the access of a row that ended
cannot give it: such a place is never `PassedIn` (`notPassed`), and a row whose
next access writes there does not end (`refused`). The rows below show that the
refusal comes from the root alone: the same store and the same row end where
the place is an object's state or where the access reads.
-/

namespace FirstWrites

open Kernel Kernel.FirstWrites

variable {now : Store} {act : ActId}

/-- The premise under which a completed access is traced leaves these roots out. -/
theorem notPassed {binders : List String} {s : Store} {q : Place} (at_ : fixed q.root = true) :
    ¬ PassedIn binders s act q := by
  rintro (⟨_, _, root, _⟩ | ⟨_, root, _⟩) <;> rw [root] at at_ <;> cases at_

/-- A row whose next access writes there does not end. -/
theorem refused {P : Type} {r : StrandReach} {row : Row P} {acc : List RowEvent} {a : Access} {value : Option Held}
    (next : row.attempt r = .access a value) (writes : a.kind ≠ .read) (at_ : fixed a.place.root = true)
    (store : Store) (evs : List RowEvent) (ctl : Control P) : execRow r row now acc ≠ .ok store evs ctl := by
  have no : ∀ holding, a.defined now holding = false := by
    intro holding
    have reads : (a.kind == .read) = false := beq_eq_false_iff_ne.mpr writes
    have bars : a.admitted holding = false := by
      unfold Access.admitted
      cases root : a.place.root with
      | constant _ => exact reads
      | frozen _ => exact reads
      | _ => rw [root] at at_; cases at_
    unfold Access.defined
    rw [bars, Bool.and_false]
  cases row <;> simp only [Row.attempt, Attempt.access.injEq, reduceCtorEq] at next
  all_goals obtain ⟨rfl, _⟩ := next
  · exact absurd rfl writes
  all_goals simp [execRow, no]

/-! ## The same row at each kind of root -/

private def strand : StrandId := []
private def object : ObjId := (strand, 0)
private def value : Held := .owned (.int 8 false 7)

/-- A store whose one root is `r`. -/
private def holding (r : Root) : Store := { roots := [(r, value)], acts := [(strand, 0)] }

private def ends (r : Root) (row : Place → Row Unit) : Bool :=
  match execRow { holding := [object] } (row ⟨r, []⟩) (holding r) [] with
  | .ok .. => true
  | _ => false

private def writing (p : Place) : Row Unit := .write p value (.finish (.goto ()))
private def reading (p : Place) : Row Unit := .read p fun _ => .finish (.goto ())

#guard ends (.state object) writing && ends (.binding (strand, 0) "x") writing
#guard !ends (.constant "k") writing && !ends (.frozen object) writing
#guard ends (.constant "k") reading && ends (.frozen object) reading

/-- The refused write is still what the row attempts. -/
private def attempted : Bool :=
  match (writing ⟨.frozen object, []⟩).attempt { holding := [object] } with
  | .access a _ => a.writes && fixed a.place.root && !a.defined (holding (.frozen object)) [object]
  | _ => false

#guard attempted

#print axioms notPassed
#print axioms refused

end FirstWrites
