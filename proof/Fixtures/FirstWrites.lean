import Whitefoot.OwnProofs.Cover
import Whitefoot.Attempts
import Whitefoot.MemberView

/-!
# The formal behind a first write the store refuses

A write or take of a constant or a frozen value never completes, so a lemma
about the accesses of a row that ended says nothing of it. What the row
attempts gives its location instead (`located`), and one that would be stored
there starts at a reference parameter (`formal`). An ordered member's names
do not change which root it is (`named`), and a range with no element holds
no place to write (`emptyRange`).
-/

namespace FirstWrites

open Kernel

def fixed : Root → Bool
  | .constant _ | .frozen _ => true
  | _ => false

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation} {entry now : Store}
  {act : ActId} {l : Loc T}

/-- The location of an attempted write or take, with no premise that the
store admits it. -/
theorem located {P : Type} {c : Ctx T} {prog : OwnProgram T} {nodeOf : NodeMap P T} {r : StrandReach}
    {frames : List (Frame P)} {before : Nat → Option Store} {st0 : AState T} {node : Node T} {row : Row P}
    {acc : List RowEvent} {a : Access} {value : Option Held}
    (checked : attemptRealizes c prog nodeOf r frames val entry act before st0 node row now acc = true)
    (next : row.attempt r = .access a value) (writes : a.kind ≠ .read) (off : a.atWord = false) :
    ∃ sa, (nodeAccesses (keyWidths val) c st0 node.evs)[(RowEvent.accesses acc).length]? = some sa ∧
      a.kind = sa.kind ∧ ∃ l ∈ sa.locs,
        concretizesB c.tc val (formationStore entry now act l.known.root) act l a.place = true ∧
        l.stored c.tc val (formationStore entry now act l.known.root) act a.place = true := by
  unfold attemptRealizes at checked
  simp only [next, Bool.and_eq_true] at checked
  obtain ⟨sa, found, each⟩ := (Option.any_eq_true _ _).mp checked.2
  simp only [Bool.and_eq_true] at each
  have matched := each.1.1.1.2
  unfold accessMatches at matched
  simp only [Bool.and_eq_true] at matched
  obtain ⟨⟨⟨kind, _⟩, _⟩, place⟩ := matched
  refine ⟨sa, found, beq_iff_eq.mp kind, ?_⟩
  split at place
  · simp [off] at place
  · obtain ⟨l, hl, at_⟩ := List.any_eq_true.mp place
    simp only [Bool.and_eq_true, Bool.or_eq_true] at at_
    exact ⟨l, hl, at_.1, at_.2.2.resolve_left fun read => writes (beq_iff_eq.mp read)⟩

/-- A location stored in a value no one may write starts at a reference
parameter, unless it names a constant itself. -/
theorem formal {q : Place} (plain : l.known.hasDeref = false) (unnamed : ∀ c, l.known.root ≠ .constant c)
    (stored : l.stored tc val (formationStore entry now act l.known.root) act q = true)
    (at_ : fixed q.root = true) : ∃ x, l.known.root = .refParam x := by
  obtain ⟨r, hr, cover⟩ := storedStart plain stored
  rw [(ov_covers_iff.mp cover).1] at at_
  cases root : l.known.root with
  | refParam x => exact ⟨x, rfl⟩
  | constant c => exact absurd root (unnamed c)
  | binding x =>
    rw [root] at hr
    have eq : r = Place.binding act x := List.mem_singleton.mp hr
    rw [eq] at at_
    cases at_
  | state x =>
    rw [root] at hr
    simp only [formationStore, rootSel] at hr
    split at hr
    · have eq := List.mem_singleton.mp hr
      rw [eq] at at_
      cases at_
    · cases hr

/-- The exchanges of the members under way leave such a root as it is. -/
theorem named (xs : List (ActId × MemberAt)) {r : Root} (at_ : fixed r = true) : viewNames xs r = r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have same : x.2.exchange x.1 r = r := by
      cases r <;> first | rfl | cases at_
    change viewNames xs (x.2.exchange x.1 r) = r
    rw [same]
    exact ih

omit [DecidableEq T] in
/-- An interval with no element stores nowhere, whatever its base. -/
theorem emptyRange {st : Store} {b : RunBase} (sel : concretize tc val st act l.known = some (.elems b [])) (q : Place) :
    l.stored tc val st act q = false := by
  simp [Loc.stored, sel, Sel.places]

/-! ## What a completed row cannot show -/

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

#print axioms located
#print axioms formal
#print axioms named
#print axioms emptyRange
#print axioms refused

end FirstWrites
