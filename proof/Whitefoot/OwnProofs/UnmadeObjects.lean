import Whitefoot.OwnProofs.WholeRuns
import Whitefoot.ConcurrencyProof.ObjectRoots
import Whitefoot.OwnProofs.StackOrder

/-!
# No reference names an object that is not made yet (part L8, #2123)

A reference to an object's state comes from an atomic statement's beginning on
the object, or from another reference to it. An object keeps its record once it
has one, so where an object has no record none of the machines before had one
of it (`absent_before`), and no statement had begun on it. So no reference in
the store selects a place in its state, or has a base or a key set there
(`unmade_refs`), whether an analysis still counts the reference as valid or
not; nor does one in the store that the row of the object's creation leaves
(`unmade_after`).
-/

namespace Kernel
namespace StackOrder

open ObjectPlaces

section

variable {C P : Type} [Code C P] {c : C} {env : Env} {o : ObjId}

/-- An object without a record had none at an earlier machine. -/
theorem absent_before {n m : Machine P} (path : Reaches c env n m) :
    Reaches c env (Machine.start c) n → m.obj? o = none → n.obj? o = none := by
  have law : StepLaw (P := P) c := stepLaw c
  induction path with
  | refl => exact fun _ absent => absent
  | step a b d src first _ ih =>
    intro start absent
    have later := ih (appendPath start (.step _ _ _ src first (.refl _))) absent
    have valid := (reachedState (o := o) law start).1
    refine Classical.byContradiction fun made => ?_
    have life_ : life a o ≠ none := (life_ne a o).mpr made
    have gone : life b o = none := (life_none b o).mpr later
    rcases stepSplit first with strand | quiet
    · exact (law valid strand).stays life_ gone
    · rw [(quiet valid).live] at gone
      exact life_ gone

/-- The next object of an origin has no record yet. -/
theorem next_unmade {m : Machine P} (reach : Reaches c env (Machine.start c) m) (origin : StrandId) :
    m.obj? (origin, (m.counts origin).creations) = none := by
  cases found : m.obj? (origin, (m.counts origin).creations) with
  | none => rfl
  | some ob =>
    have bound := (reachableWellFormed C P c env m reach).2.2.2.2.1 _ ob (Machine.mem_of_obj? found)
    exact absurd bound (Nat.lt_irrefl _)

end

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {o : ObjId}

/-- A machine where an object has no record was reached through such machines alone. -/
theorem passed_absent (h : R.run.Reached m) (absent : m.obj? o = none) :
    R.run.ReachedWith (fun n => n.obj? o = none) m :=
  ⟨h.1, absent, h.2.2.1, h.2.2.2.1,
    fun _ _ src start step rest => absent_before (.step _ _ _ src step (Realized.run_passes.mp rest)) (Realized.run_at.mp start) absent, h.2.2.2.2.2⟩

/-- No reference of the store names an object without a record. -/
theorem unmade_refs (h : R.run.Reached m) (absent : m.obj? o = none) {r : Root} {v : Held} {ts : List Place}
    (hv : m.store.root? r = some v) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (· ≠ .state o) :=
  unnamed (passed_absent h absent) (fun _ none_ => none_) (ov_root?_mem hv) ht

/-- Nor does one of the store a row leaves that begins no atomic statement on it. -/
theorem unmade_after {k : ObjKind} (h : R.run.Reached m) (absent : m.obj? o = none) {sid : StrandId} {st : Strand P} {f : Frame P}
    {t : Store} {evs : List RowEvent} {ctl : Control P} (run : RunningFrame R.code R.env m sid st f)
    (res : R.result m st f = .ok t evs ctl) (other : ∀ o' hd n, ctl = .atomicBegin o' hd n → o ∉ hd.held o') {r : Root} {v : Held}
    {ts : List Place} (hv : t.root? r = some v) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (· ≠ k.root o) :=
  unnamedAfterRow (passed_absent h absent) (fun _ none_ => none_) (Realized.run_running.mpr run) res other (ov_root?_mem hv) ht

end StackOrder
end Kernel
