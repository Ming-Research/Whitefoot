module

public import Whitefoot.ConcurrencyProof.HandleLeaves
public import Whitefoot.OwnProofs.RowSteps
public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.ConcurrencyProof.ObjectRoots
public import Whitefoot.OwnProofs.StackOrder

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

@[expose] public section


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

end

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {o : ObjId}

/-- Retain both sources of registration evidence through the absence
induction. A typed formation uses the cut fit, a completed argument uses
the handle inventory. -/
structure AbsentAt (R : Realized C P Ty) (o : ObjId) (m : Machine P) : Prop where
  missing : m.obj? o = none
  facts : R.run.MachineFacts m
  empty : RootsEmpty m

theorem AbsentAt.cut (h : AbsentAt R o m) {sid : StrandId} {st : Strand P} {f : Frame P}
    (run : R.run.Running m sid st f) {n : Nat} {u : Store} (atCut : rowStoreBefore R.code m st f n = some u)
    {hs : List Place} {x : ObjId} {t : Ty}
    (typed : RowEdit.reachTy R.tc u (R.run.rootTy st.frames u) hs (.frozen x) = some t) : x ≠ o := by
  intro eq
  subst o
  obtain ⟨_, present, _⟩ := (h.facts.frozen.2 sid st f run n u atCut).of_reachTy hs x t typed
  have gone := (h.empty x ((life_none m x).mpr h.missing)).1
  rw [RowEdit.frozen_root (rowStoreBefore_frozen atCut) x, gone] at present
  cases present

theorem AbsentAt.result (h : AbsentAt R o m) {sid : StrandId} {st : Strand P} {f : Frame P}
    (run : R.run.Running m sid st f) {u : Store} {evs : List RowEvent} {ctl : Control P}
    (res : R.result m st f = .ok u evs ctl) {p : Place} {x : ObjId} (held : HandleIn u p x) : x ≠ o := by
  intro eq
  subst o
  obtain ⟨v, get, has⟩ := held
  obtain ⟨_, _, leaf⟩ := HandleLeaves.below get has
  obtain ⟨a, mem, named⟩ := List.mem_flatMap.mp leaf.held
  have row : rowHandlesHeld R.code m st f = true := h.facts.rowHandles sid st f run
  unfold rowHandlesHeld at row
  unfold Realized.result at res
  rw [res] at row
  obtain ⟨e, he, present⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp row a mem) x named)
  obtain ⟨_, found, _⟩ := h.facts.handles run.2.1 e he x (by simpa using present)
  rw [h.missing] at found
  cases found

theorem AbsentAt.excludes (h : AbsentAt R o m) : ExcludesRows R.run o m :=
  fun _ _ _ run _ _ _ res =>
    ⟨fun _ _ held => h.result run res held, fun _ _ cut _ _ _ typed => h.cut run cut typed⟩

/-- A machine where an object has no record was reached through such machines alone. -/
theorem passed_absent (h : R.run.Reached m) (absent : m.obj? o = none) :
    R.run.ReachedWith (AbsentAt R o) m := by
  have along : ∀ u, R.run.At u → R.run.Passes u m → AbsentAt R o u := by
    intro u reached path
    have start := Realized.run_at.mp reached
    have facts := h.2.2.2.2.1.inclusive h.2.1 u reached path
    exact ⟨absent_before (Realized.run_passes.mp path) start absent, facts.toMachineFacts,
      (reachedFacts (stepLaw R.code) start).1⟩
  exact ⟨h.1, along m h.2.2.1 (.refl _), h.2.2.1, h.2.2.2.1,
    fun _ _ src start step rest => along _ start (.step _ _ _ src step rest), h.2.2.2.2.2⟩

/-- No reference of the store names an object without a record. -/
theorem unmade_refs (h : R.run.Reached m) (absent : m.obj? o = none) {r : Root} {v : Held} {ts : List Place}
    (hv : m.store.root? r = some v) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (· ≠ .state o) :=
  unnamed (passed_absent h absent) (fun _ a => a.missing) (ov_root?_mem hv) ht

/-- Nor does one of the store a row leaves that begins no atomic statement on it. -/
theorem unmade_after {k : ObjKind} (h : R.run.Reached m) (absent : m.obj? o = none) {sid : StrandId} {st : Strand P} {f : Frame P}
    {t : Store} {evs : List RowEvent} {ctl : Control P} (run : RunningFrame R.code R.env m sid st f)
    (res : R.result m st f = .ok t evs ctl) (other : ∀ o' hd n, ctl = .atomicBegin o' hd n → o ∉ hd.held o') {r : Root} {v : Held}
    {ts : List Place} (hv : t.root? r = some v) (ht : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (· ≠ k.root o) :=
  unnamedAfterRow (passed_absent h absent) (fun _ a => a.missing)
    (fun _ a => a.excludes) (Realized.run_running.mpr run) res other (ov_root?_mem hv) ht

end StackOrder
end Kernel
