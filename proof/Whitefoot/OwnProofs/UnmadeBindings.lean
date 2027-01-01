module

public import Whitefoot.OwnProofs.FrameSteps
public import Whitefoot.OwnProofs.UnmadeObjects

/-!
# No binding of the trace names an object that is not made yet (part L8, #2123)

What `UnmadeObjects.lean` says of the store holds of the trace's last bindings
too, of a root that no longer holds its reference as well. A step binds what its
row records or what the row's control passes to the activation it begins
(`FrameSteps.step_binds`), and neither names an object without a record
(`StackOrder.unnamedRecords`, `StackOrder.unnamedArgs`). A row that begins an
atomic statement binds the states of its objects, which have records.
-/

@[expose] public section


namespace Kernel
namespace StackOrder

open ExitHistory

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {o : ObjId}
  {st : Strand P} {f : Frame P} {t : Store} {evs : List RowEvent} {ctl : Control P}

/-- No last binding of this trace names the object. -/
def Unbound (k : ObjKind) (o : ObjId) (t : History) : Prop :=
  ∀ r i ts b, lastBind t r = some (i, ts, b) → ExitFacts.rootsOf ts b (· ≠ k.root o)

variable {k : ObjKind}

/-- A row that begins no atomic statement on it leaves the object unbound. -/
private theorem row_unbound (reach : R.run.ReachedWith (AbsentAt R o) m)
    (absent : ∀ n, AbsentAt R o n → n.obj? o = none)
    (before : Unbound k o m.trace) {s : StrandId} (run : R.run.Running m s st f)
    (res : R.result m st f = .ok t evs ctl) (other : ∀ o' hd n, ctl = .atomicBegin o' hd n → o ∉ hd.held o') :
    Unbound k o (m.afterRow s t evs).trace := by
  intro r i ts b last
  have recorded := last
  rw [RowKept.trace_after _ (recording reach)] at recorded
  rcases FrameSteps.bound_or_old _ _ recorded with new | old
  · obtain ⟨ev, mem, eq⟩ := List.mem_map.mp new
    cases ev with
    | access => cases eq
    | refBind r' ts' b' =>
      simp only [RowEvent.toEvKind, EvKind.refBind.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      rcases unnamedRecords (k := k) reach absent (fun _ a => a.excludes) run res other mem with apart | ⟨o', hd, n, begins, i, held, state⟩
      · exact apart
      · obtain ⟨j, _, logged, _⟩ := recordedAfter reach run res _ _ _ state rfl
        have same := Option.some.inj (last.symm.trans logged)
        obtain ⟨targets, support⟩ := Prod.mk.inj (Prod.mk.inj same).2
        rw [targets, support]
        have apart : i ≠ o := fun same => other o' hd n begins (same ▸ held)
        refine ⟨?_, fun q hq => by simp [RefSupport.places, Held.support, Held.base, Held.selectors] at hq⟩
        intro q hq
        rw [List.mem_singleton.mp hq]
        intro wrong
        cases k with
        | shared => exact apart (Root.state.inj wrong)
        | frozen | word => cases wrong
  · exact before r i ts b old

/-- No last binding of the trace names an object without a record. -/
theorem unmade_last (h : R.run.Reached m) (absent : m.obj? o = none) {r : Root} {i : Nat} {ts : List Place}
    {b : RefSupport} (last : lastBind m.trace r = some (i, ts, b)) :
    ExitFacts.rootsOf ts b (· ≠ k.root o) := by
  have none_ : ∀ n, AbsentAt R o n → n.obj? o = none := fun _ a => a.missing
  refine (passed_absent h absent).invariant (fun x => Unbound k o x.trace) ?_ ?_ r i ts b last
  · intro r i ts b last
    obtain ⟨x, v, rfl, arg, targets, rfl⟩ := StartState.last_argument last
    have apart : ∀ q : Place, q ∈ ts ∨ q ∈ v.support.places → q.root ≠ k.root o := fun q named eq => by
      have admits := (Code.entryStart_formed (P := P) R.code).refs _ arg q
        (named.imp_left fun mem => by rw [targets]; exact mem)
      rw [eq] at admits
      cases k with
      | shared | word => exact admits.elim
      | frozen =>
        obtain ⟨_, registered, _⟩ := frozen_at_start admits
        have missing := absent_before (Realized.run_at.mp h.2.2.1) (.refl _) absent
        rw [registered] at missing
        cases missing
    exact ⟨fun q mem => apart q (.inl mem), fun q mem => apart q (.inr mem)⟩
  intro x y src reach _ before step r i ts b last
  by_cases strand : ∃ id, src = .strand id
  · obtain ⟨id, rfl⟩ := strand
    change stepBy R.code R.env x id = some y at step
    obtain ⟨z, eff, hs⟩ := stepBy_next step
    unfold stepBy at step
    simp only [hs] at step
    split at step
    · obtain rfl := Option.some.inj step
      rcases FrameSteps.step_binds (n := z) reach hs last with old | ⟨st, f, u, es, ctl, run, res, begun, new⟩
      · exact before r i ts b old
      · have other : ∀ o' hd n, ctl = .atomicBegin o' hd n → o ∉ hd.held o' :=
          fun o' hd n eq held => begun o' hd n eq o held reach.known.missing
        rcases new with row | ⟨args, begins, v, mem, targets, rfl⟩
        · exact row_unbound reach none_ before run res other r i ts b row
        · exact unnamedArgs reach none_ (fun _ a => a.excludes) run res begins mem targets
    · cases step
  · have same := FrameSteps.other_binds reach step fun id eq => strand ⟨id, eq⟩
    exact before r i ts b ((same r).symm.trans last)

/-- Nor does one of the trace after a row that begins no atomic statement on it. -/
theorem unmade_last_after (h : R.run.Reached m) (absent : m.obj? o = none) {s : StrandId}
    (run : RunningFrame R.code R.env m s st f) (res : R.result m st f = .ok t evs ctl)
    (other : ∀ o' hd n, ctl = .atomicBegin o' hd n → o ∉ hd.held o') {r : Root} {i : Nat} {ts : List Place} {b : RefSupport}
    (last : lastBind (m.afterRow s t evs).trace r = some (i, ts, b)) :
    ExitFacts.rootsOf ts b (· ≠ k.root o) :=
  row_unbound (passed_absent h absent) (fun _ a => a.missing)
    (fun _ _ _ _ old => unmade_last h absent old) (Realized.run_running.mpr run) res other r i ts b last

end StackOrder
end Kernel
