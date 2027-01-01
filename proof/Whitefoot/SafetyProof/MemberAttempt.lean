module

public import Whitefoot.ConcurrencyProof.AttemptReplay
public import Whitefoot.ConcurrencyProof.LateSteps
public import Whitefoot.ReadyArrivalsProof
public import Whitefoot.SafetyProof.SourceValues

/-! The first attempted row on a particular launch history. -/

@[expose] public section

namespace Kernel.MemberEntry
open CallProof

section
variable {P C : Type} {ms : Nat → Machine P} {i p : Nat}

/-- A running strand is unchanged until it takes a step. A host
production cannot be its first turn while its mode is still run.
After a strand step its counter cannot return to the old count. -/
theorem sameCount [Code C P] {c : C} {env : Env} {y : StrandId} {child : Strand P}
    (run : RunTo c env ms p) (le : i ≤ p) (found : (ms i).strand? y = some child)
    (mode : child.mode = .run) (live : (ms p).ended = none)
    (count : ((ms p).strand? y).map (·.steps) = some child.steps) :
    (ms p).strand? y = some child := by
  have active : ∀ n ≤ p, (ms n).ended = none := by
    intro n np
    rcases Nat.lt_or_eq_of_le np with lt | rfl
    · obtain ⟨_, step⟩ := run.2 n lt
      exact LateSteps.goingBefore step
    · exact live
  have walk : ∀ n, i ≤ n → n ≤ p → ∃ t, (ms n).strand? y = some t ∧
      (t = child ∨ child.steps < t.steps) := by
    intro n lower
    induction lower with
    | refl => exact fun _ => ⟨child, found, .inl rfl⟩
    | @step n lower ih =>
      intro upper
      have np := Nat.le_of_lt (show n < p from upper)
      have reach := run.started np
      obtain ⟨src, step⟩ := run.2 n upper
      obtain ⟨t, get, eq | gt⟩ := ih np
      · subst t
        by_cases own : y = src.concerns
        · have going := active (n+1) upper
          cases src with
          | terminate =>
            have ended := ReadyArrivalsProof.terminate_ended step
            rw [going] at ended
            cases ended
          | host s =>
            change y = s at own
            subst s
            simp [stepAt, produceStep, get, mode] at step
          | strand s =>
            change y = s at own
            subst s
            rcases StrandSteps.ownCount reach step get with ended | ⟨t, next, inc⟩
            · rw [going] at ended
              cases ended
            · exact ⟨t, next, .inr (by rw [inc]; exact Nat.lt_succ_self _)⟩
        · exact ⟨child, StrandSteps.otherKeeps reach step get own, .inl rfl⟩
      · obtain ⟨u, next, rise⟩ := StrandSteps.stepCount reach step get
        exact ⟨u, next, .inr (Nat.lt_of_lt_of_le gt rise)⟩
  obtain ⟨t, get, rfl | gt⟩ := walk p le (Nat.le_refl _)
  · exact get
  · rw [get, Option.map_some] at count
    exact absurd (Option.some.inj count).symm (Nat.ne_of_lt gt)

/-- A separate argument is needed for each actual access. -/
theorem betweenStores {q : Place} (le : i ≤ p)
    (keep : ∀ j, i ≤ j → j < p → StorePut.Agrees (ms j).store (ms (j+1)).store q) :
    StorePut.Agrees (ms i).store (ms p).store q := by
  induction le with
  | refl => exact .refl _ _
  | @step n lower ih =>
    exact (ih fun j lo hi => keep j lo (Nat.lt_succ_of_lt hi)).compose
      (keep n lower (Nat.lt_succ_self _))

open PrefixInduction ReadyArrivalsProof

private theorem historyAt (seq : Nat → Machine P) (n : Nat) :
    ∀ k ≤ n, (fromStart (seq n :: prior seq n))[k]? = some (seq k) := by
  have len : ∀ t, (prior seq t).length = t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [prior, ih]
  induction n with
  | zero =>
    intro k le
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    intro k le
    rw [prior, fromStart_cons, snoc_get]
    have size : (fromStart (seq n :: prior seq n)).length = n + 1 := by
      simp [fromStart, len]
    rw [size]
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · rw [ite_eq_left lt]
      exact ih k (Nat.le_of_lt_succ lt)
    · simp

/-- Recover a ready row's arrival on the selected execution, including
a resumed starter. Replaying the cut needs only agreement since that
arrival, never across the join that delivered the new frame. -/
theorem atArrival [Code C P] {c : C} {env : Env} {y : StrandId}
    {f : Frame P} {st : Strand P} {out : Store} {events : List RowEvent} {why : String}
    (run : RunTo c env ms p) (ready : Ready (ms p) y f) (found : (ms p).strand? y = some st)
    (path : RowPrefix st.reach (Code.rowAt c f.point f.act) (ms p).store (.outside why) out events) :
    ∃ j ≤ p, (∃ a ∈ arrivalsAt (fromStart (ms p :: prior ms p)) j, a.strand = y ∧ a.frame = f) ∧
      (∀ k, j ≤ k → k ≤ p → (ms k).strand? y = some st) ∧
      ((∀ a ∈ RowEvent.accesses events, ∀ k, j ≤ k → k < p →
          StorePut.Agrees (ms k).store (ms (k+1)).store a.place) →
        ∃ u, RowPrefix st.reach (Code.rowAt c f.point f.act) (ms j).store (.outside why) u events) := by
  obtain ⟨j, le, arrived, same⟩ := ready_since_arrival C P c env _ (PrefixInduction.actual run)
    p (ms p) y f (historyAt ms p p (Nat.le_refl _)) ready
  refine ⟨j, le, arrived, ?_, ?_⟩
  · intro k lo hi
    have eq := same k lo hi
    rw [historyAt ms p k hi, found] at eq
    exact eq
  · intro keep
    obtain ⟨u, moved, _⟩ := AttemptReplay.prefixMatch (u := (ms j).store)
      (fun a mem => betweenStores (ms := ms) (i := j) (p := p) le (keep a mem)) path
    exact ⟨u, moved⟩

#print axioms atArrival

end

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {ms : Nat → Machine SourcePt}
  {p j : Nat} {y : StrandId} {k : MemberKey}

/-- Select the launch from this run. Even the inputs for the enclosing
layers refer to this indexing of the machines. -/
theorem selectedLaunch (w : Witness R) (accepted : R.Accepts src)
    (base : R.TrustedBase permits src env start)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (run : RunTo (R.started src start received) env ms p)
    (past : PrefixInduction.Before (R.started src start received) env
      (fun v => ¬ Race v.trace ∧ Prior v) (ms p))
    (listed : (y,k) ∈ (ms p).members) (taken : k.taken = true)
    (inputs : ∀ i st g es cs q,
      ∀ L : MemberLaunch (R.started src start received) env ms p i st g es cs q y k,
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p i y →
      SourceBatch (R.started src start received) (ms i) (ms (i+1)) st g es cs q →
      LaunchInputs w src start received run L) :
    ∃ i st g es cs q, ∃ L : MemberLaunch (R.started src start received) env ms p i st g es cs q y k,
      (ms i).taken < (ms p).taken ∧
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p i y ∧
      SourceBatch (R.started src start received) (ms i) (ms (i+1)) st g es cs q ∧
      BirthValues w src start received run L := by
  obtain ⟨i, st, g, es, cs, q, L⟩ := member_launched run listed taken
  have lt := L.begins.lt
  have reach := run.started (Nat.le_of_lt lt)
  have step : stepAt (R.started src start received) env (ms i) (.strand st.id) =
      some (ms (i+1)) := L.begins.begins.step
  have rest := run.reaches (i := i+1) (j := p) lt (Nat.le_refl _)
  have strict := Nat.lt_of_lt_of_le (StrandSteps.taken_lt reach step)
    (StrandSteps.taken_le (reach.tail step) rest)
  have batch := sourceBatch L names (past _ _ _ reach step rest).2
  have layers := layersAt (y := y) (permittedLaunches_started (received := received) base.choice)
    run lt past
  exact ⟨i, st, g, es, cs, q, L, strict, layers, batch,
    launchValues w accepted base run L (inputs i st g es cs q L layers batch)⟩

/-- Invert a stopped first turn before asking for any store agreement.
Only turns between the birth and this attempt can affect its operands. -/
theorem firstCut {w : Witness R} {st : Strand SourcePt} {g : Frame SourcePt}
    {es : Entries} {cs : List Cell} {q : SourcePt} {why : String}
    (run : RunTo (R.started src start received) env ms p)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (values : BirthValues w src start received run L)
    (zero : ((ms p).strand? y).map (·.steps) = some 0)
    (stop : stepStrand (R.started src start received) env (ms p) y = .stop (.stuck why))
    (owner : stuckOwner why = some .operations) :
    let d := ((ms j).counts g.origin).started + k.index
    let e := es[k.index]'L.index
    let child := Launch.childStrand st.id g.origin cs st.reach d e
    let f := Launch.childFrame g.origin d e
    let row := Code.rowAt (R.started src start received) f.point f.act
    ∃ out events, RowPrefix child.reach row (ms p).store (.outside why) out events ∧
      ((∀ a ∈ RowEvent.accesses events, ∀ i, j+1 ≤ i → i < p →
          StorePut.Agrees (ms i).store (ms (i+1)).store a.place) →
        ∃ u, RowPrefix child.reach row (ms (j+1)).store (.outside why) u events) := by
  have look := sameCount (i := j+1) run L.begins.lt values.child rfl (Stops.stuck_at stop).1 zero
  rcases AttemptReplay.attempted stop owner with
    ⟨f, child, ready, found, out, events, path⟩ | ⟨child, _, _, _, _, found, _, _, mode, _⟩
  · obtain ⟨_, z, hz, _, _, _, _, frames⟩ := ready
    have ez := Option.some.inj (hz.symm.trans found)
    subst z
    have eq := Option.some.inj (found.symm.trans look)
    subst child
    have head := (List.cons.inj frames).1
    subst f
    refine ⟨out, events, path, fun keep => ?_⟩
    obtain ⟨u, moved, _⟩ := AttemptReplay.prefixMatch (u := (ms (j+1)).store)
      (fun a mem => betweenStores (ms := ms) (i := j+1) (p := p) L.begins.lt (keep a mem)) path
    exact ⟨u, moved⟩
  · have eq := Option.some.inj (found.symm.trans look)
    subst child
    cases mode

#print axioms sameCount
#print axioms selectedLaunch
#print axioms firstCut

end Kernel.MemberEntry
