import Whitefoot.ConcurrencyProof.AttemptReplay
import Whitefoot.SafetyProof.SourceValues

/-! The first attempted row on a particular launch history. -/

namespace Kernel.MemberEntry
open CallProof

section
variable {P C : Type} {ms : Nat → Machine P} {i p : Nat}

/-- No turn concerns the child between installation and its first attempt.
The child must already exist, since another turn can create a new strand. -/
theorem beforeAttempt [Code C P] {c : C} {env : Env} {y : StrandId}
    (run : RunTo c env ms p) (le : i ≤ p) (present : ((ms i).strand? y).isSome = true)
    (other : ∀ j, i ≤ j → j < p →
      ∃ src, stepAt c env (ms j) src = some (ms (j+1)) ∧ y ≠ src.concerns) :
    (ms p).strand? y = (ms i).strand? y := by
  obtain ⟨child, found⟩ := Option.isSome_iff_exists.mp present
  rw [found]
  suffices ∀ n, i ≤ n → n ≤ p → (ms n).strand? y = some child from this p le (Nat.le_refl _)
  intro n lower
  induction lower with
  | refl => exact fun _ => found
  | @step n lower ih =>
    intro upper
    obtain ⟨src, step, ne⟩ := other n lower upper
    have np := Nat.le_of_lt (show n < p from upper)
    exact StrandSteps.otherKeeps (run.started np) step (ih np) ne

/-- A separate argument is needed for each actual access. -/
theorem betweenStores {q : Place} (le : i ≤ p)
    (keep : ∀ j, i ≤ j → j < p → StorePut.Agrees (ms j).store (ms (j+1)).store q) :
    StorePut.Agrees (ms i).store (ms p).store q := by
  induction le with
  | refl => exact .refl _ _
  | @step n lower ih =>
    exact (ih fun j lo hi => keep j lo (Nat.lt_succ_of_lt hi)).compose
      (keep n lower (Nat.lt_succ_self _))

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
    (other : ∀ i, j+1 ≤ i → i < p →
      ∃ a, stepAt (R.started src start received) env (ms i) a = some (ms (i+1)) ∧ y ≠ a.concerns)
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
  have same := beforeAttempt (y := y) (i := j+1) run L.begins.lt
    (by rw [values.child]; rfl) other
  have look := same.trans values.child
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

#print axioms selectedLaunch
#print axioms firstCut

end Kernel.MemberEntry
