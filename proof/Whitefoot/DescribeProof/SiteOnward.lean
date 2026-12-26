import Whitefoot.DescribeProof.SiteBegins
import Whitefoot.DescribeProof.SiteWays
import Whitefoot.DescribeProof.Forms.Narrowing
import Whitefoot.DescribeProof.VersionsKept

/-!
# The way of an edge that makes no act (part L8, #2024)

Transfers that make no act (`Formed.Onward`) keep the arrival but for the input
a join at their end records, and are the way of one step (`goes_way`). The
versions follow the store at its end where they did at its start. The record
of an activation that arrives from a member's return takes the same edge at
that join (`member_record`).
-/

namespace Kernel
namespace DescribeProof
namespace SiteSteps

open _root_.Kernel.DescribeProof.Formed ReadyArrivalsProof FormsProof Others

variable {R : Reader} {src : SourceProgram} {env : Env}

/-! ## The way -/

/-- The point a header is entered from has a state where the header has one. -/
theorem header_entered {σ : StateSetting} {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (formed : CodeFormed σ c derives) {q e : SPt} {eacts : List (Act σ)} {h : HeaderInfo} {T : State σ}
    (into : SymCode.into c q = .header e eacts h) (state : stateAt c derives q = some T) :
    ∃ est, stateAt c derives e = some est := by
  obtain ⟨rule, made, _⟩ := Option.map_eq_some_iff.1 (state_made formed.1 state)
  rw [into] at made
  have made : (stateAt c derives e).map (fun st => header σ derives (st.applyAll eacts) h) = some rule := made
  obtain ⟨est, at_, _⟩ := Option.map_eq_some_iff.1 made
  exact ⟨est, at_⟩

/-- The transfer by which an arrival comes to a point is one the code enters it
by. -/
theorem arriving_enters {σ : StateSetting} {c : SrcCode σ} {derives : State σ → Obligation → Bool} {p q : SPt}
    {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ} {out after : SValuation → Prop}
    (goes : Arriving c derives p acts st a out q b after) : Enters c p acts q := by
  cases goes with
  | step into => exact .step into
  | join j fork inputs i into input => exact .join j fork inputs i into input
  | headerEnter h into => exact .headerEnter h into
  | headerNext e eacts h est into next _ => exact .headerNext e eacts h into next
  | invariant inv site into => exact .invariant inv site into

/-- The state at the point `q`, where it has one, has no root that `S` lacks. -/
def NarrowsAt (R : Reader) (src : SourceProgram) (S : State (R.setting src)) (q : SPt) : Prop :=
  ∀ T, R.stateAt src q = some T → Narrows S T

/-- A transfer that makes no act leads to a state with no more roots. -/
theorem NarrowsAt.goes (laws : StateLaws (R.setting src))
    (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (wf : ∀ p st, R.stateAt src p = some st → st.WellFormed = true) {S st : State (R.setting src)} {p q : SPt}
    (near : NarrowsAt R src S p) (at_ : R.stateAt src p = some st) (enters : Enters (R.symbolic src) p [] q) :
    NarrowsAt R src S q :=
  fun _ state => (near st at_).trans (enters_narrows laws formed wf at_ state enters)

/-- Transfers that make no act, and a last one that makes none, are the way of
a step, at whose end the versions follow the store. The arrivals on it pass
where they do at each point whose state has no root that `S` lacks. -/
theorem onward_way (laws : StateLaws (R.setting src))
    (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (wf : ∀ p st, R.stateAt src p = some st → st.WellFormed = true)
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    {passes : SPt → ArrivalAt (R.setting src) → Prop} {a : ArrivalAt (R.setting src)} {S : State (R.setting src)}
    (valid : ∀ q, NarrowsAt R src S q → passes q a) {q : SPt} {final : ArrivalAt (R.setting src)}
    (ends : NarrowsAt R src S q → passes q final) {p r : SPt}
    (on : Formed.Onward (R.symbolic src) (R.derives src) p r) :
    (∀ st inputs, R.stateAt src r = some st →
      ∃ out, Arriving (R.symbolic src) (R.derives src) r [] st a inputs q final out) →
    ∀ inputs, (∃ st, R.stateAt src p = some st) → NarrowsAt R src S p →
      VersionsFollowStore (R.symbolic src) (R.derives src) p a inputs →
      ∃ to_, R.StepWay src passes p a inputs q final to_ ∧
        VersionsFollowStore (R.symbolic src) (R.derives src) q final to_ := by
  induction on with
  | here p =>
    intro last inputs ⟨st, at_⟩ near follow
    obtain ⟨out, goes⟩ := last st inputs at_
    exact ⟨out, .last _ _ _ _ _ _ (goes.transfer at_ (.nil st a inputs))
        (ends (near.goes laws formed wf at_ (arriving_enters goes))),
      versions_step laws formed wf (parts _ _) at_ goes fun v given cover => follow st at_ v given cover⟩
  | invariant p x r inv site T into state tag _ ih =>
    intro last inputs ⟨st, at_⟩ near follow
    have goes : Arriving (R.symbolic src) (R.derives src) p [] st a inputs x a
        (FromInput (st.applyAll []) a inputs) := .invariant inv site into
    have followed := versions_step laws formed wf (parts _ _) at_ goes
      fun v given cover => follow st at_ v given cover
    have next_ := near.goes laws formed wf at_ (arriving_enters goes)
    obtain ⟨to_, way, follows⟩ := ih last _ ⟨T, state⟩ next_ followed
    exact ⟨to_, .more _ _ _ _ _ _ _ _ _ (goes.transfer at_ (.nil st a inputs)) (valid x next_) tag way, follows⟩
  | header p x r e eacts h T into next state tag _ ih =>
    intro last inputs ⟨st, at_⟩ near follow
    obtain ⟨est, entering⟩ := header_entered formed into state
    have goes : Arriving (R.symbolic src) (R.derives src) p [] st a inputs x a
        (FromHeader (est.applyAll eacts) (st.applyAll []) h a inputs) := .headerNext e eacts h est into next entering
    have followed := versions_step laws formed wf (parts _ _) at_ goes
      fun v given cover => follow st at_ v given cover
    have next_ := near.goes laws formed wf at_ (arriving_enters goes)
    obtain ⟨to_, way, follows⟩ := ih last _ ⟨T, state⟩ next_ followed
    exact ⟨to_, .more _ _ _ _ _ _ _ _ _ (goes.transfer at_ (.nil st a inputs)) (valid x next_) tag way, follows⟩

/-- Where an arrival goes on from one point to another past transfers that make
no act (`GoesOn`), those are the way of a step. The arrival at its end is the
one at its start, but for the input the join there records. The arrivals on the
way pass where they do at each point whose state has no root that the state at
its start lacks. -/
theorem goes_way (laws : StateLaws (R.setting src))
    (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (wf : ∀ p st, R.stateAt src p = some st → st.WellFormed = true)
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    {passes : SPt → ArrivalAt (R.setting src) → Prop} {a : ArrivalAt (R.setting src)}
    {p : SPt} {S : State (R.setting src)} (at_ : R.stateAt src p = some S)
    (valid : ∀ q (took : String → Option Nat), NarrowsAt R src S q → passes q { a with took := took })
    {from_ d : SourcePt} (goes : Formed.GoesOn (R.symbolic src) (R.derives src) p from_ d)
    {inputs : SValuation → Prop}
    (follow : VersionsFollowStore (R.symbolic src) (R.derives src) p a inputs) :
    ∃ took to_, R.StepWay src passes p a inputs (SPt.of d) { a with took := took } to_ ∧
      VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of d) { a with took := took } to_ ∧
      (((R.symbolic src).joinOf d = none ∧ took = a.took) ∨
        ∃ j i, (R.symbolic src).joinOf d = some j ∧
          ((R.symbolic src).preds d).findIdx? (· == from_) = some i ∧
          took = fun x => if x == j then some i else a.took x) := by
  have near : NarrowsAt R src S p := by
    intro T state
    obtain rfl := Option.some.inj (at_.symm.trans state)
    exact .refl _
  obtain ⟨_, r, on, ⟨into, alone⟩ | ⟨j, fk, ins, i, into, input, joined, index⟩⟩ := goes
  · obtain ⟨to_, way, follows⟩ := onward_way laws formed wf parts (fun q => valid q a.took) (q := SPt.of d)
      (final := { a with took := a.took }) (valid _ a.took) on (fun st inputs _ => ⟨inputs, .step into⟩) inputs
      ⟨S, at_⟩ near follow
    exact ⟨a.took, to_, way, follows, .inl ⟨alone, rfl⟩⟩
  · obtain ⟨to_, way, follows⟩ := onward_way laws formed wf parts (fun q => valid q a.took) (q := SPt.of d)
      (final := { a with took := fun x => if x == j then some i else a.took x }) (valid _ _) on
      (fun st inputs _ => ⟨_, .join j fk ins i into input⟩) inputs ⟨S, at_⟩ near follow
    exact ⟨_, to_, way, follows, .inr ⟨j, i, joined, index, rfl⟩⟩

/-! ## The state where a run stands -/

/-- A run of an accepted program stands at a point that has a state: the code
goes on to no other. -/
theorem run_stated (accepts : R.Accepts src) (reads : R.Reads src) {p : SPt} {a : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} (run : SymRun (R.setting src) (R.symbolic src) (R.derives src) p a inputs) :
    ∃ st, R.stateAt src p = some st := by
  have cases_ : ∀ q, (∃ st, R.stateAt src q = some st) ∨ SymCode.into (R.symbolic src) q = .step q [] := by
    intro q
    cases found : (R.symbolic src).table.find? (·.1 == q) with
    | none =>
      right
      show (((R.symbolic src).table.find? (·.1 == q)).map (·.2)).getD (.step q []) = _
      rw [found]
      rfl
    | some x =>
      left
      obtain rfl : x.1 = q := beq_iff_eq.1 (List.find?_some (p := fun y : SPt × Into (R.setting src) SPt => y.1 == q) found)
      exact table_stated accepts reads x (List.mem_of_find?_eq_some found)
  induction run
  case others ih => exact ih
  case step into at_ _ _ _ =>
    exact (cases_ _).elim id fun h => by
      rw [h] at into
      cases into
      exact ⟨_, at_⟩
  case entry into _ => exact (cases_ _).elim id fun h => by rw [h] at into; cases into
  case join into _ _ _ _ _ => exact (cases_ _).elim id fun h => by rw [h] at into; cases into
  case headerEnter into _ _ _ _ _ _ _ _ _ _ _ => exact (cases_ _).elim id fun h => by rw [h] at into; cases into
  case headerNext into _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact (cases_ _).elim id fun h => by rw [h] at into; cases into
  case continuation into _ _ _ _ _ _ _ _ _ => exact (cases_ _).elim id fun h => by rw [h] at into; cases into
  case invariant into _ _ _ _ _ _ _ => exact (cases_ _).elim id fun h => by rw [h] at into; cases into

/-! ## The edge the record takes -/

/-- What a join's edge reads after it is set: its own input, and of another
join the one before. -/
theorem took_lookup (j : String) (i : Nat) (x : String) : ∀ took : List (String × Nat),
    (setTook took j (some i)).lookup x = if x == j then some i else took.lookup x := by
  intro took
  have mapped : ∀ l : List (String × Nat), x ≠ j →
      (l.map fun e => if e.1 == j then (j, i) else e).lookup x = l.lookup x := by
    intro l ne
    induction l with
    | nil => rfl
    | cons e l ih =>
      obtain ⟨k, v⟩ := e
      rw [List.map_cons, List.lookup_cons]
      by_cases here : k = j
      · subst here
        have no : (x == k) = false := beq_false_of_ne ne
        rw [ite_eq_left (show ((k, v).1 == k) = true from beq_self_eq_true k), List.lookup_cons, no]
        exact ih
      · rw [ite_eq_right (show ¬ ((k, v).1 == j) = true from fun e => here (beq_iff_eq.1 e)), List.lookup_cons, ih]
  have set : ∀ l : List (String × Nat), l.any (·.1 == j) = true →
      (l.map fun e => if e.1 == j then (j, i) else e).lookup j = some i := by
    intro l there
    induction l with
    | nil => cases there
    | cons e l ih =>
      obtain ⟨k, v⟩ := e
      rw [List.map_cons]
      by_cases here : k = j
      · subst here
        rw [ite_eq_left (show ((k, v).1 == k) = true from beq_self_eq_true k), List.lookup_cons, beq_self_eq_true]
      · have no : (k == j) = false := beq_false_of_ne here
        have no' : (j == k) = false := beq_false_of_ne (Ne.symm here)
        rw [ite_eq_right (show ¬ ((k, v).1 == j) = true from fun e => here (beq_iff_eq.1 e)), List.lookup_cons, no']
        refine ih ?_
        rw [List.any_cons, no, Bool.false_or] at there
        exact there
  have added : ∀ l : List (String × Nat), x ≠ j → (l ++ [(j, i)]).lookup x = l.lookup x := by
    intro l ne
    induction l with
    | nil =>
      have no : (x == j) = false := beq_false_of_ne ne
      rw [List.nil_append, List.lookup_cons, no]
    | cons e l ih =>
      obtain ⟨k, v⟩ := e
      rw [List.cons_append, List.lookup_cons, List.lookup_cons, ih]
  have new : ∀ l : List (String × Nat), l.any (·.1 == j) = false → (l ++ [(j, i)]).lookup j = some i := by
    intro l none_
    induction l with
    | nil => rw [List.nil_append, List.lookup_cons, beq_self_eq_true]
    | cons e l ih =>
      obtain ⟨k, v⟩ := e
      rw [List.any_cons, Bool.or_eq_false_iff] at none_
      have no' : (j == k) = false := beq_false_of_ne fun e => by
        have := none_.1
        rw [e, beq_self_eq_true] at this
        cases this
      rw [List.cons_append, List.lookup_cons, no']
      exact ih none_.2
  unfold setTook
  dsimp only
  by_cases same : x = j
  · subst same
    rw [ite_eq_left (beq_self_eq_true x)]
    split
    · exact set took (by assumption)
    · exact new took (Bool.eq_false_iff.2 (by assumption))
  · rw [ite_eq_right (show ¬ (x == j) = true from fun e => same (beq_iff_eq.1 e))]
    split
    · exact mapped took same
    · exact added took same

/-- The record of an activation that arrives past a member's return took, at a
join where it stands, the edge from the member's statement. -/
theorem member_record {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.code src) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (arrives : Reader.Arrives (m :: prior) s f) {r : ArrivalRecord SourcePt}
    (record : recordOf R src prior s f.readAct = some r) (member : r.last.caller.isSome = true) :
    ∃ r', recordOf R src (m :: prior) s f.readAct = some r' ∧
      r'.took = match (R.symbolic src).joinOf (PointReading.statement f.point) with
        | some j => setTook r.took j
            (((R.symbolic src).preds (PointReading.statement f.point)).findIdx?
              (· == PointReading.statement r.last))
        | none => r.took := by
  cases prior with
  | nil => simp [recordOf, Reader.recordsOf, arrivalRecords, fromStart] at record
  | cons m0 before =>
    obtain ⟨arr, mem, rfl, rfl⟩ := arrives_any arrives
    have mem := step_arrival mem
    have nd := strandIds_nodup (newest_reached ex)
    obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) before m0
    have hw' : R.recordsOf src (m0 :: before) = some w := hw
    have old : (R.recordsOf src (m0 :: before)).bind (·.get (arr.strand, arr.frame.readAct)) = some r := record
    rw [hw', Option.bind_some] at old
    have e : R.recordsOf src (m :: m0 :: before) = _ := recordsAt_cons (m := m) hw
    have here : joinPoint r.last arr.frame.point = PointReading.statement arr.frame.point := by
      have apart : (PointReading.statement r.last == r.last) = false := beq_false_of_ne fun e => by
        have stands : (PointReading.statement r.last).caller = none := by
          have eq : PointReading.statement r.last = { r.last with
              phase := if r.last.phase == discardPhase then discardPhase else 0, caller := none } :=
            ite_eq_left member
          rw [eq]
        rw [← e, stands] at member
        cases member
      unfold joinPoint
      rw [apart]
      exact ite_eq_right Bool.false_ne_true
    unfold recordOf
    rw [e, Option.bind_some, into_get_self _ w (stepArrivals_strands nd) mem, step_get_self, old]
    refine ⟨_, rfl, ?_⟩
    simp only [here]
    generalize (R.symbolic src).joinOf (PointReading.statement arr.frame.point) = joined
    cases joined <;> rfl

end SiteSteps
end DescribeProof
end Kernel
