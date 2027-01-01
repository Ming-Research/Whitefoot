module

public import Whitefoot.DescribeProof.SiteBegins
public import Whitefoot.DescribeProof.SiteWays
public import Whitefoot.DescribeProof.VersionsKept

/-!
# The way of an edge that makes no act (part L8, #2024)

Transfers that make no act (`Formed.Onward`) update the arrival at each join
and form the way of one step (`goes_way`). The
versions follow the store at its end where they did at its start. The record
of an activation that arrives from a member's return takes the same edge at
that join (`member_record`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace SiteSteps

open _root_.Kernel.DescribeProof.Formed ReadyArrivalsProof FormsProof Others

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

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

/-- Replay in a valuation agrees with every lookup in the machine's
record, also for a prefix ending at a read. -/
def edgeValuation (before : String → Option Nat) (events : List EdgeEvent) : String → Option Nat :=
  events.foldl (fun t event => match event with
    | .choose j i => fun x => if x == j then some i else t x
    | .read _ => t) before

theorem edgeValuation_reads (before : String → Option Nat) (xs : List EdgeEvent) (ps : List SPos) :
    edgeValuation before (xs ++ ps.map EdgeEvent.read) = edgeValuation before xs := by
  unfold edgeValuation
  rw [List.foldl_append]
  induction ps with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Transfers that make no act, and a last one that makes none, are the way of
a step, at whose end the versions follow the store. -/
theorem onward_way (laws : StateLaws (R.setting src))
    (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (wf : ∀ p st, R.stateAt src p = some st → st.WellFormed = true)
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    {passes : SPt → ArrivalAt (R.setting src) → Prop} {a : ArrivalAt (R.setting src)} (valid : ∀ q took, passes q { a with took := took })
    {q : SPt} {final : ArrivalAt (R.setting src)} (ends : passes q final) {p r : SPt} {log}
    (on : Formed.Onward (R.symbolic src) (R.derives src) p r log) :
    (∀ st inputs, R.stateAt src r = some st →
      ∃ out, Arriving (R.symbolic src) (R.derives src) r [] st { a with took := edgeValuation a.took log } inputs q final out) →
    ∀ inputs, (∃ st, R.stateAt src p = some st) →
      VersionsFollowStore (R.symbolic src) (R.derives src) p a inputs → a.saved = none →
      ∃ to_, R.StepWay src passes p a inputs q final to_ ∧
        VersionsFollowStore (R.symbolic src) (R.derives src) q final to_ := by
  induction on generalizing a with
  | here p =>
    intro last inputs ⟨st, at_⟩ follow clean
    obtain ⟨out, goes⟩ := last st inputs at_
    exact ⟨out, .last _ _ _ _ _ _ (goes.transfer at_ (.nil st a inputs) clean) ends,
      versions_step laws formed wf (parts _ _) at_ goes fun v given cover => follow st at_ v given cover⟩
  | invariant p x r inv pos T into state tag _ ih =>
    intro last inputs ⟨st, at_⟩ follow clean
    have goes : Arriving (R.symbolic src) (R.derives src) p [] st a inputs x a
        (FromInput (st.applyAll []) a inputs) := .invariant inv s!"invariant {pos}" into
    have followed := versions_step laws formed wf (parts _ _) at_ goes
      fun v given cover => follow st at_ v given cover
    obtain ⟨to_, way, follows⟩ := ih valid last _ ⟨T, state⟩ followed clean
    exact ⟨to_, .more _ _ _ _ _ _ _ _ _ (goes.transfer at_ (.nil st a inputs) clean) (valid x _) tag way, follows⟩
  | join p x r j fk ins i T into slot state tag _ ih =>
    intro last inputs ⟨st, at_⟩ follow clean
    let b := { a with took := fun y => if y == j then some i else a.took y }
    have goes : Arriving (R.symbolic src) (R.derives src) p [] st a inputs x b
        (fun w => ∃ v, inputs v ∧ CoversUnder (R.setting src) (st.applyAll []) a v ∧
          w = v.atJoin (st.applyAll []) a j i) := .join j fk ins i into slot
    have followed := versions_step laws formed wf (parts _ _) at_ goes
      fun v given cover => follow st at_ v given cover
    obtain ⟨to_, way, follows⟩ := ih (a := b) (fun q t => valid q t) last _ ⟨T, state⟩ followed clean
    exact ⟨to_, .more _ _ _ _ _ _ _ _ _ (goes.transfer at_ (.nil st a inputs) clean) (valid x b.took) tag way, follows⟩
  | header p x r e eacts h T into next state tag _ ih =>
    intro last inputs ⟨st, at_⟩ follow clean
    obtain ⟨est, entering⟩ := header_entered formed into state
    have goes : Arriving (R.symbolic src) (R.derives src) p [] st a inputs x a
        (FromHeader (est.applyAll eacts) (st.applyAll []) h a inputs) := .headerNext e eacts h est into next entering
    have followed := versions_step laws formed wf (parts _ _) at_ goes
      fun v given cover => follow st at_ v given cover
    obtain ⟨to_, way, follows⟩ := ih valid last _ ⟨T, state⟩ followed clean
    exact ⟨to_, .more _ _ _ _ _ _ _ _ _ (goes.transfer at_ (.nil st a inputs) clean) (valid x _) tag way, follows⟩

/-- Where an arrival goes on from one point to another past transfers that make
no act (`GoesOn`), those are the way of a step. The arrival at its end is the
one at its start with all the choices along the edge recorded. -/
theorem goes_way (laws : StateLaws (R.setting src))
    (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (wf : ∀ p st, R.stateAt src p = some st → st.WellFormed = true)
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    {passes : SPt → ArrivalAt (R.setting src) → Prop} {a : ArrivalAt (R.setting src)}
    (valid : ∀ q (took : String → Option Nat), passes q { a with took := took }) {p : SPt} {from_ d : SourcePt}
    (goes : Formed.GoesOn (R.symbolic src) (R.derives src) p from_ d) {inputs : SValuation → Prop}
    (state : ∃ st, R.stateAt src p = some st)
    (follow : VersionsFollowStore (R.symbolic src) (R.derives src) p a inputs) (clean : a.saved = none) :
    ∃ took to_, R.StepWay src passes p a inputs (SPt.of d) { a with took := took } to_ ∧
      VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of d) { a with took := took } to_ ∧
      ∃ log, (R.symbolic src).joinOf.itinerary from_ d = some log ∧ took = edgeValuation a.took log := by
  obtain ⟨_, r, log, on, ⟨into, itinerary⟩ | ⟨j, fk, ins, i, into, input, itinerary⟩⟩ := goes
  · obtain ⟨to_, way, follows⟩ := onward_way laws formed wf parts valid (q := SPt.of d)
      (final := { a with took := edgeValuation a.took log }) (valid _ _) on
      (fun st inputs _ => ⟨inputs, .step into⟩) inputs state follow clean
    exact ⟨_, to_, way, follows, log, itinerary, rfl⟩
  · let after := fun x => if x == j then some i else edgeValuation a.took log x
    obtain ⟨to_, way, follows⟩ := onward_way laws formed wf parts valid (q := SPt.of d)
      (final := { a with took := after }) (valid _ _) on
      (fun st inputs _ => ⟨_, .join j fk ins i into input⟩) inputs state follow clean
    refine ⟨after, to_, way, follows, _, itinerary, ?_⟩
    unfold edgeValuation
    rw [List.foldl_append]
    rfl

/-! ## The state where a run stands -/

/-- A run of an accepted program stands at a point that has a state: the code
goes on to no other. -/
theorem run_stated (accepts : R.Accepts src) (reads : R.Reads src) {p : SPt} {a : ArrivalAt (R.setting src)}
    {good : SPt → ArrivalAt (R.setting src) → (SValuation → Prop) → Prop} {inputs : SValuation → Prop}
    (run : SymRun (R.setting src) (R.symbolic src) (R.derives src) good p a inputs) :
    ∃ st, R.stateAt src p = some st := by
  have cases_ := stated_or_stays accepts reads
  induction run
  case others ih => exact ih
  case step into at_ _ _ _ =>
    exact (cases_ _).elim id fun h => by
      rw [h] at into
      cases into
      exact ⟨_, at_⟩
  case entry into _ => exact (cases_ _).elim id fun h => by rw [h] at into; cases into
  case join into _ _ _ _ _ => exact (cases_ _).elim id fun h => by rw [h] at into; cases into
  case headerEnter into _ _ _ _ _ _ _ _ _ _ _ _ => exact (cases_ _).elim id fun h => by rw [h] at into; cases into
  case headerNext into _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact (cases_ _).elim id fun h => by rw [h] at into; cases into
  case continuation back _ =>
    cases back with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ into =>
      exact (cases_ _).elim id fun h => by rw [h] at into; cases into
  case invariant into _ _ _ _ _ _ _ _ => exact (cases_ _).elim id fun h => by rw [h] at into; cases into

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

theorem recordEdge_lookup (events : List EdgeEvent) (taken : Choices) :
    (fun x => (recordEdge taken events).lookup x) = edgeValuation (fun x => taken.lookup x) events := by
  induction events generalizing taken with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | read => exact ih taken
    | choose j i =>
      change (fun x => (recordEdge (setTook taken j (some i)) rest).lookup x) =
        edgeValuation (fun x => if x == j then some i else taken.lookup x) rest
      rw [ih]
      exact congrArg (fun t => edgeValuation t rest) (funext fun x => took_lookup j i x taken)

/-- At the nth read on a transition the valuation is the one obtained
from the earlier choices, even if another join follows the read. -/
theorem read_lookup (taken : Choices) (xs ys : List EdgeEvent) (pos : SPos) :
    ((edgeReads taken (xs ++ .read pos :: ys))[(edgeReads taken xs).length]?).map
      (fun r => (r.1, fun x => r.2.lookup x)) =
    some (pos, edgeValuation (fun x => taken.lookup x) xs) := by
  rw [edgeReads_prefix, ← recordEdge_lookup]
  rfl

/-- A read inside a machine transition sees the prefix of that transition.
The witness at its destination sees the entire transition, starting from
the same activation record in both cases. -/
theorem witness_choices {σ : StateSetting} (source : Source) (code : SrcCode σ)
    (hist : Array Event → σ.History) (records : ArrivalState SourcePt) (a : StepArrival SourcePt)
    (m : Machine SourcePt) (w : Wit) {r : ArrivalRecord SourcePt}
    (prior : records.get (recordKey a.strand a.frame) = some r)
    {xs ys : List EdgeEvent} {pos : SPos}
    (path : code.joinOf.itinerary (PointReading.statement r.last) (joinPoint r.last a.frame.point) =
      some (xs ++ .read pos :: ys)) :
    let events := xs ++ EdgeEvent.read pos :: ys
    let after := arrivalStep code.joinOf code.preds code.opens records a m
    let view := arrivalRead σ hist referentBinding (some after) a.strand a.frame m
    let initial := fun x => r.took.lookup x
    ((edgeReads r.took events)[(edgeReads r.took xs).length]?).map
      (fun t => (t.1, fun x => t.2.lookup x)) = some (pos, edgeValuation initial xs) ∧
    (witnessValuation source view a.frame.act a.frame.point w).took = edgeValuation initial events := by
  refine ⟨read_lookup r.took xs ys pos, ?_⟩
  change (fun j => ((arrivalStep code.joinOf code.preds code.opens records a m).get
    (recordKey a.strand a.frame)).bind (fun recd => recd.took.lookup j)) = _
  unfold recordKey at prior
  unfold arrivalStep recordKey
  simp only [prior, put_get_self, Option.bind_some, JoinMap.record, path]
  exact recordEdge_lookup _ _

/-- A returning member's activation records the itinerary from its
previous statement to the statement at which it resumes. -/
theorem member_record {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (arrives : Reader.Arrives (m :: prior) s f) {r : ArrivalRecord SourcePt}
    (record : recordOf R src prior s f.readAct = some r)
    (here : joinPoint r.last f.point = PointReading.statement f.point) :
    ∃ r', recordOf R src (m :: prior) s f.readAct = some r' ∧
      r'.took = (R.symbolic src).joinOf.record (R.symbolic src).preds
        (PointReading.statement r.last) (PointReading.statement f.point) r.took := by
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
    unfold recordOf
    rw [e, Option.bind_some, into_get_self _ w (stepArrivals_strands nd) mem, step_get_self, old]
    refine ⟨_, rfl, ?_⟩
    simp only [here]

end SiteSteps
end DescribeProof
end Kernel
