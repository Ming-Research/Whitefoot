import Whitefoot.DescribeStatements
import Whitefoot.ReadyArrivalsProof
import Whitefoot.FactsStep
import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# Runs that read an execution, and the executions before it (part L8)

A run that reads an execution (`Reader.Traced`) is a run (`traced_run`) and
reads every longer execution (`traced_later`). An execution that takes no
parallel group's permission took none before (`noneTaken_before`), and its
records are those of its beginning (`arrivalRecords_append`).
-/

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-! ## Runs that read the execution are runs -/

theorem return_run {C P : Type} {σ : StateSetting} [BEq P] [SymCode C P σ] {c : C}
    {derives : State σ → Obligation → Bool} {p q : P} {a b : ArrivalAt σ} {before after : SValuation → Prop}
    {a1 a2 : ArrivalAt σ} {args : SValuation → Prop} (run : SymRun σ c derives p a before)
    (back : SymReturn c derives p a before a1 args a2 q b after) :
    SymRun σ c derives q b after := by
  cases back with
  | mk _ _ pre post info st _ _ _ _ _ _ _ params result into at_ acts returned entry posts invs rest =>
    exact .continuation q p pre post info st a a1 a2 b before args after params result into at_ run acts returned
      entry posts invs rest

theorem traced_run {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)} {p : SPt}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (h : R.Traced src s act ms p a inputs) :
    R.Run src p a inputs := by
  induction h with
  | entry ms p sig a into arrival _ _ => exact .entry p sig a into arrival
  | along ms p q a b before after _ _ run _ => exact run
  | returned ms p q a b before after a1 args a2 _ back _ ih => exact return_run ih back
  | later m ms p a inputs _ ih => exact ih
  | settles m prior f a inputs _ _ _ keeps _ took ih =>
    exact .others _ a _ inputs ih keeps.1 keeps.2.1 took keeps.2.2

/-! ## The stretch of a run since a visit -/

section Since

variable {s : StrandId} {act : ActId} {passes : SPt → Prop} {q p : SPt} {visited ms : List (Machine SourcePt)}
  {previous a : ArrivalAt (R.setting src)} {earlier inputs : SValuation → Prop}

/-- A stretch goes on from a run that reads the execution up to the visit. -/
theorem since_visit (since : R.Since src s act passes q visited previous earlier ms p a inputs) :
    R.Traced src s act visited q previous earlier := by
  induction since with
  | visit traced => exact traced
  | along _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | later _ _ _ _ _ _ ih => exact ih
  | settles _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- With the run up to its visit, a stretch is a run that reads the execution. -/
theorem since_traced (since : R.Since src s act passes q visited previous earlier ms p a inputs) :
    R.Traced src s act ms p a inputs := by
  induction since with
  | visit traced => exact traced
  | along ms p r a b before after _ step run _ ih => exact .along ms p r a b before after ih step run
  | returned ms p r a b before after a1 args a2 _ back ended _ ih =>
    exact .returned ms p r a b before after a1 args a2 ih back ended
  | later m ms p a inputs _ ih => exact .later m ms p a inputs ih
  | settles m prior f a inputs _ ready same settled valid took ih =>
    exact .settles m prior f a inputs ih ready same settled valid took

/-- The machines up to the visit begin those the stretch reads. -/
theorem since_suffix (since : R.Since src s act passes q visited previous earlier ms p a inputs) :
    visited <:+ ms := by
  induction since with
  | visit _ => exact List.suffix_refl _
  | along _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | later m ms _ _ _ _ ih => exact ih.trans (List.suffix_cons m ms)
  | settles _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- A stretch ends at its visit's point or at one that `passes` holds of. -/
theorem since_ends (since : R.Since src s act passes q visited previous earlier ms p a inputs) : p = q ∨ passes p := by
  induction since with
  | visit _ => exact .inl rfl
  | along _ _ _ _ _ _ _ _ _ _ holds _ => exact .inr holds
  | returned _ _ _ _ _ _ _ _ _ _ _ _ _ holds _ => exact .inr holds
  | later _ _ _ _ _ _ ih => exact ih
  | settles _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

end Since

/-- A way whose arrivals meet one condition is a way under any weaker one. -/
theorem stepWay_mono {passes more : SPt → ArrivalAt (R.setting src) → Prop} (weaker : ∀ p a, passes p a → more p a)
    {p q : SPt} {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (way : R.StepWay src passes p a before q b after) : R.StepWay src more p a before q b after := by
  induction way with
  | here p a inputs tag holds => exact .here p a inputs tag (weaker _ _ holds)
  | last p q a b before after step holds => exact .last p q a b before after step (weaker _ _ holds)
  | more p q r a b d before here after step holds tag _ ih =>
    exact .more p q r a b d before here after step (weaker _ _ holds) tag ih

/-- A run that reads an execution reads every longer one. -/
theorem traced_later {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} {ms : List (Machine SourcePt)} (h : R.Traced src s act ms p a inputs) :
    ∀ more : List (Machine SourcePt), R.Traced src s act (more ++ ms) p a inputs
  | [] => h
  | m :: more => .later m (more ++ ms) p a inputs (traced_later h more)

theorem walked_later {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} {ms : List (Machine SourcePt)} (h : R.Walked src s act ms p a inputs) :
    ∀ more : List (Machine SourcePt), R.Walked src s act (more ++ ms) p a inputs
  | [] => h
  | m :: more => .later m (more ++ ms) p a inputs (walked_later h more)

/-! ## No permission taken before -/

/-- An execution up to a machine took no group's permission where it took none
up to a later one. -/
theorem noneTaken_before {m m0 : Machine SourcePt} {before : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: m0 :: before)) (none_ : NoneTaken m) : NoneTaken m0 := by
  have ex' : (∃ from_, stepAt (R.started src start received) env m0 from_ = some m) ∧ Execution (R.started src start received) env (m0 :: before) := ex
  obtain ⟨⟨from_, step⟩, earlier⟩ := ex'
  have reach := execution_reaches earlier _ _ (fromStart_last m0 before)
  have grow := members_of_reaches reach ((Reaches.refl m0).tail step)
  exact fun x hx => none_ x (grow hx)

/-! ## The records of the execution's beginning -/

section Records

variable {P : Type} [BEq P] [PointReading P] {joinOf : P → Option String} {preds : P → List P}
  {opens : P → List (String × String)}

theorem recordsAfter_append : ∀ (rest more : List (Machine P)) (w : ArrivalState P) (m : Machine P) (i : Nat),
    i < rest.length →
      (recordsAfter joinOf preds opens w m (rest ++ more))[i]? = (recordsAfter joinOf preds opens w m rest)[i]?
  | [], _, _, _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, _, _, 0, _ => rfl
  | m' :: rest, more, w, m, i + 1, h => by
    simp only [List.cons_append, recordsAfter, List.getElem?_cons_succ]
    exact recordsAfter_append rest more _ m' i (Nat.lt_of_succ_lt_succ h)

/-- The records of an execution up to a machine are those of its beginning. -/
theorem arrivalRecords_append (l more : List (Machine P)) (i : Nat) (h : i < l.length) :
    (arrivalRecords joinOf preds opens (l ++ more))[i]? = (arrivalRecords joinOf preds opens l)[i]? := by
  cases l with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons m rest =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, arrivalRecords, List.getElem?_cons_succ]
      exact recordsAfter_append rest more _ m i (Nat.lt_of_succ_lt_succ h)

end Records

end DescribeProof

end Kernel
