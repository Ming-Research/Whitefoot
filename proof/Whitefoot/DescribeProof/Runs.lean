import Whitefoot.DescribeStatements
import Whitefoot.ReadyArrivalsProof
import Whitefoot.FactsStep
import Whitefoot.ConcurrencyProof.MemberRestrict
import Whitefoot.ConcurrencyProof.SourceStops

/-!
# Runs that read an execution, and the executions before it (part L8)

A run that reads an execution (`Reader.Traced`) is a run (`traced_run`) and
reads every longer execution (`traced_later`). An execution that reaches no
parallel group reached none before (`noMember_before`), none of its frames
stands at a member's entry (`noMember_plain`), and its records are those of its
beginning (`arrivalRecords_append`).
-/

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env}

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
  | entry ms p sig a into arrival _ => exact .entry p sig a into arrival
  | along ms p q a b before after _ _ run _ => exact run
  | returned ms p q a b before after a1 args a2 _ back _ ih => exact return_run ih back
  | later m ms p a inputs _ ih => exact ih
  | settles m prior f a inputs _ _ _ keeps _ took ih =>
    exact .others _ a _ inputs ih keeps.1 keeps.2.1 took keeps.2.2

/-- A run that reads an execution reads every longer one. -/
theorem traced_later {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} {ms : List (Machine SourcePt)} (h : R.Traced src s act ms p a inputs) :
    ∀ more : List (Machine SourcePt), R.Traced src s act (more ++ ms) p a inputs
  | [] => h
  | m :: more => .later m (more ++ ms) p a inputs (traced_later h more)

/-! ## No parallel group before -/

/-- An execution up to a machine reached no parallel group where it reached
none up to a later one. -/
theorem noMember_before {m m0 : Machine SourcePt} {before : List (Machine SourcePt)}
    (ex : Execution (R.code src) env (m :: m0 :: before)) (none_ : NoMember m) : NoMember m0 := by
  have ex' : (∃ from_, stepAt (R.code src) env m0 from_ = some m) ∧ Execution (R.code src) env (m0 :: before) := ex
  obtain ⟨⟨from_, step⟩, earlier⟩ := ex'
  have reach := execution_reaches earlier _ _ (fromStart_last m0 before)
  have grow := members_of_reaches reach ((Reaches.refl m0).tail step)
  have none' : m.members = [] := none_
  rw [none'] at grow
  exact List.eq_nil_of_subset_nil grow

/-- Where an execution reached no parallel group, no frame stands at a member's
entry, whose point alone saves its caller. -/
theorem noMember_plain (formed : SitesFormed (R.code src))
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source) {m : Machine SourcePt}
    (reach : Reaches (R.code src) env (Machine.start (R.code src)) m) (none_ : NoMember m) :
    m.SettledIn fun q : SourcePt => q.caller = none := by
  refine reaches_invariant (c := R.code src) (env := env) (m₀ := Machine.start (R.code src))
    (fun m => m.members = [] → m.SettledIn fun q : SourcePt => q.caller = none) ?_ ?_ reach none_
  · intro _ st hst
    obtain rfl := List.mem_singleton.mp hst
    refine ⟨fun f mem => ?_, True.intro⟩
    obtain rfl := List.mem_singleton.mp mem
    show (R.code src).base.source.entryPt.caller = none
    unfold Source.entryPt
    split
    · exact entryWith_caller _
    · rfl
  · intro m n from_ before kept step none'
    have grow := members_of_reaches before ((Reaches.refl m).tail step)
    rw [none'] at grow
    exact SourceStops.settled_step (L := Control.Launches)
      (fun pt act plain => SiteCode.rowAt_noCaller formed texts plain act)
      (fun l h same => SourceStops.launched l h (same.trans none')) (kept (List.eq_nil_of_subset_nil grow)) step

/-! ## The records of the execution's beginning -/

section Records

variable {P : Type} [BEq P] {joinOf : P → Option String} {preds : P → List P} {opens : P → List (String × String)}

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
