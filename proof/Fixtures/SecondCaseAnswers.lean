import Whitefoot.CertStatements
import Whitefoot.SecondCaseOwnership
import Whitefoot.OwnProofs.Common
import Fixtures.SecondCasePrefixes

/-!
# Answers on the second program's running frames

The walk checks every question generated at a bound site, including
both the written and the resolved base. One projection proves the answer
in the store directly. The other uses the integer in the named frame and
the actual length in the store to transport the translated comparison.
-/

namespace SecondCaseRuns.LoweredWalk
open Kernel OwnFixture SecondCaseBody

variable {env : Env} {m : M} {s : StrandId} {strand : Strand Pt} {f : F}
  {prior : List M} {fn j : Nat} {st : S} {a : A} {b : Body String} {q : Query String} {o : Obligation}

/-- Both spellings really get a yes at the write and at the read. -/
theorem bounds :
    secondCasePr 1 3 (.ltLen iSymF (via "values")) = true ∧
    secondCasePr 1 3 (.ltLen iSymF ⟨.refParam "values", []⟩) = true ∧
    secondCasePr 2 3 (.ltLen iSymT (via "values")) = true ∧
    secondCasePr 2 3 (.ltLen iSymT ⟨.refParam "values", []⟩) = true := by
  decide +kernel

private theorem generated (h : checkQuestions m f st a = true)
    (yes : secondCasePr f.point.1 f.point.2 q = true) :
    ∃ b, secondCaseProg[f.point.1]? = some b ∧ checkQuestion m f b st a q = true := by
  unfold secondCasePr secondCasePrIn at yes
  obtain ⟨u, hu, hq⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp yes).1
  obtain ⟨hsite, hmem⟩ := Bool.and_eq_true_iff.mp hq
  unfold checkQuestions at h
  split at h
  · cases h
  · rename_i b hb
    have all := List.all_eq_true.mp h u hu
    rw [ite_eq_left hsite] at all
    exact ⟨b, hb, List.all_eq_true.mp all q (List.contains_iff_mem.mp hmem)⟩

private theorem checked (run : RunningFrame secondCaseLowered env m s strand f)
    (ex : Execution secondCaseLowered env (m :: prior))
    (aligned : reading.aligned some secondCaseStateAt m s f prior = some (fn, j, st, a))
    (hb : secondCaseProg[fn]? = some b) (yes : secondCasePr fn j q = true) :
    checkQuestion m f b st a q = true := by
  obtain ⟨st', a', ha, _, h⟩ := arrival run ex
  rw [ha] at aligned
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (by simpa only [Option.some.injEq, Prod.mk.injEq] using aligned :
    f.point.1 = fn ∧ f.point.2 = j ∧ st' = st ∧ a' = a)
  obtain ⟨b', hb', hq⟩ := generated h yes
  rw [hb] at hb'
  cases hb'
  exact hq

/-- An answer of the walk names no identity of a key set, so it holds
whatever values those take (`KeyVals`). -/
private theorem unkeyed {store : Store} {act : ActId} {val v : Valuation} {offset : Sym} {base : RPlace String}
    (h : ((offset :: base.steps.flatMap StepR.syms).all fun i => !i.keyed) = true) (keys : KeyVals val v) :
    v offset = val offset ∧ lenOf secondCaseCells v store act base = lenOf secondCaseCells val store act base := by
  have all : ∀ i ∈ offset :: base.steps.flatMap StepR.syms, v i = val i := fun i hi =>
    keys i (by simpa using List.all_eq_true.mp h i hi)
  refine ⟨all _ List.mem_cons_self, ?_⟩
  unfold lenOf
  rw [concretize_congr base fun i hi => all i (List.mem_cons_of_mem _ hi)]

/-- Independent of the interpretation of the obligation: use only the
operands and the last conjunct of the test, evaluated on the actual machine. -/
theorem direct (env : Env) :
    FrameAnswersThroughout secondCaseLowered env secondCaseCells secondCasePr { node := some } valuation := by
  intro m s strand f fn j run point v keys q yes
  apply Query.answer_of_holds
  have hp : f.point = (fn, j) := Option.some.inj point
  obtain ⟨prior, ex⟩ := ReadyArrivalsProof.execution_of_reaches run.1
  obtain ⟨st, a, _, _, h⟩ := arrival run ex
  have yes' : secondCasePr f.point.1 f.point.2 q = true := by rw [hp]; exact yes
  obtain ⟨b, _, hq⟩ := generated h yes'
  unfold checkQuestion at hq
  split at hq
  · cases hq
  · obtain ⟨before, holds⟩ := Bool.and_eq_true_iff.mp hq
    have read := (Bool.and_eq_true_iff.mp before).2
    cases q with
    | ltLen offset base =>
      simp only [boundOperands, Bool.and_eq_true] at read
      obtain ⟨hi, hl⟩ := unkeyed (store := m.store) (act := f.readAct) read.2 keys
      simp only [Query.holds, hi, hl]
      exact holds
    | _ => simp [boundOperands] at read

private theorem bound_eq (h : isBound o = true) :
    o = .entails [] (.rel (.cmp .lt (.name "i") (.lit 64 false 4))) := by
  unfold isBound at h
  split at h
  · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    rw [rel_term_beq_eq _ _ hl, rel_term_beq_eq _ _ hr]
  · cases h

private theorem translation (h : checkQuestion m f b st a q = true)
    (ho : q.toObligation b f.point.2 st = some o) :
    o = .entails [] (.rel (.cmp .lt (.name "i") (.lit 64 false 4))) ∧
    frameReads secondCaseStateSetting (a.frameOf st) o.rootReads = true ∧
    o.decideIn secondCaseRelSetting (a.frameOf st) = true ∧
    boundOperands (a.frameOf st) m.store f.act (valuation m f) q = true := by
  simp only [checkQuestion, ho, Bool.and_eq_true] at h
  exact ⟨bound_eq h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

private theorem aligned_node (run : RunningFrame secondCaseLowered env m s strand f)
    (ex : Execution secondCaseLowered env (m :: prior))
    (aligned : reading.aligned some secondCaseStateAt m s f prior = some (fn, j, st, a)) :
    f.point.2 = j := by
  obtain ⟨_, _, ha, _⟩ := arrival run ex
  rw [ha] at aligned
  exact congrArg (fun p => p.2.1) (Option.some.inj aligned)

theorem reads (env : Env) :
    AtRunningArrivals reading secondCaseLowered env some secondCaseStateAt fun _ _ fn j st a =>
      ∀ b q o, secondCaseProg[fn]? = some b → secondCasePr fn j q = true →
        q.toObligation b j st = some o →
          frameReads secondCaseStateSetting (a.frameOf st) o.rootReads = true ∧
          ObligationHolds secondCaseRelSetting (a.frameOf st) o := by
  intro m s strand f run prior ex fn j st a aligned b q o hb yes ho
  have h := checked run ex aligned hb yes
  rw [← aligned_node run ex aligned] at ho
  obtain ⟨rfl, hread, htrue, _⟩ := translation h ho
  refine ⟨hread, ?_⟩
  intro _
  exact decideStated_holds htrue

theorem sound (env : Env) :
    LocalDerivationSound reading secondCaseLowered env some secondCaseStateAt secondCaseProg
      secondCasePr secondCaseDerives := by
  intro m s strand f run prior ex fn j st a aligned b q o hb yes ho _ _
  exact (reads env m s strand f run prior ex fn j st a aligned b q o hb yes ho).2

/-- The two operands for *each* affirmative question at this arrival.
The captured index comes from the activation taking this step. -/
theorem operands (run : RunningFrame secondCaseLowered env m s strand f)
    (ex : Execution secondCaseLowered env (m :: prior))
    (aligned : reading.aligned some secondCaseStateAt m s f prior = some (fn, j, st, a))
    (hb : secondCaseProg[fn]? = some b) (yes : secondCasePr fn j q = true)
    (ho : q.toObligation b j st = some o) :
    o = .entails [] (.rel (.cmp .lt (.name "i") (.lit 64 false 4))) ∧
    ∃ offset base, q = .ltLen offset base ∧
      evalInt secondCaseRelSetting (a.frameOf st) (.name "i") = some (Int.ofNat (valuation m f offset)) ∧
      lenOf secondCaseCells (valuation m f) m.store f.act base = some 4 ∧
      ((offset :: base.steps.flatMap StepR.syms).all fun i => !i.keyed) = true := by
  have h := checked run ex aligned hb yes
  rw [← aligned_node run ex aligned] at ho
  obtain ⟨he, _, _, hm⟩ := translation h ho
  refine ⟨he, ?_⟩
  cases q <;> simp only [boundOperands, Bool.and_eq_true, beq_iff_eq] at hm
    <;> first | contradiction | exact ⟨_, _, rfl, hm.1.1, hm.1.2, hm.2⟩

theorem agrees (env : Env) :
    QueryAgrees reading secondCaseLowered env some secondCaseStateAt secondCaseProg
      secondCasePr secondCaseCells valuation := by
  intro m s strand f run prior ex fn j st a aligned b q o hb yes ho holds v keys
  obtain ⟨rfl, offset, base, rfl, hi, hlen, names⟩ := operands run ex aligned hb yes ho
  obtain ⟨sameOffset, sameLength⟩ := unkeyed (store := m.store) (act := f.readAct) names keys
  have hlen : lenOf secondCaseCells (valuation m f) m.store f.readAct base = some 4 := hlen
  have cmp : Holds secondCaseRelSetting (a.frameOf st)
      (.rel (.cmp .lt (.name "i") (.lit 64 false 4))) := holds (by simp)
  have lt : Int.ofNat (valuation m f offset) < 4 :=
    of_decide_eq_true ((holds_cmp_ints (op := .lt) hi (evalInt_lit (b := 64) (s := false) (z := 4))).mp cmp)
  simp only [Query.holds, sameOffset, sameLength, hlen, decide_eq_true_eq]
  apply Int.ofNat_lt.mp
  exact lt

theorem answers (env : Env) :
    FrameAnswersThroughout secondCaseLowered env secondCaseCells secondCasePr { node := some } valuation :=
  provesHoldsOfCover Lowered Pt String secondCaseStateSetting reading secondCaseLowered env
    secondCaseCells secondCaseProg secondCaseDerives noHeads secondCaseStateAt some valuation secondCasePr
    secondCase_fromState (covered env) (sound env) (agrees env)
    (localValuesSound_noHeads _ _ _ _ _ _ _) (headersAgree_noHeads _ _ _ _ _ _ _ _ _)

/-- In particular, the same program meets the premise for executions
up to their first overlap. -/
theorem answersInOrder (env : Env) :
    ProvesHolds secondCaseLowered env secondCaseCells secondCasePr { node := some } valuation :=
  fun m _ => answers env m

end SecondCaseRuns.LoweredWalk
