module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
import all Whitefoot.ArrayRows
public import Whitefoot.SecondCaseStatements
public import Whitefoot.FactsStep
public import Whitefoot.OpenOrders
public import Whitefoot.WalkSafe
public import Whitefoot.RaceByEvents
public import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# The second whole program's execution (part L14)

The walk checks each machine and accumulates the problems of every ready
frame. A leaf has status 0, only root-strand events and no problems.
Race freedom follows for prefixes because steps append to the trace.
For coverage, follow each execution from the start, keeping the walk's
arrival records equal to the execution's at the same index. The walk
carries the call results along with those records.
-/

@[expose] public section


namespace Kernel
namespace SecondCaseWalk

/-- The states read of a trace which references are valid. -/
def spec (c : SrcCode secondCaseStateSetting) : FactsSpec secondCaseStateSetting :=
  { src := secondCaseSource, sym := c, derives := secondCaseDerives,
    hist := ValidityDigest.ofTrace, referent := referentBinding }

/-- A call result is a value of its own even when the caller discards
it. Read it from the returning row before advancing the caller's witness
over the continuation [CALL-6]. -/
def returnedWitness (code : SourceCodeK) (c : SrcCode secondCaseStateSetting) (k : FactsCarry) (sa : StepArrival SourcePt) :
    Option (ActId × Wit) := do
  let .back := sa.how | none
  let act := sa.frame.act
  let w ← k.wits.lookup act
  let [edge] := c.arrive w.last sa.frame.point | none
  let name ← edge.result
  let f ← sa.stepped
  let st ← k.prev.strand? sa.strand
  let .ok _ _ (.ret [v]) := execRow st.reach (Code.rowAt code f.point f.act) k.prev.store [] | none
  return (act, { w with own := (name, .owned v) :: w.own.filter (·.1 != name) })

/-- Advance the witnesses and records together. The fixture also runs
this step on a symbolic code with a false entry fact. -/
def advanceWith (code : SourceCodeK) (c : SrcCode secondCaseStateSetting) (k : FactsCarry) (next : Machine SourcePt) : FactsCarry :=
  let arrivals := stepArrivals k.prev next
  let results := arrivals.filterMap (returnedWitness code c k)
  let wits := results ++ k.wits.filter (fun w => (results.lookup w.1).isNone)
  factsAdvance { spec c with src := code.source } k wits arrivals next

def advance := advanceWith secondCaseCode

def finish (k : FactsCarry) (m : Machine SourcePt) : Bool :=
  k.problems.isEmpty && decide (m.ended = some [(.owned (exitStatusValue 0))]) &&
    m.trace.toList.all (fun e => e.strand == [])

def start := factsStart (spec secondCaseSym) (Machine.start secondCaseCode)

/-- The one execution takes 86 steps, and the bound includes the terminal
machine. Running out of steps fails the walk. -/
def secondCaseWalkSteps : Nat := 88

private theorem fullWalk :
    walk secondCaseCode ({} : Env).unordered (checked secondCaseCode) (advance secondCaseSym)
      finish secondCaseWalkSteps start (Machine.start secondCaseCode) = true := by
  decide +kernel

/-- Two conflicting accesses must be made by different strands [EXEC-4]. -/
theorem rootOnly {t : Array Event} (h : t.toList.all (fun e => e.strand == []) = true) :
    ¬ Race t := by
  intro hr
  obtain ⟨i, j, hij, hj, hc, _⟩ := races_elim hr
  obtain ⟨a, ha⟩ : ∃ a, t[i]? = some a := ⟨_, Array.getElem?_eq_getElem (Nat.lt_trans hij hj)⟩
  obtain ⟨b, hb⟩ : ∃ b, t[j]? = some b := ⟨_, Array.getElem?_eq_getElem hj⟩
  rw [conflict_eq_conflictE ha hb] at hc
  rw [← Array.getElem?_toList] at ha hb
  have ha' := eq_of_beq (List.all_eq_true.mp h a (List.mem_of_getElem? ha))
  have hb' := eq_of_beq (List.all_eq_true.mp h b (List.mem_of_getElem? hb))
  unfold conflictE at hc
  split at hc <;> simp [ha', hb'] at hc

private theorem noRace {m : Machine SourcePt}
    (hr : Reaches secondCaseCode ({} : Env).unordered (Machine.start secondCaseCode) m) :
    ¬ Race m.trace := by
  obtain ⟨n, hn, hf⟩ := walk_ends fullWalk hr
  obtain ⟨_, hp⟩ := reaches_iff_path.mp hr
  obtain ⟨_, hq⟩ := reaches_iff_path.mp hn
  have leaf := walk_final fullWalk (Confluence.Path.append hp hq) hf
  exact fun race => rootOnly (Bool.and_eq_true_iff.mp leaf).2 (race_of_prefix race (prefix_of_reaches hr hn))

/-! ## Coverage at each execution index -/

open ReadyArrivalsProof

/-- A problem at any prefix would still be present at the leaf. -/
private theorem clean {n : Nat} {k : FactsCarry} {m : Machine SourcePt}
    (hw : walk secondCaseCode ({} : Env).unordered (checked secondCaseCode) (advance secondCaseSym)
      finish n k m = true) : k.problems = [] := by
  induction n generalizing k m with
  | zero => cases hw
  | succ n ih =>
    rw [walk_succ] at hw
    have h := (Bool.and_eq_true_iff.mp hw).2
    cases he : nextMachines secondCaseCode ({} : Env).unordered m with
    | nil =>
      simp only [he, List.isEmpty_nil, ↓reduceIte, finish, Bool.and_eq_true, List.isEmpty_iff] at h
      exact h.1.1
    | cons x xs =>
      simp only [he, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.all_cons, Bool.and_eq_true] at h
      have hx := ih h.1
      simp only [advance, advanceWith, factsAdvance, factsFrom, List.append_eq_nil_iff] at hx
      exact hx.1

/-- The carry after a step, including the start arrivals, has checked
the actual ready frames with its new records. -/
private theorem ready {r : ArrivalState SourcePt} {w : List (ActId × Wit)} {p : List FactsProblem}
    {arr : List (StepArrival SourcePt)} {m : Machine SourcePt}
    (h : (factsFrom (spec secondCaseSym) r w p arr m).problems = []) :
    let k := factsFrom (spec secondCaseSym) r w p arr m
    ∀ sf ∈ readyOf m, readyCheck (spec secondCaseSym) k.records (ValidityDigest.ofTrace m.trace) k.wits m sf.1 sf.2 = [] := by
  simp only [factsFrom, readyProblems, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
    List.map_eq_nil_iff] at h
  exact fun sf hs => (h.2 sf hs).2

/-- Replay the steps of any execution, including one with restricted
input orders. Each permitted step is also a step of the walk, so the
predecessor store, the returning row and the arrival records agree. -/
private theorem atIndex {env : Env} {ms : List (Machine SourcePt)} (ex : Execution secondCaseCode env ms) :
    ∀ (i : Nat) (m : Machine SourcePt), (fromStart ms)[i]? = some m → m.ended = none →
      ∃ (n : Nat) (k : FactsCarry),
        walk secondCaseCode ({} : Env).unordered (checked secondCaseCode) (advance secondCaseSym)
          finish n k m = true ∧ k.prev = m ∧
        (arrivalRecords secondCaseSym.joinOf secondCaseSym.preds secondCaseSym.opens (fromStart ms))[i]? = some k.records ∧
        ∀ sf ∈ readyOf m, readyCheck (spec secondCaseSym) k.records (ValidityDigest.ofTrace m.trace) k.wits m sf.1 sf.2 = []
  | 0, m, hm, _ => by
    have h0 := (execution_steps ex).1
    rw [h0] at hm
    cases hm
    exact ⟨secondCaseWalkSteps, start, fullWalk, rfl, arrivalRecords_zero h0, ready (clean fullWalk)⟩
  | i + 1, next, hn, hend => by
    obtain ⟨m, hm⟩ := prev_some hn
    obtain ⟨src, hsrc⟩ := (execution_steps ex).2 i m next hm hn
    have hlive := running_of_stepAt hsrc
    obtain ⟨n, k, hw, hp, hr, _⟩ := atIndex ex i m hm hlive
    cases n with
    | zero => cases hw
    | succ n =>
      have free := (checked_parts m (walk_reaches hw (Reaches.refl m))).1
      obtain ⟨s, hs⟩ := stepAt_strand_of hsrc hend fun t => produceStep_none (readsEnv_free free t) hlive
      have step := stepBy_empty (readsEnv_free free s) (stepBy_open hs)
      have hw' := walk_step (s := .strand s) hw step
      refine ⟨n, advance secondCaseSym k next, hw', rfl, ?_, ready (clean hw')⟩
      rw [arrivalRecords_succ hm hn hr]
      simp only [advance, advanceWith, factsAdvance, factsFrom, spec, hp]

end SecondCaseWalk

open SecondCaseWalk

theorem secondCaseSafe : SecondCaseSafe := by
  intro env m hr
  obtain ⟨stuck, _, reach, _⟩ := walk_safe fullWalk (fun _ h => h) env
  refine ⟨stuck m hr, ?_⟩
  rcases reach m hr with hm | ⟨x, hx, ht⟩
  · exact noRace hm
  · obtain ⟨_, _, _, _, _, htrace⟩ := terminate_shape ht
    intro race
    rcases htrace with h | h <;> rw [h] at race
    · exact noRace hx (race_of_push race fun _ h => by cases h)
    · exact noRace hx race

theorem secondCaseEnds : SecondCaseEnds := by
  intro env m hr hf hb
  obtain ⟨hr₀, hf₀⟩ := (walk_safe fullWalk (fun _ h => h) env).2.1 m hr hf hb
  obtain ⟨_, hp⟩ := reaches_iff_path.mp hr₀
  have h := walk_final fullWalk hp hf₀
  simp only [finish, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem secondCaseCovered : SecondCaseCovered := by
  intro env ms ex x hx _
  obtain ⟨i, m, s, f, hm, hr, rfl⟩ := mem_readyArrivals_of hx
  have hend : m.ended = none := by
    cases he : m.ended with
    | none => rfl
    | some v => simp [readyOf, he] at hr
  obtain ⟨_, k, _, _, hrec, hready⟩ := atIndex ex i m hm hend
  rw [hrec]
  exact readyCheck_covers (F := spec secondCaseSym) (hready (s, f) hr)

end Kernel
