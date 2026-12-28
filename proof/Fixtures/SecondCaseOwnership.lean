import Whitefoot.SecondCaseOwnership
import Whitefoot.SecondCaseProof.Acceptance
import Whitefoot.OwnProofs.ReturnStep
import Whitefoot.OwnProofs.SharesReached
import Whitefoot.OwnProofs.CountedRuns
import Fixtures.SecondCaseAnswers
import Fixtures.SecondCaseRealizes
import Fixtures.CountedRows

/-!
# Ownership of the second whole program's lowered code

The acceptance proof leaves only the three named chapter 7 results as premises.
The execution, answers and realization here belong to the transcription
with its operation patches. They say nothing about realization of the
construct rows.
-/

namespace SecondCaseRuns.LoweredWalk
open Kernel OwnFixture

theorem final_state {m : M} (reach : Reaches secondCaseLowered inputs start m)
    (final : Final secondCaseLowered inputs m) :
    m.ended = some (.owned (exitStatusValue 0)) ∧ m.endedByHost = false ∧ ¬ Race m.trace := by
  obtain ⟨w, hw⟩ := reaches_iff_path.mp reach
  have h := walk_final walked hw final
  simp only [leaf, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2, SecondCaseWalk.rootOnly h.1.1.2⟩

theorem ends : ∃ m, Reaches secondCaseLowered inputs start m ∧ Final secondCaseLowered inputs m ∧
    m.ended = some (.owned (exitStatusValue 0)) ∧ m.endedByHost = false := by
  obtain ⟨m, reach, final⟩ := walk_ends walked (.refl _)
  have h := final_state reach final
  exact ⟨m, reach, final, h.1, h.2.1⟩

private theorem clean {m : M} (reach : Reaches secondCaseLowered inputs start m) : ¬ Race m.trace := by
  intro race
  obtain ⟨last, steps, final⟩ := walk_ends walked reach
  obtain ⟨_, hx⟩ := reaches_iff_path.mp reach
  obtain ⟨_, hy⟩ := reaches_iff_path.mp steps
  have h := (final_state (reaches_iff_path.mpr ⟨_, Confluence.Path.append hx hy⟩) final).2.2
  exact h (race_of_prefix race (prefix_of_reaches reach steps))

/-- Every indexed selection has contents, each live binding has a value,
and every valid reference names existing places. -/
theorem ownership (holes : NoHoleObserved)
    (live : ConsumedNotReused) (refs : ValidReferenceExists) (env : Env)
    (m : M) (s : StrandId) (st : Strand Pt) (f : F)
    (run : RunningFrame secondCaseLowered env m s st f) :
    (∀ (b : Body String) (nd : Node String), secondCaseProg[f.point.1]? = some b →
      b.nodes[f.point.2]? = some nd → ∀ e ∈ nd.evs.head?.toList, ∀ p ∈ e.places,
      ∀ (base : RPlace String) (t : String) (i : Sym), p = base.extend [.index t i] →
      ∀ sel, resolvePlace secondCaseCells b (valuation m f) m.store f.act p = some sel →
        ∀ q ∈ sel.places, m.store.holds q = true) ∧
    (∀ (a : AState String) (x : String),
      (secondCaseRealized secondCaseLowered env { node := some } valuation).stateAt f.point.1 f.point.2 = some a →
      x ∈ a.live → m.store.holds (Place.binding f.act x) = true) ∧
    (∀ (an : Analysis String) (r : String),
      (secondCaseRealized secondCaseLowered env { node := some } valuation).analysis f.point.1 = some an →
      staticValid an f.point.2 r = true →
      ∀ q ∈ heldTargets m.store (.binding f.act r), m.store.placeExists q = true) := by
  have reach := live_empty run.1 run.2.1
  have record := walk_reaches walked reach
  simp only [node, Bool.and_eq_true] at record
  exact secondCaseOwnership Lowered Pt secondCaseLowered env { node := some } valuation secondCaseAccepted
    holes live refs provesHoldsOfCover (realizes env) (covered env) (sound env) (agrees env)
    m s st f f.point.1 f.point.2 run.1 (fun _ passed _ => facts passed) record.1.1.1.2 (clean reach) run rfl

/-! ## The call of `fill`, entered before anything is known of its row -/

private abbrev lowered (env : Env) := secondCaseRealized secondCaseLowered env { node := some } valuation

private def callsHere (m : M) : Bool :=
  match m.strand? [] with
  | none => false
  | some s =>
    match s.pending, s.mode, s.frames with
    | [], .run, f :: _ =>
      match rowResult m s f with
      | .ok _ _ (.call ..) => m.ended.isNone
      | _ => false
    | _, _, _ => false

private def untilCall : Nat → M → M
  | 0, m => m
  | k + 1, m =>
    if callsHere m then m else
      match stepAt secondCaseLowered {} m (.strand []) with
      | some n => untilCall k n
      | none => m

private theorem untilCall_reaches : ∀ (k : Nat) (m : M), Reaches secondCaseLowered {} m (untilCall k m)
  | 0, m => .refl m
  | k + 1, m => by
    unfold untilCall
    split
    · exact .refl m
    · split
      · rename_i n step
        exact .step m n _ _ step (untilCall_reaches k n)
      · exact .refl m

private def atCall : M := untilCall 16 start
private def entered : M := (stepAt secondCaseLowered {} atCall (.strand [])).getD atCall

private theorem calls : callsHere atCall = true ∧
    ((entered.strand? []).map fun s => (s.frames.length, s.frames.head?.map (·.point))) = some (2, some (1, 0)) := by
  decide +kernel

private theorem callStep : stepAt secondCaseLowered {} atCall (.strand []) = some entered := by
  have some_ : (stepAt secondCaseLowered {} atCall (.strand [])).isSome = true := by decide +kernel
  unfold entered
  cases h : stepAt secondCaseLowered {} atCall (.strand []) with
  | none => rw [h] at some_; cases some_
  | some _ => rfl

private theorem reachedAt {m : M} (reach : Reaches secondCaseLowered {} start m) : (lowered {}).Reached m :=
  Realized.ReachedWith.of_all ((realizes {}).mono (fun _ _ => trivial) (fun _ _ _ _ => trivial)) reach rfl
    fun u first _ => ⟨facts first, answers {} u⟩

private theorem callReached : Reaches secondCaseLowered {} start atCall := untilCall_reaches 16 start

/-- The callee agrees with the state on entry to its body and shares its
target identities, from the caller's row and the edge alone: of the callee the
edge gives a first node, and no row. -/
private theorem enteredEdge : (lowered {}).Carries atCall (.strand []) entered ∧ (lowered {}).Arrived entered ∧
    (lowered {}).EntryNodes entered := by
  have after : Reaches secondCaseLowered {} start entered := callReached.tail (s := .strand []) callStep
  have parts := Realized.realization_iff (R := lowered {}) |>.mp (realizes {})
  exact ⟨parts.2.2 _ _ _, .of_past parts.1 after rfl (fun u _ => parts.2.1 u) fun u src v _ => parts.2.2 u src v,
    Realized.EntryNodes.of_bodies (R := lowered {}) (by decide +kernel) _⟩

example : (lowered {}).AgreedRun entered ∧ (lowered {}).AllShare entered ∧
    ∀ s st f rest, RunningFrame secondCaseLowered {} entered s st f → st.frames = f :: rest →
      (lowered {}).FrameAgreesAt entered st.frames f [] [] := by
  have source := reachedAt callReached
  have run := agreedRun_step returnAgrees (lowered {}) _ _ _ source
    ⟨enteredEdge.1, enteredEdge.2.1, enteredEdge.2.2, statements_live {} _ (callReached.tail (s := .strand []) callStep)⟩
    (allAgree_of_agreeing returnAgrees _ _ source) callStep
  exact ⟨run, run.share, fun _ _ _ _ running stack => (OpenStates.running_agrees run running stack).1⟩

/-! ## The handles counted across that call

Only the rows of the caller up to its call are tested. The callee's first row is
none of them: each step adds two to what is taken, and the call is the second. -/

private def callerCounted (m : M) : Bool :=
  Nat.ble 4 m.taken || runningAll m (rowCounted (lowered {}) m)

private theorem callerWalked :
    walk secondCaseLowered inputs callerCounted (fun _ _ => ()) (fun _ _ => true) 128 () start = true := by
  decide +kernel

private theorem beforeCall {u : M} (before : StrictlyBefore secondCaseLowered {} entered u) :
    CountSteps.SourceEvidence (lowered {}) u ∧ RowsKeepHandleTypesAt (lowered {}) u := by
  have less : u.taken < 4 :=
    Nat.lt_of_lt_of_le (CountedRuns.before_taken (R := lowered {}) before) (by decide +kernel)
  have source := reachedAt before.1
  refine evidence_of_rows source (allAgree_of_agreeing returnAgrees _ _ source) fun s st f run => ?_
  have tested := walk_reaches callerWalked (live_empty before.1 run.2.1)
  exact runningAll_at ((Bool.or_eq_true_iff.mp tested).resolve_left fun late =>
    Nat.not_le_of_lt less (Nat.le_of_ble_eq_true late)) run

private theorem callPast : CountSteps.EvidenceBefore (lowered {}) entered :=
  fun _ v src reach step rest => (beforeCall ⟨reach, v, src, step, rest⟩).1

/-- Both frames agree, and the caller's and the callee's handles are counted,
where the callee has only been entered. -/
private theorem enteredCounted : (lowered {}).Arrival entered :=
  have source := reachedAt callReached
  have run := allAgree_of_agreeing returnAgrees _ _ source
  have here : (lowered {}).Arrival atCall :=
    ⟨OtherStep.Inv.path callReached (OtherStep.Inv.start _), statements_live {} _ callReached, run,
      CountSteps.balanced run (Realized.ReachedOver.arrived source) (callPast.source (src := .strand []) callStep)⟩
  here.step callPast enteredEdge.2.1 enteredEdge.1 enteredEdge.2.2 callStep

example : HandlesCountedIn entered ∧ (lowered {}).Before HandlesCountedIn entered ∧
    ∀ H, HandleTypes.Trail (lowered {}) entered H → StrandCount.Count (lowered {}) (fun _ => 0) entered (some H) :=
  ⟨enteredCounted.counted, callPast.counts, fun _ trail =>
    CountSteps.trailed (show literalsWithoutHandles secondCaseProg = true by decide +kernel) trail enteredEdge.2.1 callPast
      (fun _ v src reach step rest => (beforeCall ⟨reach, v, src, step, rest⟩).2)
      (Option.isNone_iff_eq_none.mp (by decide +kernel))⟩

end SecondCaseRuns.LoweredWalk
