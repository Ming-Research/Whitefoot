import Whitefoot.SecondCaseOwnership
import Whitefoot.SecondCaseProof.Acceptance
import Whitefoot.OwnProofs.ReturnStep
import Whitefoot.OwnProofs.SharesReached
import Whitefoot.OwnProofs.WholeRuns
import Fixtures.SecondCaseAnswers
import Fixtures.SecondCaseRealizes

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
    m s st f f.point.1 f.point.2 run.1 (noneTaken run.1 run.2.1) (fun _ passed _ => facts passed) record.1.1.1.2 (clean reach) run rfl

/-! ## The call of `fill`, entered before anything is known of its row -/

private abbrev lowered (env : Env) := secondCaseRealized secondCaseLowered env { node := some } valuation

/-- No group is launched, and each frame is read in its own activation. -/
private theorem noMembers (env : Env) : (lowered env).MemberFree :=
  Realized.memberFree_of_walk (R := lowered env) walked free fun _ _ _ _ _ _ => rfl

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

/-- The callee agrees with the state on entry to its body and shares its
target identities, from the caller's row and the edge alone: of the callee the
edge gives a first node, and no row. -/
example : (lowered {}).run.AgreedRun entered ∧ (lowered {}).run.AllShare entered ∧
    ∀ s st f rest, RunningFrame secondCaseLowered {} entered s st f → st.frames = f :: rest →
      (lowered {}).run.FrameAgreesAt entered st.frames f [] [] := by
  have reach : Reaches secondCaseLowered {} start atCall := untilCall_reaches 16 start
  have after : Reaches secondCaseLowered {} start entered := reach.tail (s := .strand []) callStep
  have parts := SeqRun.realization_iff (R := (lowered {}).run) |>.mp
    (Realized.run_realizes (noMembers {}) (realizes {}))
  have source : (lowered {}).run.Reached atCall := SeqRun.ReachedWith.of_all
    (Realized.run_realizesOn (noMembers {}) ((realizes {}).mono (fun _ _ => trivial) (fun _ _ _ _ => trivial)))
    (Realized.run_at.mpr reach) rfl fun u first _ =>
      ⟨Realized.run_machineFacts (noMembers {}) (Realized.run_at.mp first) (facts (Realized.run_at.mp first)),
        Realized.run_provesHoldsAt (noMembers {}) (answers {} u)⟩
  have arrived : (lowered {}).run.Arrived entered :=
    .of_past parts.1 (Realized.run_at.mpr after) rfl (fun u _ => parts.2.1 u) fun u src v _ => parts.2.2 u src v
  have run := agreedRun_step returnAgrees (lowered {}).run _ _ _ source
    ⟨parts.2.2 _ _ _, arrived, SeqRun.EntryNodes.of_bodies (R := (lowered {}).run) (by decide +kernel) _,
      statements_live {} _ after⟩
    (allAgree_of_agreeing returnAgrees _ _ source) callStep
  exact ⟨run, run.share, fun _ _ _ _ running stack =>
    (OpenStates.running_agrees run (Realized.run_running.mpr running) stack).1⟩

end SecondCaseRuns.LoweredWalk
