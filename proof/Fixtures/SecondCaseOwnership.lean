import Whitefoot.SecondCaseOwnership
import Whitefoot.SecondCaseWalk
import Whitefoot.SecondCaseProof.Acceptance
import Whitefoot.OwnProofs.ReturnStep
import Whitefoot.OwnProofs.SharesReached
import Whitefoot.OwnProofs.CountedRuns
import Fixtures.SecondCaseAnswers
import Fixtures.SecondCaseJoint
import Fixtures.SecondCaseRealizes
import Fixtures.CountedRows
import Fixtures.LoweringWalks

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
  obtain ⟨reach, quiet⟩ := (passed env).open_ m run.1 run.2.1
  exact secondCaseOwnership Lowered Pt secondCaseLowered env { node := some } valuation secondCaseAccepted
    holes live refs provesHoldsOfCover (realizes (passed env)) (covered env) (sound env) (agrees env)
    m s st f f.point.1 f.point.2 run.1 (fun _ reach _ => facts (passed env) reach) quiet.record (clean reach) run rfl

/-- `ownership` from the joint invariant alone: the coverage, the answers, the
realization, the absence of a race and what the machines passed show are its
conclusions. -/
theorem ownership_of (walked : Enumerated) (holes : NoHoleObserved)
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
  have here := walked.passed env
  exact secondCase_owns holes live refs ⟨⟨realizes here, answered walked env, run.1,
    (here.open_ m run.1 run.2.1).2.record, raceFree walked run.1, rfl, fun _ reach _ => facts here reach⟩, ⟨s, run⟩, rfl⟩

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

/-- The first machine at which `stop` holds, following the root strand. -/
private def runTo (stop : M → Bool) : Nat → M → M
  | 0, m => m
  | k + 1, m =>
    if stop m then m else
      match stepAt secondCaseLowered {} m (.strand []) with
      | some n => runTo stop k n
      | none => m

private theorem runTo_reaches (stop : M → Bool) : ∀ (k : Nat) (m : M),
    Reaches secondCaseLowered {} m (runTo stop k m)
  | 0, m => .refl m
  | k + 1, m => by
    unfold runTo
    split
    · exact .refl m
    · split
      · rename_i n step
        exact .step m n _ _ step (runTo_reaches stop k n)
      · exact .refl m

private def atCall : M := runTo callsHere 16 start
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

private theorem callReached : Reaches secondCaseLowered {} start atCall := runTo_reaches callsHere 16 start

private theorem parts : (lowered {}).Static ∧ (∀ m, (lowered {}).RealizesAt m) ∧
    ∀ m src n, (lowered {}).Carries m src n := Realized.realization_iff.mp (realizes {})

private theorem arrivedAt {m : M} (reach : Reaches secondCaseLowered {} start m) : (lowered {}).Arrived m :=
  .of_past parts.1 reach rfl (fun u _ => parts.2.1 u) fun u src v _ => parts.2.2 u src v

/-- Of a frame put at a function's entry the edge gives a first node, and no
row. -/
private theorem entries (m : M) : (lowered {}).EntryNodes m :=
  Realized.EntryNodes.of_bodies (R := lowered {}) (by decide +kernel) _

/-- The callee agrees with the state on entry to its body and shares its
target identities, from the caller's row and the edge alone. -/
example : (lowered {}).AgreedRun entered ∧ (lowered {}).AllShare entered ∧
    ∀ s st f rest, RunningFrame secondCaseLowered {} entered s st f → st.frames = f :: rest →
      (lowered {}).FrameAgreesAt entered st.frames f [] [] := by
  have source := reachedAt callReached
  have run := agreedRun_step returnAgrees (lowered {}) _ _ _ source
    ⟨parts.2.2 _ _ _, arrivedAt (callReached.tail (s := .strand []) callStep), entries _,
      statements_live {} _ (callReached.tail (s := .strand []) callStep)⟩
    (allAgree_of_agreeing returnAgrees _ _ source) callStep
  exact ⟨run, run.share, fun _ _ _ _ running stack => (OpenStates.running_agrees run running stack).1⟩

/-! ## The walks of the exits of `fill` and `total`

The two functions leave scopes that hold words and booleans. The lowering
carries for each release the walk of its type under the fixtures' cells, and
what is owed is the walk under the program's own. -/

private def plainRelease : Loc T × T → Bool
  | (.path ⟨.binding _, []⟩, t) => t == "u64" || t == "bool"
  | _ => false

private theorem plainRelease_at {e : Loc T × T} (h : plainRelease e = true) :
    ∃ x t, e = (.path ⟨.binding x, []⟩, t) ∧ (t = "u64" ∨ t = "bool") := by
  unfold plainRelease at h
  split at h
  · rename_i x t
    exact ⟨x, t, rfl, by simpa using h⟩
  · cases h

private theorem walks_same {t : T} (word : t = "u64" ∨ t = "bool") :
    releaseWalk cells t = releaseWalk secondCaseCells t := by
  rcases word with rfl | rfl
  · exact (walk_bare (tc := cells) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (walk_bare (tc := secondCaseCells) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm
  · exact (walk_bare (tc := cells) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (walk_bare (tc := secondCaseCells) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm

private theorem walksOf_at {act : ActId} : ∀ (low : List (Loc T × T)), low.all plainRelease = true →
    ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), (walksOf act low)[k]? = some (q, w) →
      ∃ l t, low[k]? = some (l, t) ∧ w = releaseWalk secondCaseCells t
  | [], _, _, _, _, found => by simp [walksOf] at found
  | e :: rest, plain, k, q, w, found => by
    have both : (plainRelease e && rest.all plainRelease) = true := plain
    have both := Bool.and_eq_true_iff.mp both
    obtain ⟨x, t, rfl, word⟩ := plainRelease_at both.1
    have shape : walksOf act ((.path ⟨.binding x, []⟩, t) :: rest) =
        (⟨.binding act x, []⟩, releaseWalk cells t) :: walksOf act rest := rfl
    rw [shape] at found
    cases k with
    | zero =>
      rw [List.getElem?_cons_zero] at found
      exact ⟨_, t, List.getElem?_cons_zero, (Prod.mk.inj (Option.some.inj found)).2.symm.trans (walks_same word)⟩
    | succ k =>
      rw [List.getElem?_cons_succ] at found
      obtain ⟨l, t', got, walk⟩ := walksOf_at rest both.2 k q w found
      exact ⟨l, t', List.getElem?_cons_succ.trans got, walk⟩

/-- The nodes of `fill` and `total` that leave scopes. -/
private def exitNodes : List Pt := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (2, 7)]

private def exitNode (p : Pt) : Bool := decide (p ∈ exitNodes)

private def releasesAgree (low high : List (Loc T × T)) : Bool := decide (low = high) && low.all plainRelease

/-- The lowering's releases of a node are chapter 7's, of words and booleans. -/
private def exitAgrees (fn j : Nat) : Bool :=
  match secondCaseProg[fn]? with
  | none => false
  | some b =>
    match b.nodes[j]?, ((secondCaseLowered.insOf fn b)[j]?).bind id, (lowered {}).stateAt fn j with
    | some node, some st0, some a =>
      releasesAgree (secondCaseLowered.releasesOf fn j b node st0)
        (nodeReleases (ctxAt secondCaseCells (secondCasePr fn) b j) a node.evs).1
    | _, _, _ => false

private theorem exitsAgree : (exitNodes.all fun p => exitAgrees p.1 p.2) = true := by decide +kernel

private theorem patches : ∀ x ∈ secondCaseLowered.patch, ∃ f, x.2 = patchRow f id := by
  intro x mem
  change x ∈ secondCasePatches wrapAdd at mem
  simp only [secondCasePatches, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- Each release a row of `fill` or `total` carries has the derived walk of
its type, as a function. -/
private theorem exitWalks {m : M} (st : Strand Pt) (f : F) (store : Store) (evs : List RowEvent) (ctl : Control Pt)
    (rel : List (Place × (Owned → List ObjId))) (listed : exitNode f.point = true)
    (ok : (lowered {}).result m st f = .ok store evs ctl) (exits : ctl.exitReleases = some rel)
    (fn j : Nat) (b : Body String) (node : Node String) (a : AState String)
    (point : (lowered {}).nodeOf f.point = some (fn, j)) (body : (lowered {}).prog[fn]? = some b)
    (at_ : b.nodes[j]? = some node) (state : (lowered {}).stateAt fn j = some a) (k : Nat) (q : Place)
    (w : Owned → List ObjId) (found : rel[k]? = some (q, w)) :
    ∃ l t, (nodeReleases (ctxAt (lowered {}).tc ((lowered {}).pr fn) b j) a node.evs).1[k]? = some (l, t) ∧
      w = releaseWalk (lowered {}).tc t := by
  have ran : execRow st.reach (Code.rowAt secondCaseLowered f.point f.act) m.store [] = .ok store evs ctl := ok
  obtain ⟨b', node', st0, hb, hn, hs, carried⟩ :=
    own_execRow_finishes st.reach (exits_rowAt secondCaseLowered patches f.point f.act) ran rel exits
  have here : f.point = (fn, j) := Option.some.inj point
  rw [here] at listed hb hn hs carried
  dsimp only at hb hn hs carried
  have body : secondCaseProg[fn]? = some b := body
  obtain rfl : b = b' := Option.some.inj (body.symm.trans hb)
  obtain rfl : node = node' := Option.some.inj (at_.symm.trans hn)
  have agree : exitAgrees fn j = true := List.all_eq_true.mp exitsAgree (fn, j) (of_decide_eq_true listed)
  unfold exitAgrees at agree
  rw [body] at agree
  dsimp only at agree
  rw [at_, hs, state] at agree
  dsimp only at agree
  unfold releasesAgree at agree
  have both := Bool.and_eq_true_iff.mp agree
  rw [carried] at found
  obtain ⟨l, t, got, walk⟩ := walksOf_at _ both.2 k q w found
  rw [of_decide_eq_true both.1] at got
  exact ⟨l, t, got, walk⟩

/-! ## The handles counted through both calls

The arrival is carried by its step over each edge from the start: into `fill`,
through its loop, out of its scopes and back to `main`, and the same through
`total`, which hands a result back. The rows from the machine after `total` on,
the exits of `main` among them, are not tested, since no arrival up to there
reads them. -/

private def standsAt (p : Pt) (m : M) : Bool := ((m.strand? []).bind (·.frames.head?)).any (·.point == p)

private def afterFill : M := runTo (standsAt (0, 2)) 128 entered
private def inTotal : M := runTo (standsAt (2, 0)) 128 afterFill
private def afterTotal : M := runTo (standsAt (0, 3)) 128 inTotal

private def lastTaken : Nat := lit% afterTotal.taken

private def within (m : M) : Bool := Nat.ble m.taken lastTaken && m.ended.isNone

/-- The points of the root strand's frames, where it goes on by a row. -/
private def stack (m : M) : Option (List Pt) :=
  (m.strand? []).bind fun s =>
    match s.pending, s.mode with
    | [], .run => some (s.frames.map (·.point))
    | _, _ => none

private theorem stops :
    (within entered = true ∧ stack entered = some [(1, 0), (0, 2)]) ∧
    (within afterFill = true ∧ stack afterFill = some [(0, 2)]) ∧
    (within inTotal = true ∧ stack inTotal = some [(2, 0), (0, 3)]) ∧
    within afterTotal = true ∧ stack afterTotal = some [(0, 3)] := by
  decide +kernel

private def lookUp := nodeAtIns secondCaseCells secondCaseProg secondCasePr ins

private theorem lookUp_eq : lookUp = nodeAt? secondCaseCells secondCaseProg secondCasePr :=
  funext fun fn => funext (nodeAtIns_eq ins_eq fn)

private def countedBefore (m : M) : Bool :=
  Nat.ble lastTaken m.taken || runningAll m fun st f => rowCounted (lowered {}) m st f exitNode lookUp

private theorem rowsWalked :
    walk secondCaseLowered inputs countedBefore (fun _ _ => ()) (fun _ _ => true) 128 () start = true := by
  decide +kernel

private theorem evidenceAt {u : M} (reach : Reaches secondCaseLowered {} start u) (less : u.taken < lastTaken) :
    CountSteps.SourceEvidence (lowered {}) u ∧ RowsKeepHandleTypesAt (lowered {}) u := by
  have source := reachedAt reach
  refine evidence_of_exits (walks := exitNode) (look := lookUp) lookUp_eq source
    (allAgree_of_agreeing returnAgrees _ _ source) exitWalks fun s st f run => ?_
  have tested := walk_reaches rowsWalked (live_empty reach run.2.1)
  exact runningAll_at ((Bool.or_eq_true_iff.mp tested).resolve_left fun late =>
    Nat.not_le_of_lt less (Nat.le_of_ble_eq_true late)) run

private theorem evidenceBefore {m : M} (early : m.taken ≤ lastTaken) :
    (lowered {}).Before
      (fun u => CountSteps.SourceEvidence (lowered {}) u ∧ RowsKeepHandleTypesAt (lowered {}) u) m :=
  fun _ v src reach step rest => evidenceAt reach
    (Nat.lt_of_lt_of_le (CountedRuns.before_taken (R := lowered {}) ⟨reach, v, src, step, rest⟩) early)

private theorem pastOf {m : M} (early : m.taken ≤ lastTaken) : CountSteps.EvidenceBefore (lowered {}) m :=
  fun u v src reach step rest => (evidenceBefore early u v src reach step rest).1

/-- `Arrival.step` over every edge up to there, a return and the exits
included. -/
private theorem arrivals : ∀ (n : Nat) (m : M), Reaches secondCaseLowered {} start m → m.taken < n →
    m.taken ≤ lastTaken → (lowered {}).Arrival m
  | 0, _, _, less, _ => absurd less (Nat.not_lt_zero _)
  | n + 1, m, reach, less, early => by
    rcases reach.last with eq | ⟨w, src, first, step⟩
    · rw [eq]
      exact Realized.Arrival.initial parts.1.toEntryChecks parts.1.cells
    · have lt : w.taken < m.taken := StrandSteps.taken_lt first step
      have before := arrivals n w first (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ less))
        (Nat.le_trans (Nat.le_of_lt lt) early)
      exact before.step (pastOf early) (arrivedAt reach) (parts.2.2 w src m) (entries m) step

/-- What an arrival says of the frames and the handles. -/
private abbrev Known (m : M) : Prop :=
  (∀ s st f rest, RunningFrame secondCaseLowered {} m s st f → st.frames = f :: rest →
      (lowered {}).FrameAgreesAt m st.frames f [] []) ∧
    HandlesCountedIn m ∧ (lowered {}).Before HandlesCountedIn m ∧
    ∀ H, HandleTypes.Trail (lowered {}) m H → StrandCount.Count (lowered {}) (fun _ => 0) m (some H)

private theorem known {m : M} (reach : Reaches secondCaseLowered {} start m) (ok : within m = true) : Known m := by
  obtain ⟨early, live⟩ := Bool.and_eq_true_iff.mp ok
  have early := Nat.le_of_ble_eq_true early
  have arrival := arrivals (m.taken + 1) m reach (Nat.lt_succ_self _) early
  exact ⟨fun _ _ _ _ running stack => (OpenStates.running_agrees arrival.agreed running stack).1, arrival.counted,
    (pastOf early).counts, fun _ trail =>
      CountSteps.trailed (show literalsWithoutHandles secondCaseProg = true by decide +kernel) trail (arrivedAt reach)
        (pastOf early) (fun u v src first step rest => (evidenceBefore early u v src first step rest).2)
        (Option.isNone_iff_eq_none.mp live)⟩

/-- Where `fill` is entered, where it has returned and `main` goes on, where
`total` is entered, and where it has returned its sum. -/
example : Known entered ∧ Known afterFill ∧ Known inTotal ∧ Known afterTotal := by
  have first : Reaches secondCaseLowered {} start entered := callReached.tail (s := .strand []) callStep
  have second := first.trans (runTo_reaches (standsAt (0, 2)) 128 entered)
  have third := second.trans (runTo_reaches (standsAt (2, 0)) 128 afterFill)
  exact ⟨known first stops.1.1, known second stops.2.1.1, known third stops.2.2.1.1,
    known (third.trans (runTo_reaches (standsAt (0, 3)) 128 inTotal)) stops.2.2.2.1⟩

end SecondCaseRuns.LoweredWalk
