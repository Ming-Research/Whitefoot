import Whitefoot.OwnProofs.WholeRuns
import Whitefoot.SecondCaseOwnership
import Whitefoot.SecondCaseProof.Acceptance
import Whitefoot.OwnProofs.ReturnStep
import Whitefoot.OwnProofs.SharesReached
import Whitefoot.OwnProofs.CountedRuns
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
    m.ended = some [(.owned (exitStatusValue 0))] ∧ m.endedByHost = false ∧ ¬ Race m.trace := by
  obtain ⟨w, hw⟩ := reaches_iff_path.mp reach
  have h := walk_final enumerated hw final
  simp only [lastMoment, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.2.1, h.2.2, raceFree enumerated reach⟩

theorem ends : ∃ m, Reaches secondCaseLowered inputs start m ∧ Final secondCaseLowered inputs m ∧
    m.ended = some [(.owned (exitStatusValue 0))] ∧ m.endedByHost = false :=
  endsNormally enumerated

theorem realization (env : Env) :
    RealizesProgram secondCaseLowered env secondCaseCells secondCasePr secondCaseProg { node := some } valuation :=
  realizationOfRows (enumerated.passed env).toQuietRun (runningRows enumerated env)

private theorem machineFacts {env : Env} {m : M} (reach : Reaches secondCaseLowered env start m) :
    MachineFacts secondCaseLowered env secondCaseCells secondCasePr secondCaseProg { node := some } m :=
  facts (enumerated.passed env).toQuietRun (runningRows enumerated env) reach

private abbrev lowered (env : Env) := secondCaseRealized secondCaseLowered env { node := some } valuation

/-- No group is launched, and each frame is read in its own activation. -/
private theorem noMembers (env : Env) : (lowered env).MemberFree :=
  Realized.memberFree_of_walk (R := lowered env)
    (node := nodeB) (carry := nextMoment) (leaf := lastMoment) (n := 128) (a := firstMoment)
    enumerated (fun _ h => (quiet_of (Bool.and_eq_true_iff.mp h).1).free) fun _ _ _ _ _ _ => rfl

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
  have quiet := ((enumerated.passed env).open_ m run.1 run.2.1).2
  exact secondCase_owns holes live refs
    ⟨RunPremises.of_realizes (realization env) (fun u _ => answered enumerated env u) run.1
      ((noMembers env).noneTaken run.1) quiet.record
      (raceFree enumerated run.1) rfl (fun _ reach _ => machineFacts reach), ⟨s, run⟩, rfl⟩

/-! ## The call of `fill`, entered before anything is known of its row -/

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

private theorem reachedAt {m : M} (reach : Reaches secondCaseLowered {} start m) : (lowered {}).run.Reached m :=
  SeqRun.ReachedWith.of_all
    (Realized.run_realizesOn (noMembers {}) ((realization {}).mono (fun _ _ => trivial) (fun _ _ _ _ => trivial)))
    (Realized.run_at.mpr reach) rfl fun u first _ =>
      ⟨Realized.run_machineFacts (noMembers {}) (Realized.run_at.mp first) (machineFacts (Realized.run_at.mp first)),
        Realized.run_provesHoldsAt (noMembers {}) (answered enumerated {} u)⟩

private theorem callReached : Reaches secondCaseLowered {} start atCall := runTo_reaches callsHere 16 start

private theorem realizationParts : (lowered {}).run.Static ∧ (∀ m, (lowered {}).run.RealizesAt m) ∧
    ∀ m src n, (lowered {}).run.Carries m src n :=
  (SeqRun.realization_iff (R := (lowered {}).run) (Realized.run_at.mpr (.refl _))).mp (Realized.run_realizes (noMembers {}) (realization {}))

private theorem arrivedAt {m : M} (reach : Reaches secondCaseLowered {} start m) : (lowered {}).run.Arrived m :=
  .of_past realizationParts.1 (Realized.run_at.mpr reach) rfl (fun u _ => realizationParts.2.1 u) fun u src v _ => realizationParts.2.2 u src v

/-- Of a frame put at a function's entry the edge gives a first node, and no
row. -/
private theorem entries (m : M) : (lowered {}).run.EntryNodes m :=
  SeqRun.EntryNodes.of_bodies (R := (lowered {}).run) (by decide +kernel) _

/-- The callee agrees with the state on entry to its body and shares its
target identities, from the caller's row and the edge alone. -/
example : (lowered {}).run.AgreedRun entered ∧ (lowered {}).run.AllShare entered ∧
    ∀ s st f rest, RunningFrame secondCaseLowered {} entered s st f → st.frames = f :: rest →
      (lowered {}).run.FrameAgreesAt entered st.frames f [] [] := by
  have source := reachedAt callReached
  have run := agreedRun_step returnAgrees (lowered {}).run _ _ _ source
    ⟨realizationParts.2.2 _ _ _, arrivedAt (callReached.tail (s := .strand []) callStep), entries _,
      statements_live (enumerated.passed {}).toQuietRun _ (callReached.tail (s := .strand []) callStep)⟩
    (allAgree_of_agreeing returnAgrees _ _ source) callStep
  exact ⟨run, run.share, fun _ _ _ _ running stack =>
    (OpenStates.running_agrees run (Realized.run_running.mpr running) stack).1⟩

/-! ## The walks of the exits of `fill` and `total`

The two functions leave scopes that hold words and booleans. The lowering
carries for each release the walk of its type under the fixtures' cells, and
what is owed is the walk under the program's own. -/

private def plainRelease : Loc String × String → Bool
  | (.path ⟨.binding _, []⟩, t) => t == "u64" || t == "bool"
  | _ => false

private theorem plainRelease_at {e : Loc String × String} (h : plainRelease e = true) :
    ∃ x t, e = (.path ⟨.binding x, []⟩, t) ∧ (t = "u64" ∨ t = "bool") := by
  unfold plainRelease at h
  split at h
  · rename_i x t
    exact ⟨x, t, rfl, by simpa using h⟩
  · cases h

private theorem walks_same {t : String} (word : t = "u64" ∨ t = "bool") :
    releaseWalk cells t = releaseWalk secondCaseCells t := by
  rcases word with rfl | rfl
  · exact (walk_bare (tc := cells) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (walk_bare (tc := secondCaseCells) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm
  · exact (walk_bare (tc := cells) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (walk_bare (tc := secondCaseCells) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm

private theorem walksOf_at {act : ActId} : ∀ (low : List (Loc String × String)), low.all plainRelease = true →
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

private def releasesAgree (low high : List (Loc String × String)) : Bool := decide (low = high) && low.all plainRelease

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

private def frameAt (p : Pt) (m : M) : Bool := ((m.strand? []).bind (·.frames.head?)).any (·.point == p)

private def afterFill : M := runTo (frameAt (0, 2)) 128 entered
private def inTotal : M := runTo (frameAt (2, 0)) 128 afterFill
private def afterTotal : M := runTo (frameAt (0, 3)) 128 inTotal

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
    CountSteps.SourceEvidence (lowered {}).run u ∧ (lowered {}).run.RowsKeepHandleTypesAt u := by
  have source := reachedAt reach
  refine evidence_of_exits (walks := exitNode) (look := lookUp) lookUp_eq source
    (allAgree_of_agreeing returnAgrees _ _ source) (prefixOrigins_of_no_handles fun _ => rfl) exitWalks fun s st f run => ?_
  have tested := walk_reaches rowsWalked (((enumerated.passed {}).open_ u reach run.2.1).1)
  exact runningAll_at ((Bool.or_eq_true_iff.mp tested).resolve_left fun late =>
    Nat.not_le_of_lt less (Nat.le_of_ble_eq_true late)) run

private theorem evidenceBefore {m : M} (early : m.taken ≤ lastTaken) :
    (lowered {}).run.Before
      (fun u => CountSteps.SourceEvidence (lowered {}).run u ∧ (lowered {}).run.RowsKeepHandleTypesAt u) m :=
  fun _ v src reach step rest => evidenceAt (Realized.run_at.mp reach)
    (Nat.lt_of_lt_of_le (CountedRuns.before_taken (R := (lowered {}).run) ⟨reach, v, src, step, rest⟩) early)

private theorem pastOf {m : M} (early : m.taken ≤ lastTaken) : CountSteps.EvidenceBefore (lowered {}).run m :=
  fun u v src reach step rest => (evidenceBefore early u v src reach step rest).1

/-- `Arrival.step` over every edge up to there, a return and the exits
included. -/
private theorem arrivals : ∀ (n : Nat) (m : M), Reaches secondCaseLowered {} start m → m.taken < n →
    m.taken ≤ lastTaken → (lowered {}).run.Arrival m
  | 0, _, _, less, _ => absurd less (Nat.not_lt_zero _)
  | n + 1, m, reach, less, early => by
    rcases reach.last with eq | ⟨w, src, first, step⟩
    · rw [eq]
      exact SeqRun.Arrival.initial (R := (lowered {}).run) realizationParts.1.toEntryChecks realizationParts.1.cells
        (Realized.run_at.mpr (.refl _))
    · have lt : w.taken < m.taken := StrandSteps.taken_lt first step
      have before := arrivals n w first (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ less))
        (Nat.le_trans (Nat.le_of_lt lt) early)
      exact before.step (pastOf early) (arrivedAt reach) (realizationParts.2.2 w src m) (entries m) step

/-- What an arrival says of the frames and the handles. -/
private abbrev Known (m : M) : Prop :=
  (∀ s st f rest, RunningFrame secondCaseLowered {} m s st f → st.frames = f :: rest →
      (lowered {}).run.FrameAgreesAt m st.frames f [] []) ∧
    HandlesCountedIn m ∧ (lowered {}).run.Before HandlesCountedIn m ∧
    ∀ H, HandleTypes.Trail (lowered {}).run m H → StrandCount.Count (lowered {}).run (fun _ => 0) m (some H)

private theorem known {m : M} (reach : Reaches secondCaseLowered {} start m) (ok : within m = true) : Known m := by
  obtain ⟨early, live⟩ := Bool.and_eq_true_iff.mp ok
  have early := Nat.le_of_ble_eq_true early
  have arrival := arrivals (m.taken + 1) m reach (Nat.lt_succ_self _) early
  exact ⟨fun _ _ _ _ running stack => (OpenStates.running_agrees arrival.agreed (Realized.run_running.mpr running) stack).1, arrival.counted,
    (pastOf early).counts, fun _ trail =>
      CountSteps.trailed (show literalsWithoutHandles secondCaseProg = true by decide +kernel) trail (arrivedAt reach)
        (pastOf early) (fun u v src first step rest => (evidenceBefore early u v src first step rest).2)
        (Option.isNone_iff_eq_none.mp live)⟩

/-- Where `fill` is entered, where it has returned and `main` goes on, where
`total` is entered, and where it has returned its sum. -/
example : Known entered ∧ Known afterFill ∧ Known inTotal ∧ Known afterTotal := by
  have first : Reaches secondCaseLowered {} start entered := callReached.tail (s := .strand []) callStep
  have second := first.trans (runTo_reaches (frameAt (0, 2)) 128 entered)
  have third := second.trans (runTo_reaches (frameAt (2, 0)) 128 afterFill)
  exact ⟨known first stops.1.1, known second stops.2.1.1, known third stops.2.2.1.1,
    known (third.trans (runTo_reaches (frameAt (0, 3)) 128 inTotal)) stops.2.2.2.1⟩

end SecondCaseRuns.LoweredWalk
