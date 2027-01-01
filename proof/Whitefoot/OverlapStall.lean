module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.FirstCaseSchedules
public import Whitefoot.OverlapCase
public import Whitefoot.FirstCaseProof.Fixed
public import Whitefoot.WalkTests

/-!
# A member of the first overlap case never returns

Replace the first call with a loop writing the same binding. The second
call can still return if the site is taken. Under either choice at the
site the starter cannot run the statement after it [WAIT-2], every prefix
the host has not terminated has empty external history, and the execution
always has a next step.

The host may terminate the execution at any step [HOST-2]: the variant
takes no host effect, so a termination after none is always due. A
terminated prefix ends with the host's status and its one termination
event; the statement of the external history speaks of it as of every
prefix, and the statement that the execution runs on says nothing of it.

The two finite sets checked below cover arbitrary prefixes by
`closes_reaches`. They keep host events and forget other events, so the
comparison makes no assertion about races on the variant's traces. They
compare machines but for the release walks in them and put the code's walk
back (`MachineKey.lean`), since the loop's assignment owes the release of the
value it displaced at some of them.
-/

@[expose] public section


namespace Kernel

/-- The lines of the compiler's
`the_first_overlap_case_variant_whose_first_call_never_returns_is_permitted`.
Only the first call changes in `main`. -/
def overlapStallLines : List String := [
  "fn spin(slot: &u64, value: u64) -> result: unit writes(slot) {",
  "  loop {",
  "    set slot^ = value;",
  "  }",
  "}",
  ""] ++ (overlapCaseLines.map fun l =>
    if l == "  store(slot: &left, value: 3_u64);" then "  spin(slot: &left, value: 3_u64);" else l)

def overlapStallItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes overlapStallLines))

def overlapStallSource : Source := readSource (.node "program" (CTree.toTreeList overlapStallItems))

def overlapStallPlainCode : SourceCodeK :=
  { source := overlapStallSource, params := overlapCaseParams }

/-- The two calls are at the same positions as in the returning case. -/
def overlapStallSites : List SourceSite := overlapCaseSites

def overlapStallCode : SiteCode := ⟨overlapStallPlainCode, overlapStallSites⟩

/-! ## Statements -/

/-- The judgment of [PAR-1] derives the site used for these runs and, besides
it, only the run of the two `let` statements, as of the returning case. -/
def OverlapStallSites : Prop :=
  sitesOf overlapCaseParams overlapStallSource = overlapCaseLets :: overlapStallSites

/-- The two declarations and the point of the run of calls in `main`. -/
def overlapStallEntryPoints : List SourcePt :=
  [0, 1, 2].map fun i => { fn := "main", pos := [i] }

/-- The root is live. When running its own entry activation it has reached
at most the site. In order the member frames sit above the saved resume
point of `main`. With the site taken the root waits in `joining`. -/
def StarterHeld (m : Machine SourcePt) : Prop :=
  ∃ st f fs, m.strand? [] = some st ∧ st.completed = false ∧ st.frames = f :: fs ∧
    (st.mode = .run → f.act = ([], 0) → f.point ∈ overlapStallEntryPoints)

/-- At every prefix under either choice that the host has not terminated
there is no end [EXEC-8], no host event [EXEC-7] and no stuck strand. Some
strand can step and the starter has not passed the join. It says nothing of
a prefix the host has terminated [HOST-2], which has ended with the host's
status. -/
def OverlapStallRunsOn : Prop :=
  ∀ (env : Env) (m : Machine SourcePt),
    Reaches overlapStallCode env.unordered (Machine.start overlapStallCode) m →
      m.endedByHost = false →
      m.ended = none ∧ history m.trace = [] ∧
      (∀ s why, stepStrand overlapStallCode env.unordered m s ≠ .stop (.stuck why)) ∧
      ¬ Final overlapStallCode env.unordered m ∧ StarterHeld m

/-- The external history at every prefix agrees with a prefix of the
source executed in order, as in `OverlapCaseHostHistory`. -/
def OverlapStallHostHistory : Prop :=
  ∀ (env : Env) (m : Machine SourcePt),
    Reaches overlapStallCode env.unordered (Machine.start overlapStallCode) m →
      ∃ m₀, Reaches overlapStallPlainCode env.unordered (Machine.start overlapStallPlainCode) m₀ ∧
        m₀.ended = m.ended ∧ (history m₀.trace).map Event.proj = (history m.trace).map Event.proj

/-- Some execution taking the site completes the later member and has 5
in `right`. No execution of the same code declining the site has that value. -/
def OverlapStallLaterMemberRuns : Prop :=
  (∃ m, Reaches overlapStallCode overlapTaken.unordered (Machine.start overlapStallCode) m ∧
    CompletedIn m [1] ∧ m.store.get? overlapCaseRight = some (.owned (.int 64 false 5))) ∧
  ∀ (env : Env) (m : Machine SourcePt),
    Reaches overlapStallCode env.inOrder.unordered (Machine.start overlapStallCode) m →
      m.store.get? overlapCaseRight ≠ some (.owned (.int 64 false 5))

/-! ## The two closures -/

theorem overlapCase_walks (src : Source) : overlapCaseParams.Walks src firstCaseWalk :=
  have h := firstCase_walks src
  { create := h.create, release := fun _ _ _ _ he => (List.not_mem_nil he).elim, remaining := h.remaining,
    resultRelease := h.resultRelease, target := h.target, displaced := h.displaced, discarded := h.discarded,
    handleWalk := h.handleWalk, parts := h.parts }

/-- Put the release walk of the variant's code back in a kept machine. -/
def stallFix : Machine SourcePt → Machine SourcePt :=
  Machine.fixUp overlapStallCode.headerAt firstCaseWalk

private theorem stallFix_reached {env : Env} (x : Machine SourcePt)
    (hx : Reaches overlapStallCode env.unordered (Machine.start overlapStallCode) x) :
    stallFix x.forget = x.forget := by
  have fixed : Machine.fixUp overlapStallCode.headerAt firstCaseWalk x = x :=
    codeFixed_of_rows (siteRowsFixed overlapStallCode (overlapCase_walks _))
      (fun _ h => absurd h List.not_mem_nil) _ x hx
  unfold stallFix
  rw [fixUp_forget, fixed]

theorem overlapStallSites_derived : OverlapStallSites := by
  unfold OverlapStallSites
  decide +kernel

def starterHeld (m : Machine SourcePt) : Bool :=
  match m.strand? [] with
  | none => false
  | some st =>
    decide (st.completed = false) &&
      match st.frames with
      | [] => false
      | f :: _ =>
        match st.mode with
        | .run => decide (f.act = ([], 0) → f.point ∈ overlapStallEntryPoints)
        | _ => true

private theorem starterHeld_of_forget {m : Machine SourcePt} (h : starterHeld m.forget = true) :
    StarterHeld m := by
  cases hs : m.strand? [] with
  | none => simp [starterHeld, Machine.forget_strand?, hs] at h
  | some st =>
    cases hf : st.frames with
    | nil => simp [starterHeld, Machine.forget_strand?, hs, Strand.unstep, hf] at h
    | cons f fs =>
      simp only [starterHeld, Machine.forget_strand?, hs, Option.map_some, Strand.unstep,
        hf, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨st, f, fs, hs, h.1, hf, ?_⟩
      intro hr
      have ht := h.2
      rw [hr] at ht
      exact of_decide_eq_true ht

/-- Check also the choice key and absence of input reads, so that the two
closures suffice for all environments. -/
def stallNode (e : Env) (m : Machine SourcePt) : Bool :=
  checkedAt overlapStallCode e ([], 0) m && (starterHeld m &&
    decide (m.ended = none ∧ history m.trace = [] ∧ m.hostDone = 0 ∧ m.record = true ∧
      (nextMachines overlapStallCode e.unordered m).isEmpty = false ∧
      (e.overlap [] 0 = false → m.store.get? overlapCaseRight ≠ some (.owned (.int 64 false 5)))))

private theorem stallNode_checked {e : Env} (m : Machine SourcePt) (h : stallNode e m = true) :
    checkedAt overlapStallCode e ([], 0) m = true :=
  (Bool.and_eq_true_iff.mp h).1

private theorem stall_inOrder :
    closes overlapStallCode ({} : Env).unordered (stallNode {})
      stallFix Machine.sameKeyB 16 = true := by
  decide +kernel

private theorem stall_taken :
    closes overlapStallCode overlapTaken.unordered (stallNode overlapTaken)
      stallFix Machine.sameKeyB 256 = true := by
  decide +kernel

/-- What the test at a machine gives. -/
private theorem stallNode_facts {e : Env} {m : Machine SourcePt} (h : stallNode e m = true) :
    starterHeld m = true ∧ m.ended = none ∧ history m.trace = [] ∧ m.hostDone = 0 ∧
      m.record = true ∧ (nextMachines overlapStallCode e.unordered m).isEmpty = false ∧
      (e.overlap [] 0 = false → m.store.get? overlapCaseRight ≠ some (.owned (.int 64 false 5))) := by
  simp only [stallNode, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- The closure under the choice an environment takes at the site, which
names no termination. -/
private theorem stall_closes (env : Env) : ∃ (e : Env) (fuel : Nat),
    closes overlapStallCode e.unordered (stallNode e) stallFix Machine.sameKeyB fuel = true ∧ e.inputs.termination = none ∧
      env.overlap [] 0 = e.overlap [] 0 := by
  cases hk : env.overlap [] 0 with
  | false => exact ⟨{}, _, stall_inOrder, rfl, rfl⟩
  | true => exact ⟨overlapTaken, _, stall_taken, rfl, rfl⟩

theorem overlapStallRunsOn : OverlapStallRunsOn := by
  intro env m hr hb
  obtain ⟨e, _, hc, h0, hk⟩ := stall_closes env
  obtain ⟨hs, hm⟩ := closes_reaches hc h0 stallNode_checked (fun _ _ h => fixUp_of_sameKeyB _ _ h)
    stallFix_reached hk hr
  rcases hm with ⟨ht, hf⟩ | ⟨_, _, _, hx⟩
  · obtain ⟨hh, he, hhist, _, _, hnext, _⟩ := stallNode_facts ht
    refine ⟨he, by rw [← Machine.history_forget]; exact hhist, hs, ?_, starterHeld_of_forget hh⟩
    intro hfinal
    rw [nextMachines_of_final (hf hfinal)] at hnext
    contradiction
  · rw [(terminate_shape hx).2.1] at hb
    cases hb

theorem overlapStallHostHistory : OverlapStallHostHistory := by
  intro env m hr
  obtain ⟨e, _, hc, h0, hk⟩ := stall_closes env
  rcases (closes_reaches hc h0 stallNode_checked (fun _ _ h => fixUp_of_sameKeyB _ _ h)
    stallFix_reached hk hr).2 with ⟨ht, _⟩ | ⟨x, _, ht, hxt⟩
  · obtain ⟨_, he, hh, _⟩ := stallNode_facts ht
    refine ⟨Machine.start overlapStallPlainCode, Reaches.refl _, he.symm, ?_⟩
    rw [← Machine.history_forget m, hh]
    rfl
  · -- The host terminated a prefix that has made no host effect: it may
    -- terminate the source executed in order at its start alike.
    obtain ⟨_, _, hh, hd, hrec, _⟩ := stallNode_facts ht
    simp only [stepAt] at hxt
    split at hxt
    · obtain ⟨m', ht', hend, hhist⟩ := terminateStep_alike (y := Machine.start overlapStallPlainCode)
        hxt hd rfl hrec (by rw [← Machine.history_forget x]; exact hh) rfl
      have hmay : (Machine.start overlapStallPlainCode : Machine SourcePt).hostMay env.unordered = true := by
        simp [Machine.hostMay, exhausted_unordered, Machine.start, Machine.startAt]
      refine ⟨m', Reaches.step _ m' m' .terminate ?_ (Reaches.refl _), hend, by rw [hhist]⟩
      simp [stepAt, hmay, ht']
    · cases hxt

/-! ## A schedule on which the second member returns -/

/-- The root initializes both bindings and starts the members. The first
member calls, enters the loop and writes once. The second calls, writes,
releases the value it displaced, returns from the call and finishes its member
frame. -/
def stallSchedule : List StrandId := [[], [], [], [0], [0], [0], [1], [1], [1], [1], [1]]

private theorem stall_schedule_finishes_store :
    ((stepsAlong overlapStallCode overlapTaken.unordered stallSchedule (Machine.start overlapStallCode)).any
      fun m => (m.strand? [1]).any (·.completed) &&
        decide (m.store.get? overlapCaseRight = some (.owned (.int 64 false 5)))) = true := by
  decide +kernel

theorem overlapStallLaterMemberRuns : OverlapStallLaterMemberRuns := by
  constructor
  · have hw := stall_schedule_finishes_store
    cases hp : stepsAlong overlapStallCode overlapTaken.unordered stallSchedule
        (Machine.start overlapStallCode) with
    | none => simp [hp] at hw
    | some m =>
      cases hs : m.strand? [1] with
      | none => simp [hp, hs] at hw
      | some st =>
        simp [hp, hs] at hw
        exact ⟨m, stepsAlong_reaches _ _ _ hp, ⟨st, hs, hw.1⟩, hw.2⟩
  · intro env m hr
    rcases (closes_reaches stall_inOrder rfl stallNode_checked
        (fun _ _ h => fixUp_of_sameKeyB _ _ h) stallFix_reached (env := env.inOrder) rfl hr).2 with
      ⟨ht, _⟩ | ⟨x, _, ht, hxt⟩
    · exact (stallNode_facts ht).2.2.2.2.2.2 rfl
    · rw [(terminate_shape hxt).2.2.2.1]
      exact (stallNode_facts ht).2.2.2.2.2.2 rfl

end Kernel
