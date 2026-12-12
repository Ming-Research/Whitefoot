import Whitefoot.ConcurrencyLemmas

/-! # The reduction of completed children and restoration of the starter (#1034)

The raw join exists before the turn test and independently of replay.
On a committed join, run the site on the starter's isolated stack from
each supplied pause. Every child boundary gives one link for every cell.
-/

namespace Kernel

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P} {y : StrandId}

private theorem appendPath {a b d : Machine P} (ab : Reaches c env a b) (bd : Reaches c env b d) :
    Reaches c env a d := by
  induction ab with
  | refl => exact bd
  | step _ _ _ _ h _ ih => exact .step _ _ _ _ h (ih bd)

/-- The paused birth survives the launch, intervening steps and commit. -/
private theorem joinedBirth {k : MemberKey} {b : MemberSite P} {start next : Machine P}
    (birth : MemberStart c env b.before y k start) (launch : b.Occurs c env m)
    (step : stepBy c env m y = some next) : MemberStart c env next y k start := by
  obtain ⟨before, s, pre, first, path, fresh, mem, taken⟩ := birth
  obtain ⟨_, _, _, _, _, _, _, launched, later⟩ := launch
  exact ⟨before, s, pre, first, (appendPath (path.tail launched) later).tail step, fresh, mem, taken⟩

private theorem appendSolo {a b d : Machine P} {inside : Machine P → Prop}
    (ab : StepsAlone c env y inside a b) (bd : StepsAlone c env y (fun _ => True) b d) :
    StepsAlone c env y (fun _ => True) a d := by
  induction ab with
  | refl => exact bd
  | step _ _ _ _ h _ ih => exact .step _ _ _ trivial h (ih bd)

variable {T : Place → Owned → Prop} {st : Strand P} {b : MemberSite P}
  {ids : List StrandId} {a u : Machine P}

private theorem JoinSegments.path (segments : JoinSegments c env T m y st b ids a u) :
    StepsAlone c env.solo y (fun _ => True) a u := by
  induction segments with
  | nil => exact .refl _
  | cons _ _ _ _ _ path _ _ ih => exact appendSolo path ih

/-- Project one column from the same sequence of segment boundaries.
In particular, no absent mark is filtered out of the list. -/
theorem JoinSegments.chain (segments : JoinSegments c env T m y st b ids a u)
    (i : Nat) (cl : Cell) (hi : b.cells[i]? = some cl) :
    cl.family.CopyChain (T cl.cell) (returnedCopies m.store ids i)
      (a.store.get? (st.reached cl.cell)) (u.store.get? (st.reached cl.cell)) := by
  induction segments with
  | nil => rfl
  | cons _ _ _ out _ _ link _ ih =>
    exact ⟨out.store.get? (st.reached cl.cell), link i cl hi, ih⟩

variable {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q} {k : MemberKey} {n : Machine P}

/-- One raw successor for every possible birth witnessing the pause.
Keeping that birth fixes the interval of outside protection. -/
theorem memberJoinFrom_of (launch : MemberJoinLaunch) (available : MemberJoinAvailable)
    (reduce : MemberJoinReduce) (replay : MemberJoinReplay) (order : MemberJoinOrder)
    (facts : MemberFacts c env J V den T m) (ready : JoinReady c env m y k st b ids n) :
    MemberStepResult c env m y (fun next =>
      next.ended = none ∧ (y, k) ∈ next.members ∧
      ∀ start, MemberPosition c env b.before y k b.starter start n →
        ∃ t u, MemberPosition c env next y k t start u ∧ t.completed = false ∧
          (∃ after, stepBy c env.solo n y = some after ∧
            StepsAlone c env.solo y (fun _ => True) after u) ∧
          ∃ f fs, t.frames = f :: fs ∧ f.point = b.next) := by
  have inputs := available C P Q c env J V den T m facts y k st b ids n ready
  obtain ⟨raw, t, step, result⟩ := reduce C P c env T m y st b ids inputs
  refine ⟨raw, [], step, ?_⟩
  intro turn
  have actual : stepBy c env m y = some (commit raw []) := by
    simp only [stepBy, step, turn, ↓reduceIte]
  refine ⟨result.live, by rw [result.members]; exact ready.member, ?_⟩
  intro start paused
  obtain ⟨after, first, entries⟩ :=
    launch C P Q c env J V den T m facts y k st b ids n start ready.wait paused
  obtain ⟨u, ordered⟩ := order replay C P Q c env J V den T m facts y k st b ids n start after
    (commit raw []) t ready paused first entries inputs actual result
  have rest := ordered.segments.path
  obtain ⟨s, present, control, storage⟩ := ordered.control
  refine ⟨t, u, ?_, result.running, ⟨after, first, rest⟩, result.continuation⟩
  refine ⟨joinedBirth paused.birth ready.wait.launch actual,
    appendSolo paused.alone (.step _ _ _ trivial first rest), result.current, result.id,
    fun o h => (result.counts o).trans (ordered.counts o h), s, present, control, storage ?_⟩
  intro i cl hi
  apply result.endpoint i cl hi
  rw [ordered.initial i cl hi]
  exact ordered.segments.chain i cl hi

/-- Definedness of the first ordinary step uses the program facts at
the actual successor. It requires no induction over execution prefixes. -/
theorem memberJoinFirstStep_of (launch : MemberJoinLaunch) (available : MemberJoinAvailable)
    (reduce : MemberJoinReduce) (replay : MemberJoinReplay) (order : MemberJoinOrder)
    (places : MemberPlacesStable) (ordinary : MemberStepTransfers)
    (facts : MemberFacts c env J V den T m) (ready : JoinReady c env m y k st b ids n)
    {next : Machine P} (step : stepBy c env m y = some next)
    (more : MemberFacts c env J V den T next) :
    ∀ why, stepStrand c env next y ≠ .stop (.stuck why) := by
  obtain ⟨live, member, resume⟩ :=
    (memberJoinFrom_of launch available reduce replay order facts ready).preserved step
  obtain ⟨start, paused⟩ := ready.wait.paused
  obtain ⟨t, u, pos, running, _⟩ := resume start paused
  have stable := places C P Q c env J V den T next more y k t member ready.taken live running
  exact (ordinary C P Q c env J V den T next more y k t start u member ready.taken live
    pos running (stable.1 start u pos)).defined

end

/-- Forget the choice of birth for the endpoint in the member proof. -/
theorem memberJoinTransfers_of (launch : MemberJoinLaunch) (available : MemberJoinAvailable)
    (reduce : MemberJoinReduce) (replay : MemberJoinReplay) (order : MemberJoinOrder) :
    MemberJoinTransfers := by
  intro C P Q _ c env J V den T m facts y k st b ids n member taken live wait running ready targets
  have h : JoinReady c env m y k st b ids n := ⟨member, taken, live, wait, running, ready, targets⟩
  obtain ⟨raw, effects, step, keep⟩ := memberJoinFrom_of launch available reduce replay order facts h
  refine ⟨raw, effects, step, ?_⟩
  intro turn
  obtain ⟨start, paused⟩ := wait.paused
  obtain ⟨t, u, pos⟩ := (keep turn).2.2 start paused
  exact ⟨t, start, u, pos⟩

end Kernel
