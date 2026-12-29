import Whitefoot.SafetyProof.LaunchRecord
import Whitefoot.SafetyProof.LaunchSelection
import Whitefoot.ConcurrencyProof.FrameStep

namespace Kernel.MemberEntry
open CallProof

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- Keep the history of the same launch as the installed store. -/
private theorem traceAt (L : MemberLaunch code env ms p j st g es cs q y k) :
    ∃ base : Machine SourcePt, base.trace = (ms j).trace ∧ base.record = true ∧
      (base.counts g.origin).started = ((ms j).counts g.origin).started ∧
      (ms (j+1)).trace = (startMembers base st.id g.origin ((ms j).counts g.origin).sites
        cs st.reach 0 es).1.trace := by
  obtain ⟨fs, store, evs, ready⟩ := L.running
  have row := ready.row
  obtain ⟨_, _, _, _, finish⟩ := SiteCode.launch_row (c := code.code) row
  change execRow st.reach (Code.rowAt code.code g.point g.act) (ms j).store [] = _ at row
  rw [finish] at row
  change RowResult.ok (ms j).store [] (.overlap es cs q) = _ at row
  cases row
  have on := (FrameStep.inv_reaches L.begins.begins.running.1 (FrameStep.inv_start code)).record
  let u := ms j
  let a := u.afterRow st.id u.store []
  let base := Launch.prepare u st.id g.origin u.store []
  have prepared : base.trace = u.trace := by
    change (u.afterRow st.id u.store []).trace = _
    simp [Machine.afterRow, Machine.noteClaims, Machine.emit, RowEvent.accesses, u, on]
  refine ⟨base, prepared, (Machine.afterRow_record u st.id u.store []).trans on, ?_, ?_⟩
  · have count := congrArg Counts.started (Launch.preparedCount u st.id g.origin u.store [])
    exact count
  have go : stepStrand code env u st.id = applyControl env a (Launch.tick st) g fs
      (.overlap es cs q) (RowEvent.accesses []) [] := by
    rw [stepStrand_row ready.live ready.lookup ready.active ready.room ready.empty ready.mode]
    have ran := ready.row
    simp only [rowStep, Launch.tick, ready.frames, Strand.reach] at ran ⊢
    rw [ran] <;> rfl
  have taken : env.overlap g.origin (a.counts g.origin).sites = true := by
    rw [show a.counts g.origin = u.counts g.origin from Machine.afterRow_counts ..]
    exact L.choice
  have step := L.begins.begins.step
  change stepBy code env u st.id = _ at step
  rw [stepBy, go] at step
  simp only [applyControl, taken, ↓reduceIte] at step
  split at step
  · rw [← Option.some.inj step]
    rw [← show (a.counts g.origin).sites = ((ms j).counts g.origin).sites from
      congrArg Counts.sites (Machine.afterRow_counts u st.id u.store [] g.origin)]
    rfl
  · contradiction

theorem preservedSelection (L : MemberLaunch code env ms p j st g es cs q y k)
    {root : Root} {ts : List Place} {support : RefSupport} {i : Nat}
    (live : (ms j).store.rootExists root = true)
    (old : Selected root ts support i (ms j).trace) :
    Selected root ts support i (ms (j+1)).trace := by
  obtain ⟨base, trace, on, count, birth⟩ := traceAt L
  obtain ⟨fs, store, evs, ready⟩ := L.running
  have row := ready.row
  obtain ⟨_, _, _, _, finish⟩ := SiteCode.launch_row (c := code.code) row
  change execRow st.reach (Code.rowAt code.code g.point g.act) (ms j).store [] = _ at row
  rw [finish] at row
  change RowResult.ok (ms j).store [] (.overlap es cs q) = _ at row
  cases row
  rw [birth]
  constructor
  · rw [batchUnrelated _ _ _ _ _ _ _ _ on, trace]
    · exact old.recorded
    · intro d le x
      rw [count] at le
      exact Ne.symm (Launch.Running.apart (Launch.reachedValid L.begins.begins.running.1) ready live le x)
  · exact (batchValid _ _ _ _ _ _ _ _ on).1 root (trace.symm ▸ old.valid)

theorem installedSelection (L : MemberLaunch code env ms p j st g es cs q y k)
    (prior : List (String × Held)) (x : String) (v : Held) (rest : List (String × Held))
    (args : (es[k.index]'L.index).2 = prior ++ (x,v) :: rest)
    (last : x ∉ rest.map Prod.fst) (plain : x.startsWith copyPrefix = false)
    (ts : List Place) (targets : v.targets = some ts) :
    (ms (j+1)).store.root? (.binding (y,0) x) = some v ∧
      ∃ i, Selected (.binding (y,0) x) ts v.support i (ms (j+1)).trace := by
  refine ⟨installedLast L prior x v rest args last plain, ?_⟩
  obtain ⟨base, trace, on, count, birth⟩ := traceAt L
  have entry : es[k.index]? = some ((es[k.index]'L.index).1, prior ++ (x,v)::rest) := by
    rw [← args, List.getElem?_eq_getElem L.index]
  obtain ⟨i, bound⟩ := batchLast base st.id g.origin ((ms j).counts g.origin).sites cs st.reach
    0 es on k.index _ prior x v rest ts entry targets last
  have valid := batchArgument base st.id g.origin ((ms j).counts g.origin).sites cs st.reach
    0 es on k.index _ entry x v ts (by simp) targets
  rw [birth, L.id, ← count]
  exact ⟨i, bound, valid⟩

#print axioms preservedSelection
#print axioms installedSelection

end Kernel.MemberEntry
