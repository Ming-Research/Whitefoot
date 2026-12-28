import Whitefoot.DescribeProof.AfterReturn
import Whitefoot.DescribeProof.Entries
import Whitefoot.DescribeProof.Others
import Whitefoot.DescribeProof.Forms.ListReady
import Whitefoot.DescribeProof.Forms.Returning.ListTypes

/-!
# Completed list items along one execution (#2124)

Count machines rather than completed items. A holding row can keep the
count unchanged and a call can take many steps before its result arrives.
The comparison for a completed item includes the write and all cleanup
up to the ready machine. No valuation crosses from one prefix to another.
-/

namespace Kernel.FormsProof.ListStage

open DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {fn : SourceFn} {pos : SPos} {es : List Tree}
  {s : StrandId} {f : Frame SourcePt} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- A predecessor at the same return. Its row either held operands for
this item or delivered it, possibly through a callee. -/
def ListPredecessor {σ : StateSetting} (sp : SourceStateParams σ) (fn : SourceFn) (pos : SPos) (es : List Tree)
    (s : StrandId) (f : Frame SourcePt) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∃ n earlier g, (n :: earlier) <:+ prior ∧ Ready n s g ∧
    g.point.fn = fn.name ∧ g.point.pos = pos ∧ g.point.caller = none ∧ g.readAct = f.readAct ∧
    let i := count es.length g.point.phase
    (f.point.phase = 20 + 2 * i + 1 ∧ Earlier f.readAct i n.store m.store) ∨
    (f.point.phase = afterListed es.length i ∧ ∃ e, es[i]? = some e ∧
      Filled σ f.readAct i n.store m.store (sp.exprTy fn pos e))

/-- Transport the holding or completing step across the actual cleanup
interval. The previous ready frame rules out every intervening turn of
this activation, even if the strand executed other work. -/
theorem predecessor_after_cleanup
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f)
    {n n1 : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    (left : LeftFrom prior s f.readAct n earlier g)
    (name : g.point.fn = fn.name) (place : g.point.pos = pos) (plain : g.point.caller = none)
    (sub : (n1 :: n :: earlier) <:+ (m :: prior)) {st : Strand SourcePt}
    (found : n1.strand? s = some st) (mode : st.mode = .run)
    {callers : List (Frame SourcePt)} (frames : st.frames = f :: callers)
    (cleanup : Arrivals.CleanupOnly st.pending)
    {i : Nat} (index : count es.length g.point.phase = i)
    (delivery :
      (f.point.phase = 20 + 2 * i + 1 ∧ Earlier g.readAct i n.store (n1.store.emptied st.owedPlaces)) ∨
      (f.point.phase = afterListed es.length i ∧ ∃ e, es[i]? = some e ∧
        Filled (R.setting src) g.readAct i n.store (n1.store.emptied st.owedPlaces)
          ((R.stateParams src).exprTy fn pos e))) :
    ListPredecessor (R.stateParams src) fn pos es s f m prior := by
  have kept := slots_since h free ex sub found mode frames cleanup ready fun x rest before size =>
    left.2.2.2 x rest before (by simp only [List.length_cons] at size; omega) f rfl
  refine ⟨n, earlier, g, left.1, left.2.1, name, place, plain, left.2.2.1, ?_⟩
  dsimp only
  rw [index]
  rw [left.2.2.1] at delivery
  rcases delivery with ⟨phase, same⟩ | ⟨phase, e, item, made⟩
  · exact .inl ⟨phase, same.kept fun j _ => kept j⟩
  · exact .inr ⟨phase, e, item, made.kept fun j _ => kept j⟩

/-- A source or supplied body returns to the saved list stage. The
argument walk and the callee each preserve the older slots in their own
interval. The continuation types the value actually written back. -/
theorem predecessor_after_call
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made atEnd : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g k : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {given : List (String × Held)} {rs : List Owned}
    {i : Nat} {e : Tree}
    (name : g.point.fn = fn.name) (place : g.point.pos = pos) (plain : g.point.caller = none)
    (index : count es.length g.point.phase = i) (item : es[i]? = some e)
    (next : resume.phase = afterListed es.length i)
    (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.call entry given [listSlot g.act i] resume))
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd)
    (arguments : Earlier g.act i made.store store)
    (body : Earlier g.act i store atEnd.store)
    (typed : ∀ value, m.store.get? (listSlot f.readAct i) = some (.owned value) →
      ∀ t, (R.stateParams src).exprTy fn pos e = some t → typedHeld (R.setting src) (.owned value) t = true) :
    ListPredecessor (R.stateParams src) fn pos es s f m prior := by
  obtain ⟨got, kept⟩ := returned_list_slot h free ex ready arrives plain row ends
  have resumed := (returned_writes h free ex ready arrives row ends).1
  have own : g.act = f.readAct := ((SourcePt.reading_plain plain).1 _).symm.trans row.own
  rw [own] at arguments body
  refine ⟨made, earlier, g, row.before, row.ready, name, place, plain, row.own, ?_⟩
  dsimp only
  rw [index]
  refine .inr ⟨by rw [resumed]; exact next, e, item, ?_, _, got, typed _ got⟩
  exact fun j lt => (kept j lt).trans ((body j lt).trans (arguments j lt))

private theorem other_step (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {n : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: n :: earlier))
    (ready : Ready m s f) (was : Ready n s f) (same : m.strand? s = n.strand? s) :
    ∀ j, m.store.get? (listSlot f.readAct j) = n.store.get? (listSlot f.readAct j) := by
  have both : (∃ from_, stepAt (R.started src start received) env n from_ = some m) ∧
      Execution (R.started src start received) env (n :: earlier) := ex
  obtain ⟨⟨_, step⟩, prev⟩ := both
  have reach := newest_reached prev
  obtain ⟨owned, run⟩ := Others.owned_reached h free reach
  rw [Others.read_ready h free reach was]
  obtain ⟨live, st, found, _, _, _, _, frames⟩ := was
  have busy : st.frames ≠ [] := by rw [frames]; exact List.cons_ne_nil _ _
  have kept := Others.unread_kept owned run (Others.owned_reached h free (newest_reached ex)).1
    step ready.1 found same busy
  have own : f.act.1 = s := by
    refine (ExitHistory.frame_ids owned live (List.mem_of_find?_eq_some found) f ?_).trans
      (ExitOthers.strand_id found)
    rw [frames]
    exact List.mem_cons_self
  exact fun _ => StrandLocal.get?_same kept own

theorem occupied_of_arrivals (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (arrivals : ∀ n earlier g, DescribedSoFar (R := R) src env start received n earlier →
      R.Described src env start (n :: earlier) → Ready n s g →
      g.point.fn = fn.name → g.point.pos = pos → g.point.caller = none →
      count es.length g.point.phase ≠ 0 → Reader.Arrives (n :: earlier) s g →
      ListPredecessor (R.stateParams src) fn pos es s g n earlier)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {f : Frame SourcePt}
    (so : DescribedSoFar (R := R) src env start received m prior)
    (now : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (name : f.point.fn = fn.name) (place : f.point.pos = pos) (plain : f.point.caller = none) :
    Occupied (R.stateParams src) fn pos es f.readAct m.store (count es.length f.point.phase) := by
  by_cases zero : count es.length f.point.phase = 0
  · rw [zero]
    exact Occupied.start
  rcases same_or_arrives so.execution ready with ⟨n, earlier, rfl, was, same⟩ | launch | arrives
  · have sub := List.suffix_refl (n :: earlier)
    have old := occupied_of_arrivals h free arrivals (m := n) (prior := earlier)
      (soFar_before so sub) (so.before _ sub) was name place plain
    exact old.keep fun j _ => other_step h free so.execution ready was same j
  · obtain ⟨_, _, _, _, _, launched⟩ := launch
    simp [SourcePt.callAct?, plain] at launched
  · obtain ⟨n, earlier, g, sub, was, called, atPos, caller, act, delivery⟩ :=
      arrivals m prior f so now ready name place plain zero arrives
    have old := occupied_of_arrivals h free arrivals (m := n) (prior := earlier)
      (soFar_before so sub) (so.before _ sub) was called atPos caller
    rw [act] at old
    rcases delivery with ⟨phase, same⟩ | ⟨phase, e, item, same, value, got, typed⟩
    · rw [phase, held_count]
      exact old.keep same
    · rw [phase]
      refine old.finish same item ?_
      intro v stored
      obtain rfl := Held.owned.inj (Option.some.inj (stored.symm.trans got))
      exact typed
termination_by prior.length
decreasing_by
  all_goals first | exact Nat.lt_succ_self _ | (have := sub.length_le; simp only [List.length_cons] at this; omega)

end Kernel.FormsProof.ListStage
