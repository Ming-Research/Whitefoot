module

public import Whitefoot.DescribeProof.Forms.ObjectEdge
public import Whitefoot.DescribeProof.Forms.WaitingHandle

/-!
# The source point of a waiting strand (part L8, #2123)

The source of the begin control identifies the statement. Of its
reachable phases, the call of its guard, the test of what that returned,
completion and the following jump cannot begin it,
and it has no edge after a part move.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {s : StrandId} {f : Frame SourcePt}
  {made m : Machine SourcePt} {earlier prior : List (Machine SourcePt)}
  {x st : Strand SourcePt} {fn : SourceFn} {tree : Tree} {state : State (R.setting src)}
  {inputs : SValuation → Prop} {callers : List (Frame SourcePt)} {o : ObjId} {hd : Atomic} {next : SourcePt}

theorem waiting_origin (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received made earlier)
    (H : Here R src made earlier s f x fn tree state inputs)
    {store : Store} {evs : List RowEvent}
    (ran : StepUses.Ran (R.started src start received) made x f callers store evs (.atomicBegin o hd next)) :
    tree.stmt.prod = "atomic_stmt" ∧ f.point.phase = 0 := by
  have row : execRow x.reach (Code.rowAt (R.code src) f.point f.act) made.store [] =
      .ok store evs (.atomicBegin o hd next) := ran.row
  have code := (H.row row (fun _ eq => by cases eq)).resolve_right (by rintro ⟨_, _, eq⟩; cases eq)
  rw [code] at row
  obtain ⟨pi, info, stmt, _⟩ := position_info (pt := f.point) H.stands
  have origin := own_execRow_finishes x.reach
    (sourceRowWith_fromSource (fun q _ => q) (R.params src) (R.source src) posInfo f.point f.act) row
  obtain ⟨_, fn', pi', found, at', kind⟩ := origin
  have eqFn := Option.some.inj (found.symm.trans H.fn_)
  subst fn'
  have eqPi := Option.some.inj (at'.symm.trans info)
  subst pi'
  rw [stmt] at kind
  refine ⟨kind, ?_⟩
  have arrived : Began.Came (R.source src) earlier (f.act, f.point) := by
    refine Began.came covered earlier made (h.runsAt free (newest_reached so.execution)).toLandsAt so H.ready.1 x (List.mem_of_find?_eq_some H.at_) _ ?_
    rw [ran.mode, ran.frames]
    exact Began.mem_targets List.mem_cons_self
  have atomic : prodAt fn.body f.point.pos = some "atomic_stmt" := by
    rw [prodAt, H.stands, Option.map_some, kind]
  have phase : f.point.phase = 0 ∨ f.point.phase = 2 ∨ f.point.phase = 3 ∨ f.point.phase = 7 ∨
      f.point.phase = 8 ∨ f.point.phase = 11 :=
    arrived.1 fn H.fn_ atomic
  have stage : listStage? (R.params src) (R.source src) f.point.fn tree.stmt f.point.phase = none := by
    simp [listStage?, kind]
  simp only [sourceRowOf, sourceRowWith, H.caller, H.fn_, info, stmt, stage, Opening.whole_atomic kind] at row
  have guarded : ¬ (f.point.phase = 2 ∨ f.point.phase = 3) := fun held => by
    have leads := own_execRow_finishes x.reach
      (AtomicPoints.guardRow_leads (scope := []) (h.runsAt free (newest_reached so.execution)).rows.texts
        H.fn_ H.caller H.stands (.inl stmt) (by rw [stmt]; exact kind) held) row
    have zero := (leads.first _ _ _ rfl).1
    omega
  rcases phase with first | call | test | done | jump | moved
  · exact first
  · exact absurd (.inl call) guarded
  · exact absurd (.inr test) guarded
  · simp only [stmtRow, done, early7, stmt, kind, ↓reduceIte, execRow] at row
    cases row
  · simp only [stmtRow, jump, early8, stmt, kind, ↓reduceIte] at row
    have impossible := own_execRow_finishes x.reach
      (edge_finishes (Q := fun c => c ≠ .atomicBegin o hd next)
        (fun _ eq => by cases eq) (fun _ _ _ _ eq => by cases eq)) row
    exact absurd rfl impossible
  · exact absurd (Opening.no_second (pt := f.point) H.stands kind moved) (H.listed h.accepts h.reads).1


/-- The row and the waiting machine use the same inputs. Coverage for
the latter follows from its standing run, including the intervening steps. -/
theorem waiting_start (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (others : OthersKeep R src env m prior) (live : m.ended = none)
    {seen : List (Held × Nat)} (look : m.strand? s = some st) (owes : st.pending = [])
    (mode : st.mode = .atomic o hd seen next) (frames : st.frames = f :: callers) :
    ∃ made earlier x fn tree state original inputs,
      Here R src made earlier s f x fn tree state original ∧
      tree.stmt.prod = "atomic_stmt" ∧ f.point.phase = 0 ∧
      R.RunAtRow src prior s f inputs ∧
      Along R src m prior s f state inputs [] (R.reading src m prior s f) inputs ∧
      VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs ∧
      R.StartedHold src (m :: prior) s f inputs ∧
      (∃ entry : Arrival, enterWith fn.body f.point.pos 0 = some entry ∧
        (guardCall? (R.params src) (R.source src) f.point.fn tree.stmt = none →
          next = {fn := f.point.fn, pos := entry.1.1, phase := entry.1.2})) ∧
      ∀ z ∈ atomicTargets tree.stmt,
        (∃ i ∈ hd.held o, m.store.get? (Place.binding f.readAct (binderName z.1 (f.point.pos ++ [0]))) =
          some (.ref ⟨.state i, []⟩)) ∧
        ∃ i events place, (∀ e ∈ events, e.IsRead) ∧ Walks (Q := SourcePt) st.reach m.store
          (withPlace (R.params src) (R.source src) f.readAct (scopeAt fn f.point.pos)
            (tree.stmt.tokens.length * 4 + 8) z.2) (.gives m.store events place) ∧
          st.reach.redirect = [] ∧
          ({kind := .read, place := place.place} : Access).defined m.store st.reach.holding = true ∧ m.store.get? place.place = some (.owned (.handle i)) := by
  obtain ⟨made, earlier, x, store, evs, inputs, sub, ready, found, ran, ⟨after, tail, step⟩,
      idle, atRow, stands, _, follows, started⟩ := waiting_run (h.runsAt free (newest_reached so.execution)).toLandsAt so others look owes mode frames
  have before := soFar_before so sub
  obtain ⟨strand, fn, tree, state, original, H⟩ := here_of (h.runsAt free (newest_reached before.execution)) covered (so.before _ sub) ready
    (SiteCode.has_of_ran h.contexts.sites (Others.ready_plain (h.runsAt free (newest_reached before.execution)) ready) ran.row)
  obtain rfl := Option.some.inj (H.at_.symm.trans found)
  obtain ⟨kind, first⟩ := waiting_origin h covered free before H ran
  obtain ⟨entry, walks⟩ :=
    waiting_handle h free so.execution live look H kind first ran tail step idle
  obtain ⟨current, v, atState, holds, covers, _⟩ :=
    covered R src h.accepts h.reads h.laws h.sound _ _ inputs (standing_run stands.standing)
  have eq := Option.some.inj (atState.symm.trans H.state)
  subst current
  exact ⟨made, earlier, _, fn, tree, state, original, inputs, H, kind, first, atRow,
    Along.start H.state stands ⟨v, holds, covers⟩, follows, started, entry, walks⟩

end Kernel.FormsProof
