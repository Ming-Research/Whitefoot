module

public import Whitefoot.DescribeProof.Forms.Inside
public import Whitefoot.DescribeProof.Expressions.WaitingEdge

/-!
# Previous openings in a waiting activation

Even after leaving the block the activation can retain an opening
from an earlier iteration. Its place is still a state root. The
fallback when no iteration opened it is a synthetic binding.
-/

@[expose] public section


namespace Kernel.DescribeProof.WaitingCuts

open ReadyArrivalsProof AtomicInside CallProof Home Others StrandLocal Opening _root_.Kernel.DescribeProof.Formed Began

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits}

def States (r : ArrivalRecord SourcePt) : Prop :=
  ∀ name p, r.opened.lookup name = some p → ∃ o, p = ⟨.state o, []⟩

/-- What an arrival at a statement's block records at a name is a state
it opened there or what was recorded before. -/
private theorem opened_states {store : Store} {act : ActId} {pos : SPos} {ts : List (String × Tree)}
    {objects : List ObjId} {os : List (String × Place)}
    (refers : ∀ z ∈ ts, ∃ i ∈ objects, referredPlace store act (openedAt pos z.1).2 = some ⟨.state i, []⟩)
    (old : ∀ name p, os.lookup name = some p → ∃ o, p = ⟨.state o, []⟩) {name : String} {p : Place}
    (found : (openedAfter store act (ts.map fun z => openedAt pos z.1) os).lookup name = some p) :
    ∃ o, p = ⟨.state o, []⟩ := by
  let place := fun r => (referentBinding r).bind (referredPlace store act)
  have at_ : ∀ z ∈ ts, ∃ i, referredPlace store act (openedAt pos z.1).2 = some ⟨.state i, []⟩ ∧
      place (openedAt pos z.1).1 = some ⟨.state i, []⟩ := by
    intro z hz
    obtain ⟨i, _, eq⟩ := refers z hz
    refine ⟨i, eq, ?_⟩
    simpa only [place, openedAt, referentBinding_referentName, Option.bind_some] using eq
  have bound : ∀ r ∈ ts.map fun z => openedAt pos z.1, ∃ q, referredPlace store act r.2 = some q ∧ place r.1 = some q := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    obtain ⟨_, eq⟩ := at_ z hz
    exact ⟨_, eq⟩
  rw [Arrivals.opened_many bound] at found
  split at found
  · rename_i hit
    obtain ⟨r, hr, same⟩ := List.any_eq_true.mp hit
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, _, eq⟩ := at_ z hz
    rw [← eq_of_beq same, eq] at found
    exact ⟨i, (Option.some.inj found).symm⟩
  · exact old name p found

/-- The step that stands before a launch is left out: the frame is at a point
without a caller, as each frame of a machine whose row was executed is. -/
private theorem ready_states (covered : RunsCovered) :
    ∀ (N : Nat) (prior : List (Machine SourcePt)) (m : Machine SourcePt), prior.length < N →
      LandsAt w permits src env entryStart received m → DescribedSoFar (R := R) src env entryStart received m prior →
      ∀ (s : StrandId) (f : Frame SourcePt), Ready m s f → f.point.caller = none →
      ∀ r, recordOf R src (m :: prior) s f.readAct = some r → States r := by
  intro N
  induction N with
  | zero => intro prior m size; omega
  | succ N ih =>
    intro prior m size h so s f ready caller r record
    rcases same_or_arrives so.execution ready with ⟨m0, before, rfl, ready0, same⟩ | launches | prepares | arrives
    · rw [recordOf_same so.execution same] at record
      exact ih before m0 (by simp only [List.length_cons] at size; omega)
        (h.earlier so.execution (List.suffix_refl _)).toLandsAt (soFar_before so (List.suffix_refl _)) s f ready0 caller
        r record
    · obtain ⟨_, _, _, _, _, launch⟩ := launches
      rw [SourcePt.callAct?, caller] at launch
      cases launch
    · obtain ⟨_, _, _, _, role⟩ := prepares
      rw [caller] at role
      cases role
    · by_cases first : R.lastPoint src prior s f = none
      · obtain ⟨r', hit, empty, _⟩ := first_record so.execution arrives first
        obtain rfl := Option.some.inj (record.symm.trans hit)
        intro name p found
        rw [empty] at found
        cases found
      cases prior with
      | nil => exact (first rfl).elim
      | cons m0 before =>
        obtain ⟨r0, record0⟩ : ∃ r0, recordOf R src (m0 :: before) s f.readAct = some r0 := by
          cases e : recordOf R src (m0 :: before) s f.readAct with
          | some q => exact ⟨q, rfl⟩
          | none =>
            apply False.elim
            apply first
            change (recordOf R src (m0 :: before) s f.readAct).map (·.last) = none
            rw [e]; rfl
        obtain ⟨r', hit, _, opened⟩ := record_after (joinOf := (R.symbolic src).joinOf)
          (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) so.execution (arrives_any arrives) record0
        have eq : r = r' := Option.some.inj (record.symm.trans hit)
        subst r'
        obtain ⟨made, earlier, g, left, last, recordMade⟩ := left_from (joinOf := (R.symbolic src).joinOf)
          (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) before m0 (execution_tail so.execution).2
          s f.readAct r0 record0
        have soMade := soFar_before so left.1
        have there := h.earlier so.execution left.1
        have plainG := ready_plain there left.2.1
        have short := left.1.length_le
        simp only [List.length_cons] at short size
        have old := ih earlier made (by omega) there.toLandsAt soMade s g left.2.1 plainG r0 (by rw [left.2.2.1]; exact recordMade)
        obtain ⟨n1, strand1, store, events, ctl, sub, step, _, running, row, mem⟩ :=
          next_point h so.execution ready arrives left
        have sourceG := SiteCode.has_of_ran h.contexts.sites plainG row
        obtain ⟨_, fn, t, _, _, G⟩ := FormsProof.here_of there covered (so.before _ left.1) left.2.1 sourceG
        obtain rfl := Option.some.inj (running.symm.trans G.at_)
        have stmtPoint : PointReading.statement r0.last = g.point := by
          rw [← last]
          exact (SourcePt.reading_plain G.caller).2.1
        rw [stmtPoint] at opened
        intro name p found
        rw [opened] at found
        by_cases firstG : prodAt fn.body g.point.pos = some "atomic_stmt" ∧ g.point.phase = 0
        · have kind : t.stmt.prod = "atomic_stmt" := by
            have at_ := firstG.1
            unfold prodAt at at_
            rw [G.stands, Option.map_some] at at_
            exact Option.some.inj at_
          have row' : execRow strand1.reach (Code.rowAt (R.code src) g.point g.act) made.store [] =
              .ok store events ctl := row
          have ordinary : ∀ q, ctl = .goto q → q.caller = none := by
            rintro q rfl
            have eq : f.point = q := List.mem_singleton.mp mem
            rw [← eq]
            exact caller
          rcases G.row row' ordinary with code | ⟨header, _⟩
          · rw [code] at row'
            obtain ⟨_, _, _, _, refers⟩ := binding_since h so.execution ready.1 left sub
              step running G.reach_plain row' code G.fn_ G.caller G.stands kind firstG.2
            rw [opens_at h.accepts h.reads G.caller G.state G.mem G.named G.stands firstG.2 kind] at found
            have own : g.act = f.readAct := G.own.symm.trans left.2.2.1
            rw [own] at refers
            have states := fun z hz => (refers z hz).imp fun _ hit => And.intro hit.1 hit.2.1
            exact opened_states states old found
          · omega
        · rw [opens_away h.reads G.mem G.named (fun at_ zero => firstG ⟨at_, zero⟩)] at found
          exact old name p found

/-- The most recent record of an activation keeps only state places in
its opening table, including when the activation is waiting. -/
theorem recorded_states {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m)
    (covered : RunsCovered) {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env entryStart received m prior) {s : StrandId}
    (plain : ∀ g, Ready m s g → g.point.caller = none) {act : ActId} {r : ArrivalRecord SourcePt}
    (hit : recordOf R src (m :: prior) s act = some r) : States r := by
  obtain ⟨made, earlier, g, left, _, record⟩ := left_from (joinOf := (R.symbolic src).joinOf)
    (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) prior m so.execution s act r hit
  have past : DescribedSoFar (R := R) src env entryStart received made earlier ∧ g.point.caller = none := by
    rcases List.suffix_cons_iff.mp left.1 with eq | sub
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact ⟨so, plain g left.2.1⟩
    · exact ⟨soFar_before so sub, ready_plain (h.earlier so.execution sub) left.2.1⟩
  exact ready_states covered (earlier.length + 1) earlier made (by omega) (h.suffix so.execution left.1) past.1
    s g left.2.1 past.2 r
    (by rw [left.2.2.1]; exact record)

/-- A strand that waits is at no row, so `plain` asks nothing of it. -/
theorem previous_opening {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m)
    (covered : RunsCovered) {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env entryStart received m prior) {s : StrandId}
    (plain : ∀ g, Ready m s g → g.point.caller = none) {f : Frame SourcePt} {x : String} {pos : SPos} {p : Place}
    (placed : (R.reading src m prior s f).place (referentName (binderName x pos)) = some p) :
    p = Place.binding f.readAct (referentName (binderName x pos)) ∨ ∃ o, p = ⟨.state o, []⟩ := by
  have declared : declaredInBody (binderName x pos) = true := by
    unfold declaredInBody binderName
    rw [List.contains_iff_mem, String.toList_append, String.toList_append]
    exact List.mem_append_left _ (List.mem_append_right _ (by decide +kernel))
  let rec? := recordOf R src (m :: prior) s f.readAct
  change placesAt ((rec?.map (·.entry)).getD m.store) ((rec?.map (·.opened)).getD [])
    f.readAct referentBinding (referentName (binderName x pos)) = some p at placed
  unfold placesAt at placed
  rw [referentBinding_referentName] at placed
  cases hit : rec? with
  | none =>
    rw [hit] at placed
    simp [declared] at placed
    exact .inl placed.symm
  | some r =>
    have all := recorded_states h covered so plain hit
    simp only [hit, Option.map_some, Option.getD_some, declared, ↓reduceIte] at placed
    split at placed
    · rename_i q found
      cases placed
      exact .inr (all _ _ found)
    · exact .inl (Option.some.inj placed).symm

end Kernel.DescribeProof.WaitingCuts
