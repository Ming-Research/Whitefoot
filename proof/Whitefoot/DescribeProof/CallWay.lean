module

public import Whitefoot.DescribeProof.BodyKept
public import Whitefoot.DescribeProof.EdgeArrivals
public import Whitefoot.DescribeProof.Forms.EdgeEnd

/-!
# From the caller's continuation to its next arrival (part L8, #2187)

The result of a body or of a join is taken at the continuation. Only scope
ends can remain for the transfers past invariants, a loop header and a join.
The same argument as for a row without a call carries the arrival along those
transfers. A body or join resumes in the newest machine's view. An
operation can also leave scopes, so its moment may precede cleanup.
-/

@[expose] public section


namespace Kernel.DescribeProof.Arrivals

open ReadyArrivalsProof StrandLocal Others StateProof FormsProof _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}

/-- What the acts taking a result leave at the continuation, whose state is
`S`. The machine need only match the store on roots still read after the
leavings. Hidden slots are compared with the machine directly, since the
arrival need not hold them. -/
structure TakenAt (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (S : State (R.setting src)) (gone : List (Act (R.setting src)))
    (b : ArrivalAt (R.setting src)) (out : SValuation → Prop) (t : MomentView) (ends : List Root) : Prop where
  leaves : ∀ rest, List.Perm rest gone → ∃ last, LeavesIn f.readAct t.trace ends S rest b last
  holds : Reader.holdsAt S t.store b = true
  same : SameOn (ReadUnder (S.applyAll gone) b) b.store m.store
  versions : ∀ v, out v → CoversUnder (R.setting src) S b v →
    versionsFollow (R.setting src) (S.applyAll gone) v b = true
  slots : ∀ v, out v → CoversUnder (R.setting src) S b v →
    slotsAgree (R.setting src) S v (R.reading src m prior s f) f.readAct
      (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) f.point f.act) f.point
        f.readAct) = true

/-- A body return or a join leaves no pending scope ends. -/
abbrev TakenResult (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (S : State (R.setting src)) (gone : List (Act (R.setting src)))
    (b : ArrivalAt (R.setting src)) (out : SValuation → Prop) : Prop :=
  TakenAt R src m prior s f S gone b out m.view []

/-- Where a root holds a reference at its own binding, the machine
records that binding even when the arrival agrees on only some roots. -/
theorem placed_refs_of_get {σ : StateSetting} {S : State σ} {b : ArrivalAt σ} {act : ActId}
    {store : Store} {t : History}
    (logged : ExitHistory.Logged store t)
    (placed : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → b.store.get? p = store.get? p)
    (whole : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → ∀ h, store.get? p = some h →
      h.targets.isNone = false → p = .binding act r.1) :
    RefsLast S act t b := by
  intro r mem p place h held refers
  have there : store.get? p = some h := (placed r mem p place).symm.trans held
  obtain rfl := whole r mem p place h there refers
  refine ⟨rfl, fun _ => ?_⟩
  cases targets : h.targets with
  | none => rw [targets] at refers; cases refers
  | some ts =>
    obtain ⟨i, _, last, _⟩ := logged (.binding act r.1) h ts there targets
    exact ⟨i, last⟩

theorem placed_refs {σ : StateSetting} {S : State σ} {b : ArrivalAt σ} {act : ActId}
    {store : Store} {t : History} {Z : Root → Prop}
    (logged : ExitHistory.Logged store t) (same : SameOn Z b.store store)
    (placed : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → Z p.root)
    (whole : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → ∀ h, store.get? p = some h →
      h.targets.isNone = false → p = .binding act r.1) :
    RefsLast S act t b := by
  exact placed_refs_of_get logged (fun r mem p loc => (same.get? p.path (placed r mem p loc)).symm) whole

/-- When the machine has performed the result writes, its own trace
accounts for the last binding of each remaining reference. A leaving
postponed to the walk is of a name no valid reference selects. -/
theorem taken_result {S : State (R.setting src)} {gone : List (Act (R.setting src))}
    {b : ArrivalAt (R.setting src)} {out : SValuation → Prop} {Z : Root → Prop}
    (reads : ReadsTrace (R.setting src) (R.history src))
    (history : ∀ r ∈ S.roots, (R.setting src).refValid b.history (.binding f.readAct r.1) =
      refValid m.trace (.binding f.readAct r.1))
    (logged : ExitHistory.Logged m.store m.trace)
    (same : SameOn Z b.store m.store) (constants : ∀ k, Z (.constant k))
    (placed : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → Z p.root)
    (whole : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → ∀ h, m.store.get? p = some h →
      h.targets.isNone = false → p = .binding f.readAct r.1)
    (within : ∀ x h, m.store.get? (Place.binding f.readAct x) = some h →
      refValid m.trace (.binding f.readAct x) = true → ∀ q ∈ heldPlaces h, Z q.root)
    (left : ∀ a ∈ gone, ∃ x, a = .leave x ∧ b.place x = some (.binding f.readAct x) ∧
      OwnUnselected m.trace f.readAct (.binding f.readAct x))
    (versions : ∀ v, out v → CoversUnder (R.setting src) S b v →
      versionsFollow (R.setting src) (S.applyAll gone) v b = true)
    (slots : ∀ v, out v → CoversUnder (R.setting src) S b v →
      slotsAgree (R.setting src) S v (R.reading src m prior s f) f.readAct
        (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) f.point f.act) f.point
          f.readAct) = true) :
    TakenResult R src m prior s f S gone b out := by
  have refs : RefsLast S f.readAct m.trace b := placed_refs logged same placed whole
  have valid : Reader.validAt S f.readAct m.trace [] b = true :=
    leaves_first history
      fun _ mem => absurd (mem_ended.mp mem).1 List.not_mem_nil
  have all : AllLeave gone := fun a mem => (left a mem).imp fun _ h => h.1
  refine ⟨fun rest perm => leaves_chain_own reads rest valid refs ?_, ?_, sameOn_fewer same ?_, versions, slots⟩
  · intro a mem
    obtain ⟨x, eq, place, away⟩ := left a (perm.mem_iff.mp mem)
    exact ⟨x, eq, place, .inr away⟩
  · refine holds_of_same (a := b) (Z := Z) ⟨fun r hr => (same.root r hr).symm, fun a x hx => (same.act a x hx).symm⟩
      fun r mem _ p place => ⟨placed r mem p place, ?_⟩
    intro h there ok q hq
    have refers : h.targets.isNone = false := by
      cases h with
      | owned _ => cases hq
      | ref | range => rfl
    obtain rfl := whole r mem p place h there refers
    exact within r.1 h there ((history r mem).symm.trans ok) q hq
  · rintro _ (⟨k, rfl⟩ | ⟨r, mem, p, place, rfl⟩)
    · exact constants k
    · exact placed r (leaves_roots all r mem) p place

/-- The state at the continuation includes the acts that receive the
result. Formation checks those acts against the state after the call. -/
theorem continuation_formed (accepts : R.Accepts src) (reads : R.Reads src) (known : CodeKnown R src)
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a args) :
    R.stateAt src q = some ((callContinuation (R.setting src) (st.applyAll before) info).applyAll after).readMeasures ∧
      st.actsFormed before = true ∧ info.formedIn (st.applyAll before) = true ∧
      (callContinuation (R.setting src) (st.applyAll before) info).actsFormed after = true := by
  have state : R.stateAt src q =
      some ((callContinuation (R.setting src) (st.applyAll before) info).applyAll after).readMeasures := by
    rcases stated_or_stays accepts reads q with ⟨T, there⟩ | loop
    · obtain ⟨rule, madeRule, eq⟩ := Option.map_eq_some_iff.1 (state_made known.formed.1 there)
      have base := at_.state
      unfold Reader.stateAt at base
      rw [at_.into] at madeRule
      simp only [transferRule, base, Option.map_some, Option.some.injEq] at madeRule
      subst madeRule
      subst eq
      exact there
    · rw [at_.into] at loop
      cases loop
  obtain ⟨_, _, formed⟩ := formed_nexts known.formed state
  have base := at_.state
  unfold Reader.stateAt at base
  rw [at_.into] at formed
  simp only [Into.formedIn, base, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
  exact ⟨state, formed.1.1, formed.1.2, formed.2⟩

/-- After a call or join the walk starts at the point of the call,
after the acts taking the result. Its last arrival agrees with the reading of
the frame, including the input chosen at a join. -/
theorem call_way {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (closed : (R.symbolic src).opens (PointReading.statement g.point) = [])
    {t : MomentView} {ends : List Root} (moment : R.Moment src m prior s f t ends)
    {fn : SourceFn} (hf : fn ∈ (R.source src).fns) {e : SymEdge (R.setting src)}
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (source : e.src = g.point) (dst : e.dst = f.point)
    {c : SymCall (R.setting src)} (called : e.call = some c)
    {st : State (R.setting src)} {inputs args out : SValuation → Prop} {a1 a2 b : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a1 args)
    (kept : a1.sameBut a2) (clean : a2.saved = none) {result : RootEntry (R.setting src).toRelSetting}
    (taken : ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll e.acts) c.info)
      (walkLeaves e c.after).2 a2 b (FromCall (st.applyAll e.acts) c.info a1 a2 result.held args) out)
    (same : a2.sameBut b)
    (landed : TakenAt R src m prior s f
      (((callContinuation (R.setting src) (st.applyAll e.acts) c.info).applyAll (walkLeaves e c.after).2).readMeasures)
      (walkLeaves e c.after).1 b out t ends)
    (endsKept : ∀ T, R.stateAt src (SPt.of f.point) = some T →
      let S := ((callContinuation (R.setting src) (st.applyAll e.acts) c.info).applyAll (walkLeaves e c.after).2).readMeasures
      ∀ x ∈ (S.applyAll (walkLeaves e c.after).1).roots, Root.binding f.readAct x.1 ∈ ends →
        ∃ ver, (x.1, ver) ∈ T.roots) :
    WayOn R src m prior s f e.callPoint (st.applyAll e.acts) c.info (walkLeaves e c.after).2 a1 args a2 result := by
  obtain ⟨b, out, unmarked, taken, same, landed⟩ :
      ∃ (z : ArrivalAt (R.setting src)) (less : SValuation → Prop), z.saved = none ∧
        ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll e.acts) c.info)
          (walkLeaves e c.after).2 a2 z (FromCall (st.applyAll e.acts) c.info a1 a2 result.held args) less ∧
        a2.sameBut z ∧ TakenAt R src m prior s f
          (((callContinuation (R.setting src) (st.applyAll e.acts) c.info).applyAll (walkLeaves e c.after).2).readMeasures)
          (walkLeaves e c.after).1 z less t ends := by
    obtain ⟨less, run, fewer⟩ := FormsProof.taken_unmarked taken clean
    refine ⟨b.unmark, less, rfl, run, same, fun rest perm => ?_, landed.holds, landed.same,
      fun v hv => landed.versions v (fewer v hv), fun v hv => landed.slots v (fewer v hv)⟩
    obtain ⟨last, left⟩ := landed.leaves rest perm
    exact ⟨last.unmark, FormsProof.leavesIn_unmark left⟩
  let S := ((callContinuation (R.setting src) (st.applyAll e.acts) c.info).applyAll (walkLeaves e c.after).2).readMeasures
  have stays := stated_or_stays h.accepts h.reads
  have state : R.stateAt src e.callPoint = some S := (continuation_formed h.accepts h.reads known at_).1
  have route := (call_route h.accepts h.reads hf live called).2
  rw [source, dst] at route
  obtain ⟨gone, perm, legs⟩ := route_legs route [] (walkLeaves e c.after).1 rfl
    fun _ mem => absurd mem List.not_mem_nil
  obtain ⟨last, left⟩ := landed.leaves gone perm
  have all := leavesIn_all left
  have whole := leaves_perm perm all S
  have placeB : b.place = (R.reading src made earlier s g).place :=
    same.2.1.trans (kept.2.1.trans at_.place)
  have placed : Reader.bindingsPlaced S f.readAct b = true := by
    refine List.all_eq_true.2 fun r _ => ?_
    show ((referentBinding r.1).isSome || b.place r.1 == some (.binding f.readAct r.1)) = true
    cases ref : referentBinding r.1 with
    | some _ => rfl
    | none =>
      rw [placeB, reading_place ref, row.own]
      simp
  obtain ⟨used, took, to_, records, tookThere, carried⟩ := legs_way (act := f.readAct) (t := t) (ends := ends)
    known.laws known.formed known.states parts stays legs state (.nil S b out) left placed landed.holds
    (fun T stateT x mem ended => by
      change x ∈ (S.applyAll gone).roots at mem
      rw [whole] at mem
      exact endsKept T stateT x mem ended)
    (fun v hv cover => by
      change versionsFollow _ (S.applyAll gone) v b = true
      rw [whole]
      exact landed.versions v hv cover) unmarked
  -- The activation kept its record until it resumed at this point.
  have exPrior : Execution (R.started src start received) env prior := by
    cases prior with
    | nil => exact absurd (List.suffix_nil.mp row.before) (List.cons_ne_nil _ _)
    | cons m0 before => exact (execution_tail ex).2
  obtain ⟨r, record, lastPoint, recordMade⟩ := record_left exPrior
    (show LeftFrom prior s f.readAct made earlier g from ⟨row.before, row.ready, row.own, row.last⟩)
  have plainF := ready_plain (h.runsAt free (newest_reached ex)) ready
  have plainG := ready_plain (h.runsAt free (newest_reached (execution_suffix prior made earlier exPrior row.before))) row.ready
  have statementG := (SourcePt.reading_plain plainG).2.1
  obtain ⟨r', record', entry', opened', took'⟩ := record_step ex arrives record lastPoint statementG
    (SourcePt.reading_plain plainF).2.1
  have before : recordOf R src (made :: earlier) s g.readAct = some r := by
    rw [row.own]
    exact recordMade
  rw [statementG] at closed
  rw [closed] at opened'
  obtain ⟨entryM, places⟩ := places_opened row.own before record' entry' opened' (place := fun _ => none)
    (fun _ mem => absurd mem List.not_mem_nil) (fun _ mem => absurd mem List.not_mem_nil)
  have placeM : (R.reading src m prior s f).place = b.place := by
    funext x
    simp [placeB, places x]
  have entryB := same.1.trans (kept.1.trans at_.entry)
  have tookB := same.2.2.1.trans (kept.2.2.1.trans at_.took)
  have tookM : (R.reading src m prior s f).took = took := by
    funext j
    rw [(reading_record record').2.2 j]
    exact took_there records tookThere (fun k => by rw [tookB]; exact (reading_record before).2.2 k) took' j
  -- Only the history and the selected input change along the way.
  obtain ⟨T, stateT, narrow⟩ := legs_narrows known.laws known.formed known.states stays legs state all
  obtain ⟨hist, rfl⟩ : ∃ hist, last = { b with history := hist } := ⟨last.history, leavesIn_same left⟩
  have constants : ConstantsKept (R.setting src).toRelSetting b.store m.store := fun x _ _ _ =>
    (landed.same.root (.constant x) (.inl ⟨x, rfl⟩)).symm
  have under : ∀ U, stateAt (R.symbolic src) (R.derives src) (SPt.of f.point) = some U → ∀ x ∈ U.roots,
      ∀ p, b.place x.1 = some p → ReadUnder (S.applyAll (walkLeaves e c.after).1) b p.root := by
    intro U atU x mem p atP
    obtain rfl := Option.some.inj (stateT.symm.trans atU)
    obtain ⟨ver, root⟩ := narrow.roots x mem
    rw [← whole]
    exact .inr ⟨(x.1, ver), root, p, atP, rfl⟩
  have entry := entryM.trans entryB.symm
  obtain ⟨settles, _, follows⟩ := SitePlaces.kept_reading (c := R.symbolic src) (derives := R.derives src)
    (q := SPt.of f.point) (Z := ReadUnder (S.applyAll (walkLeaves e c.after).1) b)
    (a := { b with history := hist, took := took }) (a' := R.reading src m prior s f) (inputs := to_)
    (known.states _) entry placeM tookM landed.same constants under
  refine ⟨b, out, _, to_, taken, same.2.2.1, ⟨_, _, moment, carried.way⟩, same.1, same.2.1, settles.2.2,
    follows carried.versions, ?_⟩
  intro U atU v hv cover
  obtain rfl := Option.some.inj (stateT.symm.trans atU)
  by_cases headed : (Formed.headerOf e.passed).isSome = true
  · rw [read_ready (h.runsAt free (newest_reached ex)).toLandsAt ready, header_slots h.reads hf live headed dst f.act]
    rfl
  · have cover' := covers_back (Z := ReadUnder (S.applyAll (walkLeaves e c.after).1) b)
      (a := { b with history := hist, took := took }) (a' := R.reading src m prior s f)
      (known.states _ _ stateT) entry placeM tookM landed.same constants cover (under T stateT)
    obtain ⟨u, hu, coverU, names⟩ := carried.back T stateT v hv cover'
    exact slots_back (fun _ => rfl) (names headed) (landed.slots u hu coverU)

end Kernel.DescribeProof.Arrivals
