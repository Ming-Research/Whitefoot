module

public import Whitefoot.DescribeProof.ArrivalReads
public import Whitefoot.DescribeProof.CallPoints
public import Whitefoot.DescribeProof.Continued
public import Whitefoot.DescribeProof.Entries
public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.Forms.Unmarked
public import Whitefoot.DescribeProof.GuardPassed
public import Whitefoot.DescribeProof.Moments
public import Whitefoot.DescribeProof.SiteRows
public import Whitefoot.DescribeProof.StartedCalls

/-!
# From the edge a step took to the strand's next arrival (part L8, #2026)

`FormsReachEdges` gives at the step of a row the edge it took
(`Reader.EdgeTakenBy`). The strand's next arrival is reached by the way of that
edge (`reached_of_edge`): the acts of the edge lead from the reading of the
machine that ran the row to an arrival there, the leavings are taken over the
invariants, the header and the join the edge passes (`legs_way`), and what the
last state reads is what the machine at the arrival holds, as the strand came to
no row between.

`edgesReachArrivals` puts this together with where the strand is between the
two machines: it goes on at once (`store_since`), waits for the contexts it
started (`joined_since`), or waits at the guard of an atomic statement, whose
edge is then taken from the machine that tested it (`guard_entered`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.Arrivals

open ReadyArrivalsProof StrandLocal Others StateProof FormsProof _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {s : StrandId}

/-! ## The machine an activation left last -/

section Left

variable {P : Type} [PointReading P] {ms : List (Machine P)} {act : ActId}

theorem left_same {made made' : Machine P} {earlier earlier' : List (Machine P)} {f f' : Frame P}
    (h : LeftFrom ms s act made earlier f) (h' : LeftFrom ms s act made' earlier' f') :
    made :: earlier = made' :: earlier' ∧ f = f' := by
  have size : earlier.length = earlier'.length := by
    rcases Nat.lt_trichotomy earlier.length earlier'.length with lt | eq | lt
    · exact absurd h'.2.1 (h.2.2.2 made' earlier' h'.1 lt f' h'.2.2.1)
    · exact eq
    · exact absurd h.2.1 (h'.2.2.2 made earlier h.1 lt f h.2.2.1)
  have whole : made :: earlier = made' :: earlier' :=
    (List.suffix_of_suffix_length_le h.1 h'.1 (by simp [size])).eq_of_length (by simp [size])
  refine ⟨whole, ?_⟩
  obtain ⟨rfl, _⟩ := List.cons.inj whole
  exact ready_frame h.2.1 h'.2.1

/-- It is the last one of a shorter execution that has it. -/
theorem left_within {made : Machine P} {earlier ms' : List (Machine P)} {f : Frame P}
    (h : LeftFrom ms s act made earlier f) (sub : ms' <:+ ms) (since : (made :: earlier) <:+ ms') :
    LeftFrom ms' s act made earlier f :=
  ⟨since, h.2.1, h.2.2.1, fun n rest sub' => h.2.2.2 n rest (sub'.trans sub)⟩

end Left

/-- The activation's record since the machine it left last is the one it has
there, whose last point is the one it stood at. -/
theorem record_left {ms : List (Machine SourcePt)} {act : ActId} (ex : Execution (R.started src start received) env ms)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    (left : LeftFrom ms s act made earlier g) :
    ∃ r, recordOf R src ms s act = some r ∧ r.last = g.point ∧ recordOf R src (made :: earlier) s act = some r := by
  cases ms with
  | nil => exact absurd (List.suffix_nil.mp left.1) (List.cons_ne_nil _ _)
  | cons m before =>
    obtain ⟨r, record⟩ := record_of_ready (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) before m ex made earlier s g left.1 left.2.1
    rw [left.2.2.1] at record
    obtain ⟨made', earlier', g', left', point, record'⟩ := left_from (joinOf := (R.symbolic src).joinOf)
      (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) before m ex s act r record
    obtain ⟨whole, rfl⟩ := left_same left left'
    obtain ⟨rfl, rfl⟩ := List.cons.inj whole
    exact ⟨r, record, point.symm, record'⟩

/-! ## The run at the row -/

/-- A walk that stands at the reading of a machine at which the strand executes a
row next or waits at a guard reaches that reading. -/
theorem walked_at {n : Machine SourcePt} {later : List (Machine SourcePt)} {g : Frame SourcePt}
    {inputs : SValuation → Prop}
    (h : R.StandingWalk src n later s g.readAct (SPt.of g.point) (R.reading src n later s g) inputs)
    (there : Ready n s g ∨ Reader.WaitsAtGuard n s g) :
    R.Walked src s g.readAct (n :: later) (SPt.of g.point) (R.reading src n later s g) inputs := by
  obtain ⟨a0, walked, same | ⟨_, _, _, _, took, settles, valid⟩⟩ := h
  · rw [same]
    exact walked
  · exact .settles n later g a0 inputs walked there rfl settles valid took

/-- The first acts of an edge are formed in the state they are taken from. -/
theorem legs_formed (laws : StateLaws (R.setting src))
    (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (wf : ∀ p st, R.stateAt src p = some st → st.WellFormed = true)
    (stays : ∀ q, (∃ T, R.stateAt src q = some T) ∨ SymCode.into (R.symbolic src) q = .step q []) {H : Prop}
    {End : List (String × Nat) → Prop} {p d : SPt} {made gone : List (Act (R.setting src))}
    (legs : Legs (R.symbolic src) H End p made gone d) {st : State (R.setting src)}
    (state : R.stateAt src p = some st) : st.actsFormed made = true := by
  have one : ∀ {q : SPt} {now : List (Act (R.setting src))}, TransfersInto (R.symbolic src) p (made ++ now) q →
      st.actsFormed made = true := by
    intro q now enters
    obtain ⟨T, there⟩ := enters_stated stays state enters
    have all := (enters_wellFormed laws formed wf state there enters).1
    rw [FormsProof.actsFormed_append, Bool.and_eq_true] at all
    exact all.1
  cases legs with
  | last _ _ _ _ _ enters _ _ _ => exact one enters
  | via _ _ _ _ _ _ _ enters _ _ _ _ _ => exact one enters

/-- Only a row beginning an atomic statement can open roots. -/
theorem closed_row {w : Witness R} {permits : HostPermits} (h : StaticPremises w permits src env start received)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src m prior s g strand fn s0 st0 inputs) {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt}
    (row : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) m.store [] = .ok store events ctl)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (other : ∀ o hd next, ctl ≠ .atomicBegin o hd next) :
    (R.symbolic src).opens g.point = [] := by
  apply Opening.opens_away h.reads here.mem here.named
  intro kind phase
  unfold Formed.prodAt at kind
  rw [here.stands] at kind
  have atomicKind : s0.stmt.prod = "atomic_stmt" := Option.some.inj kind
  rcases here.row row ordinary with at_ | ⟨header, _⟩
  · rw [at_] at row
    obtain ⟨_, ⟨o, hd, next, control, _⟩, _⟩ :=
      Began.binds_ran here.reach_plain (Began.atomicRow_binds here.fn_ here.caller here.stands atomicKind phase) row
    exact other o hd next control
  · omega

/-! ## The way of an edge to the next arrival -/

/-- The entry, opened states and ordered join inputs recorded on arriving from a
statement, whether its row called a function or went on directly. -/
theorem record_step {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {f : Frame SourcePt}
    (arrives : Reader.Arrives (m :: prior) s f) {r : ArrivalRecord SourcePt}
    (record : recordOf R src prior s f.readAct = some r) {p : SourcePt} (last : r.last = p)
    (statementG : PointReading.statement p = p) (statementF : PointReading.statement f.point = f.point) :
    ∃ r', recordOf R src (m :: prior) s f.readAct = some r' ∧ r'.entry = r.entry ∧
      r'.opened = openedAfter m.store f.readAct ((R.symbolic src).opens p) r.opened ∧
      r'.took = (R.symbolic src).joinOf.record (R.symbolic src).preds p f.point r.took := by
  obtain ⟨r', record', entry', opened'⟩ := record_after ex (arrives_any arrives) record
  obtain ⟨r'', record'', took'⟩ := SiteSteps.member_record ex arrives record (by
    unfold joinPoint
    rw [statementF]
    split <;> rfl)
  obtain rfl := Option.some.inj (record''.symm.trans record')
  rw [statementF, last, statementG] at took'
  rw [last, statementG] at opened'
  exact ⟨_, record', entry', opened', took'⟩

/-- The arrival after the step that took an edge is reached by the way of that
edge. `n` is the machine whose reading the edge was taken from: the one that ran
the row of the frame `g`, or the one that tested the guard at which the strand
waited since. `m1` is the machine after the step, whose strand `st1` goes on by
the frame `g1`, and `m` the one at the arrival, whose store has what that of
`m1` has at each root the strand can read (`kept`). An edge opening roots arrives immediately (`begun`). -/
theorem reached_of_edge {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : StaticPremises w permits src env start received) (covered : RunsCovered) (known : CodeKnown R src)
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q) {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior))
    {f : Frame SourcePt} (ready : Ready m s f) (plainF : f.point.caller = none) (arrives : Reader.Arrives (m :: prior) s f) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} (left : LeftFrom prior s f.readAct made earlier g)
    (actF : f.readAct = f.act) (mine : f.readAct.1 = s) (plainG : g.point.caller = none)
    (within : ∀ u ∈ m :: prior, HoldsWithin u.store)
    {n : Machine SourcePt} {later : List (Machine SourcePt)} (sub : (n :: later) <:+ prior)
    (since : (made :: earlier) <:+ (n :: later)) (there : Ready n s g ∨ Reader.WaitsAtGuard n s g)
    {g1 : Frame SourcePt} {m1 : Machine SourcePt} {st1 : Strand SourcePt} {t : MomentView} {ends : List Root}
    {inputs : SValuation → Prop} (point : g1.point = f.point) (act : g1.act = f.act) (readAct : g1.readAct = f.readAct)
    (edge : R.EdgeTakenBy src n later s g g1 m1 st1 t ends inputs) (moment : R.Moment src m prior s f t ends)
    (begins : R.Begins src m prior s f (SPt.of g.point) (R.reading src n later s g) inputs)
    (apart : ∀ o, o ∉ st1.holding → ∀ state, R.stateAt src (SPt.of f.point) = some state →
      storeRootApart state (R.reading src m prior s f) (.state o) = true)
    (kept : SameOn (Readable ActOrder.machine.home s st1.holding) (m1.store.emptied st1.owedPlaces) m.store)
    (begun : (R.symbolic src).opens g.point = [] ∨ m1 = m) :
    R.ReachedFrom src m prior s f (SPt.of g.point) := by
  obtain ⟨fn, e, st0, first, gone, a, out, found, among, dst, call, exit_, state, standing, started, gives, split,
    taken, scopes, _, holds, leaves, endsKept, placeKept, opened, same, after⟩ := edge
  -- The arrival saves nothing: a header on the way asks it.
  obtain ⟨a, out, unmarked, gives, taken, holds, leaves, placeKept, opened, same, after⟩ :
      ∃ (b : ArrivalAt (R.setting src)) (less : SValuation → Prop), b.saved = none ∧
        R.StartGives src n s g (st0.applyAll e.acts) less ∧
        ActsTaken (R.setting src) st0 first (R.reading src n later s g) b inputs less ∧
        Reader.holdsAt (st0.applyAll first) t.store b = true ∧
        (∀ gone' : List (Act (R.setting src)), gone'.Perm gone →
          ∃ c, LeavesIn g1.readAct t.trace ends (st0.applyAll first) gone' b c) ∧
        (∀ r, e.opens.any (·.1 == r) = false → b.place r = (R.reading src n later s g).place r) ∧
        (∀ r ∈ e.opens, ∃ o ∈ st1.holding, b.place r.1 = some { root := .state o, path := [] } ∧
          referredPlace m1.store g1.readAct r.2 = b.place r.1) ∧
        StrandLocal.SameOn (ReadUnder (st0.applyAll e.acts) b) b.store (m1.store.emptied st1.owedPlaces) ∧
        ∀ v, less v → CoversUnder (R.setting src) (st0.applyAll first) b v →
          let b1 := { b with store := m1.store.emptied st1.owedPlaces }
          versionsFollow (R.setting src) (st0.applyAll e.acts) v b1 = true ∧
            slotsAgree (R.setting src) (st0.applyAll e.acts) v b1 g1.readAct
              (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
                (Code.rowAt (R.code src) g1.point g1.act) g1.point g1.readAct) = true := by
    obtain ⟨less, run, fewer⟩ := taken_unmarked taken rfl
    refine ⟨a.unmark, less, rfl, ?_, run, holds, fun gone' perm => ?_, placeKept, opened, same,
      fun v hv cover => after v (fewer v hv) cover⟩
    · intro strand store events entry args dest next rel there row acts info start y x h named passed v hv
      exact gives strand store events entry args dest next rel there row acts info start y x h named passed v (fewer v hv)
    · obtain ⟨c, left⟩ := leaves gone' perm
      exact ⟨c.unmark, leavesIn_unmark left⟩
  have own : g.readAct = f.readAct := left.2.2.1
  have exn := execution_suffix (m :: prior) n later ex (sub.trans (List.suffix_cons _ _))
  have statementF : PointReading.statement f.point = f.point := (SourcePt.reading_plain plainF).2.1
  have statementG : PointReading.statement g.point = g.point := (SourcePt.reading_plain plainG).2.1
  -- The way of the edge, by its transfers.
  obtain ⟨hf, source, live⟩ := edge_live h.accepts h.reads plainG state found among exit_
  have named : g.point.fn = fn.name := by
    have eq : fn.name = g.point.fn := by simpa using List.find?_some found
    exact eq.symm
  have route := edge_route h.accepts h.reads hf live call
  rw [source, dst, point] at route
  obtain ⟨gone', perm, legs⟩ := route_legs route first gone split scopes
  obtain ⟨b, leftIn⟩ := leaves gone' perm
  rw [readAct] at leftIn
  have all := leavesIn_all leftIn
  have stays := stated_or_stays h.accepts h.reads
  have walked := walked_at standing there
  obtain ⟨wf, fold, v0, hv0, cv0⟩ := taken_covers covered R src h.accepts h.reads h.laws h.sound
    (legs_formed known.laws known.formed known.states stays legs state) state (traced_run walked.traced) taken
  have whole : st0.applyAll e.acts = (st0.applyAll first).applyAll gone' := by
    rw [split, State.applyAll_append]
    exact (leaves_perm perm all _).symm
  have basis : basisContradictory (R.setting src) ((st0.applyAll first).applyAll gone') = false :=
    StateProof.JoinCovered.basis_kept known.laws (leaves_wellFormed all wf) (leaves_covers all cv0)
      (constantsInStore_stores fold rfl rfl)
  obtain ⟨_, entryA, tookA, _⟩ := acts_back taken ⟨v0, hv0, cv0⟩
  -- The roots the edge opens.
  obtain ⟨f0, hf0, named0, s0, stands, _⟩ := point_edge h.accepts h.reads plainG state
  obtain rfl : f0 = fn := same_of_nodup_map h.reads.functionKeys f0 hf0 fn hf (named0.symm.trans named)
  obtain ⟨opensE, kindE⟩ := opens_same h.accepts h.reads plainG state hf named stands among
  have placed : Reader.bindingsPlaced (st0.applyAll first) f.readAct a = true := by
    refine List.all_eq_true.2 fun r _ => ?_
    show ((referentBinding r.1).isSome || a.place r.1 == some (.binding f.readAct r.1)) = true
    cases ref : referentBinding r.1 with
    | some _ => rfl
    | none =>
      have off : e.opens.any (·.1 == r.1) = false := by
        refine Bool.eq_false_iff.2 fun hit => ?_
        obtain ⟨t, mem, eq⟩ := List.any_eq_true.1 hit
        have name := kindE t mem
        rw [eq_of_beq eq, ref] at name
        cases name
      rw [placeKept _ off, reading_place ref, own]
      simp
  -- The way.
  obtain ⟨used, took, to_, records, tookThere, carried⟩ := legs_way (act := f.readAct) (t := t) (ends := ends)
    known.laws known.formed known.states parts stays legs state taken leftIn placed holds
    (fun T stateT x mem ended => by
      rw [← point] at stateT
      rw [← whole] at mem
      rw [← readAct] at ended
      obtain ⟨ver, eq⟩ := Option.isSome_iff_exists.1 (endsKept T stateT x mem ended)
      exact ⟨ver, StateProof.mem_of_lookup _ eq⟩)
    (fun v hv cover => by
      have follows := (after v hv cover).1
      rw [whole] at follows
      refine (versionsFollow_same (Z := ReadUnder (st0.applyAll e.acts) a) (a := a)
        (a' := { a with store := m1.store.emptied st1.owedPlaces }) rfl rfl same (leaves_covers all cover)
        fun r mem p at_ => ?_).symm.trans follows
      rw [whole]
      exact .inr ⟨r, mem, p, at_, rfl⟩) unmarked
  -- The record.
  have exPrior : Execution (R.started src start received) env prior := by
    cases prior with
    | nil => exact absurd (List.suffix_nil.mp left.1) (List.cons_ne_nil _ _)
    | cons m0 before => exact (execution_tail ex).2
  obtain ⟨r, record, last, recordMade⟩ := record_left exPrior left
  obtain ⟨r2, recordN, _, recordMade'⟩ := record_left exn (left_within left sub since)
  obtain rfl := Option.some.inj (recordMade.symm.trans recordMade')
  obtain ⟨r', record', entry', opened', took'⟩ := record_step ex arrives record last statementG statementF
  have recordN' : recordOf R src (n :: later) s g.readAct = some r := by
    rw [own]
    exact recordN
  rw [opensE] at opened'
  have bound : ∀ t ∈ e.opens, ∃ q, referredPlace m.store f.readAct t.2 = some q ∧ a.place t.1 = some q := by
    intro t mem
    rcases begun with shut | eq
    · rw [← opensE, shut] at mem
      cases mem
    obtain ⟨o, _, at_, refers⟩ := opened t mem
    rw [eq, readAct] at refers
    exact ⟨_, refers.trans at_, at_⟩
  obtain ⟨entryM, places⟩ := places_opened own recordN' record' entry' opened' kindE bound
  have placeM : ∀ y, (R.reading src m prior s f).place y = a.place y := by
    intro y
    rw [places y]
    split
    · rfl
    · rename_i miss
      exact (placeKept y (Bool.eq_false_iff.2 miss)).symm
  have tookM : (R.reading src m prior s f).took = took := by
    funext j
    rw [(reading_record record').2.2 j]
    refine took_there records tookThere (fun j => ?_) took' j
    rw [tookA]
    exact (reading_record recordN').2.2 j
  -- What the state at the arrival reads.
  obtain ⟨T, stateT, narrow⟩ := legs_narrows known.laws known.formed known.states stays legs state all
  have keptT : SameOn (ReadUnder T a) a.store m.store := by
    refine (sameOn_fewer same ?_).trans (sameOn_fewer kept ?_)
    · rintro x (⟨k, rfl⟩ | ⟨y, mem, p, at_, root⟩)
      · exact .inl ⟨k, rfl⟩
      · obtain ⟨ver, there'⟩ := narrow.roots y mem
        rw [whole]
        exact .inr ⟨(y.1, ver), there', p, at_, root⟩
    · rintro x (⟨k, rfl⟩ | ⟨y, mem, p, at_, root⟩)
      · exact True.intro
      · rw [← root]
        exact placed_readable within mine (fun o no => apart o no T stateT) y mem p
          ((placeM y.1).trans at_)
  have constants : ConstantsKept (R.setting src).toRelSetting a.store m.store := fun x _ _ _ =>
    (keptT.root (.constant x) (.inl ⟨x, rfl⟩)).symm
  obtain ⟨hist, rfl⟩ : ∃ hist, b = { a with history := hist } := ⟨b.history, leavesIn_same leftIn⟩
  have placedT : ∀ state, stateAt (R.symbolic src) (R.derives src) (SPt.of f.point) = some state → ∀ x ∈ state.roots,
      ∀ p, a.place x.1 = some p → ReadUnder T a p.root := by
    intro state' at' x mem p at_
    obtain rfl := Option.some.inj (stateT.symm.trans at')
    exact .inr ⟨x, mem, p, at_, rfl⟩
  have entryMA : (R.reading src m prior s f).entry = a.entry := entryM.trans entryA.symm
  obtain ⟨settles, _, follows⟩ := SitePlaces.kept_reading (c := R.symbolic src) (derives := R.derives src)
    (q := SPt.of f.point) (Z := ReadUnder T a) (a := { a with history := hist, took := took })
    (a' := R.reading src m prior s f) (inputs := to_) (known.states _) entryMA (funext placeM) tookM keptT constants
    placedT
  refine ⟨R.reading src n later s g, inputs, _, to_, ?_, begins, took_left own record recordN, ⟨t, ends, moment,
    carried.way, ?_⟩, settles, follows carried.versions, ?_⟩
  · obtain ⟨more, eq⟩ := sub.trans (List.suffix_cons m prior)
    rw [← own, ← eq]
    exact walked_later walked more
  · -- The arguments of the calls the activation started.
    intro n' later' g' args acts info start reach
    have sub' := start_before start
    have size : later'.length ≤ earlier.length := Nat.le_of_not_lt fun lt =>
      left.2.2.2 n' later' sub' lt g' start.own start.ready
    have size' := since.length_le
    simp only [List.length_cons] at size'
    by_cases before : later'.length + 2 ≤ (n :: later).length
    · refine .inl ?_
      have started' : ∀ n' later' g' args acts info,
          R.StartRow src (n :: later) s f.readAct n' later' g' args acts info →
          Reader.InReach (n :: later) s f.readAct later' (SPt.of g'.point) →
            R.ArgumentsKept src (SPt.of g.point) inputs info args := by
        rw [← own]
        exact started
      exact started' n' later' g' args acts info
        (start_within start (sub.trans (List.suffix_cons _ _)) before)
        (inReach_within reach (sub.trans (List.suffix_cons _ _)))
    · -- The row the way leaves is the start itself.
      simp only [List.length_cons] at before
      have same' : n' :: later' = n :: later :=
        (List.suffix_of_suffix_length_le sub' sub (by simp only [List.length_cons]; omega)).eq_of_length
          (by simp only [List.length_cons]; omega)
      have one : made :: earlier = n :: later := since.eq_of_length (by simp only [List.length_cons]; omega)
      obtain ⟨rfl, rfl⟩ := List.cons.inj same'
      obtain ⟨rfl, rfl⟩ := List.cons.inj one
      obtain rfl := ready_frame start.ready left.2.1
      have near : Reader.startReach (SPt.of g'.point) (SPt.of f.point) = true := by
        refine reach m prior (List.suffix_refl _) ?_ f ready rfl
        have := sub.length_le
        simp only [List.length_cons] at this
        omega
      obtain ⟨strand, store, events, entry, dest, next, rel, at_, row⟩ := start.row
      obtain ⟨q', b', here, step, valid, goes, names⟩ := carried.first basis
      refine .inr ⟨q', b', here, step, valid, goes, fun y x value named_ passed T' state' v hv => ?_⟩
      refine names x value (fun e' acts' eacts info' st est into next' entering at' => ?_) (fun u hu => ?_)
        T' state' v hv
      · obtain ⟨nodes, each⟩ := known.precede.loops (SPt.of g'.point) acts info start.given (SPt.of g'.point)
          (SPt.of f.point) (.inl rfl) near q' (SPt.of g'.point) e' acts' eacts info' st est into next' (.inl rfl)
          (goes.imp (fun e => e.1) fun e => ⟨.inl e.1, leads_of_way e.2⟩) entering at'
        exact ⟨nodes, each y x named_⟩
      · have value := gives strand store events entry args dest next rel at_ row acts info start.given y x value named_
          passed u hu
        rw [whole, leaves_content all] at value
        exact value
  · -- The hidden slots.
    intro T' state' v hv cover
    obtain rfl := Option.some.inj (stateT.symm.trans state')
    by_cases headed : (Formed.headerOf e.passed).isSome = true
    · have none_ := header_slots h.reads hf live headed (dst.trans point) f.act
      rw [actF, none_]
      rfl
    · have cover' := covers_back (Z := ReadUnder T a) (a := { a with history := hist, took := took })
        (a' := R.reading src m prior s f) (known.states _ _ stateT) entryMA (funext placeM) tookM keptT constants cover
        (placedT T stateT)
      obtain ⟨u, hu, coverU, names⟩ := carried.back T stateT v hv cover'
      have agree := (after u hu coverU).2
      rw [readAct, act, point] at agree
      refine slots_back (fun x => ?_) (fun x value given => ?_) agree
      · exact (kept.get? (r := .binding f.readAct x) [] mine)
      · rw [whole, leaves_content all] at given
        exact names headed x value given

/-! ## Every arrival after a row -/

/-- Evidence about the row or guard and the interval up to the arrival.
The symbolic way and the valuation at its destination are derived below. -/
def ArrivalEdges (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → R.InSource src f.point → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g, LeftFrom prior s f.readAct made earlier g →
      R.lastPoint src prior s f = some g.point → g.point.returnsMember = false → ¬ PassesCall (R.symbolic src) (SPt.of g.point) →
    ∀ st, m.strand? s = some st →
      ∃ n later m1 st1 t ends inputs, (n :: later) <:+ prior ∧ (made :: earlier) <:+ (n :: later) ∧
        (m1 :: n :: later) <:+ (m :: prior) ∧ (Ready n s g ∨ Reader.WaitsAtGuard n s g) ∧
        R.EdgeTakenBy src n later s g f m1 st1 t ends inputs ∧ R.Moment src m prior s f t ends ∧
        R.Begins src m prior s f (SPt.of g.point) (R.reading src n later s g) inputs ∧
        st.holding = st1.holding ∧
        SameOn (Readable ActOrder.machine.home s st1.holding) (m1.store.emptied st1.owedPlaces) m.store ∧
        ((R.symbolic src).opens g.point = [] ∨ m1 = m)

theorem arrivals_of_edges {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (h : StaticPremises w permits src env start received)
    (covered : RunsCovered) (known : CodeKnown R src)
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (ex : Execution (R.started src start received) env (m :: prior))
    (within : ∀ u ∈ m :: prior, HoldsWithin u.store)
    (current : ∀ s f, Ready m s f → (Reader.Arrives (m :: prior) s f → f.point.caller = none) ∧ f.readAct = f.act ∧ f.act.1 = s)
    (previous : ∀ u ys, (u :: ys) <:+ prior → ∀ s g, Ready u s g → g.point.caller = none)
    (keep : OthersKeep R src env m prior) (edges : ArrivalEdges R src m prior) :
    ArrivalsReached R src env start m prior := by
  intro s f ready source arrives p last ordinary nocall
  obtain ⟨made, earlier, g, left, rfl⟩ := last_left ex last
  obtain ⟨plain, act, own⟩ := current s f ready
  obtain ⟨_, st, found, _, _, _, rest, frames⟩ := id ready
  obtain ⟨n, later, m1, st1, t, ends, inputs, sub, since, _, there, edge, moment, begins, holds, kept, begun⟩ :=
    edges s f ready source arrives made earlier g left last ordinary nocall st found
  refine reached_of_edge h covered known parts ex ready (plain arrives) arrives left act (by rw [act]; exact own)
    (previous made earlier left.1 s g left.2.1) within sub since there rfl rfl rfl edge moment begins ?_ kept begun
  rw [← holds]
  exact fun o no => keep.apart s f st rest o found frames no

theorem arrival_edges (covered : RunsCovered) {w : Witness R} {permits : HostPermits}
    {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior)
    (steps : ∀ n later, (n :: later) <:+ prior → StepsTakeEdges R src env start n later) :
    ArrivalEdges R src m prior := by
  intro s f ready _ arrives made earlier g left _ _ nocall st found
  have ex := so.execution
  have plain := arrives_plain h ready arrives
  have coming : ∀ (n : Machine SourcePt) (rest : List (Machine SourcePt)), (n :: rest) <:+ prior → ∀ k : Frame SourcePt,
      Ready n s k → k.readAct = k.act := fun n rest sub k there =>
    read_ready (h.earlier ex sub).toLandsAt there
  have ran := h.earlier ex left.1
  have own : g.act = f.readAct := (coming made earlier left.1 g left.2.1).symm.trans left.2.2.1
  -- The activation comes to no row from there to the arrival.
  have quiet : ∀ n rest, (n :: rest) <:+ prior → (made :: earlier).length ≤ rest.length →
      ∀ k, k.act = g.act → ¬ Ready n s k := fun n rest sub size k same there =>
    left.2.2.2 n rest sub (by simp only [List.length_cons] at size; omega) k
      ((coming n rest sub k there).trans (same.trans own)) there
  obtain ⟨n1, strand, store, events, ctl, sub1, step, live1, running, row, goes⟩ := next_point h ex ready arrives
    left
  have describedMade := so.before _ left.1
  have stepsMade := steps made earlier left.1
  have stepC : stepBy (R.code src) env made s = some n1 :=
    (stepAt_started (R.started src start received) env made (.strand s)).symm.trans step
  have callRow : CallRow R src prior s f.readAct made earlier g strand store events ctl :=
    ⟨left.1, left.2.1, left.2.2.1, left.2.2.2, running, row⟩
  have none1 : NoneTaken n1 := noneTaken_suffix prior m n1 (made :: earlier) ex so.inOrder sub1
  have sourceG := SiteCode.has_of_ran h.contexts.sites (ready_plain ran left.2.1) row
  obtain ⟨strand', fn, s0, st0, inputs0, here⟩ := here_of ran covered describedMade left.2.1 sourceG
  obtain rfl := Option.some.inj (running.symm.trans here.at_)
  have ordinary : ∀ q, ctl = .goto q → q.caller = none := by
    rintro q rfl
    have eq : f.point = q := List.mem_singleton.mp goes
    rw [← eq]
    exact plain
  have closed := closed_row h.static here row ordinary
  obtain ⟨live, stm, foundM, goingM, pendM, modeM, callersM, framesM⟩ := id ready
  have owesNone : ∀ st : Strand SourcePt, st.pending = [] → st.owedPlaces = [] := by
    intro st none_
    rw [owedPlaces_eq, none_]
    rfl
  have sameStrand : st = stm := Option.some.inj (found.symm.trans foundM)
  subst st
  by_cases once : GoesAtOnce ctl
  · -- The strand goes on in the activation, and makes the releases it owes.
    obtain ⟨st1, g1, callers, found1, mode1, frames1, act1, cleans⟩ :=
      runs_after (reached_bare (newest_reached (execution_suffix (m :: prior) made earlier ex
        (left.1.trans (List.suffix_cons m prior))))) left.2.1 running row step once
    obtain ⟨z, foundZ, _, framesZ, holds, _, kept⟩ :=
      store_since (R := w.realized src env start received) found1 mode1 frames1 cleans prior m ex h.landed sub1 live
        fun n rest sub size there => quiet n rest sub size g1 act1 there
    obtain rfl : stm = z := Option.some.inj (foundM.symm.trans foundZ)
    obtain rfl : f = g1 := (List.cons.inj (framesM.symm.trans framesZ)).1
    rw [owesNone stm pendM] at kept
    have goesOn : st1.goesOn = some f := by
      unfold Strand.goesOn
      rw [mode1, frames1]
      rfl
    have edge := stepsMade.goes describedMade s g left.2.1 sourceG nocall n1 st1 f stepC live1 none1 found1 goesOn act1 strand store
      events ctl running row
    have shut := closed (by
      rintro o hd next rfl
      exact once.elim)
    by_cases exits : ∃ names rel next, ctl = .scopeExit names rel next
    · obtain ⟨names, rel, next, rfl⟩ := exits
      have edge : R.EdgeTaken src made earlier s g f n1 st1 (R.leftView src made s f strand.reach store events
          (names.map (Root.binding g.act)) rel) (names.map (Root.binding g.act)) := edge
      rw [own] at edge
      obtain ⟨inputs, edge⟩ := edge
      exact ⟨made, earlier, n1, st1, _, _, inputs, left.1, List.suffix_refl _, sub1,
        .inl left.2.1, edge, .inr ⟨made, earlier, g, strand, store, events, _, callRow, rfl, rfl⟩,
        (.row made earlier g strand store events _ inputs callRow), holds, kept, .inl shut⟩
    · have edge : R.EdgeTaken src made earlier s g f n1 st1 n1.view [] := by
        split at edge
        · exact absurd ⟨_, _, _, rfl⟩ exits
        · exact edge
      obtain ⟨inputs, edge⟩ := edge
      have moment : R.Moment src m prior s f n1.view [] := by
        refine .inr ⟨made, earlier, g, strand, store, events, ctl, callRow, ?_⟩
        split
        · exact absurd ⟨_, _, _, rfl⟩ exits
        · exact once.elim
        · exact ⟨rfl, n1, made :: earlier, sub1, Nat.lt_succ_self _, ⟨st1, f, callers, found1, mode1, frames1, rfl⟩,
            fun _ _ _ gt lt => absurd (Nat.lt_succ_iff.mp lt) (Nat.not_le_of_lt gt), rfl⟩
      exact ⟨made, earlier, n1, st1, _, _, inputs, left.1, List.suffix_refl _, sub1,
        .inl left.2.1, edge, moment, (.row made earlier g strand store events _ inputs callRow), holds, kept,
        .inl shut⟩
  · cases ctl with
    | goto => exact absurd True.intro once
    | scopeExit => exact absurd True.intro once
    | start => exact absurd True.intro once
    | create => exact absurd True.intro once
    | share => exact absurd True.intro once
    | close =>
      -- The supplied close can deliver a state later. A plain source row
      -- cannot issue that control (Control.Settled).
      have run : RunningFrame (R.started src start received) env made s strand g := by
        obtain ⟨live, st, found, _, pending, mode, rest⟩ := left.2.1
        obtain rfl := Option.some.inj (running.symm.trans found)
        exact ⟨ran.reaches, live, running, pending, mode, rest⟩
      exact False.elim (PlainPoints.rows_plain (c := R.started src start received) (sourceJudged h.accepts) h.contexts.sites
        (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once ran.noLaunch s strand g _ _ _ run
        (.inl (ready_plain ran left.2.1)) row)
    | input => exact absurd True.intro once
    | atomicEnd => exact absurd True.intro once
    | ret => cases goes
    | tail => cases goes
    | endExecution => cases goes
    | call | joinOne | host =>
      rcases here.row row ordinary with source | ⟨_, _, jump⟩
      · rw [source] at row
        exact False.elim (nocall (EntryCalls.row_passes h.accepts h.reads here.caller here.state row))
      · cases jump
    | overlap =>
      obtain ⟨liveMade, y, foundY, _, owes, runs, callers, frames⟩ := left.2.1
      obtain rfl := Option.some.inj (running.symm.trans foundY)
      exact absurd row (never_launches ran liveMade running owes runs frames)
    | join next =>
      -- The strand waits for the contexts it started.
      obtain ⟨st1, callers, found1, mode1, frames1, pend1, _⟩ := waits_after left.2.1 running row step
      obtain ⟨st1', z, found1', foundZ, holds, frame, same, _⟩ := joined_since h ex ready arrives callRow sub1
      obtain rfl := Option.some.inj (found1.symm.trans found1')
      obtain rfl : stm = z := Option.some.inj (foundM.symm.trans foundZ)
      have goesOn : st1.goesOn = some f := by
        unfold Strand.goesOn
        rw [mode1, frames1, frame]
        rfl
      obtain ⟨inputs, edge⟩ : R.EdgeTaken src made earlier s g f n1 st1 n1.view [] :=
        stepsMade.goes describedMade s g left.2.1 sourceG nocall n1 st1 f stepC live1 none1 found1 goesOn (by rw [frame]) strand store
          events _ running row
      refine ⟨made, earlier, n1, st1, _, _, inputs, left.1, List.suffix_refl _, sub1,
        .inl left.2.1, edge,
        (.inr ⟨made, earlier, g, strand, store, events, _, callRow, rfl, n1, sub1, rfl⟩),
        (.row made earlier g strand store events _ inputs callRow), holds, ?_,
        .inl (closed (fun _ _ _ eq => by cases eq))⟩
      rw [owesNone st1 pend1]
      exact same
    | atomicBegin o hd next =>
      -- The strand waits at the guard, and a later machine lets it in.
      obtain ⟨_, st1, callers, found1, going1, pend1, mode1, frames1⟩ :=
        Began.begins_after left.2.1 running row step
      obtain ⟨z, rest, stz, seen, rfl, subZ, _, foundZ, _, pendZ, modeZ, framesZ, _, stepZ, _, _, st2, found2,
        _, _, _, frames2⟩ := guard_entered (R := w.realized src env start received) found1 going1
          pend1 mode1 frames1 ex h.landed sub1 ready quiet
      obtain rfl : stm = st2 := Option.some.inj (foundM.symm.trans found2)
      have frame : f = { g with point := next } := (List.cons.inj (framesM.symm.trans frames2)).1
      have goesOn : stm.goesOn = some f := by
        unfold Strand.goesOn
        rw [modeM, framesM]
        rfl
      have stepsZ := steps z rest (List.suffix_refl _)
      obtain ⟨inputs, _, edge⟩ := stepsZ.enters (so.before _ (List.suffix_refl _)) s g stz callers o hd seen next foundZ
        pendZ modeZ framesZ m stm f
        ((stepAt_started (R.started src start received) env z (.strand s)).symm.trans stepZ) foundM goesOn
      have waits : Reader.WaitsAtGuard z s g := ⟨stz, callers, o, hd, seen, next, foundZ, pendZ, modeZ, framesZ⟩
      have moment : R.Moment src m (z :: rest) s f m.view [] := by
        refine .inr ⟨made, earlier, g, strand, store, events, _, callRow, rfl, m, z :: rest, List.suffix_refl _, ?_,
          ⟨stm, f, callersM, foundM, modeM, framesM, rfl⟩, ?_, rfl⟩
        · have := subZ.length_le
          simp only [List.length_cons] at this ⊢
          omega
        · -- Until then it waits.
          rintro x between subX gt lt ⟨stx, gx, _, foundX, modeX, _⟩
          have before : (x :: between) <:+ (z :: rest) :=
            List.suffix_of_suffix_length_le subX (List.suffix_cons m (z :: rest)) (by
              simp only [List.length_cons] at lt ⊢
              omega)
          obtain ⟨⟨st', found', going', pend', which⟩, _⟩ :=
            Began.begin_since (R := w.realized src env start received) found1 going1 pend1 mode1 frames1 between x
              (execution_suffix (m :: z :: rest) x between ex subX) (h.suffix ex subX).landed
              (List.suffix_of_suffix_length_le sub1 subX (by simp only [List.length_cons]; omega))
              (RootsLive.runs_before ex live subX)
              fun n rest' sub size k eq => quiet n rest' (sub.trans ((List.suffix_cons _ _).trans before)) size k eq
          obtain rfl := Option.some.inj (foundX.symm.trans found')
          rcases which with ⟨_, _, _, waits'⟩ | ⟨run, stack⟩
          · cases modeX.symm.trans waits'
          · exact quiet x between before gt { g with point := next } rfl
              ⟨RootsLive.runs_before ex live subX, stx, foundX, going', pend', run, _, stack⟩
      refine ⟨z, rest, m, stm, _, _, inputs, List.suffix_refl _,
        (List.suffix_cons _ _).trans subZ, List.suffix_refl _, .inr waits, edge, moment,
        (.guarded made earlier g strand store events _ z rest inputs callRow rfl waits), rfl, ?_, .inr rfl⟩
      rw [owesNone stm pendM]
      exact .refl _

/-- **The arrivals of a landed machine follow the rows executed before it.** Each
row's edge is asked at its own machine (`steps`). A strand that has just read a
run's references does not arrive (`Reader.Prepares`); of the others nothing is
asked. -/
theorem arrivals_reached (covered : RunsCovered) (known : CodeKnown R src)
    (parts' : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q) {w : Witness R} {permits : HostPermits}
    {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior)
    (keep : OthersKeep R src env m prior)
    (steps : ∀ n later, (n :: later) <:+ prior → StepsTakeEdges R src env start n later) :
    ArrivalsReached R src env start m prior := by
  refine arrivals_of_edges h.static covered known parts' so.execution (stores_within h so.execution)
    ?_ (fun _ _ sub _ _ ready => ready_plain (h.earlier so.execution sub) ready)
    keep (arrival_edges covered h so steps)
  intro s f ready
  exact ⟨fun arrives => arrives_plain h ready arrives, read_ready h ready, ready_own h ready⟩

/-- The same under the premises of a whole run. -/
theorem edgesReachArrivals : EdgesReachArrivals := by
  intro covered formed typed ways references referents knownRefs alike keys writes expressions others guarded started parts steps R w permits
    src env start received h free m prior so
  have runs := h.runsAt free (newest_reached so.execution)
  exact arrivals_reached covered (codeKnown covered formed started h.static)
    (fun p q e eacts acts info est st T => parts formed R src h.accepts h.reads h.laws q e p eacts acts info est st T)
    runs.toLandsAt so (others covered formed R w permits src env start received h free m prior so)
    fun n later sub => steps covered formed typed ways references referents knownRefs alike keys writes expressions others guarded R w
      permits
      src env start received h free n later (soFar_before so sub)

end DescribeProof.Arrivals
end Kernel
