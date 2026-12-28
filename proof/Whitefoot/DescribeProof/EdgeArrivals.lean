import Whitefoot.DescribeProof.ArrivalReads
import Whitefoot.DescribeProof.CallPoints
import Whitefoot.DescribeProof.Continued
import Whitefoot.DescribeProof.Entries
import Whitefoot.DescribeProof.Forms.Start
import Whitefoot.DescribeProof.GuardPassed
import Whitefoot.DescribeProof.Moments
import Whitefoot.DescribeProof.SiteRows
import Whitefoot.DescribeProof.StartedCalls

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

/-- A run that stands at the reading of a machine at which the strand executes a
row next or waits at a guard reads the execution up to there. -/
theorem traced_at {n : Machine SourcePt} {later : List (Machine SourcePt)} {g : Frame SourcePt}
    {inputs : SValuation → Prop}
    (h : R.Standing src n later s g.readAct (SPt.of g.point) (R.reading src n later s g) inputs)
    (there : Ready n s g ∨ Reader.WaitsAtGuard n s g) :
    R.Traced src s g.readAct (n :: later) (SPt.of g.point) (R.reading src n later s g) inputs := by
  obtain ⟨a0, traced, same | ⟨_, _, _, _, took, settles, valid⟩⟩ := h
  · rw [same]
    exact traced
  · exact .settles n later g a0 inputs traced there rfl settles valid took

/-- The first acts of an edge are formed in the state they are taken from. -/
theorem legs_formed (laws : StateLaws (R.setting src))
    (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (wf : ∀ p st, R.stateAt src p = some st → st.WellFormed = true)
    (stays : ∀ q, (∃ T, R.stateAt src q = some T) ∨ SymCode.into (R.symbolic src) q = .step q []) {H : Prop}
    {End : Option (String × Nat) → Prop} {p d : SPt} {made gone : List (Act (R.setting src))}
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
  | via _ _ _ _ _ _ enters _ _ _ _ _ => exact one enters

/-- The row of a point at which the code opens a root begins an atomic statement,
and leaves the statement's binding at the state of its object. -/
theorem opens_row {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src m prior s g strand fn s0 st0 inputs) {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt}
    (row : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) m.store [] = .ok store events ctl)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (alone : ∀ o hd next, ctl = .atomicBegin o hd next → hd.beside = []) :
    SingleAt (R.source src) g.point ∧
    ∀ u, (R.symbolic src).opens g.point = [u] → ∃ o hd next, ctl = .atomicBegin o hd next ∧
      store.get? (Place.binding g.act u.2) = some (.ref ⟨.state o, []⟩) := by
  have same : ∀ f, (R.source src).fn? g.point.fn = some f → ∀ t, stmtAt f.body g.point.pos = some t → t = s0 := by
    intro f found t at_
    obtain rfl := Option.some.inj (found.symm.trans here.fn_)
    exact Option.some.inj (at_.symm.trans here.stands)
  by_cases first : s0.stmt.prod = "atomic_stmt" ∧ g.point.phase = 0
  · obtain ⟨kind, phase⟩ := first
    rcases here.row row ordinary with at_ | ⟨header, _⟩
    · rw [at_] at row
      obtain ⟨p, v, ⟨x', target', targets', place, o, hd, next, control, value⟩, s1, put⟩ :=
        Began.binds_ran here.reach_plain (Began.atomicRow_binds here.fn_ here.caller here.stands kind phase) row alone
      refine ⟨?_, ?_⟩
      · intro f found t atT _ _
        rw [same f found t atT]
        exact ⟨x', target', targets'⟩
      intro u opens
      obtain ⟨x, target, targets, eq⟩ :=
        Opening.opens_at h.accepts h.reads here.caller here.state here.mem here.named here.stands phase kind
          ⟨x', target', targets'⟩
      obtain rfl := (List.cons.inj (opens.symm.trans eq)).1
      obtain ⟨rfl, _⟩ := Prod.mk.inj (List.cons.inj (targets.symm.trans targets')).1
      subst place value
      exact ⟨o, hd, next, control, StateProof.get?_put_self put⟩
    · omega
  · have away : Formed.prodAt fn.body g.point.pos = some "atomic_stmt" → g.point.phase ≠ 0 := by
      intro kind phase
      refine first ⟨?_, phase⟩
      unfold Formed.prodAt at kind
      rw [here.stands] at kind
      exact Option.some.inj kind
    refine ⟨?_, ?_⟩
    · intro f found t atT kind phase
      rw [same f found t atT] at kind
      exact absurd ⟨kind, phase⟩ first
    intro u opens
    have none_ := Opening.opens_away h.reads here.mem here.named away
    rw [opens] at none_
    cases none_

/-! ## The way of an edge to the next arrival -/

/-- The entry, opened states and join input recorded on arriving from a
statement, whether its row called a function or went on directly. -/
theorem record_step {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {f : Frame SourcePt}
    (arrives : Reader.Arrives (m :: prior) s f) {r : ArrivalRecord SourcePt}
    (record : recordOf R src prior s f.readAct = some r) {p : SourcePt} (last : r.last = p)
    (statementG : PointReading.statement p = p) (statementF : PointReading.statement f.point = f.point) :
    ∃ r', recordOf R src (m :: prior) s f.readAct = some r' ∧ r'.entry = r.entry ∧
      r'.opened = openedAfter m.store f.readAct ((R.symbolic src).opens p) r.opened ∧
      r'.took = match (R.symbolic src).joinOf f.point with
        | some j => setTook r.took j (((R.symbolic src).preds f.point).findIdx? (· == p))
        | none => r.took := by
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
`m1` has at each root the strand can read (`kept`). A root the edge opens is
the state of the object the strand holds, where the statement's binding points
(`begun`). -/
theorem reached_of_edge {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (covered : StepStaysCovered) (known : CodeKnown R src)
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior))
    {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} (left : LeftFrom prior s f.readAct made earlier g)
    {n : Machine SourcePt} {later : List (Machine SourcePt)} (sub : (n :: later) <:+ prior)
    (since : (made :: earlier) <:+ (n :: later)) (there : Ready n s g ∨ Reader.WaitsAtGuard n s g)
    {g1 : Frame SourcePt} {m1 : Machine SourcePt} {st1 : Strand SourcePt} {t : MomentView} {ends : List Root}
    {inputs : SValuation → Prop} (point : g1.point = f.point) (act : g1.act = f.act) (readAct : g1.readAct = f.readAct)
    (edge : R.EdgeTakenBy src n later s g g1 m1 st1 t ends inputs) (moment : R.Moment src m prior s f t ends)
    (begins : R.Begins src m prior s f (SPt.of g.point) (R.reading src n later s g) inputs)
    (apart : ∀ o, o ∉ st1.holding → ∀ state, R.stateAt src (SPt.of f.point) = some state →
      storeRootApart state (R.reading src m prior s f) (.state o) = true)
    (kept : SameOn (Readable s st1.holding) (m1.store.emptied st1.owedPlaces) m.store)
    (single : SingleAt (R.source src) g.point)
    (begun : ∀ u, (R.symbolic src).opens g.point = [u] →
      ∃ o, st1.holding = [o] ∧ referredPlace m.store f.readAct u.2 = some ⟨.state o, []⟩) :
    R.ReachedFrom src m prior s f (SPt.of g.point) := by
  obtain ⟨fn, e, st0, first, gone, a, out, found, among, dst, call, exit_, state, standing, started, gives, split,
    taken, scopes, _, holds, leaves, endsKept, placeKept, opened, same, after⟩ := edge
  have own : g.readAct = f.readAct := left.2.2.1
  have reachm := newest_reached ex
  have plainF := ready_plain h free reachm ready
  have actF := read_ready h free reachm ready
  have exn := execution_suffix (m :: prior) n later ex (sub.trans (List.suffix_cons _ _))
  have plainG : g.point.caller = none := ready_plain h free (newest_reached
    (execution_suffix (m :: prior) made earlier ex (left.1.trans (List.suffix_cons _ _)))) left.2.1
  have statementF : PointReading.statement f.point = f.point := (SourcePt.reading_plain plainF).2.1
  have statementG : PointReading.statement g.point = g.point := (SourcePt.reading_plain plainG).2.1
  have mine : f.readAct.1 = s := by
    rw [actF]
    exact ready_own h free reachm ready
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
  have traced := traced_at standing there
  obtain ⟨wf, fold, v0, hv0, cv0⟩ := taken_covers covered R src h.accepts h.reads h.laws h.sound
    (legs_formed known.laws known.formed known.states stays legs state) state (traced_run traced) taken
  have whole : st0.applyAll e.acts = (st0.applyAll first).applyAll gone' := by
    rw [split, State.applyAll_append]
    exact (leaves_perm perm all _).symm
  have basis : basisContradictory (R.setting src) ((st0.applyAll first).applyAll gone') = false :=
    StateProof.JoinCovered.basis_kept known.laws (leaves_wellFormed all wf) (leaves_covers all cv0)
      (constantsInStore_stores fold rfl rfl)
  obtain ⟨_, entryA, tookA, _⟩ := acts_back taken ⟨v0, hv0, cv0⟩
  -- The root the edge opens.
  obtain ⟨f0, hf0, named0, s0, stands, _⟩ := point_edge h.accepts h.reads plainG state
  obtain rfl : f0 = fn := same_of_nodup_map h.reads.functionKeys f0 hf0 fn hf (named0.symm.trans named)
  obtain ⟨opensE, kindE⟩ := opens_same h.accepts h.reads plainG state hf named stands single among
  have placed : Reader.bindingsPlaced (st0.applyAll first) f.readAct a = true := by
    refine List.all_eq_true.2 fun r _ => ?_
    show ((referentBinding r.1).isSome || a.place r.1 == some (.binding f.readAct r.1)) = true
    cases ref : referentBinding r.1 with
    | some _ => rfl
    | none =>
      have off : e.opens.any (·.1 == r.1) = false := by
        rcases kindE with none_ | ⟨_, _, x, _, _, one⟩
        · rw [none_]
          rfl
        · rw [one]
          refine Bool.eq_false_iff.2 fun hit => ?_
          have eq : referentName (binderName x (g.point.pos ++ [0])) = r.1 := by
            simpa [Opening.openedAt] using hit
          have some_ := referentBinding_referentName (binderName x (g.point.pos ++ [0]))
          rw [eq, ref] at some_
          cases some_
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
      exact .inr ⟨r, mem, p, at_, rfl⟩)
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
  obtain ⟨q, kindQ, atOpen⟩ : ∃ q : Place, ((R.symbolic src).opens g.point = [] ∨ ∃ (c : SPos) (x : String),
        (R.symbolic src).opens g.point = [Opening.openedAt c x] ∧
          referredPlace m.store f.readAct (Opening.openedAt c x).2 = some q) ∧
      ∀ y, ((R.symbolic src).opens g.point).any (·.1 == y) = true → a.place y = some q := by
    rcases kindE with none_ | ⟨_, _, x, _, _, one⟩
    · refine ⟨Place.binding f.readAct "", .inl (opensE.trans none_), fun y hit => ?_⟩
      rw [opensE, none_] at hit
      cases hit
    · obtain ⟨o, holding, refers⟩ := begun _ (opensE.trans one)
      refine ⟨⟨.state o, []⟩, .inr ⟨_, x, opensE.trans one, refers⟩, fun y hit => ?_⟩
      obtain ⟨o', mem, at_⟩ := opened (Opening.openedAt g.point.pos x) (by rw [one]; exact List.mem_singleton.mpr rfl)
      rw [holding] at mem
      obtain rfl := List.mem_singleton.mp mem
      rw [opensE, one] at hit
      have eq : (Opening.openedAt g.point.pos x).1 = y := by simpa using hit
      rw [← eq]
      exact at_
  obtain ⟨entryM, places⟩ := places_opened own recordN' record' entry' opened' kindQ
  have placeM : ∀ y, (R.reading src m prior s f).place y = a.place y := by
    intro y
    rw [places y]
    by_cases hit : ((R.symbolic src).opens g.point).any (·.1 == y) = true
    · rw [ite_eq_left hit]
      exact (atOpen y hit).symm
    · rw [ite_eq_right hit]
      exact (placeKept y (by rw [← opensE]; exact Bool.eq_false_iff.2 hit)).symm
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
        exact placed_readable (stores_within h free ex) mine (fun o no => apart o no T stateT) y mem p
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
    exact traced_later traced more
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

/-- The strand's next arrival after a row is reached from a run at the row's
point. A row that calls, calls the host or joins a started call stands where the
code goes on by a call's return (`EntryCalls.row_passes`), of which this is not
to speak. -/
theorem edgesReachArrivals : EdgesReachArrivals := by
  intro covered formed typed ways references referents alike writes expressions others started parts steps R w permits
    src env start received h free m prior so s f ready _ arrives p last _ nocall
  have ex := so.execution
  obtain ⟨made, earlier, g, left, here⟩ := last_left ex last
  subst here
  have known := codeKnown covered formed started h
  have parts' : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q := fun p q e eacts acts info est st T =>
    parts formed R src h.accepts h.reads h.laws q e p eacts acts info est st T
  have good : ∀ n, Reaches (R.started src start received) env (Machine.start (R.started src start received)) n →
      (w.realized src env start received).Reached n ∧ (w.realized src env start received).AgreedRun n :=
    fun n reach => owned_reached h free reach
  have coming : ∀ (n : Machine SourcePt) (rest : List (Machine SourcePt)), (n :: rest) <:+ prior → ∀ k : Frame SourcePt,
      Ready n s k → k.readAct = k.act := fun n rest sub k there =>
    read_ready h free (newest_reached (execution_suffix (m :: prior) n rest ex (sub.trans (List.suffix_cons _ _))))
      there
  have reachMade := newest_reached (execution_suffix (m :: prior) made earlier ex (left.1.trans (List.suffix_cons _ _)))
  have own : g.act = f.readAct := (coming made earlier left.1 g left.2.1).symm.trans left.2.2.1
  -- The activation comes to no row from there to the arrival.
  have quiet : ∀ n rest, (n :: rest) <:+ prior → (made :: earlier).length ≤ rest.length →
      ∀ k, k.act = g.act → ¬ Ready n s k := fun n rest sub size k same there =>
    left.2.2.2 n rest sub (by simp only [List.length_cons] at size; omega) k
      ((coming n rest sub k there).trans (same.trans own)) there
  obtain ⟨n1, strand, store, events, ctl, sub1, step, live1, running, row, goes⟩ := next_point h free ex ready arrives
    left
  have soMade := soFar_before so left.1
  have describedMade := so.before _ left.1
  have stepsMade := steps covered formed typed ways references referents alike writes expressions others R w permits
    src env start received h free made earlier soMade
  have stepC : stepBy (R.code src) env made s = some n1 :=
    (stepAt_started (R.started src start received) env made (.strand s)).symm.trans step
  have callRow : CallRow R src prior s f.readAct made earlier g strand store events ctl :=
    ⟨left.1, left.2.1, left.2.2.1, left.2.2.2, running, row⟩
  have none1 : NoneTaken n1 := noneTaken_suffix prior m n1 (made :: earlier) ex so.inOrder sub1
  have keep := others covered formed R w permits src env start received h free m prior so
  have sourceG := SiteCode.has_of_ran h.contexts.sites (ready_plain h free reachMade left.2.1) row
  obtain ⟨strand', fn, s0, st0, inputs0, here⟩ := here_of h covered free soMade describedMade left.2.1 sourceG
  obtain rfl := Option.some.inj (running.symm.trans here.at_)
  have ordinary : ∀ q, ctl = .goto q → q.caller = none := by
    rintro q rfl
    have eq : f.point = q := List.mem_singleton.mp goes
    rw [← eq]
    exact ready_plain h free (newest_reached ex) ready
  have alone : ∀ o hd next, ctl = .atomicBegin o hd next → hd.beside = [] := by
    rintro o hd next rfl
    obtain ⟨_, st, _, found, _, _, mode, _⟩ := Began.begins_after left.2.1 running row step
    have reach := newest_reached (execution_suffix (m :: prior) n1 (made :: earlier) ex sub1)
    have shape := reached_strands (codeRealizes h.accepts h.ownership free) reach
    exact (shape.2.2 st (List.mem_of_find?_eq_some found)).alone _ _ _ _ mode
  obtain ⟨single, opens⟩ := opens_row h here row ordinary alone
  obtain ⟨live, stm, foundM, goingM, pendM, modeM, callersM, framesM⟩ := id ready
  have owesNone : ∀ st : Strand SourcePt, st.pending = [] → st.owedPlaces = [] := by
    intro st none_
    rw [owedPlaces_eq, none_]
    rfl
  have apart : ∀ o, o ∉ stm.holding → ∀ state, R.stateAt src (SPt.of f.point) = some state →
      storeRootApart state (R.reading src m prior s f) (.state o) = true := fun o no state at_ =>
    keep.apart s f stm callersM o foundM framesM no state at_
  by_cases once : GoesAtOnce ctl
  · -- The strand goes on in the activation, and makes the releases it owes.
    obtain ⟨st1, g1, callers, found1, mode1, frames1, act1, plain⟩ := runs_after left.2.1 running row step once
    obtain ⟨z, foundZ, _, framesZ, holds, _, kept⟩ :=
      store_since (R := w.realized src env start received) good found1 mode1 frames1 plain prior m ex sub1 live
        fun n rest sub size there => quiet n rest sub size g1 act1 there
    obtain rfl : stm = z := Option.some.inj (foundM.symm.trans foundZ)
    obtain rfl : f = g1 := (List.cons.inj (framesM.symm.trans framesZ)).1
    rw [owesNone stm pendM] at kept
    have goesOn : st1.goesOn = some f := by
      unfold Strand.goesOn
      rw [mode1, frames1]
      rfl
    have edge := stepsMade.goes describedMade s g left.2.1 sourceG nocall n1 st1 f stepC none1 found1 goesOn act1 strand store
      events ctl running row
    have begun : ∀ u, (R.symbolic src).opens g.point = [u] →
        ∃ o, st1.holding = [o] ∧ referredPlace m.store f.readAct u.2 = some ⟨.state o, []⟩ := by
      intro u one
      obtain ⟨_, _, _, eq, _⟩ := opens u one
      rw [eq] at once
      exact once.elim
    have apart1 := holds ▸ apart
    by_cases exits : ∃ names rel next, ctl = .scopeExit names rel next
    · obtain ⟨names, rel, next, rfl⟩ := exits
      have edge : R.EdgeTaken src made earlier s g f n1 st1 (R.leftView src made s f strand.reach store events
          (names.map (Root.binding g.act)) rel) (names.map (Root.binding g.act)) := edge
      rw [own] at edge
      obtain ⟨inputs, edge⟩ := edge
      exact reached_of_edge h free covered known parts' ex ready arrives left left.1 (List.suffix_refl _)
        (.inl left.2.1) rfl rfl rfl edge (.inr ⟨made, earlier, g, strand, store, events, _, callRow, rfl, rfl⟩)
        (.row made earlier g strand store events _ inputs callRow) apart1 kept single begun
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
      exact reached_of_edge h free covered known parts' ex ready arrives left left.1 (List.suffix_refl _)
        (.inl left.2.1) rfl rfl rfl edge moment (.row made earlier g strand store events _ inputs callRow) apart1 kept single
        begun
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
        exact ⟨reachMade, live, running, pending, mode, rest⟩
      have bare := MemberStacks.uncalled_of_plain (ready_plain h free reachMade left.2.1)
      rcases (sourceRows h free).plain run bare row with ⟨settled, _⟩ | ⟨_, _, _, _, _, _, _, eq, _⟩
      · exact False.elim settled
      · cases eq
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
      exact absurd row (never_launches h free reachMade liveMade running owes runs frames)
    | join next =>
      -- The strand waits for the contexts it started.
      obtain ⟨st1, callers, found1, mode1, frames1, pend1, _⟩ := waits_after left.2.1 running row step
      obtain ⟨st1', z, found1', foundZ, holds, frame, same, _⟩ := joined_since h free ex ready arrives callRow sub1
      obtain rfl := Option.some.inj (found1.symm.trans found1')
      obtain rfl : stm = z := Option.some.inj (foundM.symm.trans foundZ)
      have goesOn : st1.goesOn = some f := by
        unfold Strand.goesOn
        rw [mode1, frames1, frame]
        rfl
      obtain ⟨inputs, edge⟩ : R.EdgeTaken src made earlier s g f n1 st1 n1.view [] :=
        stepsMade.goes describedMade s g left.2.1 sourceG nocall n1 st1 f stepC none1 found1 goesOn (by rw [frame]) strand store
          events _ running row
      refine reached_of_edge h free covered known parts' ex ready arrives left left.1 (List.suffix_refl _)
        (.inl left.2.1) rfl rfl rfl edge
        (.inr ⟨made, earlier, g, strand, store, events, _, callRow, rfl, n1, sub1, rfl⟩)
        (.row made earlier g strand store events _ inputs callRow) (holds ▸ apart) ?_ single fun u one => ?_
      · rw [owesNone st1 pend1]
        exact same
      · obtain ⟨_, _, _, eq, _⟩ := opens u one
        cases eq
    | atomicBegin o hd next =>
      -- The strand waits at the guard, and a later machine lets it in.
      obtain ⟨stored, st1, callers, found1, going1, pend1, mode1, frames1⟩ :=
        Began.begins_after left.2.1 running row step
      obtain ⟨z, rest, stz, seen, rfl, subZ, _, foundZ, _, pendZ, modeZ, framesZ, _, stepZ, storeZ, same, st2, found2,
        holds2, mode2, pend2, frames2⟩ := guard_entered (R := w.realized src env start received) good found1 going1
          pend1 mode1 frames1 ex sub1 ready quiet
      obtain rfl : stm = st2 := Option.some.inj (foundM.symm.trans found2)
      have frame : f = { g with point := next } := (List.cons.inj (framesM.symm.trans frames2)).1
      have goesOn : stm.goesOn = some f := by
        unfold Strand.goesOn
        rw [modeM, framesM]
        rfl
      have stepsZ := steps covered formed typed ways references referents alike writes expressions others R w permits
        src env start received h free z rest (soFar_before so (List.suffix_refl _))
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
            Began.begin_since (R := w.realized src env start received) good found1 going1 pend1 mode1 frames1 between x
              (execution_suffix (m :: z :: rest) x between ex subX)
              (List.suffix_of_suffix_length_le sub1 subX (by simp only [List.length_cons]; omega))
              (RootsLive.runs_before ex live subX)
              fun n rest' sub size k eq => quiet n rest' (sub.trans ((List.suffix_cons _ _).trans before)) size k eq
          obtain rfl := Option.some.inj (foundX.symm.trans found')
          rcases which with ⟨_, _, _, waits'⟩ | ⟨run, stack⟩
          · cases modeX.symm.trans waits'
          · exact quiet x between before gt { g with point := next } rfl
              ⟨RootsLive.runs_before ex live subX, stx, foundX, going', pend', run, _, stack⟩
      refine reached_of_edge h free covered known parts' ex ready arrives left (List.suffix_refl _)
        ((List.suffix_cons _ _).trans subZ) (.inr waits) rfl rfl rfl edge moment
        (.guarded made earlier g strand store events _ z rest inputs callRow rfl waits) apart ?_ single fun u one => ?_
      · rw [owesNone stm pendM]
        exact .refl _
      · obtain ⟨o', _, _, eq, bound⟩ := opens u one
        injection eq with object _ _
        subst object
        refine ⟨o, holds2, ?_⟩
        have mine : g.act.1 = s := ready_own h free reachMade left.2.1
        have there : m.store.get? (Place.binding g.act u.2) = some (.ref ⟨.state o, []⟩) := by
          rw [storeZ]
          refine (same.get? (r := .binding g.act u.2) [] mine).trans ?_
          rw [stored]
          exact bound
        unfold referredPlace
        rw [← own, there]

end DescribeProof.Arrivals
end Kernel
