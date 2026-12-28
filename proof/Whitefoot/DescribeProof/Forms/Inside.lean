import Whitefoot.DescribeProof.Forms.Began
import Whitefoot.DescribeProof.Forms.Came
import Whitefoot.DescribeProof.Forms.Opening

/-!
# Where the state of an atomic statement's object is, inside its block (part L8, #2123)

At each point inside the block of an atomic statement the activation's record
gives the root of the statement's object the place `⟨.state o, []⟩`: the row that
begins the statement bound its reference there, the record took the place from it
at the block's first point (`opens_at`), and no point since recorded another
(`opened_inside`). So the reading there places that root at the object's state
(`placed_inside`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.Began

open AtomicInside CallProof Others StrandLocal Opening DescribeProof.Formed

/-! ## Lists of opened places -/

theorem lookup_filter {k r : String} (ne : k ≠ r) : ∀ l : List (String × Place),
    (l.filter (·.1 != r)).lookup k = l.lookup k
  | [] => rfl
  | (a, p) :: l => by
    rw [List.filter_cons]
    split
    · rw [List.lookup_cons, List.lookup_cons, lookup_filter ne l]
    · rename_i drop
      have same : a = r := by simpa using drop
      have away : (k == a) = false := beq_eq_false_iff_ne.2 (same ▸ ne)
      rw [lookup_filter ne l, List.lookup_cons, away]

/-- What the record has after the arrival by which one root opens at `q`. -/
theorem opened_one {store : Store} {act : ActId} {r x : String} {q : Place} (at_ : referredPlace store act x = some q)
    (opened : List (String × Place)) (k : String) :
    (openedAfter store act [(r, x)] opened).lookup k = if k = r then some q else opened.lookup k := by
  show ((referredPlace store act x).toList.map (r, ·) ++ opened.filter (·.1 != r)).lookup k = _
  rw [at_]
  show ((r, q) :: opened.filter (·.1 != r)).lookup k = _
  rw [List.lookup_cons]
  split
  · rename_i same
    rw [ite_eq_left (eq_of_beq same)]
  · rename_i other
    have ne : k ≠ r := beq_eq_false_iff_ne.1 other
    rw [ite_eq_right ne, lookup_filter ne]

section Execution

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}

/-- At the first point of a statement's block, the store of the newest machine
holds the reference the statement's row bound to the state of the object. -/
theorem binding_since {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (m :: prior)) (live : m.ended = none) {s : StrandId}
    {act : ActId}
    {made n1 : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    (left : LeftFrom prior s act made earlier g) (sub : (n1 :: made :: earlier) <:+ (m :: prior))
    (step : stepBy (R.started src entryStart received) env made s = some n1) {strand : Strand SourcePt}
    (running : made.strand? s = some strand)
    (plain : strand.reach.redirect = []) {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : execRow strand.reach (sourceRowOf (R.params src) (R.source src) posInfo g.point g.act) made.store [] =
      .ok store events ctl)
    (code : Code.rowAt (R.code src) g.point g.act =
      sourceRowOf (R.params src) (R.source src) posInfo g.point g.act)
    {fn : SourceFn} (found : (R.source src).fn? g.point.fn = some fn) (caller : g.point.caller = none) {t : Tree}
    (stands : stmtAt fn.body g.point.pos = some t) (kind : t.stmt.prod = "atomic_stmt") (phase : g.point.phase = 0) :
    ∃ x target o, atomicTargets t.stmt = [(x, target)] ∧
      referredPlace m.store g.act (openedAt g.point.pos x).2 = some ⟨.state o, []⟩ := by
  have good : ∀ n, Reaches (R.started src entryStart received) env
      (Machine.start (R.started src entryStart received)) n →
      (w.realized src env entryStart received).Reached n ∧
    (w.realized src env entryStart received).AgreedRun n := fun n reach => owned_reached h free reach
  have made_ := newest_reached (execution_suffix (m :: prior) made earlier ex (left.1.trans (List.suffix_cons m prior)))
  -- The realization of this run rules out a second binding. Syntax alone does not.
  have alone : ∀ o hd next, ctl = .atomicBegin o hd next → hd.beside = [] := by
    rintro o hd next rfl
    rw [← code] at row
    obtain ⟨_, st, _, found1, _, _, mode, _⟩ := begins_after left.2.1 running row step
    have reached := newest_reached (execution_suffix (m :: prior) n1 (made :: earlier) ex sub)
    have shape := reached_strands (codeRealizes h.accepts h.ownership free) reached
    exact (shape.2.2 st (List.mem_of_find?_eq_some found1)).alone _ _ _ _ mode
  obtain ⟨p, v, ⟨x, target, targets, rfl, o, hd, n, rfl, rfl⟩, s1, put⟩ :=
    binds_ran plain (atomicRow_binds found caller stands kind phase) row alone
  refine ⟨x, target, o, targets, ?_⟩
  have own : g.act.1 = s := by
    obtain ⟨_, z, hz, _, _, _, callers, frames⟩ := id left.2.1
    have ids := ExitHistory.frame_ids (good made made_).1 left.2.1.1 (List.mem_of_find?_eq_some hz) g
      (by rw [frames]; exact List.mem_cons_self)
    rw [ids, ExitOthers.strand_id hz]
  rw [← code] at row
  obtain ⟨stored, st1, callers, found1, going1, pend1, mode1, frames1⟩ := begins_after left.2.1 running row step
  have kept := (begin_since (R := w.realized src env entryStart received) good found1 going1 pend1 mode1 frames1
    prior m ex sub live
    fun n rest sub' size k same there => left.2.2.2 n rest sub' (by simp only [List.length_cons] at size; omega) k
      (by
        have reach := newest_reached (execution_suffix (m :: prior) n rest ex (sub'.trans (List.suffix_cons _ _)))
        rw [read_ready h free reach there, same, ← read_ready h free made_ left.2.1]
        exact left.2.2.1) there).2
  have value : m.store.get? (Place.binding g.act (binderName x (g.point.pos ++ [0]))) =
      some (.ref ⟨.state o, []⟩) := by
    have before : store.get? (Place.binding g.act (binderName x (g.point.pos ++ [0]))) =
        some (.ref ⟨.state o, []⟩) := StateProof.get?_put_self put
    rw [← before, ← stored]
    exact kept.root (.binding g.act (binderName x (g.point.pos ++ [0]))) own
  simp only [referredPlace, openedAt, value]

/-- An activation at a point inside the block of an atomic statement has a record:
it executed a row before, since none begins inside a block. -/
theorem recorded_inside {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (described : R.Described src env entryStart (m :: prior)) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    {fn : SourceFn} {c : SPos} {t : Tree} (found : (R.source src).fn? f.point.fn = some fn)
    (stands : stmtAt fn.body c = some t) (kind : t.stmt.prod = "atomic_stmt")
    (inside : Inside c (f.point.pos, f.point.phase)) :
    ∃ m0 before r, prior = m0 :: before ∧ recordOf R src prior s f.readAct = some r := by
  have atomic : prodAt fn.body c = some "atomic_stmt" := by
    unfold prodAt
    rw [stands, Option.map_some, kind]
  obtain ⟨strand, fn', s0, st0, inputs, H⟩ := FormsProof.here_of h covered free so described ready (Option.isSome_iff_exists.2 ⟨_, found⟩)
  have reach := newest_reached so.execution
  obtain ⟨live, z, hz, _, _, mode, callers, frames⟩ := id ready
  have camePoint : Came (R.source src) prior (f.act, f.point) := by
    refine came h covered free prior m so live z (List.mem_of_find?_eq_some hz) _ ?_
    rw [mode, frames]
    exact mem_targets List.mem_cons_self
  rcases camePoint.2 with aside | ⟨n, rest, g, sub, there, own⟩
  · exact absurd inside ((aside fn found).1 c atomic)
  have ids : f.act.1 = s := by
    rw [ExitHistory.frame_ids (owned_reached h free reach).1 live (List.mem_of_find?_eq_some hz) f
      (by rw [frames]; exact List.mem_cons_self), ExitOthers.strand_id hz]
  have there : Ready n f.act.1 g := there
  have own : g.act = f.act := own
  rw [ids] at there
  cases prior with
  | nil => exact absurd (List.suffix_nil.mp sub) (List.cons_ne_nil _ _)
  | cons m0 before =>
    obtain ⟨r, hr⟩ := record_of_ready (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) before m0 (execution_tail so.execution).2 n rest s g sub there
    refine ⟨m0, before, r, rfl, ?_⟩
    have reachN := newest_reached (execution_suffix _ n rest so.execution (sub.trans (List.suffix_cons _ _)))
    rw [H.own, ← own, ← read_ready h free reachN there]
    exact hr

/-- Inside the block of an atomic statement the activation's record places the
root of the statement's object at the state of an object. -/
theorem opened_inside {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src entryStart received) env) :
    ∀ (N : Nat) (prior : List (Machine SourcePt)) (m : Machine SourcePt), prior.length ≤ N →
      DescribedSoFar (R := R) src env entryStart received m prior → R.Described src env entryStart (m :: prior) →
      ∀ (s : StrandId) (f : Frame SourcePt), Ready m s f → ∀ (fn : SourceFn) (c : SPos) (t : Tree),
        (R.source src).fn? f.point.fn = some fn → stmtAt fn.body c = some t →
          t.stmt.prod = "atomic_stmt" → Inside c (f.point.pos, f.point.phase) →
          ∃ x target r o, atomicTargets t.stmt = [(x, target)] ∧
            recordOf R src (m :: prior) s f.readAct = some r ∧
            r.opened.lookup (openedAt c x).1 = some ⟨.state o, []⟩ := by
  intro N
  induction N with
  | zero =>
    intro prior m size so described s f ready fn c t found stands kind inside
    obtain ⟨m0, before, _, rfl, _⟩ := recorded_inside h covered free so described ready found stands kind inside
    simp at size
  | succ N ih =>
    intro prior m size so described s f ready fn c t found stands kind inside
    have atomic : prodAt fn.body c = some "atomic_stmt" := by
      unfold prodAt
      rw [stands, Option.map_some, kind]
    obtain ⟨strand, fn', s0, st0, inputs, H⟩ := FormsProof.here_of h covered free so described ready (Option.isSome_iff_exists.2 ⟨_, found⟩)
    obtain ⟨m0, before, r0, rfl, record0⟩ := recorded_inside h covered free so described ready found stands kind inside
    have size : before.length ≤ N := by simpa using size
    rcases same_or_arrives so.execution ready with ⟨m0', before', eq, ready0, same⟩ | launches | arrives
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain ⟨x, target, r, o, targets, record, place⟩ := ih before m0 size (soFar_before so (List.suffix_refl _))
        (so.before _ (List.suffix_refl _)) s f ready0 fn c t found stands kind inside
      exact ⟨x, target, r, o, targets, (recordOf_same so.execution same f.readAct).trans record, place⟩
    · obtain ⟨_, _, _, _, _, launch⟩ := launches
      simp [SourcePt.callAct?, H.caller] at launch
    · obtain ⟨r, record, _, opened⟩ := record_after (joinOf := (R.symbolic src).joinOf)
        (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) so.execution (arrives_any arrives) record0
      obtain ⟨made, earlier, g, left, last, recordMade⟩ := left_from (joinOf := (R.symbolic src).joinOf)
        (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) before m0 (execution_tail so.execution).2
        s f.readAct r0 record0
      have soMade := soFar_before so left.1
      have describedMade := so.before _ left.1
      obtain ⟨n1, strand1, store, events, ctl, sub, step, _, running, row, mem⟩ :=
        next_point h free so.execution ready arrives left
      have sourceG := SiteCode.has_of_ran h.contexts.sites
        (Others.ready_plain h free (newest_reached soMade.execution) left.2.1) row
      obtain ⟨strandG, fnG, sG, stG, inputsG, G⟩ := FormsProof.here_of h covered free soMade describedMade left.2.1 sourceG
      obtain rfl := Option.some.inj (running.symm.trans G.at_)
      have cameG : Came (R.source src) earlier (g.act, g.point) := by
        obtain ⟨live, z, hz, _, _, mode, callers, frames⟩ := id left.2.1
        refine came h covered free earlier made soMade live z (List.mem_of_find?_eq_some hz) _ ?_
        rw [mode, frames]
        exact mem_targets List.mem_cons_self
      obtain ⟨_, fn1, found1, _, follows⟩ := ready_leads h covered free soMade describedMade left.2.1 sourceG cameG.1
      obtain ⟨sameFn, goes⟩ := (follows ctl ⟨strand1.reach, made.store, store, events, row⟩).1 f.point mem
      obtain rfl := Option.some.inj (found1.symm.trans G.fn_)
      obtain rfl : fn1 = fn := by
        rw [sameFn, G.fn_] at found
        exact Option.some.inj found
      have before_ : Inside c (g.point.pos, g.point.phase) → ∃ x target o,
          atomicTargets t.stmt = [(x, target)] ∧ r0.opened.lookup (openedAt c x).1 = some ⟨.state o, []⟩ := by
        intro in_
        have short : earlier.length ≤ N := by
          have := left.1.length_le
          simp only [List.length_cons] at this
          omega
        obtain ⟨x, target, r1, o, targets, record1, place⟩ := ih earlier made short soMade describedMade s g left.2.1 fn1 c t
          G.fn_ stands kind in_
        rw [left.2.2.1] at record1
        obtain rfl := Option.some.inj (record1.symm.trans recordMade)
        exact ⟨x, target, o, targets, place⟩
      have stmtPoint : PointReading.statement r0.last = g.point := by
        rw [← last]
        exact (SourcePt.reading_plain G.caller).2.1
      rw [stmtPoint] at opened
      have ownG : g.act = f.readAct := G.own.symm.trans left.2.2.1
      by_cases first : prodAt fn1.body g.point.pos = some "atomic_stmt" ∧ g.point.phase = 0
      · have kindG : sG.stmt.prod = "atomic_stmt" := by
          have := first.1
          unfold prodAt at this
          rw [G.stands, Option.map_some] at this
          exact Option.some.inj this
        obtain ⟨code, row⟩ : Code.rowAt (R.code src) g.point g.act =
            sourceRowOf (R.params src) (R.source src) posInfo g.point g.act ∧
              execRow strand1.reach (sourceRowOf (R.params src) (R.source src) posInfo g.point g.act) made.store [] =
                .ok store events ctl := by
          have ordinary : ∀ q, ctl = .goto q → q.caller = none := by
            rintro q rfl
            have eq : f.point = q := List.mem_singleton.mp mem
            rw [← eq]
            exact H.caller
          rcases G.row row ordinary with code | ⟨header, _⟩
          · exact ⟨code, by rw [← code]; exact row⟩
          · omega
        obtain ⟨x', target', o, targets', refers⟩ := binding_since h free so.execution ready.1 left sub step
          running G.reach_plain row code G.fn_ G.caller G.stands kindG first.2
        obtain ⟨x0, target0, targets0, opens⟩ :=
          opens_at h.accepts h.reads G.caller G.state G.mem G.named G.stands first.2 kindG ⟨x', target', targets'⟩
        have sameX : x0 = x' := (Prod.mk.inj (List.cons.inj (targets0.symm.trans targets')).1).1
        rw [sameX] at opens
        rw [opens] at opened
        rw [ownG] at refers
        have here : r.opened = openedAfter m.store f.readAct [openedAt g.point.pos x'] r0.opened := opened
        rcases goes.inside c atomic inside with in_ | ⟨_, same⟩
        · obtain ⟨x, target, o', targets, place⟩ := before_ in_
          have look := opened_one (r := (openedAt g.point.pos x').1) refers r0.opened (openedAt c x).1
          split at look
          · exact ⟨x, target, r, o, targets, record, by rw [here]; exact look⟩
          · exact ⟨x, target, r, o', targets, record, by rw [here]; exact look.trans place⟩
        · have same : g.point.pos = c := same
          subst c
          obtain rfl := Option.some.inj (stands.symm.trans G.stands)
          refine ⟨x', target', r, o, targets', record, ?_⟩
          rw [here, opened_one refers, ite_eq_left rfl]
      · have away : prodAt fn1.body g.point.pos = some "atomic_stmt" → g.point.phase ≠ 0 :=
          fun at' zero => first ⟨at', zero⟩
        rw [opens_away h.reads G.mem G.named away] at opened
        have opened : r.opened = r0.opened := opened
        have in_ : Inside c (g.point.pos, g.point.phase) := by
          rcases goes.inside c atomic inside with in_ | ⟨_, same⟩
          · exact in_
          have same : g.point.pos = c := same
          subst same
          rcases cameG.1 fn1 G.fn_ atomic with zero | seven | eight | eleven
          · exact absurd zero (away atomic)
          · exact .inr ⟨rfl, .inl seven⟩
          · exact .inr ⟨rfl, .inr eight⟩
          · obtain rfl := Option.some.inj (stands.symm.trans G.stands)
            exact absurd (no_second stands kind eleven) (G.listed h.accepts h.reads).1
        obtain ⟨x, target, o, targets, place⟩ := before_ in_
        exact ⟨x, target, r, o, targets, record, by rw [opened]; exact place⟩

/-- Inside the block of an atomic statement the reading places the root of the
statement's object at the state of an object. -/
theorem placed_inside {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (described : R.Described src env entryStart (m :: prior)) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    {fn : SourceFn} {c : SPos} {t : Tree}
    (found : (R.source src).fn? f.point.fn = some fn) (stands : stmtAt fn.body c = some t)
    (kind : t.stmt.prod = "atomic_stmt")
    (inside : Inside c (f.point.pos, f.point.phase)) :
    ∃ x target o, atomicTargets t.stmt = [(x, target)] ∧
      (R.reading src m prior s f).place (openedAt c x).1 = some ⟨.state o, []⟩ := by
  obtain ⟨x, target, r, o, targets, record, place⟩ := opened_inside h covered free prior.length prior m (Nat.le_refl _)
    so described s f ready fn c t found stands kind inside
  have record : (R.recordsOf src (m :: prior)).bind (·.get (recordKey s f)) = some r := record
  refine ⟨x, target, o, targets, ?_⟩
  unfold Reader.reading arrivalRead
  dsimp only
  rw [record]
  unfold placesAt
  rw [show referentBinding (openedAt c x).1 = some (openedAt c x).2 from referentBinding_referentName _]
  dsimp only [Option.map_some, Option.getD_some]
  rw [place]

end Execution

end DescribeProof.Began

end Kernel
