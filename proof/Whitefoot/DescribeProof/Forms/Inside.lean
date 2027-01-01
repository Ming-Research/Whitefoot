module

public import Whitefoot.DescribeProof.ArrivalReads
public import Whitefoot.DescribeProof.Forms.Began
public import Whitefoot.DescribeProof.Forms.Came
public import Whitefoot.DescribeProof.Forms.Opening
public import Whitefoot.DescribeProof.Others.Home
public import Whitefoot.DescribeProof.Others.LastBegan
public import Whitefoot.DescribeProof.Others.Nesting

/-!
# Where the state of an atomic statement's object is, inside its block (part L8, #2123)

At each point inside the block of an atomic statement the activation's record
gives the root of the statement's object the place `⟨.state o, []⟩`, `o` being the
object the activation last began the statement on: the row that
begins the statement bound its reference there, the record took the place from it
at the block's first point (`opens_at`), and no point since recorded another
(`opened_inside`). So the reading there places that root at the object's state
(`placed_inside`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.Began

open AtomicInside CallProof Home Others StrandLocal Opening DescribeProof.Formed

/-- Keep the actual row store as well as membership in the deduplicated
holding list. The binding may be reassigned inside the block. -/
def Bound (c : SiteCode) (ms : List (Machine SourcePt)) (a : ActId) (b : SPos) (x : String) (i : ObjId) : Prop :=
  ∃ os store, LastBeganWith c ms a b os store ∧ i ∈ os ∧
    store.get? (Place.binding a (binderName x (b ++ [0]))) = some (.ref ⟨.state i, []⟩)

section
variable {c : SiteCode} {ms : List (Machine SourcePt)} {a : ActId} {b : SPos} {x : String} {i : ObjId}

theorem Bound.named (h : Bound c ms a b x i) : Named c ms a b i := by
  obtain ⟨os, store, last, held, _⟩ := h
  exact ⟨os, ⟨store, last⟩, held⟩

theorem Bound.more {m : Machine SourcePt} (h : Bound c ms a b x i) (away : ¬ AtBegin m a b) :
    Bound c (m :: ms) a b x i := by
  obtain ⟨os, store, last, held, get⟩ := h
  exact ⟨os, store, last.more away, held, get⟩

theorem Bound.over {later : List (Machine SourcePt)} (h : Bound c ms a b x i) (sub : ms <:+ later)
    (away : ∀ n rest, (n :: rest) <:+ later → ms.length ≤ rest.length → ¬ AtBegin n a b) :
    Bound c later a b x i := by
  obtain ⟨os, store, last, held, get⟩ := h
  exact ⟨os, store, last.over sub away, held, get⟩
end

/-! ## Lists of opened places -/

private theorem opened_binding {store : Store} {act : ActId} {pos : SPos} {x : String} {target : Tree}
    {ts : List (String × Tree)} {objects : List ObjId}
    (refers : ∀ z ∈ ts, ∃ i ∈ objects, referredPlace store act (openedAt pos z.1).2 = some ⟨.state i, []⟩)
    (mem : (x, target) ∈ ts) (os : List (String × Place)) :
    ∃ i ∈ objects, referredPlace store act (openedAt pos x).2 = some ⟨.state i, []⟩ ∧ (openedAfter store act (ts.map fun z => openedAt pos z.1) os).lookup
      (openedAt pos x).1 = some ⟨.state i, []⟩ := by
  let pairs := ts.map fun z => openedAt pos z.1
  let place := fun r => (referentBinding r).bind (referredPlace store act)
  have bound : ∀ r ∈ pairs, ∃ q, referredPlace store act r.2 = some q ∧ place r.1 = some q := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, _, eq⟩ := refers z hz
    refine ⟨_, eq, ?_⟩
    simpa only [place, openedAt, referentBinding_referentName, Option.bind_some] using eq
  have hit : pairs.any (·.1 == (openedAt pos x).1) = true :=
    List.any_eq_true.mpr ⟨openedAt pos x, List.mem_map.mpr ⟨(x, target), mem, rfl⟩, beq_self_eq_true _⟩
  obtain ⟨i, held, eq⟩ := refers _ mem
  refine ⟨i, held, eq, (Arrivals.opened_many bound os _).trans ?_⟩
  rw [ite_eq_left hit]
  simpa only [place, openedAt, referentBinding_referentName, Option.bind_some] using eq

/-- The first point of a statement is not inside it. -/
theorem not_begin {c pos : SPos} {phase : Nat} (inside : Inside c (pos, phase)) (at_ : pos = c) (zero : phase = 0) :
    False := by
  rcases inside with pre | ⟨_, later⟩
  · have := pre.length_le
    simp only [List.length_append, List.length_singleton, at_] at this
    omega
  · have later : phase = 2 ∨ phase = 3 ∨ phase = 7 ∨ phase = 8 := later
    omega

section Execution

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}

/-- The activation a strand executes a row of next has its origin. -/
theorem ready_id {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) : f.act.1 = s := by
  obtain ⟨live, z, hz, _, _, _, callers, frames⟩ := id ready
  exact (ExitHistory.frame_ids h.landed.arrived live (List.mem_of_find?_eq_some hz) f
    (by rw [frames]; exact List.mem_cons_self)).trans (ExitOthers.strand_id hz)

/-- At the first point of a statement's block, the store of the newest machine
holds the reference the statement's row bound to the state of the object it began
the statement on. -/
theorem binding_since {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (m :: prior)) (live : m.ended = none) {s : StrandId} {act : ActId}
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
    ∃ o hd n, ctl = .atomicBegin o hd n ∧ ∀ z ∈ atomicTargets t.stmt, ∃ i ∈ hd.held o,
      referredPlace m.store g.act (openedAt g.point.pos z.1).2 = some ⟨.state i, []⟩ ∧
        store.get? (Place.binding g.act (binderName z.1 (g.point.pos ++ [0]))) = some (.ref ⟨.state i, []⟩) := by
  have ran := (h.earlier ex left.1).toLandsAt
  obtain ⟨ws, ⟨o, hd, n, rfl, writes, targets⟩, _, values⟩ :=
    binds_ran plain (atomicRow_binds found caller stands kind phase) row
  refine ⟨o, hd, n, rfl, ?_⟩
  intro z hz
  obtain ⟨v, mem⟩ := writes z hz
  obtain ⟨u, hu, before⟩ := values _ mem
  obtain ⟨i, held, eq⟩ := (targets _ hu).2
  change u = _ at eq
  subst u
  refine ⟨i, held, ?_, before⟩
  have own : g.act.1 = s := ready_id ran left.2.1
  rw [← code] at row
  obtain ⟨stored, st1, callers, found1, going1, pend1, mode1, frames1⟩ := begins_after left.2.1 running row step
  have kept := (begin_since (R := w.realized src env entryStart received) found1 going1 pend1 mode1 frames1 prior m ex h.landed sub live
    fun n rest sub' size k same there => left.2.2.2 n rest sub' (by simp only [List.length_cons] at size; omega) k
      (by
        rw [read_ready (h.earlier ex sub').toLandsAt there, same, ← read_ready ran left.2.1]
        exact left.2.2.1) there).2
  have value : m.store.get? (Place.binding g.act (binderName z.1 (g.point.pos ++ [0]))) =
      some (.ref ⟨.state i, []⟩) := by
    change store.get? (Place.binding g.act (binderName z.1 (g.point.pos ++ [0]))) = _ at before
    rw [← before, ← stored]
    exact kept.root (.binding g.act (binderName z.1 (g.point.pos ++ [0]))) own
  simp only [referredPlace, openedAt, value]

/-- An activation at a point inside the block of an atomic statement has a record:
it executed a row before, since none begins inside a block. -/
theorem recorded_inside {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m)
    (covered : RunsCovered) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env entryStart received m prior)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) {fn : SourceFn} {c : SPos} {t : Tree}
    (found : (R.source src).fn? f.point.fn = some fn)
    (stands : stmtAt fn.body c = some t) (kind : t.stmt.prod = "atomic_stmt")
    (inside : Inside c (f.point.pos, f.point.phase)) :
    ∃ m0 before r, prior = m0 :: before ∧ recordOf R src prior s f.readAct = some r := by
  have atomic : prodAt fn.body c = some "atomic_stmt" := by
    unfold prodAt
    rw [stands, Option.map_some, kind]
  obtain ⟨live, z, hz, _, _, mode, callers, frames⟩ := id ready
  have camePoint : Came (R.source src) prior (f.act, f.point) := by
    refine came covered prior m h so live z (List.mem_of_find?_eq_some hz) _ ?_
    rw [mode, frames]
    exact mem_targets List.mem_cons_self
  rcases camePoint.2 with aside | ⟨n, rest, g, sub, there, own⟩
  · exact absurd inside ((aside fn found).1 c atomic)
  have ids := ready_id h ready
  have there : Ready n f.act.1 g := there
  have own : g.act = f.act := own
  rw [ids] at there
  cases prior with
  | nil => exact absurd (List.suffix_nil.mp sub) (List.cons_ne_nil _ _)
  | cons m0 before =>
    obtain ⟨r, hr⟩ := record_of_ready (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) before m0 (execution_tail so.execution).2 n rest s g sub there
    refine ⟨m0, before, r, rfl, ?_⟩
    rw [read_ready h ready, ← own, ← read_ready (h.earlier so.execution sub).toLandsAt there]
    exact hr

/-- Inside the block of an atomic statement the activation's record places the
root of the statement's object at the state of the object the activation last began
the statement on. -/
theorem opened_inside {w : Witness R} {permits : HostPermits} (covered : RunsCovered) :
    ∀ (N : Nat) (prior : List (Machine SourcePt)) (m : Machine SourcePt), prior.length ≤ N →
      LandsAt w permits src env entryStart received m → DescribedSoFar (R := R) src env entryStart received m prior →
      ∀ (s : StrandId) (f : Frame SourcePt), Ready m s f → ∀ (fn : SourceFn) (c : SPos) (t : Tree) (x : String)
        (target : Tree), (R.source src).fn? f.point.fn = some fn → stmtAt fn.body c = some t →
          t.stmt.prod = "atomic_stmt" → (x, target) ∈ atomicTargets t.stmt → Inside c (f.point.pos, f.point.phase) →
          ∃ r o, recordOf R src (m :: prior) s f.readAct = some r ∧
            r.opened.lookup (openedAt c x).1 = some ⟨.state o, []⟩ ∧ Bound (R.code src) prior f.act c x o := by
  intro N
  induction N with
  | zero =>
    intro prior m size h so s f ready fn c t x target found stands kind _ inside
    obtain ⟨m0, before, _, rfl, _⟩ := recorded_inside h covered so ready found stands kind inside
    simp at size
  | succ N ih =>
    intro prior m size h so s f ready fn c t x target found stands kind targets inside
    have atomic : prodAt fn.body c = some "atomic_stmt" := by
      unfold prodAt
      rw [stands, Option.map_some, kind]
    have own_ := read_ready h ready
    obtain ⟨m0, before, r0, rfl, record0⟩ := recorded_inside h covered so ready found stands kind inside
    have size : before.length ≤ N := by simpa using size
    rcases same_or_arrives so.execution ready with ⟨m0', before', eq, ready0, same⟩ | launches | arrives
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      have ran0 := h.earlier so.execution (List.suffix_refl _)
      obtain ⟨r, o, record, place, began⟩ := ih before m0 size ran0.toLandsAt (soFar_before so (List.suffix_refl _)) s f ready0
        fn c t x target found stands kind targets inside
      refine ⟨r, o, (recordOf_same so.execution same f.readAct).trans record, place, began.more ?_⟩
      rintro ⟨k, there, act, pos, phase⟩
      have own : f.act.1 = s := ready_id h ready
      rw [own] at there
      obtain rfl := ready_frame ready0 there
      exact not_begin inside pos phase
    · obtain ⟨_, _, _, _, _, launch⟩ := launches
      rw [ready_uncalled h ready] at launch
      cases launch
    · have arrives : ∃ a ∈ arrivalsAt (fromStart (m :: m0 :: before)) ((m :: m0 :: before).length - 1),
          a.strand = s ∧ a.frame = f := arrives.elim (·.1) arrives_any
      obtain ⟨r, record, _, opened⟩ := record_after (joinOf := (R.symbolic src).joinOf)
        (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) so.execution arrives record0
      obtain ⟨made, earlier, g, left, last, recordMade⟩ := left_from (joinOf := (R.symbolic src).joinOf)
        (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) before m0 (execution_tail so.execution).2
        s f.readAct r0 record0
      have ran := h.earlier so.execution left.1
      have soMade := soFar_before so left.1
      have describedMade := so.before _ left.1
      obtain ⟨n1, strand1, store, events, ctl, sub, step, _, running, row, mem⟩ :=
        next_point_any h so.execution ready arrives left
      have sourceG := SiteCode.has_of_ran h.contexts.sites
        (ready_plain ran left.2.1) row
      obtain ⟨strandG, fnG, sG, stG, inputsG, G⟩ := FormsProof.here_of ran covered describedMade left.2.1 sourceG
      obtain rfl := Option.some.inj (running.symm.trans G.at_)
      have cameG : Came (R.source src) earlier (g.act, g.point) := by
        obtain ⟨live, z, hz, _, _, mode, callers, frames⟩ := id left.2.1
        refine came covered earlier made ran.toLandsAt soMade live z (List.mem_of_find?_eq_some hz) _ ?_
        rw [mode, frames]
        exact mem_targets List.mem_cons_self
      obtain ⟨_, fn1, found1, _, follows⟩ := ready_leads ran covered describedMade left.2.1 sourceG cameG.1
      obtain ⟨sameFn, goes⟩ := (follows ctl ⟨strand1.reach, made.store, store, events, row⟩).1 f.point mem
      obtain rfl := Option.some.inj (found1.symm.trans G.fn_)
      obtain rfl : fn1 = fn := by
        rw [sameFn, G.fn_] at found
        exact Option.some.inj found
      have ownG : g.act = f.readAct := G.own.symm.trans left.2.2.1
      have actG : g.act = f.act := ownG.trans own_
      have idG : g.act.1 = s := ready_id ran.toLandsAt left.2.1
      -- After the machine that made the last row the activation is at no row.
      have after : ∀ n' rest', (n' :: rest') <:+ (m0 :: before) → (made :: earlier).length ≤ rest'.length →
          ¬ AtBegin n' f.act c := by
        rintro n' rest' sub' longer ⟨k, there, act, _⟩
        rw [← actG, idG] at there
        refine left.2.2.2 n' rest' sub' (by simp only [List.length_cons] at longer; omega) k ?_ there
        rw [read_ready (h.earlier so.execution sub').toLandsAt there, act]
        exact own_.symm
      have before_ : Inside c (g.point.pos, g.point.phase) → ∃ o,
          r0.opened.lookup (openedAt c x).1 = some ⟨.state o, []⟩ ∧
            Bound (R.code src) (m0 :: before) f.act c x o := by
        intro in_
        have short : earlier.length ≤ N := by
          have := left.1.length_le
          simp only [List.length_cons] at this
          omega
        obtain ⟨r1, o, record1, place, began⟩ := ih earlier made short ran.toLandsAt soMade s g left.2.1 fn1 c t x target
          G.fn_ stands kind targets in_
        rw [left.2.2.1] at record1
        obtain rfl := Option.some.inj (record1.symm.trans recordMade)
        refine ⟨o, place, ?_⟩
        rw [← actG]
        refine (began.more ?_).over left.1 (by rw [actG]; exact after)
        rintro ⟨k, there, _, pos, phase⟩
        rw [idG] at there
        obtain rfl := ready_frame left.2.1 there
        exact not_begin in_ pos phase
      have stmtPoint : PointReading.statement r0.last = g.point := by
        rw [← last]
        exact (SourcePt.reading_plain G.caller).2.1
      rw [stmtPoint] at opened
      by_cases first : prodAt fn1.body g.point.pos = some "atomic_stmt" ∧ g.point.phase = 0
      · have kindG : sG.stmt.prod = "atomic_stmt" := by
          have := first.1
          unfold prodAt at this
          rw [G.stands, Option.map_some] at this
          exact Option.some.inj this
        -- No atomic statement is inside another.
        have nested : ¬ Inside c (g.point.pos, g.point.phase) := by
          rintro (pre | ⟨_, later⟩)
          · refine AtomicPoints.not_nested h.accepts.contexts G.mem c g.point.pos atomic first.1
              ⟨atomic, (List.prefix_append c [0]).trans pre, fun eq => ?_⟩
            have := pre.length_le
            simp only [List.length_append, List.length_singleton, eq] at this
            omega
          · have later : g.point.phase = 2 ∨ g.point.phase = 3 ∨ g.point.phase = 7 ∨ g.point.phase = 8 := later
            have zero := first.2
            omega
        obtain ⟨code, row⟩ : Code.rowAt (R.code src) g.point g.act =
            sourceRowOf (R.params src) (R.source src) posInfo g.point g.act ∧
              execRow strand1.reach (sourceRowOf (R.params src) (R.source src) posInfo g.point g.act) made.store [] =
                .ok store events ctl := by
          have row : execRow strand1.reach (Code.rowAt (R.code src) g.point g.act) made.store [] =
              .ok store events ctl := row
          rcases G.shape with code | ⟨_, prepares⟩ | ⟨header, _⟩
          · exact ⟨code, by rw [← code]; exact row⟩
          · -- A run's references are read before any statement of it is entered.
            obtain ⟨refs, rfl⟩ := (prepares _ _).1 _ _ _ row
            have eq : f.point = { g.point with caller := some (.launch none refs g.point.inside) } :=
              List.mem_singleton.mp mem
            rw [eq] at inside
            exact absurd inside nested
          · omega
        obtain ⟨o, hd, next, ctl_, refers⟩ := binding_since h so.execution ready.1 left sub step running G.reach_plain row code
          G.fn_ G.caller G.stands kindG first.2
        rw [opens_at h.accepts h.reads G.caller G.state G.mem G.named G.stands first.2 kindG] at opened
        have atEntry : ∀ z ∈ atomicTargets sG.stmt, ∃ i ∈ hd.held o,
            referredPlace m.store f.readAct (openedAt g.point.pos z.1).2 = some ⟨.state i, []⟩ := by
          intro z hz
          obtain ⟨i, held, look, _⟩ := refers z hz
          exact ⟨i, held, ownG ▸ look⟩
        have here : r.opened = openedAfter m.store f.readAct
            ((atomicTargets sG.stmt).map fun z => openedAt g.point.pos z.1) r0.opened := opened
        rcases goes.inside c atomic inside with in_ | ⟨_, same⟩
        · exact absurd in_ nested
        have same : g.point.pos = c := same
        subst same
        obtain rfl := Option.some.inj (stands.symm.trans G.stands)
        obtain ⟨i, held, ref, look⟩ := opened_binding atEntry targets r0.opened
        obtain ⟨j, _, ref', value⟩ := refers _ targets
        rw [ownG] at ref'
        have eq : i = j := Root.state.inj (Place.mk.inj (Option.some.inj (ref.symm.trans ref'))).1
        subst j
        refine ⟨r, i, record, by rw [here]; exact look, ?_⟩
        rw [ctl_, ← code] at row
        rw [← actG]
        have there : Ready made g.act.1 g := by rw [idG]; exact left.2.1
        have found0 : made.strand? g.act.1 = some strand1 := by rw [idG]; exact running
        refine Bound.over (ms := made :: earlier) ?_ left.1 (by rw [actG]; exact after)
        exact ⟨hd.held o, store, LastBeganWith.now ⟨g, strand1, events, o, hd, next,
          there, rfl, rfl, first.2, found0, row, rfl⟩, held, value⟩
      · have away : prodAt fn1.body g.point.pos = some "atomic_stmt" → g.point.phase ≠ 0 :=
          fun at' zero => first ⟨at', zero⟩
        rw [opens_away h.reads G.mem G.named away] at opened
        have opened : r.opened = r0.opened := opened
        have in_ : Inside c (g.point.pos, g.point.phase) := by
          rcases goes.inside c atomic inside with in_ | ⟨_, same⟩
          · exact in_
          have same : g.point.pos = c := same
          subst same
          rcases cameG.1 fn1 G.fn_ atomic with zero | two | three | seven | eight | eleven
          · exact absurd zero (away atomic)
          · exact .inr ⟨rfl, .inl two⟩
          · exact .inr ⟨rfl, .inr (.inl three)⟩
          · exact .inr ⟨rfl, .inr (.inr (.inl seven))⟩
          · exact .inr ⟨rfl, .inr (.inr (.inr eight))⟩
          · obtain rfl := Option.some.inj (stands.symm.trans G.stands)
            exact absurd (no_second stands kind eleven) (G.listed h.accepts h.reads).1
        obtain ⟨o, place, began⟩ := before_ in_
        exact ⟨r, o, record, by rw [opened]; exact place, began⟩

/-- Inside the block of an atomic statement the reading places the root of the
statement's object at the state of the object the activation last began the
statement on. -/
theorem placed_inside {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m)
    (covered : RunsCovered) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env entryStart received m prior)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) {fn : SourceFn} {c : SPos} {t : Tree} {x : String} {target : Tree}
    (found : (R.source src).fn? f.point.fn = some fn) (stands : stmtAt fn.body c = some t)
    (kind : t.stmt.prod = "atomic_stmt") (targets : (x, target) ∈ atomicTargets t.stmt)
    (inside : Inside c (f.point.pos, f.point.phase)) :
    ∃ o, (R.reading src m prior s f).place (openedAt c x).1 = some ⟨.state o, []⟩ ∧
      Bound (R.code src) prior f.act c x o := by
  obtain ⟨r, o, record, place, began⟩ := opened_inside covered prior.length prior m (Nat.le_refl _) h so s f
    ready fn c t x target found stands kind targets inside
  have record : (R.recordsOf src (m :: prior)).bind (·.get (recordKey s f)) = some r := record
  refine ⟨o, ?_, began⟩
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
