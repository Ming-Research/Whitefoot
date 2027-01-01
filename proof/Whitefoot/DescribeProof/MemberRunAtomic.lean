module

public import Whitefoot.ConcurrencyProof.RunRegions
public import Whitefoot.DescribeProof.Forms.Began
public import Whitefoot.DescribeProof.MemberRunBetween
public import Whitefoot.DescribeProof.MemberRunContext
public import Whitefoot.DescribeProof.PointEdges
public import Whitefoot.DescribeProof.RootTypes.Arrive

/-!
# An opened place is the state of an object (part L8, #2350)

An arrival record keeps, for each name an atomic statement binds, the place
the name refers to as its block begins. No member of a site holds an atomic
statement, so the activation that runs one stands outside every member
(`atomicPlain`) and its row binds the names itself (`atomicTurn`). Its strand
then waits, and no other strand's step writes to its slots (`openedWait`). So
the place recorded at the first arrival after that row is the state of an
object, and never a binding (`openedState`).
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open Others ViewedArrivals ReadyArrivalsProof SourceJoins RunRegions

/-! ## Which points open a state -/

/-- The start of an atomic statement that binds the name `x`. -/
def StartsAtomic (src : Source) (p : SourcePt) (x : String) : Prop :=
  ∃ fn t, src.fn? p.fn = some fn ∧ stmtAt fn.body p.pos = some t ∧ t.stmt.prod = "atomic_stmt" ∧ p.phase = 0 ∧
    ∃ z ∈ atomicTargets t.stmt, x = binderName z.1 (p.pos ++ [0])

theorem startsAtomic {R : Reader} {src : SourceProgram} (reads : R.Reads src) {p : SourcePt} {key x : String}
    (mem : (key, x) ∈ (R.symbolic src).opens p) : StartsAtomic (R.source src) p x := by
  unfold SrcCode.opens at mem
  cases found : (R.symbolic src).opened.lookup p with
  | none =>
    rw [found] at mem
    cases mem
  | some ps =>
    rw [found, Option.getD_some] at mem
    have pair := Opening.mem_of_lookup found
    rw [Opening.symbolic_opened] at pair
    obtain ⟨g, hg, h⟩ := List.mem_flatMap.1 pair
    rw [(Opening.part_opened R src reads hg).1] at h
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 h
    split at eq
    · cases eq
    · have eq := Option.some.inj eq
      have opens : e.opens = ps := congrArg Prod.snd eq
      have at_ : e.src = p := congrArg Prod.fst eq
      obtain ⟨edge, named, _⟩ := Formed.live_at _ _ _ _ he
      rw [at_] at edge named
      rw [← opens] at mem
      by_cases first : Formed.prodAt g.body p.pos = some "atomic_stmt" ∧ p.phase = 0
      · obtain ⟨kind, phase⟩ := first
        unfold Formed.prodAt at kind
        obtain ⟨t, stands, kind⟩ := Option.map_eq_some_iff.1 kind
        rw [(Opening.atomic_opens stands phase kind e edge).1] at mem
        obtain ⟨z, hz, same⟩ := List.mem_map.1 mem
        exact ⟨g, t, by rw [named]; exact Formed.found_fn reads hg, stands, kind, phase, z, hz,
          (congrArg Prod.snd same).symm⟩
      · rw [Opening.opens_closed
          (Opening.symEdges_shut _ _ _ (fun kind phase => first ⟨kind, phase⟩) e edge)] at mem
        cases mem

/-! ## An atomic statement stands in no member -/

variable {c : SiteCode} {fn : SourceFn} {p q : SPos} {t : Tree} {pt : SourcePt} {x : String}

private theorem apartFromMembers (formed : SitesFormed c) {s : SourceSite} (hs : s ∈ c.sites) {m : SoloMember}
    (hm : m ∈ s.solo) (found : c.base.source.fn? s.fn = some fn) (under : m.region <+: p)
    (stands : stmtAt fn.body p = some t) : t.stmt.prod ≠ "atomic_stmt" := by
  obtain ⟨_, found', quiet, _⟩ := formed s hs
  cases found.symm.trans found'
  exact (quiet m hm p t under stands).2

private theorem apartFromRun (formed : SitesFormed c) {s : SourceSite} (hs : s ∈ c.sites) (form : s.form = .run)
    (mem : q ∈ s.positions) (found : c.base.source.fn? s.fn = some fn) (under : q <+: p)
    (stands : stmtAt fn.body p = some t) : t.stmt.prod ≠ "atomic_stmt" := by
  refine apartFromMembers formed hs (m := .statement s.first q) ?_ found under stands
  unfold SourceSite.solo
  rw [form]
  exact List.mem_map.mpr ⟨q, mem, rfl⟩

private theorem notInRun (formed : SitesFormed c) {name : String} (run : c.inRun name q = true)
    (found : c.base.source.fn? name = some fn) (under : q <+: p) (stands : stmtAt fn.body p = some t) :
    t.stmt.prod ≠ "atomic_stmt" := by
  obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp run
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at at_
  exact apartFromRun formed hs at_.1.2 at_.2 (by rw [at_.1.1]; exact found) under stands

/-- No atomic statement stands in the region of a member. -/
theorem notInMember (formed : SitesFormed c) {w : MemberAt} (has : c.hasMember w = true)
    (found : c.base.source.fn? w.fn = some fn) (under : w.region <+: p) (stands : stmtAt fn.body p = some t) :
    t.stmt.prod ≠ "atomic_stmt" := by
  rcases Bool.or_eq_true_iff.mp has with run | loop
  · exact notInRun formed run found under stands
  obtain ⟨last, loop⟩ := Bool.and_eq_true_iff.mp loop
  obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp loop
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at at_
  have whole : s.first ++ [0] = w.region := by
    obtain ⟨front, eq⟩ := List.getLast?_eq_some_iff.mp (beq_iff_eq.mp last)
    rw [at_.2, eq, List.dropLast_concat]
  refine apartFromMembers formed hs (m := .iteration s.first) ?_ (by rw [at_.1.1]; exact found)
    (by rw [← whole] at under; exact under) stands
  unfold SourceSite.solo
  cases form : s.form with
  | run => exact absurd form at_.1.2
  | _ => exact List.mem_cons_self

private theorem notLaunched (formed : SitesFormed c) {s : SourceSite} (site : c.siteAt pt = some s)
    (role : pt.caller = none ∨ ∃ refs inside, pt.caller = some (.launch none refs inside))
    (found : c.base.source.fn? pt.fn = some fn) (stands : stmtAt fn.body pt.pos = some t) :
    t.stmt.prod ≠ "atomic_stmt" := by
  have form : s.form = .run := by
    have at_ := List.find?_some site
    rcases role with role | ⟨_, _, role⟩ <;> cases form : s.form <;> simp [role, form] at at_ <;> rfl
  have at_ := RunLaunches.site_point site form
  have hs := List.mem_of_find?_eq_some site
  obtain ⟨_, _, _, shape⟩ := formed s hs
  simp only [form] at shape
  obtain ⟨_, head⟩ := SiteEdges.positions_cons shape.1 shape.2.1
  exact apartFromRun formed hs form (by rw [head]; exact List.mem_cons_self) (by rw [← at_.1]; exact found)
    (by rw [at_.2.1]; exact List.prefix_refl _) stands

/-- A frame at the start of an atomic statement is of no member and launches
no site. -/
theorem atomicPlain (formed : SitesFormed c) (good : c.Good pt)
    (at_ : StartsAtomic c.base.source (PointReading.statement pt) x) :
    pt.caller = none ∧ c.siteAt pt = none ∧ StartsAtomic c.base.source pt x := by
  obtain ⟨name, pos, phase, caller⟩ := pt
  obtain ⟨fn, t, found, stands, kind, zero, named⟩ := at_
  have pos_ : (PointReading.statement (⟨name, pos, phase, caller⟩ : SourcePt)).pos = pos := by
    change (ite _ _ _ : SourcePt).pos = pos
    split <;> rfl
  have fn_ : (PointReading.statement (⟨name, pos, phase, caller⟩ : SourcePt)).fn = name := by
    change (ite _ _ _ : SourcePt).fn = name
    split <;> rfl
  rw [fn_] at found
  rw [pos_] at stands named
  rcases caller with _ | (a | w | ⟨_ | r, refs, inside⟩)
  · refine ⟨rfl, ?_, fn, t, found, stands, kind, zero, named⟩
    cases site : c.siteAt ⟨name, pos, phase, none⟩ with
    | none => rfl
    | some s => exact absurd kind (notLaunched formed site (.inl rfl) found stands)
  · have good : (phase = 0 ∨ _) ∧ c.callHeld name pos = true := good
    exact absurd kind (notInRun formed (Bool.and_eq_true_iff.mp good.2).1 found (List.prefix_refl _) stands)
  · have zero : phase = 0 := zero
    obtain ⟨has, rest⟩ := good
    have below : c.InMember w ⟨name, pos, phase, some (.member w)⟩ :=
      (rest (by change phase ≠ memberReturnPhase; rw [zero]; decide)).2
    exact absurd kind (notInMember formed has (below.2.1.symm.trans found) below.2.2 stands)
  · obtain ⟨s, site⟩ := Option.isSome_iff_exists.mp good.1
    exact absurd kind (notLaunched formed site (.inr ⟨refs, inside, rfl⟩) found stands)
  · have two : (2 : Nat) = 0 := zero
    cases two

/-! ## The row of the statement -/

/-- The row goes on at the start or the end of a statement of its own
activation. -/
private theorem atomicEntry {prm : RowParams} {src : Source} {act : ActId} (found : src.fn? pt.fn = some fn)
    (plain : pt.caller = none) (stands : stmtAt fn.body pt.pos = some t) (kind : t.stmt.prod = "atomic_stmt")
    (phase : pt.phase = 0) :
    RowFinishes (fun ctl => ∀ o hd n, ctl = .atomicBegin o hd n → n.caller = none ∧ n.phase < 8)
      (sourceRowOf prm src posInfo pt act) := by
  obtain ⟨pi, info, stmt⟩ : ∃ pi, posInfo fn pt.pos = some pi ∧ pi.stmt = t.stmt := by
    simp only [posInfo, stands, Option.map_some]
    exact ⟨_, rfl, rfl⟩
  have kind : pi.stmt.prod = "atomic_stmt" := by rw [stmt]; exact kind
  have stage : listStage? prm src pt.fn pi.stmt pt.phase = none := by simp [listStage?, kind]
  have moves : partMove? pi.scope pi.stmt = none := Opening.whole_atomic kind
  have early : (leavePhase 0 ≤ 0) = False := eq_false (by decide)
  simp only [sourceRowOf, sourceRowWith, plain, found, info, stage, moves]
  simp only [stmtRow, early, phase, kind, ↓reduceIte]
  split
  · exact .outside _
  · exact .outside _
  · rename_i entry _ enters
    refine RowFinishes.of_withHandles fun os => ?_
    split
    · refine RowFinishes.of_writeAll (.finish _ ?_)
      intro o hd n eq
      cases eq
      exact ⟨rfl, (RootTypes.resume_between _ _ _ _ _ _ enters).1.1⟩
    · exact .outside _

private theorem notBetween {n : SourcePt} (plain : n.caller = none) (small : n.phase < 8) :
    c.between n = false := by
  have edge : (n.phase == runLeavePhase) = false := beq_eq_false_iff_ne.mpr (by unfold runLeavePhase; omega)
  have loop : (n.phase == loopLaunchPhase) = false := beq_eq_false_iff_ne.mpr (by unfold loopLaunchPhase; omega)
  simp only [SiteCode.between, plain, edge, loop, Bool.false_and, Bool.or_false]

/-! ## The wait -/

variable {b : Started SiteCode} {env : Env} {m u : Machine SourcePt} {s : StrandId} {act : ActId}
  {g : Frame SourcePt} {from_ : StepSource}

/-- The slot of `x` holds a reference to the whole state of an object. -/
def StateSlot (m : Machine SourcePt) (act : ActId) (x : String) : Prop :=
  ∃ i, m.store.root? (.binding act x) = some (.ref ⟨.state i, []⟩)

/-- The strand waits to begin an atomic statement whose row the activation
`act` took and bound `x` by. -/
def WaitsAtomic (c : SiteCode) (m : Machine SourcePt) (s : StrandId) (act : ActId) (x : String) : Prop :=
  ∃ y g fs o hd seen n, m.strand? s = some y ∧ y.completed = false ∧ y.pending = [] ∧
    y.mode = .atomic o hd seen n ∧ y.frames = g :: fs ∧ g.act = act ∧ g.point.caller = none ∧
    n.caller = none ∧ c.between n = false ∧ StateSlot m act x

/-- The step of the statement's row leaves its strand waiting, with each name
bound to the state of its object. -/
theorem atomicTurn (formed : SitesFormed b.code) (h : Located b.code m) (good : b.code.Good g.point)
    (ready : Ready m s g) (at_ : StartsAtomic b.code.base.source (PointReading.statement g.point) x)
    (step : stepAt b env m from_ = some u) (own : from_.concerns = s) (live : u.ended = none) :
    WaitsAtomic b.code u s g.act x := by
  obtain ⟨plain, absent, fn, t, found, stands, kind, phase, z, hz, rfl⟩ := atomicPlain formed good at_
  have row : (Code.rowAt b g.point g.act : Row SourcePt) =
      sourceRowOf b.code.base.params b.code.base.source posInfo g.point g.act := by
    change b.code.rowAt g.point g.act = _
    simp [SiteCode.rowAt, absent, plain, SiteCode.plainRow, found, phase, runLeavePhase, loopLaunchPhase]
  have turn := readyStep ready step own live
  obtain ⟨open_, y, look, going, pending, mode, fs, frames⟩ := id ready
  obtain ⟨_, _, raw, _⟩ := ConsumeKeeps.stepBy_commit turn
  obtain ⟨_, _, room⟩ := stepStrand_next_shape raw
  rw [stepStrand_row open_ look going room pending mode] at raw
  unfold rowStep at raw
  rw [show ({ y with steps := y.steps + 1 } : Strand SourcePt).reach = y.reach from rfl] at raw
  simp only [frames] at raw
  split at raw
  · cases raw
  rename_i store events ctl ran
  have source := ran
  rw [row] at source
  obtain ⟨ws, ⟨o, hd, n, rfl, writes, targets⟩, _, values⟩ :=
    Began.binds_ran (h.straight y (List.mem_of_find?_eq_some look))
      (Began.atomicRow_binds found plain stands kind phase) source
  obtain ⟨after, small⟩ := own_execRow_finishes _ (atomicEntry found plain stands kind phase) source _ _ _ rfl
  obtain ⟨stored, z', callers, look', going', pending', mode', frames'⟩ := Began.begins_after ready look ran turn
  refine ⟨z', g, callers, o, hd, [], n, look', going', pending', mode', frames', rfl, plain, after,
    notBetween after small, ?_⟩
  obtain ⟨_, mem⟩ := writes z hz
  obtain ⟨v, bound, get⟩ := values _ mem
  obtain ⟨i, _, eq⟩ := (targets _ bound).2
  change v = _ at eq
  subst v
  exact ⟨i, by rw [stored]; exact get⟩

private theorem ownStep {y : Strand SourcePt} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)}
    {n : SourcePt} (look : m.strand? s = some y) (mode : y.mode = .atomic o hd seen n)
    (step : stepAt b env m from_ = some u) (own : from_.concerns = s) (live : u.ended = none) :
    stepBy b env m s = some u := by
  cases from_ with
  | strand i =>
    have same : i = s := own
    subst i
    exact step
  | host i =>
    have same : i = s := own
    subst i
    obtain ⟨z, _, _, _, _, _, _, hz, _, waiting, _⟩ := Strands.stepAt_host step
    cases look.symm.trans hz
    rw [mode] at waiting
    cases waiting
  | terminate =>
    have ended := terminate_ended step
    rw [live] at ended
    cases ended

/-- A step of the wait writes nothing. The strand waits on, or runs in the
statement's block. -/
theorem waitTurn (wait : WaitsAtomic b.code m s act x) (step : stepAt b env m from_ = some u)
    (own : from_.concerns = s) (live : u.ended = none) :
    WaitsAtomic b.code u s act x ∨
      ∃ k, Ready u s k ∧ k.act = act ∧ k.point.caller = none ∧ b.code.between k.point = false ∧
        StateSlot u act x := by
  obtain ⟨y, g, fs, o, hd, seen, n, look, going, pending, mode, frames, rfl, plain, after, on, i, get⟩ := wait
  obtain ⟨N, es, raw, rfl⟩ := ConsumeKeeps.stepBy_commit (ownStep look mode step own live)
  obtain ⟨open_, _, room⟩ := stepStrand_next_shape raw
  obtain ⟨X, strands, id_, _, _, _, going', _, which⟩ :=
    Strands.atomic_strands open_ look going room pending mode frames raw
  obtain ⟨X', strands', id', pending', _⟩ := Hold.atomic_out open_ look going room pending mode frames raw
  have there : (commit N es).strand? s = some X := by
    change Strands.strandAt N.strands s = some X
    rw [strands]
    exact Strands.strandAt_setL_self look id_.symm
  have there' : (commit N es).strand? s = some X' := by
    change Strands.strandAt N.strands s = some X'
    rw [strands']
    exact Strands.strandAt_setL_self look id'.symm
  obtain rfl := Option.some.inj (there.symm.trans there')
  have stored : (commit N es).store = m.store :=
    show N.store = m.store from StackOrder.atomic_store open_ look going room pending mode raw
  have slot : StateSlot (commit N es) g.act x := ⟨i, by rw [stored]; exact get⟩
  rcases which with ⟨_, frames', seen', mode'⟩ | ⟨_, mode', frames'⟩
  · exact .inl ⟨X, g, fs, o, hd, seen', n, there, going', pending'.trans pending, mode', frames'.trans frames, rfl,
      plain, after, on, slot⟩
  · exact .inr ⟨{ g with point := n },
      ⟨live, X, there, going', pending'.trans pending, mode', fs, frames'⟩, rfl, after, on, slot⟩

/-- Another strand's step keeps the wait and the slot. -/
theorem waitStays (reach : Reaches b env (Machine.start b) m) (rows : RowsStayLocalIn b env u)
    (ordered : NoneTaken m) (wait : WaitsAtomic b.code m s act x) (step : stepAt b env m from_ = some u)
    (other : from_.concerns ≠ s) (live : u.ended = none) : WaitsAtomic b.code u s act x := by
  obtain ⟨y, g, fs, o, hd, seen, n, look, going, pending, mode, frames, rfl, plain, after, on, i, get⟩ := wait
  have earlier := MemberRestriction.localRows (.step _ _ _ from_ step (.refl _)) rows
  have kept := otherBinding reach rows step live look other (f := g) (by rw [frames]; exact List.mem_cons_self)
    (by
      intro i w found member
      obtain ⟨v, atId, free⟩ := allContexts reach earlier (running_of_stepAt step) ordered w
        (List.mem_of_find?_eq_some found)
      rw [Lineage.foundId found] at atId
      cases found.symm.trans atId
      cases free.symm.trans member) x
  exact ⟨y, g, fs, o, hd, seen, n, StrandSteps.otherKeeps reach step look (Ne.symm other), going, pending, mode,
    frames, rfl, plain, after, on, i, kept.trans get⟩

/-! ## Along the records -/

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}

/-- The activation `act` is about to run the atomic statement's row. -/
def AtAtomic (src : Source) (m : Machine SourcePt) (s : StrandId) (act : ActId) (x : String) : Prop :=
  ∃ g, Ready m s g ∧ g.readAct = act ∧ StartsAtomic src (PointReading.statement g.point) x

private theorem atomicArrival {prior : ReadOrigins.History} {r : ArrivalRecord SourcePt} {f : Frame SourcePt}
    {key : String} (reads : R.Reads src) (sites : (R.code src).sites.isEmpty = false)
    (ex : Execution (R.started src start received) env (u :: prior))
    (ready : Ready (u.asStatements (R.code src)) s f)
    (record : recordOf R src ((u :: prior).map (Machine.asStatements (R.code src))) s f.readAct = some r)
    (mem : (key, x) ∈ (R.symbolic src).opens (PointReading.statement r.last)) :
    AtAtomic (R.source src) u s f.readAct x := by
  obtain ⟨r', made, same⟩ := viewed_record sites ex ready
  have eq : r = r' := Option.some.inj (record.symm.trans made)
  subst r'
  obtain ⟨g, raw, _, rfl⟩ := ready_viewed sites ready
  have point : PointReading.statement (g.asStatement (viewNames u.running)).point =
      PointReading.statement g.point := (point_reads (viewNames u.running) g.point).2.1
  rw [same, point] at mem
  exact ⟨g, raw, (frame_reads _ g).symm, startsAtomic reads mem⟩

/-- An activation whose last recorded arrival is at an atomic statement is
there still, or its strand waits to begin the statement. -/
theorem openedWait {ty : SourceTyping} {key : String}
    (accepts : sourceRejections (R.code src).base.params (R.code src).base.source ty = [])
    (formed : SitesFormed (R.code src)) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : ty.SettlesAsRows (R.code src).base.params (R.code src).base.source) (reads : R.Reads src)
    (sites : (R.code src).sites.isEmpty = false) :
    ∀ {prior : ReadOrigins.History} {u : Machine SourcePt} {r : ArrivalRecord SourcePt},
    Execution (R.started src start received) env (u :: prior) →
    RowsStayLocalIn (R.started src start received) env u → NoneTaken u → u.ended = none →
    recordOf R src ((u :: prior).map (Machine.asStatements (R.code src))) s act = some r →
    (key, x) ∈ (R.symbolic src).opens (PointReading.statement r.last) →
    AtAtomic (R.source src) u s act x ∨ WaitsAtomic (R.code src) u s act x
  | [], u, r, ex, _, _, live, record, mem => by
    left
    let t := u.asStatements (R.code src)
    have one : R.recordsOf src [t] = _ := recordsAt_one t
    unfold recordOf at record
    rw [List.map_cons, List.map_nil, one, Option.bind_some] at record
    by_cases hit : ∃ a ∈ startArrivals t, (s, act) = (a.strand, a.frame.readAct)
    · obtain ⟨a, ha, eq⟩ := hit
      rw [eq, into_get_self _ [] (startArrivals_strands (viewed_nodup ex)) ha, step_get_self] at record
      cases record
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨st, hst, id_, rest, frames⟩ := mem_startArrivals ha
      have strands : t.strands = u.strands.map (Strand.asStatements (R.code src) (viewNames u.running)) := by
        change (u.asStatements (R.code src)).strands = _
        rw [viewed_eq sites]
      rw [strands] at hst
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hst
      have shape : y.mode = .run ∧ y.completed = false ∧ y.pending = [] := by
        have ex : u = Machine.start (R.started src start received) := ex
        rw [ex] at hy
        cases List.mem_singleton.mp hy
        exact ⟨rfl, rfl, rfl⟩
      have look : u.strand? y.id = some y := strand?_of_nodup (FrameReach.struct_reaches (newest_reached ex)).nd hy
      have id_ : y.id = a.strand := id_
      have frames : y.frames.map (Frame.asStatement (viewNames u.running)) = a.frame :: rest := frames
      cases top : y.frames with
      | nil =>
        rw [top] at frames
        cases frames
      | cons g callers =>
        rw [top, List.map_cons] at frames
        have same := (List.cons.inj frames).1
        have mem : (key, x) ∈ (R.symbolic src).opens (PointReading.statement a.frame.point) := mem
        have point : PointReading.statement (g.asStatement (viewNames u.running)).point =
            PointReading.statement g.point := (point_reads (viewNames u.running) g.point).2.1
        rw [← same, point] at mem
        rw [← same, frame_reads, ← id_]
        exact ⟨g, ⟨live, y, look, shape.2.1, shape.2.2, shape.1, callers, top⟩, rfl, startsAtomic reads mem⟩
    · rw [into_get_other _ [] fun a ha eq => hit ⟨a, ha, eq⟩] at record
      cases record
  | m :: before, u, r, ex, rows, ordered, live, record, mem => by
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    let view := Machine.asStatements (R.code src)
    have reach := newest_reached earlier
    have prev := MemberRestriction.localRows (.step _ _ _ from_ step (.refl _)) rows
    have order := ordered.before reach (.step _ _ _ from_ step (.refl _))
    obtain ⟨w, hw⟩ := recordsOf_some (R := R) (src := src) (view m) (before.map view)
    have whole := record
    change recordOf R src (view u :: view m :: before.map view) s act = some r at record
    rw [recordOf, recordsOf_cons, hw, Option.map_some, Option.bind_some] at record
    by_cases hit : ∃ a ∈ stepArrivals (view m) (view u), (s, act) = (a.strand, a.frame.readAct)
    · obtain ⟨a, ha, key'⟩ := hit
      obtain ⟨open_, y, hy, id_, active, pending, mode, fs, head⟩ := mem_stepArrivals ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj key'
      have look := strand?_of_nodup (viewed_nodup ex) hy
      rw [id_] at look
      exact .inl (atomicArrival reads sites ex ⟨open_, y, look, active, pending, mode, fs, head⟩ whole mem)
    rw [into_get_other _ w fun a ha eq => hit ⟨a, ha, eq⟩] at record
    have old : recordOf R src (view m :: before.map view) s act = some r := by
      rw [recordOf, hw, Option.bind_some]
      exact record
    have there := located (b := R.started src start received) accepts formed texts once reach order
    rcases openedWait accepts formed texts once reads sites (prior := before) (u := m) earlier prev order
        (running_of_stepAt step) old mem with ⟨g, ready, same, at_⟩ | wait
    · by_cases own : from_.concerns = s
      · right
        have good : (R.code src).Good g.point := by
          obtain ⟨_, y, look, _, _, _, fs, frames⟩ := ready
          exact ((SourceStops.settled (rowsStay (b := R.started src start received) accepts formed texts once)
            reach y (List.mem_of_find?_eq_some look)).1 g (by rw [frames]; exact List.mem_cons_self)).1
        have plain := (atomicPlain formed good at_).1
        rw [← same, readAct_of_none (memberOf_plain plain)]
        exact atomicTurn (b := R.started src start received) formed there good ready at_ step own live
      · left
        obtain ⟨_, y, look, _⟩ := id ready
        have kept := StrandSteps.otherKeeps reach step look (Ne.symm own)
        exact ⟨g, ready_of_same live ready (look.trans kept.symm), same, at_⟩
    · by_cases own : from_.concerns = s
      · rcases waitTurn (b := R.started src start received) wait step own live with
          on | ⟨k, ready, same, plain, on, _⟩
        · exact .inr on
        · left
          have key' : (k.asStatement (viewNames u.running)).readAct = act := by
            rw [frame_reads, readAct_of_none (memberOf_plain plain)]
            exact same
          have arrives := atomicArrival (x := x) reads sites ex (viewed_ready sites ready on)
            (by rw [key']; exact whole) mem
          rw [key'] at arrives
          exact arrives
      · exact .inr (waitStays (b := R.started src start received) reach rows order wait step own live)

/-- What a record opened is the state of an object. -/
theorem openedState {ty : SourceTyping} {prior : ReadOrigins.History} {r : ArrivalRecord SourcePt} {key : String}
    {q : Place}
    (accepts : sourceRejections (R.code src).base.params (R.code src).base.source ty = [])
    (formed : SitesFormed (R.code src)) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : ty.SettlesAsRows (R.code src).base.params (R.code src).base.source) (reads : R.Reads src)
    (sites : (R.code src).sites.isEmpty = false)
    (ex : Execution (R.started src start received) env (u :: prior))
    (rows : RowsStayLocalIn (R.started src start received) env u) (ordered : NoneTaken u)
    (record : recordOf R src ((u :: prior).map (Machine.asStatements (R.code src))) s act = some r)
    (found : r.opened.lookup key = some q) : ∃ i, q.root = .state i := by
  obtain ⟨t, m, before, from_, a, old, x, sub, step, arrives, same, prev, opens, selected⟩ :=
    openingSource sites ex record found
  have here := execution_suffix _ _ _ ex sub
  have path := JoinStarts.suffix_reaches _ _ _ _ ex sub
  obtain ⟨_, earlier⟩ := execution_tail here
  have reach := newest_reached earlier
  have rowsT := MemberRestriction.localRows path rows
  have orderT := ordered.before (newest_reached here) path
  have rowsM := MemberRestriction.localRows (.step _ _ _ from_ step (.refl _)) rowsT
  have orderM := orderT.before reach (.step _ _ _ from_ step (.refl _))
  have there := located (b := R.started src start received) accepts formed texts once reach orderM
  have thereT := located (b := R.started src start received) accepts formed texts once (newest_reached here) orderT
  obtain ⟨openV, y, hy, id_, active, pending, mode, fs, head⟩ := mem_stepArrivals arrives
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  have liveT : t.ended = none := (viewed_ended (R.code src) t).symm.trans openV
  have look := strand?_of_nodup (viewed_nodup here) hy
  rw [id_] at look
  obtain ⟨f, ready, _, _⟩ := ready_viewed sites ⟨openV, y, look, active, pending, mode, fs, head⟩
  have waits := openedWait accepts formed texts once reads sites earlier rowsM orderM (running_of_stepAt step)
    prev opens
  -- An arrival is a step of its own strand, which was there before.
  have own : from_.concerns = a.strand := by
    apply Classical.byContradiction
    intro other
    obtain ⟨z, was⟩ : ∃ z, m.strand? a.strand = some z := by
      rcases waits with ⟨_, ⟨_, z, was, _⟩, _⟩ | ⟨z, _, _, _, _, _, _, was, _⟩ <;> exact ⟨z, was⟩
    have kept := StrandSteps.otherKeeps reach step was (Ne.symm other)
    have now : (t.asStatements (R.code src)).strand? a.strand =
        some (z.asStatements (R.code src) (viewNames t.running)) := by
      rw [viewed_strand sites, kept]
      rfl
    have before : (m.asStatements (R.code src)).strand? a.strand =
        some (z.asStatements (R.code src) (viewNames m.running)) := by
      rw [viewed_strand sites, was]
      rfl
    rcases arrival_moved (viewed_nodup here) arrives now with none_ | ⟨w, atW, steps, _⟩
    · rw [before] at none_
      cases none_
    · cases before.symm.trans atW
      exact steps rfl
  have running : ∀ {act x}, WaitsAtomic (R.code src) t a.strand act x → False := by
    rintro act x ⟨z, _, _, _, _, _, _, atZ, _, _, waiting, _⟩
    obtain ⟨_, w, atW, _, _, run, _⟩ := ready
    cases atZ.symm.trans atW
    rw [run] at waiting
    cases waiting
  rcases waits with ⟨g, before, _, at_⟩ | wait
  · exfalso
    have good : (R.code src).Good g.point := by
      obtain ⟨_, z, atZ, _, _, _, gs, frames⟩ := before
      exact ((SourceStops.settled (rowsStay (b := R.started src start received) accepts formed texts once)
        reach z (List.mem_of_find?_eq_some atZ)).1 g (by rw [frames]; exact List.mem_cons_self)).1
    exact running (atomicTurn (b := R.started src start received) formed there good before at_ step own liveT)
  rcases waitTurn (b := R.started src start received) wait step own liveT with on | ⟨k, turn, act, plain, _, i, get⟩
  · exact (running on).elim
  obtain ⟨_, z, atZ, _, _, _, gs, frames⟩ := turn
  have free : k.point.inside = none := by simp only [SourcePt.inside, plain]
  obtain ⟨d, p, slot, ⟨v, ts, bound, targets, hit⟩, rfl⟩ := selected
  rw [← act] at slot get
  have eq := (Root.binding.inj (viewNames_injective t.running _ _
    (slot.trans (thereT.fixed (List.mem_of_find?_eq_some atZ) frames free x).symm))).1
  subst d
  cases get.symm.trans bound
  have targets : some [(⟨.state i, []⟩ : Place)] = some ts := targets
  cases targets
  have place : p = ⟨.state i, []⟩ := by
    rcases hit with mem | base
    · exact List.mem_singleton.mp mem
    · have base : (none : Option Place) = some p := base
      cases base
  subst place
  exact ⟨i, (viewNames_rootMap t.running).state i⟩

#print axioms atomicPlain
#print axioms openedWait
#print axioms openedState

end Kernel.DescribeProof.MemberStacks
