module

public import Whitefoot.ConcurrencyProof.HandleOrder
public import Whitefoot.ConcurrencyProof.HandleTurns
public import Whitefoot.ConcurrencyProof.JoinFrozen
public import Whitefoot.ConcurrencyProof.LateSteps
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.ConcurrencyProof.StrandSteps
public import Whitefoot.ConcurrencyProof.StrandTrace
public import Whitefoot.DescribeProof.FirstReads
public import Whitefoot.JoinCover
public import Whitefoot.MemberSteps
public import Whitefoot.ReadyArrivalsProof
public import Whitefoot.SiteSeparation
public import Whitefoot.OwnProofs.ExitControlSame
public import Whitefoot.SiteLaunches
public import Whitefoot.SafetyProof.FirstReturn
public import Whitefoot.SafetyProof.LaunchTurn
public import Whitefoot.SafetyProof.MemberBinder
public import Whitefoot.SafetyProof.MemberIteration

/-! # The physical inputs of an independent iteration [PAR-1, PAR-2] -/

@[expose] public section

namespace Kernel.MemberEntry
open CallProof

private def BindingRead (r : StrandReach) (ev : RowEvent) : Prop :=
  ∃ act x, ev = .access {kind := .read, place := (Place.binding act x).redirectBy r.redirect} none

private theorem refsKeep {reach : StrandReach} {s : Store} {before after : List RowEvent}
    {home : String → ActId} {names : List String} {seen : List (String × Held)}
    {next : List (String × Held) → SourcePt} {dest : SourcePt}
    (ran : execRow reach (readRefs home names seen fun refs => .finish (.goto (next refs))) s before =
      .ok s after (.goto dest)) : before <+: after ∧
      ∀ ev ∈ after, ev ∈ before ∨ BindingRead reach ev := by
  induction names generalizing seen before with
  | nil =>
    simp only [readRefs, execRow] at ran
    cases ran
    exact ⟨List.prefix_refl _, fun _ mem => .inl mem⟩
  | cons name names ih =>
    rw [readRefs, execRow] at ran
    split at ran
    · obtain ⟨pre, reads⟩ := ih ran
      refine ⟨(List.prefix_append _ _).trans pre, ?_⟩
      intro ev mem
      rcases reads ev mem with old | fresh
      · rcases List.mem_append.mp old with earlier | last
        · exact .inl earlier
        exact .inr ⟨home name, name, List.mem_singleton.mp last⟩
      exact .inr fresh
    · cases ran

private def Recorded (a b : Machine SourcePt) (id : StrandId) (d : Place) : Prop :=
  ∃ ev ∈ stepEvents a b, ev.strand = id ∧ ev.kind = .access {kind := .read, place := d}

private theorem logReads {code : Started SiteCode} {env : Env} {a b : Machine SourcePt}
    {id : StrandId} {parent : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {events : List RowEvent} {dest : SourcePt}
    (reach : Reaches code env (Machine.start code) a) (step : stepBy code env a id = some b)
    (look : a.strand? id = some parent) (pending : parent.pending = []) (mode : parent.mode = .run)
    (frames : parent.frames = f :: fs)
    (ran : execRow parent.reach (Code.rowAt code f.point f.act) a.store [] = .ok a.store events (.goto dest))
    (d : Place) (read : RowEvent.access {kind := .read, place := d} none ∈ events) :
    Recorded a b id d := by
  have uses : StepUses.Ran code a parent f fs a.store events (.goto dest) := ⟨pending, mode, frames, ran⟩
  obtain ⟨later, batch⟩ := row_batch reach step look uses
  unfold Recorded
  rw [batch]
  have listed := List.mem_map_of_mem (f := (rowStamp code a a.store parent f fs (.goto dest)).kind) read
  refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ listed)),
    Lineage.foundId look, ?_⟩
  rfl

private def QuietGuard (a b : Machine SourcePt) (id : StrandId) : Prop :=
  ∀ ev ∈ stepEvents a b, ∀ other : Event, other.strand ≠ id → other.kind ≠ .join id →
    directE ev other = false

/-- A goto adds no control suffix. The entire turn consists of reads
of bindings (including relocated copies) and an optional window stamp. -/
private theorem quietGuard {code : Started SiteCode} {env : Env} {a b : Machine SourcePt}
    {id : StrandId} {parent : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {events : List RowEvent} {dest : SourcePt}
    (reach : Reaches code env (Machine.start code) a) (step : stepBy code env a id = some b)
    (look : a.strand? id = some parent) (pending : parent.pending = []) (mode : parent.mode = .run)
    (frames : parent.frames = f :: fs)
    (ran : execRow parent.reach (Code.rowAt code f.point f.act) a.store [] = .ok a.store events (.goto dest))
    (reads : ∀ ev ∈ events, BindingRead parent.reach ev) : QuietGuard a b id := by
  obtain ⟨m, es, ctl, done⟩ := ReplaySteps.rowNextOf step look pending mode frames ran
  let w := rowStamp code a a.store parent f fs (.goto dest)
  have trace : b.trace.toList = a.trace.toList ++ (w.kinds events).map
      (fun k => ({strand := parent.id, kind := k, origin := a.originOf parent.id} : Event)) := by
    rw [done]
    simp only [applyControl] at ctl
    cases ctl
    change (a.afterStampedRow parent.id a.store events w).trace.toList = _
    rw [Machine.afterStampedRow_eq, PlaceFrame.trace_note,
      ChildEvents.emit_trace _ _ _ (FrameStep.inv_reaches reach (FrameStep.inv_start code)).record]
  intro ev mem other diff noJoin
  rw [StepCounts.stepEvents_append trace] at mem
  obtain ⟨k, listed, rfl⟩ := List.mem_map.mp mem
  have ne : (parent.id == other.strand) = false :=
    beq_eq_false_iff_ne.mpr (fun eq => diff (eq.symm.trans (Lineage.foundId look)))
  have join : (match other.kind with
      | .join c => parent.id == c
      | _ => false) = false := by
    split
    · rename_i c kind
      exact beq_eq_false_iff_ne.mpr fun eq => noJoin (kind.trans
        (congrArg EvKind.join (eq.symm.trans (Lineage.foundId look))))
    · rfl
  rcases List.mem_append.mp listed with row | window
  · obtain ⟨raw, present, rfl⟩ := List.mem_map.mp row
    obtain ⟨act, x, rfl⟩ := reads _ present
    obtain ⟨owner, name, root⟩ := reachedWholeBinding reach look act x
    unfold Strand.reached at root
    rw [root]
    simp only [directE, ne, WindowStamp.kind, Event.shared, WindowStamp.access,
      Access.shared, Place.binding, Bool.false_and, Bool.false_or, Bool.or_false]
    exact join
  · obtain ⟨boundary, _, rfl⟩ := List.mem_map.mp window
    simp only [directE, ne, Event.shared, Bool.false_and, Bool.false_or, Bool.or_false]
    exact join

private theorem savedWords {parent : Strand SourcePt} {s : Store} {events : List RowEvent}
    {lower upper : Place} {home : String → ActId} {names : List String}
    {next : Int → Int → List (String × Held) → SourcePt} {leave dest : SourcePt}
    {lo hi : Int} {refs inside owner}
    (caller : dest.caller = some (.launch (some (lo,hi)) refs inside))
    (ran : execRow parent.reach (headerReads lower upper home names next leave) s [] =
      .ok s events (.goto dest))
    (low : ∃ a x, lower = Place.binding a x) (high : ∃ a x, upper = Place.binding a x)
    (exit : leave.caller ≠ dest.caller)
    (saves : ∀ l u xs, (next l u xs).caller = some (.launch (some (l,u)) xs owner)) :
    inside = owner ∧ (∀ ev ∈ events, BindingRead parent.reach ev) ∧
    (RowEvent.access {kind := .read, place := parent.reached lower} none ∈ events ∧
      RowEvent.access {kind := .read, place := parent.reached upper} none ∈ events) ∧
    s.get? (parent.reached lower) = some (.owned (.int 64 false lo)) ∧
    s.get? (parent.reached upper) = some (.owned (.int 64 false hi)) ∧
    lo < hi ∧ refs.map Prod.fst = names ∧
    ∀ x v, (x,v) ∈ refs → s.get? (parent.reached (Place.binding (home x) x)) = some v := by
  rw [headerReads, execRow] at ran
  split at ran
  · rename_i _ _ a
    rw [execRow] at ran
    split at ran
    · rename_i _ _ b
      split at ran
      · rename_i l u
        split at ran
        · rename_i less
          obtain ⟨more, destEq, listed, reads⟩ := prepared ran
          rw [List.nil_append] at destEq
          rw [destEq, saves] at caller
          cases caller
          obtain ⟨kept, all⟩ := refsKeep ran
          refine ⟨rfl, ?_, ⟨kept.subset List.mem_cons_self, kept.subset (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
            a, b, less, listed, reads⟩
          intro ev mem
          rcases all ev mem with old | fresh
          · obtain ⟨act, x, rfl⟩ := low
            obtain ⟨act', y, rfl⟩ := high
            simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
              or_false] at old
            rcases old with rfl | rfl
            · exact ⟨act, x, rfl⟩
            · exact ⟨act', y, rfl⟩
          exact fresh
        · simp only [execRow] at ran
          cases ran
          exact absurd rfl exit
      · cases ran
    · cases ran
  · cases ran

private theorem guardCommit {code : Started SiteCode} {env : Env} {m m' : Machine SourcePt}
    {id : StrandId} {x : Strand SourcePt} {f : Frame SourcePt} {fs events dest}
    (here : m.strand? id = some x) (frames : x.frames = f :: fs)
    (pending : x.pending = []) (mode : x.mode = .run)
    (step : stepBy code env m id = some m')
    (ran : execRow x.reach (Code.rowAt code f.point f.act) m.store [] =
      .ok m.store events (.goto dest)) : m'.store = m.store := by
  obtain ⟨next, effects, raw⟩ := stepBy_next step
  simp only [stepBy, raw] at step
  split at step
  · obtain rfl := Option.some.inj step
    change next.store = m.store
    obtain ⟨going, ⟨other, found, active⟩, room⟩ := stepStrand_next_shape raw
    obtain rfl := Option.some.inj (here.symm.trans found)
    let advanced := { x with steps := x.steps + 1 }
    have top : advanced.frames = f :: fs := frames
    have row : execRow advanced.reach (Code.rowAt code f.point f.act) m.store [] =
        .ok m.store events (.goto dest) := ran
    rw [stepStrand_row going here active room pending mode] at raw
    change rowStep code env m advanced = _ at raw
    simp only [rowStep, top, row] at raw
    rw [ControlSame.goto_store raw, Machine.noteClaims_store, Machine.emit_store]
  · cases step

/-- Read the saved range at the starter's last turn before this launch.
The enclosing member selects each home before the strand redirects it. -/
private theorem lastGuard {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside)) :
    ∃ i : Fin j, ∃ parent : Strand SourcePt,
      (ms i.val).strand? st.id = some parent ∧ parent ≠ st ∧
      stepBy code env (ms i.val) st.id = some (ms (i.val+1)) ∧
      (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) ∧
      QuietGuard (ms i.val) (ms (i.val+1)) st.id ∧
      (ms (i.val+1)).store = (ms i.val).store ∧
      (∀ x ∈ [n.root, hiddenName "upper" site.first], Recorded (ms i.val) (ms (i.val+1)) st.id
        (parent.reached (Place.binding (homeIn inside g.act x) x))) ∧
      (∀ x, (ms i.val).store.rootExists
        (parent.reached (Place.binding (homeIn inside g.act x) x)).root = true) ∧
      let read := fun x => (ms i.val).store.get? (parent.reached (Place.binding (homeIn inside g.act x) x))
      read n.root = some (.owned (.int 64 false lo)) ∧
      read (hiddenName "upper" site.first) = some (.owned (.int 64 false hi)) ∧
      lo < hi ∧ refs.map Prod.fst = usedRefs fn [site.first] ∧
      ∀ x v, (x,v) ∈ refs → read x = some v := by
  obtain ⟨i, parent, frame, fs, events, strand, frames, pending, mode, step, stable, own, name, pos, phase, role, ran⟩ :=
    SavedTurn.guardBefore inputs run L atSite loop
  have changed : parent ≠ st := by
    intro eq
    obtain ⟨_, top⟩ := L.site.2.2.2.1
    rw [eq, top] at frames
    have same := (List.cons.inj frames).1
    rw [← same] at role
    rcases role with plain | ⟨w, member, _⟩
    · rw [caller] at plain
      cases plain
    · rw [caller] at member
      cases member
  refine ⟨i, parent, strand, changed, step, stable, ?_⟩
  have store := guardCommit strand frames pending mode step ran
  have quiet := quietGuard (run.started (Nat.le_of_lt (Nat.lt_trans i.isLt L.begins.lt))) step strand
    pending mode frames ran
  have live : ∀ x, (ms i.val).store.rootExists
      (parent.reached (Place.binding (homeIn frame.point.inside frame.act x) x)).root = true := by
    intro x
    have le := Nat.le_of_lt (Nat.lt_trans i.isLt L.begins.lt)
    have reach := run.started le
    obtain ⟨_, _, raw⟩ := stepBy_next step
    obtain ⟨_, ⟨other, look, active⟩, _⟩ := stepStrand_next_shape raw
    obtain rfl := Option.some.inj (strand.symm.trans look)
    rw [Strand.reached, Strand.reach_redirect, Place.redirectBy]
    split
    · rename_i cell copy hit
      have mem : (cell, copy) ∈ parent.redirect := List.mem_of_find?_eq_some hit
      change (ms i.val).store.rootExists copy.root = true
      cases root : copy.root with
      | binding a name =>
        exact List.contains_iff_mem.mpr (liveRedirects reach strand active _ mem a name root)
      | _ => rfl
    · have home := (inputs.alignedAt run le).homeLive reach x parent frame fs
        (by rw [CalleeRows.found_id strand]; exact strand) active frames
      exact List.contains_iff_mem.mpr home
  have counts : DescribeProof.RootTypes.Counts fn site.first h := siteCounts lookup
  obtain ⟨s0, _, atLoop, _⟩ := counts n counter
  have hasInfo : ∃ pi, posInfo fn site.first = some pi := by
    unfold posInfo
    rw [atLoop, Option.map_some]
    exact ⟨_, rfl⟩
  obtain ⟨pi, info⟩ := hasInfo
  have log := logReads (run.started (Nat.le_of_lt (Nat.lt_trans i.isLt L.begins.lt))) step strand
    pending mode frames ran
  rw [countedRoot counts counter info, ← pos, ← own]
  have info' : posInfo fn frame.point.pos = some pi := by rw [pos]; exact info
  have valid : frame.point.caller = none ∨
      ∃ w, frame.point.caller = some (.member w) ∧ code.code.hasMember w = true := by
    rcases role with plain | ⟨w, member, has, _⟩
    · exact .inl plain
    · exact .inr ⟨w, member, has⟩
  have body : code.code.base.source.fn? frame.point.fn = some fn := by rw [name]; exact found
  have isLoop : code.code.isLoop frame.point.fn frame.point.pos = true :=
    List.any_eq_true.mpr ⟨site, List.mem_of_find?_eq_some atSite, by simp [name, pos, loop]⟩
  have row := (DescribeProof.Loop.atHeader (b := code) (g := frame) valid (.inl phase) body isLoop).2
  rw [ite_eq_left phase] at row
  unfold DescribeProof.Loop.localPoint at row
  rw [ordinaryHeader fn {frame.point with caller := none} frame.act pi info'] at row
  rw [row] at ran
  rcases role with plain | ⟨w, member, _, region⟩
  · have outside : frame.point.inside = none := by simp [SourcePt.inside, plain]
    rw [outside, DescribeProof.Loop.withinFrame] at ran
    obtain ⟨rfl, all, logged, result⟩ := savedWords (parent := parent) (owner := none) caller ran
      ⟨_, _, rfl⟩ ⟨_, _, rfl⟩
      (by simp [caller]) (fun _ _ _ => rfl)
    rw [outside] at live
    refine ⟨quiet all, store, ?_, live, result⟩
    intro x mem
    apply log
    rcases List.mem_cons.mp mem with rfl | last
    · exact logged.1
    obtain rfl := List.mem_singleton.mp last
    exact logged.2
  · have nested : frame.point.inside = some w := by simp [SourcePt.inside, member]
    rw [nested, DescribeProof.Loop.withinFrame, nestedHeader] at ran
    obtain ⟨rfl, all, logged, result⟩ := savedWords (parent := parent) (owner := some w) caller ran
      (by simp [MemberAt.place, Place.binding]) (by simp [MemberAt.place, Place.binding])
      (by simp [MemberAt.next, region, caller]) (by intros; simp [MemberAt.next, region])
    rw [nested] at live
    refine ⟨quiet all, store, ?_, live, ?_⟩
    · intro x mem
      apply log
      rcases List.mem_cons.mp mem with rfl | last
      · simpa [MemberAt.place, Place.binding, homeIn] using logged.1
      obtain rfl := List.mem_singleton.mp last
      simpa [MemberAt.place, Place.binding, homeIn] using logged.2
    simpa [MemberAt.place, Place.binding, homeIn] using result

/-- Read the saved range at the starter's last turn before this launch.
The enclosing member selects each home before the strand redirects it. -/
theorem guardReads {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside)) :
    ∃ i : Fin j, ∃ parent : Strand SourcePt,
      (ms i.val).strand? st.id = some parent ∧
      stepBy code env (ms i.val) st.id = some (ms (i.val+1)) ∧
      (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) ∧
      let read := fun x => (ms i.val).store.get? (parent.reached (Place.binding (homeIn inside g.act x) x))
      read n.root = some (.owned (.int 64 false lo)) ∧
      read (hiddenName "upper" site.first) = some (.owned (.int 64 false hi)) ∧
      lo < hi ∧ refs.map Prod.fst = usedRefs fn [site.first] ∧
      ∀ x v, (x,v) ∈ refs → read x = some v := by
  obtain ⟨i, parent, here, _, step, stable, _, _, _, _, rest⟩ := lastGuard inputs run L atSite loop found lookup counter caller
  exact ⟨i, parent, here, step, stable, rest⟩

section
variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {p i : Nat}

private def EarlierCell (code : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (i : Nat) (r : Root) : Prop :=
  ∃ l < i, ∃ (parent : Strand SourcePt) (g : Frame SourcePt), ∃ entries cells next,
    stepBy code env (ms l) parent.id = some (ms (l+1)) ∧
    AtSite code.code (ms l) parent g entries cells next ∧
    ∃ cl ∈ cells, cl.cell.root = r

private theorem joiningSource (run : RunTo code env ms p) (le : i ≤ p) :
    ∀ l ≤ i, ∀ s x, (ms l).strand? s = some x → ∀ ids cells next, x.mode = .joining ids cells next →
      ∀ cl ∈ cells, EarlierCell code env ms i cl.cell.root := by
  intro l
  induction l with
  | zero =>
    intro _ s x look ids cells next mode
    rw [run.1] at look
    rw [(SerialJoins.start_strand look).1] at mode
    cases mode
  | succ l ih =>
    intro lt s x look ids cells next mode cl mem
    have prior := ih (Nat.le_of_lt lt)
    have bound : l < p := Nat.lt_of_lt_of_le lt le
    obtain ⟨src, step⟩ := run.2 l bound
    rcases SerialJoins.records (run.started (Nat.le_of_lt bound)) step look with
      same | ⟨y, rfl, old, _, entered⟩ | ⟨_, _, _, never⟩ | ⟨running, _⟩
    · exact prior s x same ids cells next mode cl mem
    · rcases entered ids cells next mode with ⟨_, eq⟩ |
        ⟨active, idle, _, _, f, fs, store, evs, ctl, frames, row, how⟩
      · exact prior s y old ids cells next (eq.symm.trans mode) cl mem
      rcases how with ⟨rfl, _⟩ | ⟨entries, rfl, _⟩
      · cases mem
      refine ⟨l, lt, y, f, entries, cells, next, ?_,
        ⟨Lineage.lookupSelf old, idle, active, ⟨fs, frames⟩, store, evs, row⟩, cl, mem, rfl⟩
      rw [Lineage.foundId old]
      exact step
    · exact (never ids cells next mode).elim
    · rw [running] at mode
      cases mode

private theorem redirectSource (run : RunTo code env ms p) (le : i ≤ p) :
    ∀ l ≤ i, ∀ z ∈ (ms l).strands, ∀ e ∈ z.redirect, EarlierCell code env ms i e.1.root := by
  intro l
  induction l with
  | zero =>
    intro _ z hz e he
    rw [run.1] at hz
    cases List.mem_singleton.mp hz
    cases he
  | succ l ih =>
    intro lt z hz e he
    have prior := ih (Nat.le_of_lt lt)
    obtain ⟨src, step⟩ := run.2 l (Nat.lt_of_lt_of_le lt le)
    rcases HeldLive.stepRecords step with ⟨x, X, get, _, now, fol, all⟩ | same
    · have before := prior x (List.mem_of_find?_eq_some get) e
      rcases all z hz with was | rfl | born
      · exact prior z was e he
      · rw [fol.same.redirect] at he
        exact before he
      rcases born.layer with empty | ⟨ids, cells, next, mode, shape⟩
      · rw [empty] at he
        cases he
      rw [shape, ReplayPlaces.redirectOf, fol.same.redirect] at he
      rcases List.mem_append.mp he with added | inherited
      · obtain ⟨n, hn, rfl⟩ := (JoinProtection.inLayer (z := z.id) (cells := cells)).mp added
        exact joiningSource run le (l+1) lt _ X now ids cells next mode _ (List.getElem_mem hn)
      · exact before inherited
    · rw [same] at hz
      exact prior z hz e he

end

/-- A redirect can only come from a cell installed by a strictly earlier
launch in this run. The candidate occurrence need not be the current use. -/
theorem redirectCandidate
    {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p i : Nat} {s : StrandId} {z : Strand SourcePt}
    (run : RunTo code env ms p) (le : i ≤ p) (look : (ms i).strand? s = some z)
    (act : ActId) (x : String)
    (moved : z.reached (Place.binding act x) ≠ Place.binding act x) :
    ∃ l < i, ∃ (parent : Strand SourcePt) (g : Frame SourcePt),
      ∃ entries cells next, ∃ (site : SourceSite) (fn : SourceFn),
      stepBy code env (ms l) parent.id = some (ms (l+1)) ∧
      AtSite code.code (ms l) parent g entries cells next ∧
      code.code.siteAt g.point = some site ∧ code.code.base.source.fn? site.fn = some fn ∧
      act = homeIn g.point.inside g.act x ∧
      (∃ cl ∈ cells, cl.cell = Place.binding act x) ∧
      (∃ u, (siteBindings code.code.base.source fn code.code.base.params).lookup x = some (.owned u)) ∧
      ∃ m ∈ site.solo, x ∉ declaredInside m fn ∧
        ∃ pos node name, (pos,node) ∈ m.statementNodes fn ∧
          name ∈ (MemberCtx.of code.code.base.params code.code.base.source fn site.outer m).mayCell node ∧
          (scopeAt fn pos).lookup name = some x := by
  unfold Strand.reached Place.redirectBy at moved
  split at moved
  · rename_i cell copy found
    have mem := List.mem_of_find?_eq_some found
    rw [ReplayPlaces.redirectOf] at mem
    obtain ⟨l, lt, parent, g, entries, cells, next, step, launch, cl, listed, root⟩ :=
      redirectSource run le i (Nat.le_refl _) z (List.mem_of_find?_eq_some look) _ mem
    have hit := List.find?_some found
    change cell.covers (Place.binding act x) = true at hit
    obtain ⟨_, _, part, over⟩ := (CellPlaces.covers_iff _ _).mp hit
    have eq : Root.binding act x = cl.cell.root := (ov_covers_iff.mp over).1.trans (part.root.trans root.symm)
    obtain ⟨store, events, row⟩ := launch.2.2.2.2
    obtain ⟨site, atSite, _, layout, _⟩ := SiteCode.launch_row row
    have actual := listed
    rw [layout, SourceSite.launchCells] at listed
    obtain ⟨candidate, member, rfl⟩ := List.mem_map.mp listed
    change Root.binding act x = Root.binding (homeIn g.point.inside g.act candidate.root) candidate.root at eq
    obtain ⟨home, rfl⟩ := Root.binding.inj eq
    cases known : code.code.base.source.fn? site.fn with
    | none => simp [SourceSite.cells, known] at member
    | some fn =>
      obtain ⟨index, item⟩ := List.getElem?_of_mem member
      obtain ⟨u, typed, _, occurrence⟩ := cellCandidate known item
      refine ⟨l, lt, parent, g, entries, cells, next, site, fn, step, launch, atSite, known,
        home, ?_, ⟨u, typed⟩, occurrence⟩
      rw [home]
      exact ⟨_, actual, rfl⟩
  · exact (moved rfl).elim

#print axioms redirectCandidate

/-- Every redirect source was looked up by a source name. Compiler slots
begin with a character that the source reading excludes from such names. -/
theorem hiddenDirect {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p i : Nat} {s : StrandId} {z : Strand SourcePt} {bound : List (String × Owned)}
    (reads : SiteReads code.code.base.source code.code.base.params bound)
    (run : RunTo code env ms p) (le : i ≤ p) (look : (ms i).strand? s = some z)
    (act : ActId) (label : String) (pos : SPos) :
    z.reached (Place.binding act (hiddenName label pos)) = Place.binding act (hiddenName label pos) := by
  apply Classical.byContradiction
  intro moved
  obtain ⟨_, _, _, _, _, _, _, _, fn, _, _, _, found, _, _, _, _, _, _, atPos, _, _, _, _, scope⟩ :=
    redirectCandidate run le look act _ moved
  have names := DescribeProof.FirstReads.reads_unhashed reads
    (show fn ∈ code.code.base.source.fns from List.mem_of_find?_eq_some found)
  exact DescribeProof.FirstReads.hidden_hashed label pos ((SourceNames.scopeAt names atPos).lookup scope)

/-- A new strand's redirect sources already had live homes before the
strand's number was allocated. Later turns preserve the redirect table. -/
theorem localDirect {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p i : Nat} {s : StrandId} {z : Strand SourcePt} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (le : i ≤ p) (look : (ms i).strand? s = some z)
    (act : ActId) (x : String) (own : s <+: act.1) :
    z.reached (Place.binding act x) = Place.binding act x := by
  suffices all : ∀ t ≤ p, ∀ y ∈ (ms t).strands, y.id <+: act.1 →
      y.reached (Place.binding act x) = Place.binding act x by
    exact all i le z (List.mem_of_find?_eq_some look) (by rw [Lineage.foundId look]; exact own)
  intro t
  induction t with
  | zero =>
    intro _ y mem _
    rw [run.1] at mem
    cases List.mem_singleton.mp mem
    rfl
  | succ t ih =>
    intro bound y mem under
    have upto := Nat.le_of_succ_le bound
    obtain ⟨src, step⟩ := run.2 t bound
    have state := FrameReach.struct_reaches (run.started upto)
    rcases FrameReach.taken state.inv state.nd state.org step with
      ⟨same, _⟩ | ⟨old, next, new, gone, born, get, moved, _⟩
    · rw [same] at mem
      exact ih upto y mem under
    rcases moved.strands y mem with rfl | ⟨was, _⟩ | child
    · rw [moved.id] at under
      have direct := ih upto old (List.mem_of_find?_eq_some get) under
      rw [Strand.reached, Strand.reach_redirect, moved.redirect]
      rwa [Strand.reached, Strand.reach_redirect] at direct
    · exact ih upto y was under
    apply Classical.byContradiction
    intro hit
    have found : (ms (t+1)).strand? y.id = some y :=
      OwnStep.find?_of_nodup (FrameReach.struct_reaches (run.started bound)).nd mem
    obtain ⟨l, lt, parent, g, _, _, _, _, _, turn, site, _, _, home, _⟩ :=
      redirectCandidate run bound found act x hit
    have earlier := Nat.le_of_lt_succ lt
    have before := Nat.le_trans earlier upto
    have reach := run.started before
    obtain ⟨_, _, raw⟩ := stepBy_next turn
    obtain ⟨_, ⟨other, lookup, active⟩, _⟩ := stepStrand_next_shape raw
    obtain rfl := Option.some.inj (site.1.symm.trans lookup)
    obtain ⟨fs, frames⟩ := site.2.2.2.1
    have live : act ∈ (ms l).store.acts := by
      rw [home]
      exact (inputs.alignedAt run before).homeLive reach x parent g fs site.1 active frames
    have inv := FrameStep.inv_reaches reach (FrameStep.inv_start code)
    have used := (inv.acts act live).2.above under
    exact (FrameReach.Struct.moved_born moved y child).fresh
      (FrameStep.reservedGrow used (startsGrow (run.reaches earlier upto) inv))

#print axioms localDirect

/-- A chain starting in the saving turn must take a first direct edge
out of that turn before it can order an intervening write. -/
private theorem guardChain {m n u : Machine SourcePt}
    (pre : n.trace.toList <+: u.trace.toList)
    (apart : ∀ a ∈ stepEvents m n, ∀ b ∈ stepEvents n u, directE a b = false)
    {i j : Nat} (lo : m.trace.size ≤ i) (mid : i < n.trace.size)
    (chain : Relation.TransGen (fun p q => direct u.trace p q = true) i j) :
    j < n.trace.size := by
  have one : ∀ {k l : Nat}, m.trace.size ≤ k → k < n.trace.size →
      direct u.trace k l = true → l < n.trace.size := by
    intro k l start bound edge
    have ⟨lt, last⟩ := direct_lt edge
    apply Nat.lt_of_not_ge
    intro later
    have x : n.trace[k]? = some n.trace[k] := by simp [bound]
    have y : u.trace[l]? = some u.trace[l] := by simp [last]
    rw [direct_eq_directE ((getElem?_of_prefix pre bound).trans x) y lt,
      apart _ (StrandTrace.mem_events start x) _ (StrandTrace.mem_events later y)] at edge
    cases edge
  induction chain with
  | single edge => exact one lo mid edge
  | tail earlier edge ih =>
    exact one (Nat.le_trans lo (Nat.le_of_lt (transGen_lt earlier).1)) ih edge

private theorem guardSpared {m n u : Machine SourcePt} {a b : Event} {d : Place}
    (pre : n.trace.toList <+: u.trace.toList) (free : ¬ Race u.trace)
    (apart : ∀ a ∈ stepEvents m n, ∀ b ∈ stepEvents n u, directE a b = false)
    (hit : a ∈ stepEvents m n) (read : a.kind = .access {kind := .read, place := d})
    (other : b ∈ stepEvents n u) : b.writesOver d = false := by
  obtain ⟨i, lo, ai⟩ := HandleOrder.step_index hit
  obtain ⟨j, hi, bj⟩ := HandleOrder.step_index other
  have mid := (Array.getElem?_eq_some_iff.mp ai).1
  have au : u.trace[i]? = some a := (getElem?_of_prefix pre mid).trans ai
  have diff : (a.strand != b.strand) = true := by
    have bad := apart a hit b other
    simp only [directE, Bool.or_eq_false_iff] at bad
    simp [bne, bad.1.1.1.1]
  apply Bool.eq_false_iff.mpr
  intro write
  obtain ⟨w, kind, wr, ov⟩ := Event.writesOver_iff.mp write
  apply free
  apply races_intro (Nat.lt_of_lt_of_le mid hi) (Array.getElem?_eq_some_iff.mp bj).1
  · rw [conflict_eq_conflictE au bj]
    have flip : d.overlaps w.place = true := by
      unfold Place.overlaps at ov ⊢
      rw [Bool.or_comm]
      exact ov
    simp [conflictE, read, kind, diff, Access.overlaps, flip, wr]
  · intro chain
    exact (Nat.not_lt_of_le hi) (guardChain pre apart lo mid chain)

private theorem counterInside {fn : SourceFn} {pos : SPos} {h : HeaderInfo} {n : Counted}
    (counts : DescribeProof.RootTypes.Counts fn pos h) (counter : h.counted = some n)
    (m : SoloMember) (pre : m.region <+: pos) : n.root ∈ declaredInside m fn := by
  obtain ⟨t, x, atPos, kind, binds, root, _⟩ := counts n counter
  have here : pos ∈ m.positions fn :=
    List.mem_filter.mpr ⟨mem_bodyPositions atPos, List.isPrefixOf_iff_prefix.mpr pre⟩
  have self : ∀ s : Tree, s.prod = "for_stmt" → s.stmt = s := by
    intro s form
    have other : s.prod ≠ "stmt" := by rw [form]; decide
    unfold Tree.stmt
    split
    · exact absurd rfl other
    · rfl
  have names : bindsIn t 0 = [x] := by
    unfold bindsIn at binds ⊢
    rw [self t.stmt kind] at binds
    exact binds
  have block : 0 ∈ List.range (blocksOf t).length := by
    simp [blocksOf, valueForm?, formBlocks, kind]
  unfold declaredInside
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨pos, here, List.mem_append_right _ ?_⟩
  rw [atPos]
  exact List.mem_flatMap.mpr ⟨0, block, List.mem_map.mpr ⟨x, by simp [names], root.symm⟩⟩

section

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside))
    {i : Fin j} {parent : Strand SourcePt} (here : (ms i.val).strand? st.id = some parent)
    (changed : parent ≠ st) (stable : ∀ l, i.val < l → l < j → (ms l).strand? st.id = some st)

private theorem guardEventStep {ev : Event} (before : j ≤ p)
    (mem : ev ∈ stepEvents (ms (i.val+1)) (ms j)) (path : RunTo code env ms p) :
    ∃ l, i.val < l ∧ l < j ∧ ev ∈ stepEvents (ms l) (ms (l+1)) := by
  suffices split : ∀ t, i.val + 1 ≤ t → t ≤ j →
      ev ∈ stepEvents (ms (i.val+1)) (ms t) →
      ∃ l, i.val < l ∧ l < t ∧ ev ∈ stepEvents (ms l) (ms (l+1)) from
    split j i.isLt (Nat.le_refl _) mem
  intro t le
  induction le with
  | refl =>
    intro _ hit
    obtain ⟨k, low, atK⟩ := HandleOrder.step_index hit
    exact (Nat.not_lt_of_le low (Array.getElem?_eq_some_iff.mp atK).1).elim
  | @step t after ih =>
    intro upto hit
    have limit := Nat.le_trans upto before
    have earlier := Nat.le_of_succ_le limit
    have inv := FrameStep.inv_reaches (path.started earlier) (FrameStep.inv_start code)
    have pre := JoinFrozen.tracePrefixInv
      (FrameStep.inv_reaches (path.started (Nat.le_trans after earlier)) (FrameStep.inv_start code))
      (path.reaches after earlier)
    rw [JoinFrozen.eventsSplit pre (JoinFrozen.tracePrefixInv inv (path.reaches (Nat.le_succ t) limit))] at hit
    rcases List.mem_append.mp hit with old | last
    · obtain ⟨l, lo, hi, found⟩ := ih (Nat.le_of_succ_le upto) old
      exact ⟨l, lo, Nat.lt_succ_of_lt hi, found⟩
    exact ⟨t, after, Nat.lt_succ_self _, last⟩

include run L stable in
/-- A join needs a completed child. The saved starter is still active
at every intervening turn, including when it is itself a member. -/
theorem guardNoJoin : ∀ ev ∈ stepEvents (ms (i.val+1)) (ms j), ev.kind ≠ .join st.id := by
  intro ev mem kind
  obtain ⟨l, after, lt, hit⟩ := guardEventStep (i := i) (Nat.le_of_lt L.begins.lt) mem run
  have before := Nat.lt_trans lt L.begins.lt
  have reach := run.started (Nat.le_of_lt before)
  obtain ⟨src, step⟩ := run.2 l before
  obtain ⟨s, x, ids, cells, next, rfl, look, idle, mode, member⟩ :=
    HandleSteps.join_source reach step hit kind
  have joins : x.mode.joins st.id = true := by
    rw [mode]
    exact List.contains_iff_mem.mpr member
  have recOn := (FrameStep.inv_reaches reach (FrameStep.inv_start code)).record
  have done := (StrandTrace.joinsFirst recOn step (by simp) look idle joins).1 st (stable l after lt)
  obtain ⟨_, _, _, ready⟩ := L.running
  rw [ready.active] at done
  cases done

include run L stable in
/-- In run mode a turn by the starter would advance its step count.
A termination event cannot precede the launch. -/
theorem guardOther : ∀ ev ∈ stepEvents (ms (i.val+1)) (ms j), ev.strand ≠ st.id := by
  intro ev mem same
  obtain ⟨l, after, lt, hit⟩ := guardEventStep (i := i) (Nat.le_of_lt L.begins.lt) mem run
  obtain ⟨_, _, _, ready⟩ := L.running
  have limit : l + 1 < p := Nat.lt_of_le_of_lt lt L.begins.lt
  obtain ⟨_, later⟩ := run.2 (l+1) limit
  have going := LateSteps.goingBefore later
  have before := Nat.lt_trans lt L.begins.lt
  obtain ⟨src, step⟩ := run.2 l before
  have live : src ≠ .terminate := by
    rintro rfl
    have ended := ReadyArrivalsProof.terminate_ended step
    rw [going] at ended
    cases ended
  have own : st.id = src.concerns := by
    rcases StepEvents.after step with ⟨_, _, made⟩ | ⟨term, _⟩
    · exact same.symm.trans (made.log.events hit).1
    exact (live term).elim
  have get := stable l after lt
  cases src with
  | terminate => exact live rfl
  | host s =>
    change st.id = s at own
    subst s
    simp [stepAt, produceStep, get, ready.mode] at step
  | strand s =>
    change st.id = s at own
    subst s
    rcases StrandSteps.ownCount (run.started (Nat.le_of_lt before)) step get with
      ended | ⟨t, next, inc⟩
    · rw [going] at ended
      cases ended
    have finalLook : (ms (l+1)).strand? st.id = some st := by
      rcases Nat.eq_or_lt_of_le (show l + 1 ≤ j from lt) with eq | earlier
      · rw [eq]
        exact ready.lookup
      exact stable _ (Nat.lt_succ_of_lt after) earlier
    obtain rfl := Option.some.inj (next.symm.trans finalLook)
    omega

include inputs run L atSite found lookup counter in
private theorem counterOwner {bound : List (String × Owned)}
    (reads : SiteReads code.code.base.source code.code.base.params bound) :
    st.id <+: (homeIn g.point.inside g.act n.root).1 := by
  obtain ⟨fs, _, _, ready⟩ := L.running
  have reach := L.begins.begins.running.1
  have aligned := inputs.alignedAt run (Nat.le_of_lt L.begins.lt)
  have head := head_line ready.lookup ready.frames
  have under := ((StrandOrigins.everyone reach _ _ ready.lookup).ran g
    (by rw [ready.frames]; exact List.mem_cons_self)).under
  apply Classical.byContradiction
  intro away
  have outside : ¬ st.id <+: (reaching g.point.inside g.act).1 := fun pre =>
    away (pre.trans ((aligned.reaching_above reach ready.lookup ready.active _ g
      (Nat.lt_succ_self _) head).2 n.root))
  obtain ⟨v, on, enc⟩ := aligned.climb reach ready.lookup ready.active _ g
    (Nat.lt_succ_self _) head under outside
  obtain ⟨w₀, w, one, two, near, region⟩ := enc.regions
  obtain ⟨_, _, made, given⟩ := aligned.enclosing_launch reach ready.lookup ready.active on enc.act enc.origin one
  have good : code.code.Good g.point := by
    have line := aligned.line ((ms j).strands.length + 1) ready.lookup ready.active
    simp only [Machine.frameLine, ready.lookup, ready.frames, List.cons_append] at line
    exact line.1
  obtain ⟨same, pre, _⟩ := inner_region atSite good two near region
  have home := (enc.homes n.root).resolve_left away
  obtain ⟨other, _⟩ := given n.root (by rw [← home]; exact away)
  have member : ∃ m : SoloMember, m.region = w₀.region := by
    obtain ⟨⟨outer, _, _, _, _, _, ⟨_, pos, _, _, rfl⟩ | ⟨_, _, rfl⟩⟩, _⟩ := id made
    · exact ⟨.statement outer.first pos, rfl⟩
    · exact ⟨.iteration outer.first, rfl⟩
  obtain ⟨m, atRegion⟩ := member
  have excluded := undeclared inputs.formed (MemberNames.unkeyed_of_reads reads) made other
    (same.symm.trans found) atRegion
  exact excluded (counterInside (siteCounts lookup) counter m (by rw [atRegion]; exact pre))

include inputs run L atSite loop found lookup counter caller here changed stable

/-- Two candidate predecessors cannot differ: at the later one the earlier
candidate would already require the strand to have its launch record. -/
private theorem lastGuardAt :
    QuietGuard (ms i.val) (ms (i.val+1)) st.id ∧
    (ms (i.val+1)).store = (ms i.val).store ∧
    (∀ x ∈ [n.root, hiddenName "upper" site.first], Recorded (ms i.val) (ms (i.val+1)) st.id
      (parent.reached (Place.binding (homeIn inside g.act x) x))) ∧
    (∀ x, (ms i.val).store.rootExists
      (parent.reached (Place.binding (homeIn inside g.act x) x)).root = true) ∧
    stepBy code env (ms i.val) st.id = some (ms (i.val+1)) ∧
    let read := fun x => (ms i.val).store.get? (parent.reached (Place.binding (homeIn inside g.act x) x))
    read n.root = some (.owned (.int 64 false lo)) ∧
    read (hiddenName "upper" site.first) = some (.owned (.int 64 false hi)) ∧
    lo < hi ∧ refs.map Prod.fst = usedRefs fn [site.first] ∧
    ∀ x v, (x,v) ∈ refs → read x = some v := by
  obtain ⟨k', other, look, different, step, kept, quiet, store, logged, live, saved⟩ :=
    lastGuard inputs run L atSite loop found lookup counter caller
  have same : k' = i := by
    apply Fin.ext
    rcases Nat.lt_trichotomy k'.val i.val with lt | eq | gt
    · exact (changed (Option.some.inj (here.symm.trans (kept i.val lt i.isLt)))).elim
    · exact eq
    · exact (different (Option.some.inj (look.symm.trans (stable k'.val gt k'.isLt)))).elim
  subst k'
  obtain rfl := Option.some.inj (look.symm.trans here)
  exact ⟨quiet, store, logged, live, step, saved⟩

/-- An intervening turn of another strand does not change the selected guard. -/
theorem guardReadsAt :
    stepBy code env (ms i.val) st.id = some (ms (i.val+1)) ∧
    let read := fun x => (ms i.val).store.get? (parent.reached (Place.binding (homeIn inside g.act x) x))
    read n.root = some (.owned (.int 64 false lo)) ∧
    read (hiddenName "upper" site.first) = some (.owned (.int 64 false hi)) ∧
    lo < hi ∧ refs.map Prod.fst = usedRefs fn [site.first] ∧
    ∀ x v, (x,v) ∈ refs → read x = some v :=
  (lastGuardAt inputs run L atSite loop found lookup counter caller here changed stable).2.2.2.2

/-- A consumed local still has a home. A redirected one uses the copy's activation. -/
theorem guardLiveAt :
    ∀ x, (ms i.val).store.rootExists
      (parent.reached (Place.binding (homeIn inside g.act x) x)).root = true :=
  (lastGuardAt inputs run L atSite loop found lookup counter caller here changed stable).2.2.2.1

/-- The guard commits the same store, even if the goto updates window metadata. -/
theorem guardStoreAt : (ms (i.val + 1)).store = (ms i.val).store :=
  (lastGuardAt inputs run L atSite loop found lookup counter caller here changed stable).2.1

/-- Only intervening writes to this home matter. The starter keeps the home
live even when it belongs to an enclosing activation. -/
theorem guardUnchanged (x : String) :
    let d := Place.binding (homeIn inside g.act x) x
    parent.reached d = d →
    (∀ l, i.val < l → l < j → ∀ ev ∈ stepEvents (ms l) (ms (l+1)), ev.writesOver d = false) →
    (ms i.val).store.get? (parent.reached d) = (ms j).store.get? d := by
  intro d direct quiet
  obtain ⟨fs, _, _, ready⟩ := L.running
  have live (l : Nat) (after : i.val < l) (le : l ≤ j) :
      homeIn inside g.act x ∈ (ms l).store.acts := by
    have look : (ms l).strand? st.id = some st := by
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · rw [eq]
        exact ready.lookup
      · exact stable l after lt
    have bound := Nat.le_trans le (Nat.le_of_lt L.begins.lt)
    have owner : g.point.inside = inside := by simp [SourcePt.inside, caller]
    rw [← owner]
    exact (inputs.alignedAt run bound).homeLive (run.started bound) x st g fs look ready.active ready.frames
  rw [direct]
  suffices kept : ∀ l, i.val < l → l ≤ j → (ms i.val).store.get? d = (ms l).store.get? d from
    kept j i.isLt (Nat.le_refl _)
  intro l
  induction l with
  | zero => exact fun lt => (Nat.not_lt_zero _ lt).elim
  | succ l ih =>
    intro after le
    have before : l < j := le
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ after) with eq | lt
    · subst l
      rw [guardStoreAt inputs run L atSite loop found lookup counter caller here changed stable]
    refine (ih lt (Nat.le_of_lt before)).trans (Eq.symm ?_)
    apply Classical.byContradiction
    intro diff
    have bound := Nat.lt_trans before L.begins.lt
    obtain ⟨src, step⟩ := run.2 l bound
    rcases frameWrites _ _ code env _ _ src d (run.started (Nat.le_of_lt bound)) step diff with
      ⟨ev, mem, write⟩ | ⟨act, name, root, change⟩
    · have hit := Event.writesOver_iff.mpr write
      rw [quiet l lt before ev mem] at hit
      cases hit
    · change Root.binding (homeIn inside g.act x) x = Root.binding act name at root
      cases root
      exact change ⟨fun _ => live _ after le, fun _ => live l lt (Nat.le_of_lt before)⟩

/-- The hidden upper word is read directly even inside a member. Only
writes between this guard and its launch remain to be excluded. -/
theorem guardUpper {bound : List (String × Owned)}
    (reads : SiteReads code.code.base.source code.code.base.params bound) :
    let x := hiddenName "upper" site.first
    let d := Place.binding (homeIn inside g.act x) x
    (∀ l, i.val < l → l < j → ∀ ev ∈ stepEvents (ms l) (ms (l+1)), ev.writesOver d = false) →
    (ms j).store.get? d = some (.owned (.int 64 false hi)) := by
  intro x d quiet
  have direct := hiddenDirect reads run (Nat.le_of_lt (Nat.lt_trans i.isLt L.begins.lt)) here
    (homeIn inside g.act x) "upper" site.first
  have same := guardUnchanged inputs run L atSite loop found lookup counter caller here changed stable x direct quiet
  exact same.symm.trans (guardReadsAt inputs run L atSite loop found lookup counter caller here changed stable).2.2.1

/-- A counter local to the starter has no inherited copy. -/
theorem guardLower (own : st.id <+: (homeIn inside g.act n.root).1) :
    let d := Place.binding (homeIn inside g.act n.root) n.root
    (∀ l, i.val < l → l < j → ∀ ev ∈ stepEvents (ms l) (ms (l+1)), ev.writesOver d = false) →
    (ms j).store.get? d = some (.owned (.int 64 false lo)) := by
  intro d quiet
  have direct := localDirect inputs run (Nat.le_of_lt (Nat.lt_trans i.isLt L.begins.lt))
    here (homeIn inside g.act n.root) n.root own
  have same := guardUnchanged inputs run L atSite loop found lookup counter caller here changed stable
    n.root direct quiet
  exact same.symm.trans (guardReadsAt inputs run L atSite loop found lookup counter caller here changed stable).2.1

/-- The two comparisons required by siteBatch, restricted to writes between
the saving turn and launch. No equality of the surrounding stores is needed. -/
theorem guardEndpoints {bound : List (String × Owned)}
    (reads : SiteReads code.code.base.source code.code.base.params bound)
    (quiet : ∀ x ∈ [n.root, hiddenName "upper" site.first], ∀ l, i.val < l → l < j →
      ∀ ev ∈ stepEvents (ms l) (ms (l+1)), ev.writesOver (Place.binding (homeIn inside g.act x) x) = false) :
    ∀ x ∈ [n.root, hiddenName "upper" site.first],
      let d := Place.binding (homeIn inside g.act x) x
      (ms i.val).store.get? (parent.reached d) = (ms j).store.get? d := by
  have owner := counterOwner inputs run L atSite found lookup counter reads
  rw [show g.point.inside = inside by simp [SourcePt.inside, caller]] at owner
  have saved := guardReadsAt inputs run L atSite loop found lookup counter caller here changed stable
  intro x mem
  have off := quiet x mem
  rcases List.mem_cons.mp mem with rfl | last
  · exact saved.2.1.trans
      (guardLower inputs run L atSite loop found lookup counter caller here changed stable owner off).symm
  obtain rfl := List.mem_singleton.mp last
  exact saved.2.2.1.trans
    (guardUpper inputs run L atSite loop found lookup counter caller here changed stable reads off).symm

/-- The two physical reads occur in the saving step of this starter,
including when the row is stamped for a window. -/
theorem guardLogged {bound : List (String × Owned)}
    (reads : SiteReads code.code.base.source code.code.base.params bound) :
    ∀ x ∈ [n.root, hiddenName "upper" site.first],
      ∃ ev ∈ stepEvents (ms i.val) (ms (i.val+1)), ev.strand = st.id ∧
        ev.kind = .access {kind := .read, place := Place.binding (homeIn inside g.act x) x} := by
  have owner := counterOwner inputs run L atSite found lookup counter reads
  rw [show g.point.inside = inside by simp [SourcePt.inside, caller]] at owner
  have le := Nat.le_of_lt (Nat.lt_trans i.isLt L.begins.lt)
  intro x mem
  have recorded := (lastGuardAt inputs run L atSite loop found lookup counter caller here changed stable).2.2.1 x mem
  have direct : parent.reached (Place.binding (homeIn inside g.act x) x) =
      Place.binding (homeIn inside g.act x) x := by
    rcases List.mem_cons.mp mem with rfl | last
    · exact localDirect inputs run le here _ _ owner
    obtain rfl := List.mem_singleton.mp last
    exact hiddenDirect reads run le here _ _ _
  rw [direct] at recorded
  exact recorded

/-- Use only the trace ending before launch. Writes in the saving
turn itself are handled by the store equality in guardStoreAt. -/
theorem guardTraceEndpoints {bound : List (String × Owned)}
    (reads : SiteReads code.code.base.source code.code.base.params bound)
    (free : ¬ Race (ms j).trace)
    (apart : ∀ a ∈ stepEvents (ms i.val) (ms (i.val+1)),
      ∀ b ∈ stepEvents (ms (i.val+1)) (ms j), directE a b = false) :
    ∀ x ∈ [n.root, hiddenName "upper" site.first],
      let d := Place.binding (homeIn inside g.act x) x
      (ms i.val).store.get? (parent.reached d) = (ms j).store.get? d := by
  have pre : ∀ {r t : Nat}, r ≤ t → t ≤ j → (ms r).trace.toList <+: (ms t).trace.toList := by
    intro r t le upto
    have endLe := Nat.le_trans upto (Nat.le_of_lt L.begins.lt)
    exact JoinFrozen.tracePrefixInv
      (FrameStep.inv_reaches (run.started (Nat.le_trans le endLe)) (FrameStep.inv_start code))
      (run.reaches le endLe)
  apply guardEndpoints inputs run L atSite loop found lookup counter caller here changed stable reads
  intro x mem l after lt ev listed
  obtain ⟨a, hit, _, read⟩ :=
    guardLogged inputs run L atSite loop found lookup counter caller here changed stable reads x mem
  apply guardSpared (pre (r := i.val+1) i.isLt (Nat.le_refl j)) free apart hit read
  rw [JoinFrozen.eventsSplit (pre (r := i.val+1) after (Nat.le_of_lt lt)) (pre (Nat.le_of_lt lt) (Nat.le_refl j)),
    JoinFrozen.eventsSplit (pre (Nat.le_succ l) lt) (pre (r := l+1) lt (Nat.le_refl j))]
  exact List.mem_append_right _ (List.mem_append_left _ listed)

/-- No direct ordering edge leaves the saving step before launch. -/
theorem guardApart : ∀ a ∈ stepEvents (ms i.val) (ms (i.val+1)),
    ∀ b ∈ stepEvents (ms (i.val+1)) (ms j), directE a b = false := by
  intro a hit b later
  exact (lastGuardAt inputs run L atSite loop found lookup counter caller here changed stable).1
    a hit b (guardOther run L stable b later) (guardNoJoin run L stable b later)

/-- The launch sees the saved bounds even with intervening turns.
Only the trace before the birth step is used. -/
theorem stableEndpoints {bound : List (String × Owned)}
    (reads : SiteReads code.code.base.source code.code.base.params bound)
    (free : ¬ Race (ms j).trace) :
    ∀ x ∈ [n.root, hiddenName "upper" site.first],
      let d := Place.binding (homeIn inside g.act x) x
      (ms i.val).store.get? (parent.reached d) = (ms j).store.get? d :=
  guardTraceEndpoints inputs run L atSite loop found lookup counter caller here changed stable reads free
    (guardApart inputs run L atSite loop found lookup counter caller here changed stable)

/-- Other binding roots may be witnessed by an earlier word in the same activation. -/
theorem guardPast :
    ∀ d : Place, (∀ act name, d.root = .binding act name →
      (∃ x, d.root = (parent.reached (Place.binding (homeIn inside g.act x) x)).root) ∨
      ∃ l ≤ i.val, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) →
    ∃ l ≤ j, (ms l).store.rootExists d.root = true := by
  intro d source
  cases root : d.root with
  | binding act name =>
    rcases source act name root with ⟨x, home⟩ | ⟨l, le, x, word⟩
    · refine ⟨i.val, Nat.le_of_lt i.isLt, ?_⟩
      rw [← root, home]
      exact guardLiveAt inputs run L atSite loop found lookup counter caller here changed stable x
    · have bound := Nat.le_trans le (Nat.le_of_lt i.isLt)
      have reach := run.started (Nat.le_trans bound (Nat.le_of_lt L.begins.lt))
      have live := (FrameStep.inv_reaches reach (FrameStep.inv_start code)).bound act x word
      exact ⟨l, bound, List.contains_iff_mem.mpr live⟩
  | _ => exact ⟨j, Nat.le_refl _, rfl⟩

end

#print axioms guardStoreAt
#print axioms guardUnchanged
#print axioms guardLiveAt
#print axioms guardPast
#print axioms guardReads
#print axioms guardReadsAt

private theorem siteOrdinary {code : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} (history : Machine SourcePt → Ledger) (r : Root)
    (plain : openingKey g.act r = false) :
    let rename := swapOwner g.act (homeIn g.point.inside g.act)
    (siteLaunchStore code env m g history).root? r = (m.store.root? (rename r)).map (Held.renamed rename) := by
  intro rename
  unfold siteLaunchStore
  rw [siteStore_ordinary _ _ _ _ _ plain]
  have eq := Store.root?_renamed (g := rename) (fun _ _ => swapOwner_injective _ _) m.store (rename r)
  rw [show rename (rename r) = r from swapOwner_twice _ _ _] at eq
  exact eq

/-- The frame reads ordinary bindings through its actual owner, including
inside an atomic body. Keep all the names in a captured reference. -/
theorem siteBinding {code : Started SiteCode} {env : Env} {m : Machine SourcePt} {g : Frame SourcePt}
    (history : Machine SourcePt → Ledger) (x : String)
    (plain : openingKey g.act (.binding g.act x) = false) :
    (siteLaunchStore code env m g history).root? (.binding g.act x) =
      (m.store.root? (.binding (homeIn g.point.inside g.act x) x)).map
        (Held.renamed (swapOwner g.act (homeIn g.point.inside g.act))) := by
  have eq := siteOrdinary (code := code) (env := env) (m := m) (g := g) history _ plain
  have own : swapOwner g.act (homeIn g.point.inside g.act) (.binding g.act x) =
      .binding (homeIn g.point.inside g.act x) x := by simp [swapOwner]
  dsimp only at eq
  rw [own] at eq
  exact eq

/-- The physical activation remains live at launch for a present word,
for the starter frame and for its enclosing homes even after consumption. -/
theorem siteRootLive {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k) (history : Machine SourcePt → Ledger)
    (r : Root)
    (origin : ∀ act name, r = .binding act name →
      act = g.act ∨ act = homeIn g.point.inside g.act name ∨
      ((siteLaunchStore code env (ms j) g history).root? r).isSome = true) :
    (ms j).store.rootExists r = true := by
  cases root : r with
  | binding act name =>
    obtain ⟨fs, _, _, ready⟩ := L.running
    have reach := L.begins.begins.running.1
    change (ms j).store.acts.contains act = true
    apply List.contains_iff_mem.mpr
    by_cases own : act = g.act
    · rw [own]
      apply (StrandOrigins.everyone reach _ _ ready.lookup).live
      rw [StrandOrigins.heldOf, ready.frames, List.map_cons, List.cons_append]
      exact List.mem_cons_self
    by_cases home : act = homeIn g.point.inside g.act name
    · rw [home]
      exact (inputs.alignedAt run (Nat.le_of_lt L.begins.lt)).homeLive reach name st g fs
        ready.lookup ready.active ready.frames
    have word := ((origin act name root).resolve_left own).resolve_left home
    have plain : openingKey g.act (.binding act name) = false := by simp [openingKey, own]
    rw [root, siteOrdinary (g := g) history _ plain] at word
    have same : swapOwner g.act (homeIn g.point.inside g.act) (.binding act name) = .binding act name := by
      simp [swapOwner, own, home]
    rw [same, Option.isSome_map] at word
    exact (FrameStep.inv_reaches reach (FrameStep.inv_start code)).bound act name word
  | _ => rfl

#print axioms siteBinding
#print axioms siteRootLive


#print axioms hiddenDirect
#print axioms guardUpper
#print axioms guardLower
#print axioms guardEndpoints
#print axioms guardLogged
#print axioms guardTraceEndpoints
#print axioms guardNoJoin
#print axioms guardOther
#print axioms guardApart
#print axioms stableEndpoints

end Kernel.MemberEntry
