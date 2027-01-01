module

public import Whitefoot.CallProof.MemberInherited
public import Whitefoot.CallProof.MemberRoots
public import Whitefoot.CallProof.MemberSupplied

/-! # Reading one call layer of a mixed launch [PAR-1, EFF-2] -/

@[expose] public section


namespace Kernel.CallProof

open Joins RowComparison StrandLocal

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t n j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s : StrandId} {k : MemberKey} {a : Access} {x : ActId}

omit [TypeSys T] [ContractReads K] in
/-- Recover the original even when the physical root is private. -/
theorem MemberRows.copy_origin (end_ : MemberRows c env J view (ms p))
    (run : RunTo c env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    (jt : j < t) (lt : t < p) (ys : y <+: s) (made : MadeAt ms t n s x a)
    (copy : CopyRoot a.place.root) : CopyOrigin (ms t) y s a := by
  obtain ⟨act, i, root⟩ := copy
  obtain ⟨b, occurs, starts, first, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
  have le := Nat.le_of_lt lt
  have reach := run.started le
  have rest := run.reaches le (Nat.le_refl _)
  have path : Reaches c env b.start (ms t) := by rw [first]; exact run.reaches jt le
  obtain ⟨sites, names, permitted⟩ := end_
  have kept := LaunchAccesses.keptThroughRows sites permitted names occurs starts path rest
  obtain ⟨src, step⟩ := run.2 t lt
  obtain ⟨same, live, z, look, why⟩ := cause reach step made.listed
  have record := kept.records s z look ys
  have step' := by_strand step same live look (by
    rcases record.good.mode with running | ⟨ids, cs, pc, joining, _⟩
    · change z.mode = .run at running
      rw [running]
      exact id
    · change z.mode = .joining ids cs pc at joining
      rw [joining]
      exact id)
  have fits : JoinWrites.StepFits LaunchAccesses.Never y z a.place := by
    cases pending : z.pending with
    | nil =>
      obtain ⟨e, mem, kind, _⟩ := made_event made
      exact ((LaunchAccesses.rowNewsOfRows sites permitted names occurs starts reach step'
        (run.reaches lt (Nat.le_refl _)) kept look ys pending).2 e mem a kind).2
    | cons due tail =>
      have news := LaunchAccesses.owedNews (Ordinary.originalCell names occurs) reach step' look pending record
      obtain ⟨idx, e, event, kind, strand⟩ := turn_of_made made
      have owner := (StrandTrace.logged (reach.tail step)).homes idx e event.seen
        (fun _ h => by rw [kind] at h; cases h)
      have under : y <+: e.strand := by rw [strand]; exact ys
      rcases news.events idx e a event.fresh event.seen kind (ov_prefix_trans under owner.under) with
        ⟨_, fits, _⟩ | flag
      · exact fits
      · have clean := Ordinary.notCleanup event.seen kind (by rw [root]; trivial)
          (fun _ state => by rw [root] at state; cases state)
        cases clean.symm.trans flag
  refine ⟨z, look, ?_⟩
  have internal : a.place.outsideCopies ≠ true := by
    have startsWith : (copyName i).startsWith copyPrefix = true := by
      rw [copyName, String.startsWith_string_iff, String.toList_append]
      exact ⟨_, rfl⟩
    simp [Place.outsideCopies, root, startsWith]
  have named (h : JoinWrites.Named z.reach a.place) :
      ∃ q : Place, ∃ cl dest, q.outsideCopies = true ∧ a.place = q.redirectBy z.redirect ∧
        z.redirect.find? (fun e => e.1.covers q) = some (cl, dest) ∧
        a.place.root = dest.root ∧ (ms t).standsFor a.place = q := by
    obtain ⟨q, plain, eq⟩ := h
    rw [ReplayPlaces.redirectOf] at eq
    have original := eq
    unfold Place.redirectBy at eq
    cases hit : z.redirect.find? (fun e => e.1.covers q) with
    | none =>
      rw [hit] at eq
      change a.place = q at eq
      exact (internal (eq.symm ▸ plain)).elim
    | some pair =>
      obtain ⟨cl, dest⟩ := pair
      rw [hit] at eq
      have sameRoot := congrArg Place.root eq
      exact ⟨q, cl, dest, plain, original, hit, sameRoot,
        by rw [original]; exact stands_for_hit reach (List.mem_of_find?_eq_some look) hit⟩
  rcases fits with h | ⟨own, other⟩ | never
  · exact .inl (named h)
  · obtain ⟨empty, ids, cs, pc, mode⟩ := other.resolve_left internal
    obtain ⟨below, plain⟩ : (∀ i ∈ ids, y <+: i) ∧ ∀ cl ∈ cs, cl.cell.outsideCopies = true := by
      rcases record.good.mode with running | ⟨js, cells', next', joining, info⟩
      · change z.mode = .run at running
        rw [mode] at running
        cases running
      · change z.mode = .joining js cells' next' at joining
        rw [mode] at joining
        cases joining
        exact info
    cases why with
    | row ran _ | control ran _ _ =>
      have runMode := ran.mode
      rw [mode] at runMode
      cases runMode
    | late late =>
      cases late with
      | release owes | emptied owes _ | given owes => rw [empty] at owes; cases owes
      | copied act idx path _ joining child source =>
        rw [mode] at joining
        cases joining
        obtain ⟨_, _, _, cl, at_, eq, _⟩ := source.original reach look mode child
        exact .inr ⟨own, ids, cs, pc, mode, act, idx, path, child, source, rfl, cl, at_, eq⟩
      | reduced _ joining mem here _ =>
        rw [mode] at joining
        cases joining
        obtain ⟨cl, at_, _, _, part⟩ := joinedParts_in mem
        exact .inl (named ⟨_, part.outside.trans (plain cl (List.mem_of_getElem? at_)), here⟩)
      | joined _ joining mem found to _ =>
        rw [mode] at joining
        cases joining
        have none := (kept.records _ _ found (below _ mem)).good.result
        cases to.symm.trans none
      | word _ h _ | test _ h _ _ _ | resumed _ h _ | produced h _ _ =>
        rw [mode] at h
        cases h
  · exact never.elim

omit [TypeSys T] [ContractReads K] in
theorem MemberEndpoint.copy_origin (end_ : MemberEndpoint c env J view (ms p))
    (run : RunTo c env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    (jt : j < t) (lt : t < p) (ys : y <+: s) (made : MadeAt ms t n s x a)
    (copy : CopyRoot a.place.root) : CopyOrigin (ms t) y s a :=
  end_.rows.copy_origin run L jt lt ys made copy

omit [TypeSys T] [ContractReads K] in
/-- An external machine copy must have been reached through a named
place and the first matching cell of this strand. This also applies
to a pending consumption, which has no current source operand. -/
theorem MemberRows.copy_source (end_ : MemberRows c env J view (ms p))
    (run : RunTo c env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    (jt : j < t) (lt : t < p) (ys : y <+: s) (made : MadeAt ms t n s x a)
    (outside : ¬ OwnRoot y a.place.root) (copy : CopyRoot a.place.root) :
    ∃ (z : Strand SourcePt) (q : Place) (cl : CellPlaces) (dest : Place), (ms t).strand? s = some z ∧ q.outsideCopies = true ∧
      a.place = q.redirectBy z.reach.redirect ∧
      z.reach.redirect.find? (fun entry => entry.1.covers q) = some (cl, dest) ∧
      cl.covers q = true ∧ a.place.root = dest.root ∧ (cl, dest) ∈ st.redirect ∧
      (ms t).standsFor a.place = q ∧ a.place = q.redirectBy st.redirect ∧
      ∀ cell ∈ cells, cell.places.covers q ≠ true := by
  obtain ⟨z, look, source⟩ := end_.copy_origin run L jt lt ys made copy
  obtain ⟨q, cl, dest, plain, redirected, hit, destRoot, stands⟩ :=
    source.resolve_right (fun h => outside h.1)
  have covered := List.find?_some hit
  have sid := Lineage.foundId look
  have mem := List.mem_of_find?_eq_some hit
  have external : ¬ OwnRoot y dest.root := by rw [← destRoot]; exact outside
  rcases L.inherits run jt (Nat.le_of_lt lt) z (by rw [sid]; exact look) (by rw [sid]; exact ys) with
    own | inherited
  · exact (external (own _ mem)).elim
  obtain ⟨same, misses⟩ := inherited.external (p := q) (by rw [← redirected]; exact outside)
  obtain ⟨front, shape, _, privateRoots⟩ := inherited
  rw [shape] at mem
  have tail := (List.mem_append.mp mem).resolve_left (fun h => external (privateRoots _ h))
  exact ⟨z, q, cl, dest, look, plain, by rw [ReplayPlaces.redirectOf]; exact redirected,
    by rw [ReplayPlaces.redirectOf]; exact hit, covered, destRoot, tail, stands,
    redirected.trans same, misses⟩

/-- #2346 supplies call statements and #2144 the non-call layer.
Both see only previous writes and the strict outer records at this access. -/
def CopyLocal (call : Bool) (prog : Prog T K) (c : Started SiteCode) (env : Env)
    (r : Realization T SourcePt) (view : LaunchReading SourcePt Q T)
    (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  ∀ t n s x a, t < p → MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
    EarlierWrites prog c r env ms p t n (Layers c env view ms p) →
    CopyRoot a.place.root → Reading prog c r env ms p t n s x a →
    ∀ j st g xs cs next y k, ∀ L : MemberLaunch c env ms p j st g xs cs next y k,
      j < t → ¬ Race (ms j).trace → y <+: s → SourceMember c.code g xs k.index L.index call →
      (∀ i z f entries cells pc v l, MemberLaunch c env ms p i z f entries cells pc v l →
        i < t → ¬ Race (ms i).trace → v <+: y → v ≠ y →
        LayerRecord c env view (ms p) (ms i) (ms t) f v s l a) →
      CopyStatement c env view (ms j) (ms t) g y s k a

/-- At a launch the binding of a cell already being accumulated
belongs to an activation whose strand number has been allocated. -/
def ReservedCells (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  ∀ j st g xs cs next y k, MemberLaunch c env ms p j st g xs cs next y k →
    ¬ Race (ms j).trace → ∀ entry ∈ st.redirect, ∃ act name,
      entry.1.root = .binding act name ∧ Lineage.Reserved (ms j) act.1

/-- Each execution says what each strand executes of member `y`. -/
theorem trackStatements (run : RunTo c env ms t) (y : StrandId) :
    ∃ current, ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none)
      (ms t) current := by
  induction t with
  | zero =>
    rw [run.1]
    exact ⟨_, .refl⟩
  | succ t ih =>
    obtain ⟨_, tracked⟩ := ih (run.before (Nat.le_succ t))
    obtain ⟨src, step⟩ := run.2 t (Nat.lt_succ_self t)
    cases src with
    | strand s => exact ⟨_, .step s tracked trivial step⟩
    | host s => exact ⟨_, .host (.host s) tracked (by simp) step⟩
    | terminate => exact ⟨_, .host .terminate tracked (by simp) step⟩

omit [TypeSys T] [ContractReads K] in
/-- The record of one access to a copy, from the statement of its original. -/
theorem MemberInputs.copy_record (I : MemberInputs c env r J view ms p) (run : RunTo c env ms p)
    (end_ : MemberRows c env J view (ms p)) (reserved : ReservedCells c env ms p) (lt : t < p)
    (made : MadeAt ms t n s x a) (copy : CopyRoot a.place.root)
    (L : MemberLaunch c env ms p j st g members cells next y k) (early : j < t) (free : ¬ Race (ms j).trace)
    (under : y <+: s) (source : CopyStatement c env view (ms j) (ms t) g y s k a) :
    LayerRecord c env view (ms p) (ms j) (ms t) g y s k a := by
  refine ⟨?_, fun plain => (plain copy).elim,
    fun h => end_.copy_origin run L early lt under made h, fun _ => source⟩
  by_cases own : OwnRoot y a.place.root
  · exact .inl own
  obtain ⟨z, q, cl, dest, _, plain, _, _, hit, root, inherited, stands, redirected, misses⟩ :=
    end_.copy_source run L early lt under made own copy
  have sourceRoot : ((ms t).standsFor a.place).root = cl.root := by
    rw [stands]
    obtain ⟨_, _, part, above⟩ := (CellPlaces.covers_iff _ _).mp hit
    exact (ov_covers_iff.mp above).1.trans part.root
  obtain ⟨act, name, binding, used⟩ := reserved _ _ _ _ _ _ _ _ L free _ inherited
  change cl.root = .binding act name at binding
  have old : ¬ OwnRoot y ((ms t).standsFor a.place).root := by
    rw [sourceRoot, binding]
    intro mine
    have pre : y <+: act.1 := List.isPrefixOf_iff_prefix.mp mine
    rw [L.id] at pre
    exact Nat.not_lt_of_ge (Nat.le_add_right _ k.index) (used _ _ pre)
  obtain ⟨current, tracked⟩ := trackStatements (run.before (Nat.le_of_lt lt)) y
  obtain ⟨_, _, _, _, _, _, _, _, u, mem, _, cover⟩ :=
    (source.member.resolve_left old).2 current tracked
  refine .inr ⟨?_, ?_⟩
  · rw [root]
    exact L.inherited_external run inherited
  · have mutable : a.place.root.immutableB = false := by
      obtain ⟨_, _, eq⟩ := copy
      rw [eq]
      rfl
    rw [ite_eq_right (by simp [mutable])]
    refine ⟨u, mem, ?_⟩
    have start := L.begins.begins.running.1
    unfold physical Physical.atLaunch
    rw [starterRedirect_at start L.site]
    have valid := (copy_origins start _ (List.mem_of_find?_eq_some L.site.1)).valid
    refine Physical.redirected (I.joint _ _ _ _ _ _ _ _ L free) (a := (ms t).asCell a)
      rfl valid ?_ ?_ ?_ copy ?_ cover
    · change ((ms t).standsFor a.place).root.isFrozen = false
      rw [sourceRoot, binding]
      rfl
    · change ((ms t).standsFor a.place).outsideCopies = true
      rw [stands]
      exact plain
    · change a.place = ((ms t).standsFor a.place).redirectBy st.redirect
      rw [stands]
      exact redirected
    · intro key d _ sel above
      change d.covers ((ms t).standsFor a.place) = true at above
      rw [stands] at above
      exact L.missed_key I.redirects.cells free misses sel above

theorem MemberInputs.copy_step (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) (end_ : MemberRows c env J view (ms p))
    (reserved : ReservedCells c env ms p)
    (calls : CopyLocal true prog c env r view ms p)
    (others : CopyLocal false prog c env r view ms p) :
    CopyStep prog c env r view ms p := by
  intro t n s x a lt made named history copy reading j st g xs cs next y k L early free under outer
  obtain ⟨flag, form⟩ := sourceMemberAt L.site L.index
  have source : CopyStatement c env view (ms j) (ms t) g y s k a := by
    cases flag with
    | false => exact others t n s x a lt made named history copy reading _ _ _ _ _ _ _ _ L early free under form outer
    | true => exact calls t n s x a lt made named history copy reading _ _ _ _ _ _ _ _ L early free under form outer
  exact I.copy_record R.run end_ reserved lt made copy L early free under source

/-- The wait flag is read only for calls by this member's first frame.
The member need not be the only kind of statement at its launch. -/
def CallWaits (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (ms : Nat → Machine SourcePt) (p : Nat) (y : StrandId) (member : Member Q) : Prop :=
  ∀ q s z fr child fn i f b site callee, q < p →
    BeginsAt c env (ms q) s z fr (ms (q + 1)) child → fr.act = (y, 0) →
    AtNode prog r fr.point fn i f b → (b.node i).callSite? = some site →
    prog.fn? site.callee = some callee → callee.boundary.waits = true → member.mayWait = true

/-- The launching function may itself wait. Only the function the member
calls, and those below it, inherit the exclusion. -/
theorem MemberInputs.child_calm (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k) (free : ¬ Race (ms j).trace)
    (calls : CallNodes prog c env r ms p y)
    (waits : CallWaits prog c env r ms p y ((view.views g.point).member k.index))
    {q child z fr} (lt : q < p) (start : BeginsAt c env (ms q) s z fr (ms (q + 1)) child)
    (own : fr.act = (y, 0)) : DoesNotWait prog r c env ms p child := by
  have step : stepAt c env (ms j) (.strand st.id) = some (ms (j + 1)) := L.begins.begins.step
  have reach := L.begins.begins.running.1
  have sites : LaunchesFitIn c J (viewsAt c view.views (ms (j + 1)))
      (denotesAt c env (launchDenotes view) (ms (j + 1))) env (ms (j + 1)) :=
    I.redirects.fits _ _ _ reach free step
  have permitted := LaunchViews.permittedChoice_viewsAt I.redirects.permitted (reach.tail step)
  obtain ⟨site, occurs, starts, _, _, entries, _⟩ :=
    L.occurs R.run (n := j + 1) (Nat.lt_succ_self j) L.begins.lt
  obtain ⟨fits, ok, _⟩ := JoinSiblingsApart.siteFactsOfFit sites permitted occurs starts
  have atView := launch_view (views := view.views) (R.run.before (show j + 1 ≤ p from L.begins.lt))
    L.site step (Nat.lt_succ_self j)
  rw [L.origin, L.count, atView] at fits ok
  rw [entries] at fits
  have allowed := (view.views g.point).unbarred J fits ok L.index
  intro t fn f le began found
  rcases began.how with first | ⟨_, _, st₁, _, gn, i, gf, gb, call, starts₁, at₀, _, node, lt', rfl⟩ |
      ⟨_, _, st₁, _, i, gf, gb, starts₁, at₀, _, node, lt'⟩
  · exact absurd first (begun_not_first R.run start lt)
  · obtain ⟨rfl, rfl, rfl⟩ := begins_once R.run start lt starts₁ (Nat.lt_of_lt_of_le lt' le)
    cases w : f.boundary.waits with
    | false => rfl
    | true =>
      have may := waits _ _ _ _ _ _ _ _ _ _ _ lt starts₁ own at₀ node found w
      simp [Member.barred, may] at allowed
  · obtain ⟨rfl, rfl, rfl⟩ := begins_once R.run start lt starts₁ (Nat.lt_of_lt_of_le lt' le)
    exact (calls _ _ _ _ _ _ _ _ _ lt starts₁ own at₀ node).elim

/-- The member's own bindings, including stores within a row, are
accounted for by the ownership reading of the launch (#2118). -/
def InitialOpening (c : Started SiteCode) (r : Realization T SourcePt)
    (ms : Nat → Machine SourcePt) (y : StrandId) (t : Nat) (o : ObjId) : Prop :=
  ∃ u z fr fn i S, u ≤ t ∧ z ∈ (ms u).strands ∧ fr ∈ z.frames ∧ fr.act = (y, 0) ∧
    r.site fr.point = some (fn, i) ∧ (S = (ms u).store ∨ ∃ n, rowStoreBefore c (ms u) z fr n = some S) ∧
    OpensState (r.states fn i).openedNames S fr.act o

theorem MemberInputs.opened_initial (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k) (free : ¬ Race (ms j).trace)
    (calls : CallNodes prog c env r ms p y)
    (waits : CallWaits prog c env r ms p y ((view.views g.point).member k.index))
    (opens : OpensOnlyWhereWaiting prog r) (le : t ≤ p) {o : ObjId}
    (opened : OpenedUnder c env r ms p (y, 0) t o) : InitialOpening c r ms y t o := by
  obtain ⟨u, z, fr, fn, i, S, early, here, frame, under, node, store, state⟩ := opened
  rcases first_child under with own | ⟨q, s, st', g', child, own, start, lt, below⟩
  · exact ⟨u, z, fr, fn, i, S, early, here, frame, own, node, store, state⟩
  · have calm : DoesNotWait prog r c env ms p child := I.child_calm R L free calls waits lt start own
    exact (calm.unopened R opens le o ⟨u, z, fr, fn, i, S, early, here, frame, below, node, store, state⟩).elim

/-- Local data for the initial call and its descendants. A launch may
also have assignment members. No condition here is imposed on them. -/
structure CallFrameFacts (prog : Prog T K) (c : Started SiteCode) (env : Env)
    (r : Realization T SourcePt) (view : LaunchReading SourcePt Q T)
    (ms : Nat → Machine SourcePt) (p j t n : Nat) (g : Frame SourcePt) (y : StrandId)
    (index : Nat) (s : StrandId) (x : ActId) (a : Access) : Prop where
  calls : CallNodes prog c env r ms p y
  waits : CallWaits prog c env r ms p y ((view.views g.point).member index)
  opens : OpensOnlyWhereWaiting prog r
  frames : FrameContributions prog c env r view ms p j g y index t x a
  readings : ∀ q u s' z fr fn i f b, j < q → q ≤ u → u ≤ t → RunningFrame c env (ms q) s' z fr →
    fr.act = (y, 0) → AtNode prog r fr.point fn i f b →
    NodeReadings prog r view ms j q u g fr index fn i b (if q = u then a.writes else false) a.place
  join : JoinReduces (ms t) s a.place → x ≠ (y, 0)
  operands : ∀ z fr fn i f b, RunningFrame c env (ms t) s z fr → fr.act = (y, 0) →
    AtNode prog r fr.point fn i f b → OperandMatch prog c r (ms t) z fr fn i b n a

/-- The source point determines the role. An iteration or ordinary
statement gets its private input from the outer binding list. -/
def InputRole (pt : SourcePt) (g : Frame SourcePt) (child d : ActId) (name : String)
    (names : Root → Root) : Prop :=
  (pt.caller = some (.call g.act) ∧ d = g.act ∧ names = id) ∨
    ∃ w, pt.caller = some (.member w) ∧ (name, d) ∈ w.outer ∧
      homeIn g.point.inside g.act name = d ∧ w.owner child name = d ∧
      names = swapOwner g.act (homeIn g.point.inside g.act)

/-- How the launch's point finds the storage of a name that the starter's own
statement or an outer member names, saved formals included. A call wrapper
launched inside a member can need the names of that member. -/
def LaunchNames (pt : SourcePt) (g : Frame SourcePt) (names : Root → Root) : Prop :=
  (pt.caller = some (.call g.act) ∧ names = id) ∨
    ((pt.caller = some (.call g.act) ∨ ∃ w, pt.caller = some (.member w)) ∧
      names = swapOwner g.act (homeIn g.point.inside g.act))

/-- The reading part of a route. At the launch's point the reading resolves a
path from a source root to `whole`, and the listing of the member at `index`
contributes that same path, for the store and the values of machine `m`. `l` is
the path, or for a read one of its position words. No later turn and no access
of the member is named here. -/
def RouteReading (r : Realization T SourcePt) (view : LaunchReading SourcePt Q T) (m : Machine SourcePt)
    (g : Frame SourcePt) (index : Nat) (fn : String) (i : Nat) (names : Root → Root) (root : SRoot)
    (whole l : Loc T) (write : Bool) : Prop :=
  ∃ raw, ∃ steps : List (StepR T), whole = .path ⟨root, steps⟩ ∧
    (r.states fn i).resolve ⟨root, raw⟩ = some whole ∧
    ContributionReading view m g index (r.states fn i).tc (r.val m g) (r.targets m g) whole write
      (m.store.renamed names) (MemberSelections.renamed names) ∧
    (l = whole ∨ write = false ∧ l ∈ whole.positionReads (r.states fn i).tc)

/-- The execution part of a route: what the path selects in the launch store
still covers the access that the member makes later. -/
def RouteSelects (r : Realization T SourcePt) (m : Machine SourcePt) (g : Frame SourcePt)
    (fn : String) (i : Nat) (names : Root → Root) (l : Loc T) (a : Access) : Prop :=
  ∃ sel, l.duringCall.select (r.states fn i).tc (r.val m g) (m.store.renamed names) g.act (r.targets m g) = some sel ∧
    ∃ z ∈ (MemberSelections.renamed names sel).accessed a.writes, z.covers a.place = true

/-- Select in the launch view, then compare physical places. Each name may
belong to a different enclosing activation. The path starts at the installed
name `name`, or, for a place the member borrowed as it began, at whichever
source root the launching frame can select, a reference parameter or an opened
state included. -/
def InstalledRoute (c : Started SiteCode) (env : Env)
    (r : Realization T SourcePt) (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt)
    (j t : Nat) (g : Frame SourcePt) (y : StrandId) (index : Nat)
    (entry : SourcePt × List (String × Held)) (cells : List Cell) (a : Access) : Prop :=
  (∀ d name, a.place.root = .binding d name → FrameStep.Allocated (ms j) d) ∧
  (∀ o, a.place.root = .state o → Lineage.Reserved (ms j) o.1) ∧
  ∃ name d names fn i, ∃ root : SRoot, ∃ whole l : Loc T,
    (∀ arg ∈ Launch.copies cells, arg.1 ≠ "%arg." ++ name) ∧
    (bindArgs {} (y, 0) entry.2).root? (.binding (y, 0) ("%arg." ++ name)) = some (.ref (Place.binding d name)) ∧
    ((root = .binding name ∧ InputRole entry.1 g (y, 0) d name names ∧ HandBackPath c env ms j d g.act) ∨
      (LaunchNames entry.1 g names ∧ ∃ key, LentBy ms j (t + 1) (y, 0) key a.place)) ∧
    r.site g.point = some (fn, i) ∧
    RouteReading r view (ms j) g index fn i names root whole l a.writes ∧
    RouteSelects r (ms j) g fn i names l a

omit [TypeSys T] [ContractReads K] in
/-- The same operand that gives the launch listing supplies the row
induction when the first store contains no saved formals. -/
theorem MemberLaunch.wrapper_layer (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (jt : j < t) (lt : t < p)
    (ordinary : ¬ PassedHandBack c r env ms t n s x a)
    (empty : ∀ key, (ms (j + 1)).store.root? (.binding (y, 0) (entryName key)) = none)
    (route : InstalledRoute c env r view ms j t g y k.index (members[k.index]'L.index) cells a) :
    InstalledLayer c r env ms j st g (y, 0) t n s x a := by
  obtain ⟨_, _, name, d, names, fn, i, root, whole, l, apart, bound, source, site,
    ⟨raw, steps, shape, resolved, _, path⟩, selects⟩ := route
  have installed := (L.argument ("%arg." ++ name) apart).trans bound
  refine ⟨ordinary, ⟨j + 1, jt, L.first run (Nat.lt_of_le_of_lt jt lt), empty⟩, empty, members, cells, next, L.site,
    k.index, _, name, d, List.getElem?_eq_getElem L.index, congrArg (fun v => (v, 0)) L.id, bound, installed, ?_⟩
  rcases source with ⟨rfl, role, back⟩ | ⟨_, lent⟩
  · have mapped : names (.binding g.act name) = .binding d name := by
      rcases role with ⟨_, rfl, rfl⟩ | ⟨_, _, _, home, _, rfl⟩
      · rfl
      · simp [swapOwner, home]
    subst shape
    exact .inl ⟨back, names, mapped, fn, i, raw, site, steps, l, resolved, path, selects⟩
  · exact .inr lent

omit [TypeSys T] [ContractReads K] in
/-- Recover the actual caller before comparing a wrapper selection.
The resulting read layer participates in the earlier-write comparison
in MemberInputs.outside even if no function parameter has been bound. -/
theorem MemberLaunch.wrapper_listed (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (mutable : a.place.root.immutableB = false)
    (passed : PassedTo c env r ms p (y, 0) t a.place)
    (route : InstalledRoute c env r view ms j t g y k.index (members[k.index]'L.index) cells a) :
    ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a := by
  obtain ⟨allocated, reserved, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, reading, path⟩, hit⟩ := route
  obtain ⟨_, _, _, _, _, listed, ordinary, mode, together⟩ := reading
  refine listed.of_selection together ?_ ordinary mutable mode path hit
  intro v h mem origin site
  have V := L.group run mem origin site
  rcases passed.kind with ⟨d, key, root⟩ | ⟨o, root⟩
  · rw [root]
    exact V.not_old (allocated d key root) key
  · rw [root]
    intro own
    have sub := List.isPrefixOf_iff_prefix.mp (show v.isPrefixOf o.1 = true from own)
    rw [V.id] at sub
    have := reserved o root _ _ sub
    omega

/-- Intermediate obligations for an external mutable access at one
call layer. The same access can be private to an enclosing iteration. -/
def CallLocal (prog : Prog T K) (c : Started SiteCode) (env : Env)
    (r : Realization T SourcePt) (view : LaunchReading SourcePt Q T)
    (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  ∀ t n s x a, t < p → MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
    EarlierWrites prog c r env ms p t n (Layers c env view ms p) →
    a.place.root.immutableB = false →
    ∀ j st g members cells next y k, ∀ L : MemberLaunch c env ms p j st g members cells next y k,
      j < t → ¬ Race (ms j).trace → y <+: s → SourceMember c.code g members k.index L.index true →
      ¬ CopyRoot a.place.root → FreshIn ms j t n y a → OuterReads c env view ms p t y a → ¬ OwnRoot y a.place.root →
      (PassedTo c env r ms p (y, 0) t a.place ∧ ¬ PassedHandBack c r env ms t n s x a ∧
        InstalledRoute c env r view ms j t g y k.index (members[k.index]'L.index) cells a) ∨
      ((¬ InstalledLayer c r env ms j st g (y, 0) t n s x a) ∧
        (∀ o, a.place.root = .state o → ¬ InitialOpening c r ms y t o) ∧
        CallFrameFacts prog c env r view ms p j t n g y k.index s x a)

/-- Only the object accessed here must originate below the launch.
There is no condition on handles in later machines. -/
def WordOriginAt (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (p t : Nat) (s : StrandId) (a : Access) : Prop :=
  ∀ j st g xs cs pc y k, MemberLaunch c env ms p j st g xs cs pc y k →
    j < t → ¬ Race (ms j).trace → y <+: s →
    ∀ o, a.place.root = .word o → a.shared = true → OwnRoot y a.place.root

/-- A mutable holder read can be reconstructed without tracing any
frozen handle. A reference to a state that the starter opened must
still be passed, as distinct from a state opened below this member. -/
theorem MemberInputs.mutable_of_origin (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberRows c env J view (ms p))
    (tails : FirstFrameTailsIn c (viewsAt c view.views (ms p)) env (ms p))
    (kept : ∀ u, u ≤ p → ∀ act, InUse c env ms u act → ActivationKeepsArguments c env prog r ms u act)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (mutable : a.place.root.immutableB = false)
    (origin : WordOriginAt c env ms p t s a)
    (inputs : CallLocal prog c env r view ms p) (returns : CallReturnsInside prog c env r ms p) :
    CallStepAt prog c env r view ms p t n s x a := by
  intro j st g members cells next y k L jt free ys form plain fresh outer
  by_cases own : OwnRoot y a.place.root
  · exact ⟨⟨a, ov_covers_refl _, .inl own⟩, fun _ => .inl own⟩
  rcases inputs t n s x a lt made named history mutable
    _ _ _ _ _ _ _ _ L jt free ys form plain fresh outer own with
      ⟨passed, _, route⟩ | ⟨functionRow, closed, frame⟩
  · have listed := L.wrapper_listed R.run mutable passed route
    exact ⟨⟨a, ov_covers_refl _, listed⟩, fun _ => listed⟩
  rcases end_.classify R L jt lt made named ys (origin _ _ _ _ _ _ _ _ L jt free ys) with
      listed | passed | copy | ⟨o, root, opened⟩ |
      ⟨o, root, _⟩
  · exact ⟨⟨a, ov_covers_refl _, listed⟩, fun _ => listed⟩
  · have inside := returns _ _ _ _ _ _ _ _ L form frame.calls t n s x a lt (end_.actor R.run L jt lt ys made)
    exact I.passed_step R cut end_ tails lt made named history L jt ys fresh outer passed free
      frame.calls frame.frames (fun u le act _ => kept u (Nat.le_trans le (Nat.le_of_lt lt)) act)
      frame.readings functionRow
      (fun back d name place out => (out (inside back d name place)).elim) frame.join
      (fun z o h seen pc look mode => (end_.no_guard R.run L jt (Nat.le_of_lt lt) ys
        z o h seen pc look mode).elim) (fun z fr fn i f b run own at_ => (frame.operands z fr fn i f b run own at_).summary)
  · exact (plain copy).elim
  · exact absurd (I.opened_initial R L free frame.calls frame.waits frame.opens (Nat.le_of_lt lt) opened) (closed o root)
  · rw [root] at mutable
    cases mutable

theorem MemberInputs.mutable_step (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberEndpoint c env J view (ms p))
    (tails : FirstFrameTailsIn c (viewsAt c view.views (ms p)) env (ms p))
    (kept : ∀ u, u ≤ p → ∀ act, InUse c env ms u act → ActivationKeepsArguments c env prog r ms u act)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (mutable : a.place.root.immutableB = false)
    (inputs : CallLocal prog c env r view ms p) (returns : CallReturnsInside prog c env r ms p) :
    CallStepAt prog c env r view ms p t n s x a := by
  refine I.mutable_of_origin R cut end_.rows tails kept lt made named history mutable ?_ inputs returns
  intro j st g xs cs pc y k L _ _ ys o root shared
  exact end_.word_owned R.run L lt made ys root shared

/-- Write coverage, including inherited copies, without tracing frozen
reads or assuming that every prefix confines decision-cell handles. -/
theorem MemberInputs.writeLayers (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberRows c env J view (ms p))
    (tails : FirstFrameTailsIn c (viewsAt c view.views (ms p)) env (ms p))
    (kept : ∀ u, u ≤ p → ∀ act, InUse c env ms u act → ActivationKeepsArguments c env prog r ms u act)
    (copies : CopyStep prog c env r view ms p)
    (other : LayerStep false prog c env r view ms p)
    (inputs : CallLocal prog c env r view ms p) (returns : CallReturnsInside prog c env r ms p)
    (words : ∀ t n s x a, t < p → MadeAt ms t n s x a → a.writes = true →
      ¬ OwnRelease (ms t) s a → WordOriginAt c env ms p t s a) :
    ∀ t, t < p → ∀ n s x a, MadeAt ms t n s x a → a.writes = true → ¬ OwnRelease (ms t) s a →
      Reading prog c r env ms p t n s x a ∧ Layers c env view ms p t n s x a := by
  apply R.inductWrites (Layers c env view ms p)
  intro t n s x a lt made write named history
  have origin := words t n s x a lt made write named
  have call : CallStepAt prog c env r view ms p t n s x a := by
    cases frozen : a.place.root.immutableB with
    | false => exact I.mutable_of_origin R cut end_ tails kept lt made named history frozen origin inputs returns
    | true =>
      intro j st g xs cs pc y k L jt free ys _ _ _ _
      by_cases own : OwnRoot y a.place.root
      · exact ⟨⟨a, ov_covers_refl _, .inl own⟩, fun _ => .inl own⟩
      have from_ := end_.actor R.run L jt lt ys made
      rcases external_kind_of_origin R lt made named from_ own (origin _ _ _ _ _ _ _ _ L jt free ys)
        with ⟨_, read⟩ | ⟨d, name, eq, _⟩ | ⟨o, eq⟩
      · cases write.symm.trans read
      · rw [eq] at frozen
        cases frozen
      · rw [eq] at frozen
        cases frozen
  obtain ⟨outside, finish⟩ := I.stepAtAccess R cut call (copies t n s x a lt made named history)
    (other t n s x a lt made named history) lt made named history
  exact ⟨fun j s st g A begins _ _ => outside j s st g A begins, finish⟩

#print axioms MemberInputs.writeLayers
#print axioms MemberRows.copy_source
#print axioms MemberInputs.read_before
#print axioms MemberInputs.mutable_step

end Kernel.CallProof
