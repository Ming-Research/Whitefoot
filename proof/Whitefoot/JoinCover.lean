module

public import Whitefoot.JoinAlone
public import Whitefoot.JoinFrames
public import Whitefoot.JoinListing
public import Whitefoot.MemberNames
public import Whitefoot.CallProof.CopyOrigins
public import Whitefoot.ConcurrencyProof.OutsideHandles
public import Whitefoot.ConcurrencyProof.SourceJoins
public import Whitefoot.SourceCopies
public import Whitefoot.ConcurrencyProof.LaunchAccesses
public import Whitefoot.ConcurrencyProof.WaitOrigins
public import Whitefoot.ConcurrencyProof.StepOrders

/-! # What the join of an inner site accesses is told of the enclosing member (#2409)

A strand joins the members of a site in a step of its own, after they have run. Of
each member the site lies in, that step reads the copies the site's own members
made of a cell, each of which stands for the cell, and by an operation reads and
writes the cell. The statement the enclosing member executes then is the launch's
(`launch_held`), and the reading tells the join's accesses there
(`joined_listed`), so they are covered (`join_covered`), whether or not a member of
the inner site contributed.

The reading `den` of the places is any that finds the cell at the launch
(`JoinEntriesRead`). For an enclosing member whose site was taken that follows from
the member standing at the launch when it runs alone (`JoinArrival.lean`); for one
that ran in order it is #2410's to show. All of it is about one launch and one
execution up to the join.

The write a mark's join makes is told of the marking statement instead
(`MarkWrite`, `mark_covered`).
-/

@[expose] public section


namespace Kernel.CallProof

open CalleeRows (Aligned)
open OutsideHandles (ownBinding)

variable {c : Started SiteCode} {ty : SourceTyping} {env : Env} {m n : Machine SourcePt} {s y : StrandId}
  {k : MemberKey} {x : Strand SourcePt} {now : ExecutingStatements} {who : StrandId → Prop}

/-! ## The joining strand stands at the launch, and the member executes it -/

theorem path_reaches {X : Type} {row : Machine SourcePt → StrandId → Option X} {start : Machine SourcePt}
    {before after : StrandId → Option X} (path : FollowedRuns c env row who start before n after) :
    Reaches c env start n := by
  induction path with
  | refl => exact .refl _
  | step s _ _ step ih => exact ih.tail (s := .strand s) step
  | host _ _ _ step ih => exact ih.tail step

theorem aligned_reached (i : CalleeRows.Inputs c ty) (reach : Reaches c env (Machine.start c) m) :
    Aligned m.members c m := by
  have ready : ∀ ms, CalleeRows.Ready ms c m := by
    refine reaches_invariant (fun u : Machine SourcePt => ∀ ms, CalleeRows.Ready ms c u) (fun _ => i.ready) ?_ reach
    exact fun _ _ _ _ ih step ms => (ih ms).step i step
  exact (ready m.members).2 (CalleeRows.Future.refl _)

/-- A strand at a join of cells runs the frame that launched the site, and each
member that frame lies in, and does not own what it reads, executes the launch. -/
def AtLaunch (c : Started SiteCode) (y : StrandId) (m : Machine SourcePt) (now : ExecutingStatements) : Prop :=
  ∀ s x ids cells next, m.strand? s = some x → x.mode = .joining ids cells next → cells ≠ [] →
    ∃ f fs store after evs entries, x.frames = f :: fs ∧
      execRow x.reach (Code.rowAt c f.point f.act) store [] = .ok after evs (.overlap entries cells next) ∧
      (y <+: f.origin → ¬ y <+: f.readAct.1 → now s = some f.point)

theorem site_read {code : SiteCode} {f : Frame SourcePt} {σ : SourceSite} (site : code.siteAt f.point = some σ) :
    f.readAct = reaching f.point.inside f.act := by
  have uncalled : f.point.callAct? = none := by
    cases called : f.point.callAct? with
    | none => rfl
    | some a =>
      obtain ⟨⟨fn, pos, phase, role⟩, act, dests, origin⟩ := f
      have eq : role = some (.call a) := DescribeProof.MemberStacks.called_role called
      subst eq
      rw [SiteCode.no_launch] at site
      cases site
  show f.point.callAct?.getD _ = _
  rw [uncalled]
  rfl

theorem head_line {f : Frame SourcePt} {fs : List (Frame SourcePt)} (look : m.strand? s = some x)
    (frames : x.frames = f :: fs) : f ∈ CalleeRows.lineOf m s := by
  show f ∈ m.frameLine (m.strands.length + 1) s
  simp only [Machine.frameLine, look, frames]
  exact List.mem_append_left _ List.mem_cons_self

private theorem own_row {f : Frame SourcePt} {fs : List (Frame SourcePt)} (look : m.strand? s = some x)
    (idle : x.pending = []) (run : x.mode = .run) (frames : x.frames = f :: fs)
    (row : m.rowOf y s (y, 0) f = true) : m.ownRow? y s = some f.point := by
  unfold Machine.ownRow?
  have head : rowFrame? m (.strand s) = some f := by
    simp only [rowFrame?, look, Option.bind_some, idle, run, frames, List.head?_cons]
  rw [head]
  show (if m.rowOf y s (y, 0) f then some f.point else none) = _
  rw [row]
  rfl

theorem no_row {ids : List StrandId} {cells : List Cell} {next : SourcePt} (look : m.strand? s = some x)
    (mode : x.mode = .joining ids cells next) {act : ActId} : m.ownRow? y s act = none := by
  unfold Machine.ownRow?
  have head : rowFrame? m (.strand s) = none := by
    simp only [rowFrame?, look, Option.bind_some, mode]
    cases x.pending <;> rfl
  rw [head]
  rfl

theorem launch_held (i : CalleeRows.Inputs c ty) (path : ExecutingRuns c env y who (Machine.start c) (fun _ => none) m now) :
    AtLaunch c y m now := by
  induction path with
  | refl =>
    intro s x ids cells next look mode _
    rw [(SerialJoins.start_strand look).1] at mode
    cases mode
  | @step a b before t path _ step ih =>
    have past := path_reaches path
    intro s x ids cells next look mode some_
    rcases SerialJoins.records past (src := .strand t) step look with
      same | ⟨x₀, src, old, _, entered⟩ | ⟨_, _, _, never⟩ | ⟨run, _⟩
    · obtain ⟨f, fs, store, after, evs, entries, frames, row, stands⟩ := ih s x ids cells next same mode some_
      refine ⟨f, fs, store, after, evs, entries, frames, row, fun under out => ?_⟩
      rw [← stands under out]
      unfold stillExecuting
      split
      · rename_i which
        rcases which with rfl | absent
        · rw [no_row same mode]
          rfl
        · rw [same] at absent
          cases absent
      · rfl
    · obtain rfl : t = s := by cases src; rfl
      rcases entered ids cells next mode with ⟨owes, eq⟩ | ⟨run, idle, _, _, f, fs, store, evs, ctl, frames, row, how⟩
      · have ran := (StepKeeps.sound past _ _ old).fit.owing owes
        rw [eq, ran] at mode
        cases mode
      rcases how with ⟨none_, _⟩ | ⟨entries, rfl, _, sameFrames, reached, _⟩
      · exact absurd none_ some_
      refine ⟨f, fs, a.store, store, evs, entries, sameFrames.trans frames, by rw [reached]; exact row, fun under out => ?_⟩
      have ok := aligned_reached i past
      have active : x₀.completed = false := by
        obtain ⟨_, _, raw⟩ := stepBy_next step
        obtain ⟨_, ⟨z, get, live⟩, _⟩ := stepStrand_next_shape raw
        rw [Option.some.inj (old.symm.trans get)]
        exact live
      obtain ⟨σ, site, _⟩ := SiteCode.launch_row (c := c.code) row
      obtain ⟨v, on, enc⟩ := ok.climb past old active _ f (Nat.lt_succ_self _) (head_line old frames) under
        (by rw [← site_read site]; exact out)
      have here := own_row old idle run frames (ok.launch_row past old active frames under out on enc.act enc.origin)
      unfold stillExecuting
      rw [ite_eq_left (.inl rfl), here]
      rfl
    · exact (never ids cells next mode).elim
    · cases run.symm.trans mode
  | @host a b before src path other step ih =>
    have past := path_reaches path
    intro s x ids cells next look mode some_
    rcases SerialJoins.records past step look with
      same | ⟨_, eq, _⟩ | ⟨_, _, _, never⟩ | ⟨run, _⟩
    · exact ih s x ids cells next same mode some_
    · exact (other s eq).elim
    · exact (never ids cells next mode).elim
    · cases run.symm.trans mode

/-! ## What the join's accesses are of -/

/-- The write that a mark's join makes of the cell. -/
def MarkWrite (m : Machine SourcePt) (x : Strand SourcePt) (a : Access) : Prop :=
  a.writes = true ∧ ∃ ids cells next cl v, x.mode = .joining ids cells next ∧
    cl ∈ joinedParts m.store (ids.map fun i => (i, 0)) 0 cells ∧ cl.family = .mark v ∧ a.place = x.reached cl.cell

theorem cell_family {prm : RowParams} {src : Source} {σ : SourceSite} {d : SiteCell} (cell : d ∈ σ.cells prm src) :
    d.how.family? = some d.family := by
  unfold SourceSite.cells at cell
  split at cell
  · unfold cellsOf at cell
    dsimp only at cell
    obtain ⟨r, _, made⟩ := List.mem_filterMap.mp cell
    obtain ⟨how, _, made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨fam, eq, rfl⟩ := Option.map_eq_some_iff.mp made
    exact eq
  · cases cell

theorem combines_of_family {prm : RowParams} {src : Source} {σ : SourceSite} {d : SiteCell}
    (cell : d ∈ σ.cells prm src) (none_ : ∀ v, d.family ≠ .mark v) : d.combines := by
  have eq := cell_family cell
  cases how : d.how with
  | op o t => exact ⟨o, t, how⟩
  | mark v =>
    rw [how] at eq
    exact absurd (Option.some.inj eq).symm (none_ v)

/-- A place that is no copy's stands for itself. -/
theorem stands_plain (reach : Reaches c env (Machine.start c) m) {p : Place} (plain : p.outsideCopies = true) :
    m.standsFor p = p := by
  unfold Machine.standsFor
  split
  · rename_i cell copy found
    obtain ⟨u, hu, look⟩ := List.exists_of_findSome?_eq_some found
    have covers : copy.covers p = true := List.find?_some (p := fun e : CellPlaces × Place => e.2.covers p) look
    have root : copy.root = p.root := (ov_covers_iff.mp covers).1.symm
    have no := LaunchAccesses.copied reach u hu _ (List.mem_of_find?_eq_some look)
    rw [Place.plain_of_root root plain] at no
    cases no
  · rfl

/-- What a strand reaches for a place that is no copy's stands for that place. -/
theorem stands_reached (reach : Reaches c env (Machine.start c) m) (look : m.strand? s = some x) {p : Place}
    (plain : p.outsideCopies = true) : m.standsFor (x.reached p) = p := by
  have through : x.reached p = p.redirectBy x.redirect := by
    unfold Strand.reached Strand.reach
    split <;> rfl
  rw [through]
  cases hit : x.redirect.find? (fun e => e.1.covers p) with
  | some e =>
    obtain ⟨from_, dest⟩ := e
    exact stands_for_hit reach (List.mem_of_find?_eq_some look) hit
  | none =>
    have same : p.redirectBy x.redirect = p := by
      unfold Place.redirectBy
      rw [hit]
    rw [same]
    exact stands_plain reach plain

/-- Each access of a join is of a cell the launch lists, as the launching frame
names it. -/
theorem CellJoin.stands (reach : Reaches c env (Machine.start c) m) (look : m.strand? s = some x)
    {ids : List StrandId} {cells : List Cell} {next : SourcePt} (mode : x.mode = .joining ids cells next)
    {prm : RowParams} {src : Source} {σ : SourceSite} {pt : SourcePt} {act : ActId}
    (listed : cells = σ.launchCells prm src pt act) (plain : ∀ cl ∈ cells, cl.cell.outsideCopies = true)
    {a : Access} (join : CellJoin m x a) :
    ∃ d ∈ σ.cells prm src, m.standsFor a.place = Place.binding (homeIn pt.inside act d.root) d.root ∧
      (a.writes = true → ∃ cl ∈ joinedParts m.store (ids.map fun i => (i, 0)) 0 cells,
        cl.family = d.family ∧ a.place = x.reached cl.cell) := by
  have origin : ∀ cl ∈ cells, ∃ d ∈ σ.cells prm src,
      cl = { cell := Place.binding (homeIn pt.inside act d.root) d.root, family := d.family } := by
    intro cl mem
    rw [listed] at mem
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mem
    exact ⟨d, hd, rfl⟩
  cases join with
  | copied act i l mode' child source =>
    cases mode.symm.trans mode'
    have nil : l = [] := by
      cases source with
      | part cl mem =>
        obtain ⟨cell, hc, _, part⟩ := (joinedParts_in mem).mem
        obtain ⟨d, _, rfl⟩ := origin cell hc
        exact part.2
      | family _ cl at_ many =>
        obtain ⟨d, _, rfl⟩ := origin cl (List.mem_of_getElem? at_)
        cases many
    subst nil
    obtain ⟨_, _, _, cl, at_, eq, _⟩ := JoinedCopy.original reach look mode child source
    obtain ⟨d, hd, rfl⟩ := origin cl (List.mem_of_getElem? at_)
    exact ⟨d, hd, eq, fun write => Bool.noConfusion (show false = true from write)⟩
  | @reduced _ _ _ cl _ mode' mem here =>
    cases mode.symm.trans mode'
    obtain ⟨cell, hc, family, part⟩ := (joinedParts_in mem).mem
    obtain ⟨d, hd, rfl⟩ := origin cell hc
    have whole : cl.cell = Place.binding (homeIn pt.inside act d.root) d.root := part.1
    refine ⟨d, hd, ?_, fun _ => ⟨cl, mem, family, here⟩⟩
    rw [here, ← whole]
    refine stands_reached reach look ?_
    rw [whole]
    exact plain _ hc

/-! ## The enclosing member's reading at the launch -/

theorem memberCtx_some {code : SiteCode} {fn : String} {region : SPos} {g : SourceFn} {σ : SourceSite}
    {sm : SoloMember} (listed : σ ∈ code.sites) (name : σ.fn = fn) (found : code.base.source.fn? fn = some g)
    (mem : sm ∈ σ.solo) (at_ : sm.region = region) :
    ∃ τ ∈ code.sites, τ.fn = fn ∧ ∃ tm ∈ τ.solo, tm.region = region ∧
      code.memberCtx? fn region = some (τ.ctx code.base.params code.base.source g tm) := by
  unfold SiteCode.memberCtx?
  rw [found]
  simp only [Option.bind_some]
  generalize hit : List.findSome? _ code.sites = result
  cases result with
  | none =>
    have miss := List.findSome?_eq_none_iff.mp hit σ listed
    rw [ite_eq_left (beq_iff_eq.mpr name)] at miss
    exact absurd (beq_iff_eq.mpr at_) (List.find?_eq_none.mp (Option.map_eq_none_iff.mp miss) sm mem)
  | some ctx =>
    obtain ⟨τ, there, here⟩ := List.exists_of_findSome?_eq_some hit
    split at here
    · rename_i same
      obtain ⟨tm, pick, rfl⟩ := Option.map_eq_some_iff.mp here
      exact ⟨τ, there, beq_iff_eq.mp same, tm, List.mem_of_find?_eq_some pick,
        beq_iff_eq.mp (List.find?_some (p := fun v : SoloMember => v.region == region) pick), rfl⟩
    · cases here

theorem member_origin (reach : Reaches c env (Machine.start c) m) :
    ∀ z j, (z, j) ∈ m.members → ∃ i, z = j.origin ++ [i] := by
  refine reaches_invariant (fun u : Machine SourcePt => ∀ z j, (z, j) ∈ u.members → ∃ i, z = j.origin ++ [i])
    ?_ ?_ reach
  · intro z j mem
    cases mem
  · intro a b src _ ih step z j mem
    by_cases old : (z, j) ∈ a.members
    · exact ih z j old
    · obtain ⟨_, f, _, _, _, _, _, origin, _, eq, _⟩ := WaitOrigins.fresh step mem old
      exact ⟨_, by rw [origin]; exact eq⟩

/-- A name the enclosing member does not own at its launch is none that a member
at its region declares. -/
theorem undeclared {code : SiteCode} {inside : Option MemberAt} {act : ActId} {w : MemberAt}
    (formed : SitesFormed code) (un : ∀ f ∈ code.base.source.fns, MemberNames.Unkeyed f)
    (made : CalleeRows.LaunchedAt code inside act w) {own : ActId} {r : String} (other : w.home own r ≠ own) {g : SourceFn}
    (fn : code.base.source.fn? w.fn = some g) {sm : SoloMember} (at_ : sm.region = w.region) :
    r ∉ declaredInside sm g := by
  obtain ⟨⟨σ, listed, h, pi, refs, found, how⟩, nest⟩ := id made
  have mem : h ∈ code.base.source.fns := List.mem_of_find?_eq_some found
  rcases how with ⟨_, p, _, info, rfl⟩ | ⟨form, info, rfl⟩
  · obtain rfl := Option.some.inj (found.symm.trans fn)
    obtain ⟨t, stands, rfl⟩ := Option.map_eq_some_iff.mp info
    exact fun declared => MemberNames.run_outside (un h mem) at_ stands declared (CalleeRows.seen_given rfl other)
  · obtain rfl := Option.some.inj (found.symm.trans fn)
    have kind : pi.stmt.prod = "for_stmt" := by
      obtain ⟨h', found', _, shape⟩ := formed σ listed
      obtain rfl := Option.some.inj (found.symm.trans found')
      cases is : σ.form with
      | run => exact absurd is form
      | loop | certified =>
        rw [is] at shape
        obtain ⟨pj, info', kind, _⟩ := shape
        rw [Option.some.inj (info.symm.trans info')]
        exact kind
    obtain ⟨t, stands, rfl⟩ := Option.map_eq_some_iff.mp info
    exact fun declared => MemberNames.loop_outside (un h mem) at_ stands (MemberNames.loop_one kind) declared
      (CalleeRows.seen_given rfl other)

/-- A site's first statement stands in its function. -/
theorem first_stands {code : SiteCode} (formed : SitesFormed code) {σ : SourceSite} (listed : σ ∈ code.sites)
    (placed : SiteNesting.Placed σ) {g : SourceFn} (fn : code.base.source.fn? σ.fn = some g) :
    ∃ t, stmtAt g.body σ.first = some t := by
  obtain ⟨h, found, _, shape⟩ := formed σ listed
  obtain rfl := Option.some.inj (found.symm.trans fn)
  cases is : σ.form with
  | run =>
    rw [is] at shape
    have mem := SourceSite.first_region placed fun _ => by omega
    simp only [SourceSite.regions, is] at mem
    obtain ⟨e, made⟩ := shape.2.2.1 none ([], 0) [] _ mem
    obtain ⟨pi, info, _⟩ := RowReasons.siteMember_entry made
    obtain ⟨t, stands, _⟩ := Option.map_eq_some_iff.mp info
    exact ⟨t, stands⟩
  | loop | certified =>
    rw [is] at shape
    obtain ⟨pi, info, _⟩ := shape
    obtain ⟨t, stands, _⟩ := Option.map_eq_some_iff.mp info
    exact ⟨t, stands⟩

/-- A site is launched only from a point that holds what its members are given. -/
theorem launched_ready {code : SiteCode} {pt : SourcePt} {act : ActId} {σ : SourceSite} (site : code.siteAt pt = some σ)
    {es : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (row : siteRow code.base.params code.base.source σ pt act = .finish (.overlap es cells next)) {g : SourceFn}
    (fn : code.base.source.fn? σ.fn = some g) : σ.ready g pt = true := by
  cases form : σ.form with
  | run =>
    cases ready : σ.ready g pt with
    | true => rfl
    | false =>
      unfold siteRow at row
      simp only [fn, form, ready, Bool.false_eq_true, ↓reduceIte] at row
      cases names : usedRefs g σ.positions with
      | nil => rw [names] at row; simp [readRefs] at row
      | cons r rs => rw [names] at row; simp [readRefs] at row
  | loop | certified =>
    have at_ := List.find?_some site
    unfold SourceSite.ready
    cases role : pt.caller with
    | none => simp [form, role] at at_
    | some by_ =>
      cases by_ with
      | call _ | member _ => simp [form, role] at at_
      | launch _ _ _ => rfl

/-- A site launched in a member stands in the member's function and region, and a
run does not begin with the member's own statement. -/
theorem inner_region {code : SiteCode} {f : Frame SourcePt} {σ : SourceSite} (site : code.siteAt f.point = some σ)
    (good : code.Good f.point) {w₀ w : MemberAt} (two : f.point.inside = some w)
    (near : code.base.source.fn? w₀.fn = code.base.source.fn? w.fn) (region : w₀.region <+: w.region) :
    code.base.source.fn? σ.fn = code.base.source.fn? w₀.fn ∧ w₀.region <+: σ.first ∧
      (σ.form = .run → w₀.region ≠ σ.first) := by
  have first := List.find?_some site
  simp only [Bool.and_eq_true, beq_iff_eq] at first
  obtain ⟨⟨name, pos⟩, _⟩ := first
  obtain ⟨_, fnAt, regionAt⟩ := (SourceJoins.launching site good).inside w two
  refine ⟨by rw [name, fnAt, ← near], by rw [pos]; exact region.trans regionAt, fun run eq => ?_⟩
  apply SourceJoins.run_strict site good run w two
  rw [pos] at eq
  rw [eq] at region
  exact regionAt.eq_of_length (Nat.le_antisymm regionAt.length_le region.length_le)

theorem named_fn {src : Source} {name : String} {g : SourceFn} (h : src.fn? name = some g) : g.name = name := by
  unfold Source.fn? at h
  exact eq_of_beq (List.find?_some (p := fun f : SourceFn => f.name == name) h)

/-- What the launch of site `σ` from frame `f` of strand `s` is for the member `y`
it lies in, `tm` of site `τ` in function `g₀`: the site stands in the member's
region, and a name that stands for no storage of `y`'s is none the member declares
and is of no other member of `y`'s launch. -/
structure EnclosingAt (c : Started SiteCode) (m : Machine SourcePt) (s y : StrandId) (k : MemberKey)
    (f : Frame SourcePt) (σ τ : SourceSite) (g₀ : SourceFn) (tm : SoloMember) : Prop where
  site : τ ∈ c.code.sites
  fn : τ.fn = σ.fn
  member : tm ∈ τ.solo
  region : tm.region <+: σ.first
  proper : σ.form = .run → tm.region ≠ σ.first
  stands : ∃ t, stmtAt g₀.body σ.first = some t
  ctx : c.code.ctxOf? m y = some (τ.ctx c.code.base.params c.code.base.source g₀ tm)
  ready : σ.ready g₀ f.point = true
  inside : f.point.inside ≠ none
  runs : ∃ v w, v ∈ CalleeRows.lineOf m s ∧ v.act = (y, 0) ∧ v.point.inside = some w
  apart : ∀ r, ¬ y <+: (homeIn f.point.inside f.act r).1 → r ∉ declaredInside tm g₀ ∧
    ∀ y' k', (y', k') ∈ m.members → k'.origin = k.origin → ¬ y' <+: (homeIn f.point.inside f.act r).1

theorem enclosing_at (i : CalleeRows.Inputs c ty) (derived : c.code = siteCodeOf c.code.base)
    (un : ∀ f ∈ c.code.base.source.fns, MemberNames.Unkeyed f) (reach : Reaches c env (Machine.start c) m)
    (member : (y, k) ∈ m.members) (look : m.strand? s = some x) (live : x.completed = false) {f : Frame SourcePt}
    {fs : List (Frame SourcePt)} (frames : x.frames = f :: fs) (under : y <+: f.origin)
    (away : ¬ y <+: (reaching f.point.inside f.act).1) {r : StrandReach} {store after : Store} {evs : List RowEvent}
    {entries : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (row : execRow r (Code.rowAt c f.point f.act) store [] = .ok after evs (.overlap entries cells next))
    {σ : SourceSite} (site : c.code.siteAt f.point = some σ) :
    ∃ τ g₀ tm, EnclosingAt c m s y k f σ τ g₀ tm := by
  have ok := aligned_reached i reach
  obtain ⟨σ', site', launches, listed, finish⟩ := SiteCode.launch_row (c := c.code) row
  obtain rfl := Option.some.inj (site.symm.trans site')
  have head := head_line look frames
  have good := (ok.line (m.strands.length + 1) look live)
  have good : c.code.Good f.point := by
    simp only [Machine.frameLine, look, frames, List.cons_append] at good
    exact good.1
  obtain ⟨v, on, enc⟩ := ok.climb reach look live _ f (Nat.lt_succ_self _) head under away
  obtain ⟨w₀, w, one, two, near, region⟩ := enc.regions
  obtain ⟨g, ⟨e, at_⟩, made, given⟩ := ok.enclosing_launch reach look live on enc.act enc.origin one
  -- The members' region and the site stand in one function.
  obtain ⟨near, pre, proper⟩ := inner_region site good two near region
  obtain ⟨σ₀, sm, listed₀, name₀, mem₀, at₀⟩ : ∃ (σ₀ : SourceSite) (sm : SoloMember), σ₀ ∈ c.code.sites ∧
      σ₀.fn = w₀.fn ∧ sm ∈ σ₀.solo ∧ sm.region = w₀.region := by
    obtain ⟨⟨σ₀, listed₀, _, _, _, _, ⟨form, p, mem, _, rfl⟩ | ⟨form, _, rfl⟩⟩, _⟩ := id made
    · refine ⟨σ₀, .statement σ₀.first p, listed₀, rfl, ?_, rfl⟩
      unfold SourceSite.solo
      rw [form]
      exact List.mem_map.mpr ⟨p, mem, rfl⟩
    · refine ⟨σ₀, .iteration σ₀.first, listed₀, rfl, ?_, rfl⟩
      unfold SourceSite.solo
      cases is : σ₀.form with
      | run => exact absurd is form
      | loop | certified => exact List.mem_cons_self
  obtain ⟨g₀, found, _⟩ := i.formed σ₀ listed₀
  rw [name₀] at found
  have found' : c.code.base.source.fn? σ.fn = some g₀ := by
    rw [near]
    exact found
  obtain ⟨τ, there, nameτ, tm, memτ, atτ, ctx⟩ := memberCtx_some listed₀ name₀ found mem₀ at₀
  have ctxOf : c.code.ctxOf? m y = some (τ.ctx c.code.base.params c.code.base.source g₀ tm) := by
    unfold SiteCode.ctxOf?
    rw [CalleeRows.base_frame reach on enc.act]
    simp only [Option.bind_some, one]
    exact ctx
  rw [← atτ] at pre proper
  have sites : c.code.sites = sitesOf c.code.base.params c.code.base.source := by
    rw [derived]
    rfl
  have hσ : σ ∈ c.code.sites := List.mem_of_find?_eq_some site
  obtain ⟨t, standing⟩ := first_stands i.formed hσ (sitesOf_first (sites ▸ hσ)) found'
  have same : τ.fn = σ.fn := by
    rw [nameτ, ← named_fn found, ← named_fn found']
  have siteRowAt : (Code.rowAt c.code f.point f.act : Row SourcePt) =
      siteRow c.code.base.params c.code.base.source σ f.point f.act := by
    show c.code.rowAt f.point f.act = _
    simp only [SiteCode.rowAt, site]
  refine ⟨τ, g₀, tm, there, same, memτ, pre, proper, ⟨t, standing⟩, ctxOf,
    launched_ready site (siteRowAt.symm.trans finish) found', fun none_ => ?_, ⟨v, w₀, on, enc.act, one⟩, fun r own => ?_⟩
  · cases none_.symm.trans two
  have home := (enc.homes r).resolve_left own
  obtain ⟨other, above⟩ := given r (by rw [← home]; exact own)
  refine ⟨undeclared i.formed un made other found atτ, fun y' k' there' originSame low => ?_⟩
  -- Another member's activations are not above the launch.
  rw [home] at low
  obtain ⟨j', eq'⟩ := member_origin reach y' k' there'
  obtain ⟨j, eq⟩ := member_origin reach y k member
  have short := (low.trans above).length_le
  have one := congrArg List.length at_
  have two := congrArg List.length eq
  rw [eq', originSame] at short
  simp only [List.length_append, List.length_cons, List.length_nil] at short one two
  omega

/-! ## The cover -/

/-- The reading `den` finds, in member `y`, each cell the join of strand `x`
combines and `y` does not own: at the entry told where the site is launched it is
the cell the launching frame names. One launch, and the reading at one endpoint. -/
def JoinEntriesRead (code : SiteCode) (den : Denotes SitePlace) (m : Machine SourcePt) (y : StrandId)
    (k : MemberKey) (x : Strand SourcePt) : Prop :=
  ∀ f fs σ ctx, x.frames = f :: fs → code.siteAt f.point = some σ → code.ctxOf? m y = some ctx →
    ∀ d ∈ σ.cells code.base.params code.base.source, ¬ y <+: (homeIn f.point.inside f.act d.root).1 →
      (den k.origin k.site).place k.index (ctx.joinPlace σ d.root)
        (Place.binding (homeIn f.point.inside f.act d.root) d.root)

theorem join_covered (i : CalleeRows.Inputs c ty) (derived : c.code = siteCodeOf c.code.base)
    (names : ReaderNames c.code.base.params c.code.base.source)
    (un : ∀ f ∈ c.code.base.source.fns, MemberNames.Unkeyed f) {den : Denotes SitePlace}
    (path : ExecutingRuns c env y who (Machine.start c) (fun _ => none) m now) (member : (y, k) ∈ m.members)
    (look : m.strand? s = some x) (live : x.completed = false) (under : y <+: m.originOf s) {a : Access}
    (join : CellJoin m x a) (unmarked : ¬ MarkWrite m x a) (reads : JoinEntriesRead c.code den m y k x) :
    StatementAccessCovered c.code den m y s k (now.next y m s) a := by
  have reach := path_reaches path
  have ok := aligned_reached i reach
  obtain ⟨ids, cells, next, mode, some_⟩ : ∃ ids cells next, x.mode = .joining ids cells next ∧ cells ≠ [] := by
    cases join with
    | copied _ _ _ mode _ source =>
      refine ⟨_, _, _, mode, fun none_ => ?_⟩
      subst none_
      cases source with
      | part _ mem => simp [joinedParts] at mem
      | family _ _ at_ _ => simp at at_
    | reduced mode mem _ =>
      refine ⟨_, _, _, mode, fun none_ => ?_⟩
      subst none_
      simp [joinedParts] at mem
  obtain ⟨f, fs, store, after, evs, entries, frames, row, stands⟩ :=
    launch_held i path s x ids cells next look mode some_
  obtain ⟨σ, site, launches, listed, finish⟩ := SiteCode.launch_row (c := c.code) row
  have plain : ∀ cl ∈ cells, cl.cell.outsideCopies = true := by
    rw [listed]
    exact SourceCopies.launchCells_plain names σ _ _
  obtain ⟨d, cell, place, wrote⟩ := join.stands reach look mode listed plain
  have origin : m.originOf s = f.origin := by simp [Machine.originOf, look, Strand.origin, frames]
  rw [origin] at under
  by_cases own : y <+: (homeIn f.point.inside f.act d.root).1
  · refine .inl ?_
    rw [place]
    exact ownBinding.mpr own
  refine .inr ?_
  have away : ¬ y <+: (reaching f.point.inside f.act).1 := fun above =>
    own (above.trans ((ok.reaching_above reach look live _ f (Nat.lt_succ_self _) (head_line look frames)).2 d.root))
  obtain ⟨τ, g₀, tm, E⟩ := enclosing_at i derived un reach member look live frames under away row site
  have sites : c.code.sites = sitesOf c.code.base.params c.code.base.source := by
    rw [derived]
    rfl
  obtain ⟨t, standing⟩ := E.stands
  obtain ⟨u, told, writes, spot, mine⟩ := joined_listed (base := c.code.base) (sites ▸ E.site) E.fn E.member E.region E.proper
    (by rw [← derived]; exact site) standing cell
  rw [← derived] at told
  have foreign : u.own = false := by
    rw [mine]
    simp only [List.contains_eq_mem, decide_eq_false_iff_not]
    exact (E.apart d.root own).1
  refine ⟨fun y' k' there originSame _ ours => ?_, ?_⟩
  · rw [place] at ours
    exact (E.apart d.root own).2 y' k' there originSame (ownBinding.mp ours)
  rw [place]
  show ExternalAccess (.binding _ d.root) a _
  refine (ite_eq_right (show ¬ (Root.binding (homeIn f.point.inside f.act d.root) d.root).immutableB = true from
    Bool.false_ne_true)).mpr ?_
  refine ⟨_, f.point, E.ctx, ?_, u, told, .inr (.inr ⟨?_, SiteCode.touches_launch site E.ready⟩), foreign, fun write => ?_,
    .inr (.inl ⟨_, _, spot, reads f fs σ _ frames site E.ctx d cell own, ?_⟩)⟩
  · unfold ExecutingStatements.next
    rw [no_row look mode, stands under (by rw [site_read site]; exact away)]
    rfl
  · unfold Machine.atStatement
    rw [look]
    simp [mode]
  · obtain ⟨cl, mem, family, here⟩ := wrote write
    refine writes (combines_of_family cell fun v eq => unmarked ⟨write, ids, cells, next, cl, v, mode, mem, ?_, here⟩)
    rw [family, eq]
  · show Place.covers _ (m.standsFor a.place) = true
    rw [place]
    exact ov_covers_refl _

#print axioms launch_held
#print axioms join_covered

end Kernel.CallProof
