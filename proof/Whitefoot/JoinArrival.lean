module

public import Whitefoot.JoinCover
public import Whitefoot.CallProof.ActivationPoints
public import Whitefoot.CallProof.Launches
public import Whitefoot.SiteViewsFormed

/-! # Where a taken member reads the entries of an inner join (#2409)

`join_covered` takes that the reading finds, at the entry told where the inner site
is launched, the cell the launching frame names (`JoinEntriesRead`). A taken member
is read at the launch of its own site (`denotesAt`), at values it has where it
stands at the entry's statement when it runs alone (`SiteValue`). So the premise
follows from such values (`arrived_reads`), and those from the member's isolated run
standing at the inner site's first statement (`solo_arrives`).

Between the two stands that the launch the reading takes is the member's own: it is
the one step that recorded the member (`member_born`), the member's region is the
one of its index there (`launch_member`) and stays with its activation
(`inside_kept`), and the site's view lists the join (`joined_viewed`). All of it is
about one launch and one execution up to the join.

A member that runs in order has no such values: #2410 reads it where it runs.
-/

@[expose] public section


namespace Kernel.CallProof

open CalleeRows (Aligned)

variable {c : Started SiteCode} {ty : SourceTyping} {env : Env} {m m₀ m₁ : Machine SourcePt} {s y : StrandId}
  {k : MemberKey} {x : Strand SourcePt} {g : Frame SourcePt}

/-! ## The step that launched the member -/

/-- The launch read for a member's site is the step that recorded the member. -/
theorem member_born (L : Launched c env m k.origin k.site m₀ g) (member : (y, k) ∈ m.members) :
    ∃ st es cells next m₁, AtSite c m₀ st g es cells next ∧ stepAt c env m₀ (.strand st.id) = some m₁ ∧
      Reaches c env m₁ m ∧ (y, k) ∈ m₁.members ∧ (y, k) ∉ m₀.members := by
  obtain ⟨st, es, cells, next, m₁, site, step, rest⟩ := L.passed
  have new := LaunchViews.launch_recorded site step
  refine ⟨st, es, cells, next, m₁, site, step, rest, ?_, fun old => ?_⟩
  · refine (reaches_invariant (c := c) (env := env) (m₀ := m₁)
      (fun u : Machine SourcePt => k.site < (u.counts k.origin).sites ∧ ((y, k) ∈ u.members → (y, k) ∈ m₁.members))
      ⟨?_, id⟩ ?_ rest).2 member
    · rw [new.sites, ite_eq_left L.origin.symm, L.origin, L.count]
      exact Nat.lt_succ_self _
    · intro u v src _ ⟨low, back⟩ step
      rcases LaunchViews.stepAt_launches step with ⟨_, sites, members⟩ | ⟨_, f, _, _, _, _, _, more⟩
      · exact ⟨by rw [sites]; exact low, fun mem => back (members ▸ mem)⟩
      · refine ⟨?_, fun mem => ?_⟩
        · rw [more.sites]
          split
          · rename_i same
            rw [← same]
            exact Nat.lt_succ_of_lt low
          · exact low
        · rcases more.members _ mem with old | ⟨origin, site⟩
          · exact back old
          · have site : k.site = (u.counts f.origin).sites := site
            have origin : k.origin = f.origin := origin
            rw [site, origin] at low
            exact (Nat.lt_irrefl _ low).elim
  · obtain ⟨pt, launched⟩ := LaunchViews.members_recorded L.reached _ old
    have low : k.site < (m₀.counts k.origin).sites := (LaunchViews.launches_fresh L.reached).1 _ launched
    rw [L.count] at low
    exact Nat.lt_irrefl _ low

/-- A taken member starts as a strand of its own at the entry of its index. -/
theorem taken_entry (reach : Reaches c env (Machine.start c) m₀) {st : Strand SourcePt}
    {es : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (site : AtSite c m₀ st g es cells next) (step : stepAt c env m₀ (.strand st.id) = some m₁)
    (member : (y, k) ∈ m₁.members) (new : (y, k) ∉ m₀.members) (taken : k.taken = true) :
    ∃ e child, es[k.index]? = some e ∧ m₁.strand? y = some child ∧ child.mode = .run ∧
      child.frames = [{ point := e.1, act := (y, 0), origin := y }] := by
  obtain ⟨here, pend, mode, ⟨fs, frames⟩, store, evs, row⟩ := site
  have step : stepBy c env m₀ st.id = some m₁ := step
  obtain ⟨_, _, hs⟩ := stepBy_next step
  obtain ⟨live, ⟨st', here', active⟩, room⟩ := stepStrand_next_shape hs
  obtain rfl := Option.some.inj (here.symm.trans here')
  have run : Launch.Running c env m₀ st g fs store evs (.overlap es cells next) :=
    ⟨live, here, active, room, pend, mode, frames, row⟩
  have starts : ((Launch.prepare m₀ st.id g.origin store evs).counts g.origin).started =
      (m₀.counts g.origin).started := by rw [Launch.preparedCount]
  have counted : ∀ flag, (y, k) ∈ Launch.records g.origin (m₀.counts g.origin).sites flag
      (m₀.counts g.origin).started 0 es.length →
      k.taken = flag ∧ k.index < es.length ∧ y = g.origin ++ [(m₀.counts g.origin).started + k.index] := by
    intro flag record
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp record
    have lt := (List.getElem?_eq_some_iff.mp hi).1
    rw [Launch.recordSize] at lt
    rw [Launch.recordAt _ _ _ _ _ _ _ lt, Nat.zero_add] at hi
    obtain ⟨id_, eq⟩ := Prod.mk.inj (Option.some.inj hi)
    cases eq
    exact ⟨rfl, lt, id_.symm⟩
  cases choice : env.overlap g.origin (m₀.counts g.origin).sites with
  | false =>
    obtain ⟨_, batch, _, all, _⟩ := (Launch.orderedExact run choice step).batch
    rw [all, batch.members, CallProof.prepared_members, starts] at member
    have flag := (counted false ((List.mem_append.mp member).resolve_left new)).1
    rw [taken] at flag
    cases flag
  | true =>
    have left := Launch.takenExact run choice step
    obtain ⟨_, batch, _, all, _⟩ := left.batch
    rw [all, batch.members, CallProof.prepared_members, starts] at member
    obtain ⟨_, lt, at_⟩ := counted true ((List.mem_append.mp member).resolve_left new)
    have ok := Launch.reachedValid reach
    have child := left.childAt ok (ok.strands _ (List.mem_of_find?_eq_some here)).1 (List.getElem?_eq_getElem lt)
    rw [← at_] at child
    refine ⟨_, _, List.getElem?_eq_getElem lt, child, rfl, ?_⟩
    rw [at_]
    rfl

/-! ## The member of an index -/

private theorem mapM_ok_at {A B E : Type} {f : A → Except E B} :
    ∀ {l : List A} {ys : List B}, l.mapM f = .ok ys → ∀ {j : Nat} {b : B}, ys[j]? = some b →
      ∃ a, l[j]? = some a ∧ f a = .ok b
  | [], ys, h => by
    rw [List.mapM_nil] at h
    have h : (.ok [] : Except E (List B)) = .ok ys := h
    cases h
    intro at_
    simp at at_
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases one : f a with
    | error e =>
      rw [one] at h
      have h : (.error e : Except E (List B)) = .ok ys := h
      cases h
    | ok y =>
      cases more : l.mapM f with
      | error e =>
        rw [one, more] at h
        have h : (.error e : Except E (List B)) = .ok ys := h
        cases h
      | ok zs =>
        rw [one, more] at h
        have h : (.ok (y :: zs) : Except E (List B)) = .ok ys := h
        cases h
        rename_i j b
        intro at_
        cases j with
        | zero =>
          obtain rfl := Option.some.inj (show some y = some b from at_)
          exact ⟨a, rfl, one⟩
        | succ j => exact mapM_ok_at more (j := j) (show zs[j]? = some b from at_)

/-- What the entry of index `j` of a launch stands in is the site's member of that
index, and each name it is given stands for what it does at the launch. -/
theorem launch_member {code : SiteCode} {σ : SourceSite} {pt : SourcePt} {act : ActId}
    {es : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt} {j : Nat}
    {e : SourcePt × List (String × Held)} {w : MemberAt} (site : code.siteAt pt = some σ)
    (row : siteRow code.base.params code.base.source σ pt act = .finish (.overlap es cells next))
    (at_ : es[j]? = some e) (inside : e.1.inside = some w) :
    ∃ sm, σ.solo[if σ.form = .run then j else 0]? = some sm ∧ sm.region = w.region ∧ w.fn = σ.fn ∧
      ∃ names, w.seen = seenNames pt.inside act names := by
  have whole := row
  unfold siteRow at row
  split at row
  · cases row
  rename_i body fn
  split at row
  · rename_i form
    split at row
    · split at row
      · cases row
      rename_i ms ok
      split at row
      · cases row
      cases row
      obtain ⟨p, position, made⟩ := mapM_ok_at ok at_
      obtain ⟨pi, info, entry⟩ := RowReasons.siteMember_entry made
      rcases entry with ⟨_, _, eq⟩ | eq
      · rw [eq] at inside
        cases inside
      rw [eq, DescribeProof.MemberStacks.next_inside] at inside
      cases inside
      refine ⟨.statement σ.first p, ?_, rfl, rfl, _, rfl⟩
      rw [ite_eq_left form]
      unfold SourceSite.solo
      rw [form]
      show (σ.positions.map (SoloMember.statement σ.first))[j]? = _
      rw [List.getElem?_map, position]
      rfl
    · rename_i unready
      exact absurd (launched_ready site whole fn) unready
  · rename_i form
    split at row
    · cases row
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? at_)
      rw [DescribeProof.MemberStacks.next_inside] at inside
      cases inside
      refine ⟨.iteration σ.first, ?_, rfl, rfl, _, rfl⟩
      rw [ite_eq_right form]
      unfold SourceSite.solo
      cases is : σ.form with
      | run => exact absurd is form
      | loop | certified => rfl
    · cases row

/-! ## The member's region stays with its activation -/

/-- What the frame of an activation stands in does not change along an execution. -/
theorem inside_kept (i : CalleeRows.Inputs c ty) (reach : Reaches c env (Machine.start c) m₁)
    (path : Reaches c env m₁ m) {act : ActId} {j : Option MemberAt} (alloc : FrameStep.Allocated m₁ act)
    (start : ∀ z ∈ m₁.strands, Facing (fun p : SourcePt => p.inside = j) act z.facing) :
    ∀ z ∈ m.strands, Facing (fun p : SourcePt => p.inside = j) act z.facing := by
  have settle := siteCode_rowsSettle (c := c) i.accepts i.formed
    (sitesFollow_of_formed i.formed) i.texts i.once
  induction path with
  | refl => exact start
  | step u u' n src step _ ih =>
    refine ih (reach.tail step) (FrameReach.allocated_grows (FrameReach.struct_reaches reach).inv step alloc) ?_
    have points := SourceStops.settled settle reach
    have fresh : ∀ z b, Opens u src z b → b ≠ act := fun z b opened same => opened.1 (same ▸ alloc)
    intro z mem
    rcases step_moves step z mem with old | ⟨x, there, ⟨move, _⟩ | born⟩
    · exact start z old
    · have before : Facing (fun p : SourcePt => p.inside = j) act (facingOf (next? x.mode) x.frames) := by
        rw [next_onward]
        exact start x there
      have after := move_facing move (fun f hf ctl ends n at_ held => by
        obtain ⟨r, store, store', events, row⟩ := ends
        exact ((i.rows ((points x there).1 f hf) row).2.onward n at_).trans held) (fresh x) before
      rw [next_onward] at after
      exact after
    · obtain ⟨run, _, _, g, _, single, _, begun, _⟩ := born
      intro h mem own
      rw [Owing.facing_run run, single] at mem
      obtain rfl := List.mem_singleton.1 mem
      exact absurd own (fresh x _ begun)

/-- A waiting strand's first frame stands in what it goes on in. -/
theorem facing_inside (ok : Aligned m.members c m) {z : Strand SourcePt} {t : StrandId} (look : m.strand? t = some z)
    {act : ActId} {j : Option MemberAt} (facing : Facing (fun p : SourcePt => p.inside = j) act z.facing)
    {v : Frame SourcePt} (mem : v ∈ z.frames) (own : v.act = act) : v.point.inside = j := by
  obtain ⟨_, _, _, goes, _⟩ := ok t z look
  unfold Strand.facing at facing
  cases mode : z.mode with
  | run =>
    rw [mode] at facing
    exact facing v mem own
  | joining _ _ next | host _ _ _ next _ | atomic _ _ _ next =>
    rw [mode] at facing goes
    cases frames : z.frames with
    | nil =>
      rw [frames] at mem
      cases mem
    | cons h rest =>
      rw [frames] at mem facing
      have facing : Facing (fun p : SourcePt => p.inside = j) act ({ h with point := next } :: rest) := facing
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (goes.2 _ _ frames).2.symm.trans (facing _ List.mem_cons_self own)
      · exact facing v (List.mem_cons_of_mem _ mem) own

/-- A frame of a taken member's first activation stands in what the member's entry
does. -/
theorem entry_inside (i : CalleeRows.Inputs c ty) (reach : Reaches c env (Machine.start c) m₁)
    (path : Reaches c env m₁ m) (member : (y, k) ∈ m₁.members) {child : Strand SourcePt} {q : SourcePt}
    (born : m₁.strand? y = some child) (run : child.mode = .run)
    (frames : child.frames = [{ point := q, act := (y, 0), origin := y }]) {t : StrandId} {z : Strand SourcePt}
    (look : m.strand? t = some z) {v : Frame SourcePt} (mem : v ∈ z.frames) (own : v.act = (y, 0)) :
    v.point.inside = q.inside := by
  have inv := (FrameReach.struct_reaches reach).inv
  have alloc : FrameStep.Allocated m₁ (y, 0) := ⟨inv.first _, WaitOrigins.reserved reach _ member⟩
  refine facing_inside (aligned_reached i (Lineage.append reach path)) look
    (inside_kept i reach path alloc ?_ z (List.mem_of_find?_eq_some look)) mem own
  intro z hz h facing act
  obtain ⟨b, here, same⟩ := facing_frame facing
  have found : m₁.strand? z.id = some z := strand?_of_nodup (FrameReach.struct_reaches reach).nd hz
  have origin : b.origin = y := (StrandOrigins.homes reach _ _ found b here).symm.trans
    (congrArg Prod.fst (same.trans act))
  have one : z.id = y := StrandOrigins.originsApart reach found born here
    (by rw [frames]; exact List.mem_singleton_self _) origin
  rw [one, born] at found
  obtain rfl := Option.some.inj found
  rw [Owing.facing_run run, frames] at facing
  obtain rfl := List.mem_singleton.mp facing
  rfl

/-! ## The reading at the launch -/

/-- The entry told of a join names its binding whole, and no offset. -/
theorem joinPlace_loc (ctx : MemberCtx) (σ : SourceSite) (r : String) :
    (ctx.joinPlace σ r).loc = .path ⟨.binding r, []⟩ := rfl

/-- At the launch of a taken member its view lists all that is told of the member, and
among it the joins of a site launched inside it; a name that is not the member's own
at that inner launch stands for what the launching frame reads under it. -/
theorem launch_views (i : CalleeRows.Inputs c ty) (derived : c.code = siteCodeOf c.code.base)
    (L : Launched c env m k.origin k.site m₀ g) (member : (y, k) ∈ m.members) (taken : k.taken = true)
    (look : m.strand? s = some x) (live : x.completed = false) {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    (frames : x.frames = f :: fs) (under : y <+: f.origin) {σ : SourceSite} (site : c.code.siteAt f.point = some σ)
    {ctx : MemberCtx} (reading : c.code.ctxOf? m y = some ctx)
    (away : ¬ y <+: (reaching f.point.inside f.act).1) :
    (∀ a ∈ ctx.view.accesses, a ∈ (((siteReading c env).views g.point).member k.index).accesses) ∧
      (∀ r, ¬ y <+: (homeIn f.point.inside f.act r).1 →
        homeIn f.point.inside f.act r = homeIn g.point.inside g.act r) ∧
      ∀ d ∈ σ.cells c.code.base.params c.code.base.source,
        ∃ a ∈ ctx.view.accesses, a.place = some (ctx.joinPlace σ d.root) := by
  obtain ⟨st, es, cells, next, m₁, launching, step, rest, born, new⟩ := member_born L member
  have reach₁ := L.reached.tail step
  have reach := Lineage.append reach₁ rest
  have ok := aligned_reached i reach
  obtain ⟨e, child, entry, strand, run, first⟩ := taken_entry L.reached launching step born new taken
  -- The enclosing member's first frame, and what it stands in.
  have head := head_line look frames
  obtain ⟨b, on, enc⟩ := ok.climb reach look live _ f (Nat.lt_succ_self _) head under away
  obtain ⟨w₀, w, one, two, near, region⟩ := enc.regions
  obtain ⟨t, z, there, mem⟩ := CalleeRows.line_frame on
  have inside : e.1.inside = some w₀ := (entry_inside i reach₁ rest born strand run first there mem enc.act).symm.trans one
  have good : c.code.Good f.point := by
    have line := ok.line (m.strands.length + 1) look live
    simp only [Machine.frameLine, look, frames, List.cons_append] at line
    exact line.1
  obtain ⟨near, pre, proper⟩ := inner_region site good two near region
  -- The site launched there, and its member of the index.
  obtain ⟨_, _, _, _, store, evs, row⟩ := launching
  obtain ⟨τ, here, _, _, finish⟩ := SiteCode.launch_row (c := c.code) row
  have siteRowAt : (Code.rowAt c.code g.point g.act : Row SourcePt) =
      siteRow c.code.base.params c.code.base.source τ g.point g.act := by
    show c.code.rowAt g.point g.act = _
    simp only [SiteCode.rowAt, here]
  obtain ⟨sm, index, at_, name, names, seen⟩ := launch_member here (siteRowAt.symm.trans finish) entry inside
  have hτ : τ ∈ c.code.sites := List.mem_of_find?_eq_some here
  have memτ : sm ∈ τ.solo := List.mem_of_getElem? index
  obtain ⟨g₀, found, _⟩ := i.formed τ hτ
  have found₀ : c.code.base.source.fn? w₀.fn = some g₀ := by rw [name]; exact found
  have sites : c.code.sites = sitesOf c.code.base.params c.code.base.source := by
    rw [derived]
    rfl
  have ctxAt : ctx = τ.ctx c.code.base.params c.code.base.source g₀ sm := by
    obtain ⟨τ', listed, name', sm', mem', at', eq⟩ := memberCtx_some hτ name.symm found₀ memτ at_
    obtain ⟨rfl, rfl⟩ := sitesOf_region (sites ▸ listed) (sites ▸ hτ) (name'.trans name) mem' memτ (at'.trans at_.symm)
    unfold SiteCode.ctxOf? at reading
    rw [CalleeRows.base_frame reach on enc.act] at reading
    simp only [Option.bind_some, one] at reading
    exact Option.some.inj (reading.symm.trans eq)
  -- Its view lists the join's entry.
  have hσ : σ ∈ c.code.sites := List.mem_of_find?_eq_some site
  have foundσ : c.code.base.source.fn? σ.fn = some g₀ := near.trans found₀
  obtain ⟨stmt, standing⟩ := first_stands i.formed hσ (sitesOf_first (sites ▸ hσ)) foundσ
  have same : τ.fn = σ.fn := by rw [← named_fn found, ← named_fn foundσ]
  rw [← at_] at pre proper
  have here' : (siteCodeOf c.code.base).siteAt g.point = some τ := by rw [← derived]; exact here
  obtain ⟨view, made, viewed⟩ := launchView_memberOf here' found index
  have listing : ((siteReading c env).views g.point).member k.index = view.1 := by
    show (c.code.launchView g.point).member k.index = view.1
    rw [derived]
    exact viewed
  refine ⟨fun a told => ?_, fun r own => ?_, fun d cell => ?_⟩
  · rw [ctxAt] at told
    rw [listing, memberOf_view made]
    exact told
  · -- The name stands for what it does at the member's launch.
    have up := (enc.homes r).resolve_left own
    rw [up, one] at own ⊢
    rcases CalleeRows.seen_home seen b.act r with eq | eq
    · refine (own ?_).elim
      show y <+: (w₀.home b.act r).1
      rw [eq, enc.act]
      exact List.prefix_refl _
    · exact eq
  · rw [ctxAt]
    exact joined_viewed (base := c.code.base) (sites ▸ hτ) (sites ▸ hσ) same memτ pre proper standing cell

/-- At a launch that gives the join's entry values, a taken member reads there the
cell the inner launch names. -/
theorem launch_reads (i : CalleeRows.Inputs c ty) (derived : c.code = siteCodeOf c.code.base)
    (L : Launched c env m k.origin k.site m₀ g) (member : (y, k) ∈ m.members) (taken : k.taken = true)
    (look : m.strand? s = some x) (live : x.completed = false) {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    (frames : x.frames = f :: fs) (under : y <+: f.origin) {σ : SourceSite} (site : c.code.siteAt f.point = some σ)
    {ctx : MemberCtx} (reading : c.code.ctxOf? m y = some ctx) {d : SiteCell}
    (cell : d ∈ σ.cells c.code.base.params c.code.base.source) (own : ¬ y <+: (homeIn f.point.inside f.act d.root).1)
    {v : Valuation} (value : SiteValue c env m₀ g k.index (ctx.joinPlace σ d.root) v) :
    (launchDenotes (siteReading c env) m₀ g).place k.index (ctx.joinPlace σ d.root)
      (Place.binding (homeIn f.point.inside f.act d.root) d.root) := by
  obtain ⟨_, _, _, _, _, _, step, rest, _⟩ := member_born L member
  have reach := Lineage.append (L.reached.tail step) rest
  have away : ¬ y <+: (reaching f.point.inside f.act).1 := fun above =>
    own (above.trans (((aligned_reached i reach).reaching_above reach look live _ f (Nat.lt_succ_self _)
      (head_line look frames)).2 d.root))
  obtain ⟨viewed, homes, lists⟩ := launch_views i derived L member taken look live frames under site reading away
  obtain ⟨a, told, place⟩ := lists d cell
  refine ⟨⟨a, viewed a told, place⟩, .path ⟨.binding d.root, []⟩, v, rfl, value, ⟨?_, rfl⟩,
    .one (Place.binding g.act d.root), rfl, Place.binding g.act d.root, List.mem_cons_self, ?_⟩
  · show RPlace.heldAt siteCells v _ g.act ⟨.binding d.root, []⟩ = true
    simp [RPlace.heldAt, RPlace.hasDeref, boundsHold, boundedIn, shapedAlong]
  · rw [homes d.root own]
    simp [siteReading, Place.renamed, Place.binding, swapOwner, homeIn]

/-- At the launch `m₀` by frame `g`, each entry of the join that strand `x` is at has
values for member `y`: the member, run alone from there, stands at the inner site's
launch. One launch, and the machine the join starts from. -/
def JoinArrivesAt (c : Started SiteCode) (env : Env) (m₀ m : Machine SourcePt) (g : Frame SourcePt) (y : StrandId)
    (k : MemberKey) (x : Strand SourcePt) : Prop :=
  ∀ f fs σ ctx, x.frames = f :: fs → c.code.siteAt f.point = some σ → c.code.ctxOf? m y = some ctx →
    ∀ d ∈ σ.cells c.code.base.params c.code.base.source, ¬ y <+: (homeIn f.point.inside f.act d.root).1 →
      ∃ v, SiteValue c env m₀ g k.index (ctx.joinPlace σ d.root) v

/-- At the launch `denotesAt` takes for the member's site, each entry of the join
has values: the member, run alone from there, stands at the inner site's launch. -/
def JoinArrives (c : Started SiteCode) (env : Env) (m : Machine SourcePt) (y : StrandId) (k : MemberKey)
    (x : Strand SourcePt) : Prop :=
  ∃ h : ∃ z : Machine SourcePt × Frame SourcePt, Launched c env m k.origin k.site z.1 z.2,
    JoinArrivesAt c env h.choose.1 m h.choose.2 y k x

theorem arrived_reads (i : CalleeRows.Inputs c ty) (derived : c.code = siteCodeOf c.code.base)
    (member : (y, k) ∈ m.members) (taken : k.taken = true) (look : m.strand? s = some x) (live : x.completed = false)
    (under : y <+: m.originOf s) (arrives : JoinArrives c env m y k x) :
    JoinEntriesRead c.code (denotesAt c env (launchDenotes (siteReading c env)) m) m y k x := by
  intro f fs σ ctx frames site reading d cell own
  obtain ⟨h, values⟩ := arrives
  obtain ⟨v, value⟩ := values f fs σ ctx frames site reading d cell own
  have origin : m.originOf s = f.origin := by simp [Machine.originOf, look, Strand.origin, frames]
  rw [origin] at under
  exact ⟨h, launch_reads i derived h.choose_spec member taken look live frames under site reading cell own value⟩

/-! ## The member alone at the inner launch -/

/-- A member's strand after `n` steps of its isolated run. -/
def soloRun (c : Started SiteCode) (env : Env) (y : StrandId) : Nat → Machine SourcePt → Option (Machine SourcePt)
  | 0, u => some u
  | n + 1, u => (stepBy c env.solo u y).bind (soloRun c env y n)

private theorem solo_seen {fn : String} {os : List SiteOffset} {start : Machine SourcePt} {initial : Ledger} :
    ∀ (n : Nat) {u u' : Machine SourcePt} {seen : List (Option Nat)} {L : Ledger},
      OffsetsSeen c env y fn os start initial u seen L → soloRun c env y n u = some u' →
        ∃ seen' L', OffsetsSeen c env y fn os start initial u' seen' L'
  | 0, _, _, _, _, path, run => by
    obtain rfl := Option.some.inj run
    exact ⟨_, _, path⟩
  | n + 1, _, _, _, _, path, run => by
    obtain ⟨_, step, run⟩ := Option.bind_eq_some_iff.mp run
    exact solo_seen n (path.step step) run

/-- Where a taken member, run alone, comes to stand at the first statement of a site
inside it, the entry told of the site's join has its value. -/
theorem solo_arrives {start u : Machine SourcePt} {j n : Nat} (starts : MemberStarts c env m₀ g j y start)
    (run : soloRun c env y n start = some u) {ctx : MemberCtx} {σ : SourceSite}
    (stands : standsAt y ctx.f.name σ.first u = true) (r : String) :
    ∃ v, SiteValue c env m₀ g j (ctx.joinPlace σ r) v := by
  have none_ : ∀ {i : Nat} {o : SiteOffset}, (ctx.joinPlace σ r).offsets[i]? ≠ some o := by
    intro i o at_
    have at_ : ([] : List SiteOffset)[i]? = some o := at_
    simp at at_
  obtain ⟨seen, L, path⟩ := solo_seen n
    (OffsetsSeen.start (c := c) (env := env) (y := y) (fn := (ctx.joinPlace σ r).fn)
      (os := (ctx.joinPlace σ r).offsets) (start := start)
      (initial := (ledgerAt c env m₀).step c.code m₀ (.strand g.act.1) start)) run
  exact ⟨fun _ => 0, fun i o at_ => (none_ at_).elim,
    y, start, u, seen, starts, L, path, stands, fun i o at_ => (none_ at_).elim⟩

#print axioms arrived_reads
#print axioms solo_arrives

end Kernel.CallProof
